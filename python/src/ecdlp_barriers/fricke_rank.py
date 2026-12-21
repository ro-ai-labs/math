"""Paper 07. Exact class theta product ranks at level 2p.

All spaces in this calculation have trivial character in weight two.
Use integral coefficient vectors and rational rank throughout. The
theta sources are binary forms, the comparison spaces are constructed
independently by pairing rational Manin symbols with their duals.
"""

import argparse
from math import isqrt

from flint import fmpz_mat, fmpz_poly, nmod_mat, nmod_poly

from .prime_winding import PRIMES, _plus_quotient, _projective, prime_row, presentation


def reduced_forms(p):
    """Reduced positive forms of discriminant -p, including inverses and imprimitive forms."""
    for a in range(1, isqrt(p // 3) + 1):
        for b in range(-a, a + 1):
            c, rem = divmod(b*b + p, 4*a)
            if rem or c < a or (b < 0 and (abs(b) == a or a == c)):
                continue
            yield a, b, c


def theta(form, bound):
    """Count lattice points by 4aQ=(2ax+by)^2+p y^2, including Q=0."""
    a, b, c = form
    p = 4*a*c - b*b
    limit = isqrt(4*a*bound // p)
    coeffs = [0] * (bound + 1)
    for y in range(-limit, limit + 1):
        r = isqrt(4*a*bound - p*y*y)
        for x in range(-((r + b*y) // (2*a)), (r - b*y) // (2*a) + 1):
            coeffs[a*x*x + b*x*y + c*y*y] += 1
    return coeffs


def _rank(rows):
    return fmpz_mat(rows).rank() if rows else 0


def _double(row):
    """Substitute q^2 in a row indexed by positive powers."""
    return [0 if n % 2 else row[n//2 - 1] for n in range(1, len(row) + 1)]


def products(p):
    """Integral multiples of h E(2z), h(2z) E through the level-2p bound."""
    bound = (p + 1) // 2
    forms = list(reduced_forms(p))
    series = [theta(Q, bound) for Q in forms]
    twice_E = [sum(col) for col in zip(*series)]
    check = [len(forms)] + [0]*bound
    for d in range(1, bound + 1):
        chi = 1 if pow(d, (p-1)//2, p) == 1 else -1
        for n in range(d, bound + 1, d):
            check[n] += 2*chi
    if twice_E != check:
        raise ArithmeticError("Class sum disagrees with the Eisenstein series")
    principal = series[0]
    basis = [[x-y for x, y in zip(t[1:], principal[1:])]
             for (_, b, _), t in zip(forms[1:], series[1:]) if b > 0]
    if 2*len(basis) + 1 != len(forms) or _rank(basis) != len(basis):
        raise ArithmeticError("Incorrect class theta dimension")
    E = fmpz_poly(twice_E)
    E2 = fmpz_poly([twice_E[0]] + _double(twice_E[1:]))

    def multiply(h, g):
        poly = fmpz_poly(h) * g
        return [poly[n] for n in range(bound)]

    return ([multiply(h, E2) for h in basis],
            [multiply(_double(h), E) for h in basis], twice_E)


def _dual(relations, size):
    R = fmpz_mat(relations) if relations else fmpz_mat(0, size)
    D, dim = R.nullspace()
    return fmpz_mat([[D[i, j] for j in range(dim)] for i in range(size)])


def prime_cusp_rows(p, genus):
    """Span S_2(p) using T_n of closed symbols {0,1/x}, 1 <= x < p."""
    if not genus:
        return []
    rows, index = _projective(p, False)
    lookup, size = _plus_quotient(rows, index)
    dual = _dual(presentation(p)[0], size)

    def add_path(total, b, d, direction):
        r, s, sign = 1, 0, 1
        while d:
            q, rem = divmod(b, d)
            r, s = s, r + q*s
            i, factor = lookup[index(sign*r, s)]
            total[i] += direction*factor
            b, d, sign = d, rem, -sign

    def hecke(n, x):
        # n<p, so all upper triangular representatives occur.
        total = [0]*size
        for d in range(1, n+1):
            a, rem = divmod(n, d)
            if rem:
                continue
            for b in range(d):
                add_path(total, b, d, 1)
                add_path(total, a + b*x, d*x, -1)
        return total

    result = []
    for x in range(2, p):
        vectors = fmpz_mat([hecke(n, x) for n in range(1, (p+1)//2 + 1)])
        result.extend((vectors * dual).transpose().tolist())
        if _rank(result) == genus:
            return result
    raise ArithmeticError("Closed Manin paths did not span the prime level")


def weight_one_bound(p, low, genus, twice_E):
    """Bound dim S_1(p, chi) using the necessary condition E T_2(u/E) in S_2(p)."""
    if not genus:
        return 0
    modulus = 65521
    b = (p+1)//2
    m = b//2
    E = nmod_poly(twice_E, modulus)
    inv = E.inverse_series_trunc(b+1)
    chi = -1 if p%8==3 else 1

    def product(u):
        h = inv.mul_low(nmod_poly([0]+[int(x) for x in u], modulus), b+1)
        op = [int(h[2*n]+(chi*h[n//2] if n%2==0 else 0)) for n in range(1,m+1)]
        t = E.mul_low(nmod_poly(op, modulus), m)
        return [int(t[i]) for i in range(m)]
    w = [[int(x) for x in u[:m]] for u in low] + [product(u) for u in low]
    return 2*genus-nmod_mat(w, modulus).rank()


def rank_row(p, *, verify=False):
    """Ranks after new projection and after projection to the zero quotient."""
    if p % 4 != 3:
        raise ValueError("Expected p congruent to 3 modulo 4")
    dims = prime_row(p, verify=verify)
    F, H, twice_E = products(p)
    low = prime_cusp_rows(p, dims["gp"])
    old = low + [_double(row) for row in low]
    relations, vectors = presentation(p, True)
    wind = (fmpz_mat(vectors) * _dual(relations, len(vectors[0]))).transpose().tolist()
    base = low + wind
    size = dims["gp"] + dims["h2p"] - dims["hp"]
    if (_rank(old) != 2*dims["gp"] or _rank(wind) != dims["h2p"]
            or _rank(base) != size or _rank(old + wind) != dims["g2p"] - dims["z_new"]):
        raise ArithmeticError("Winding and degeneracy spaces disagree")

    def new_rank(sign):
        mixed = [[a - sign*b for a, b in zip(f, h)] for f, h in zip(F, H)]
        return _rank(old + mixed) - 2*dims["gp"]

    plus, minus = new_rank(1), new_rank(-1)
    correction = _rank(base + F) - size
    new_zero = _rank(old + wind + F) - (dims["g2p"] - dims["z_new"])
    upper = weight_one_bound(p, low, dims["gp"], twice_E)
    r = len(F)
    if upper < r or not plus <= new_zero <= correction:
        raise ArithmeticError("Inconsistent theta or new quotient rank")
    if not plus <= correction <= min(dims["z_triv"], r):
        raise ArithmeticError("Inconsistent projected rank")
    if p % 8 == 3 and (plus, minus, correction) != (r, r, r):
        raise ArithmeticError("Inert-prime rank mismatch")
    return dict(p=p, r=r, s1_upper=upper, z_p=dims["z_p"], z_new=dims["z_new"],
                plus=plus, minus=minus, new_zero=new_zero, correction=correction)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="repeat with a second winding presentation")
    parser.add_argument("primes", type=int, nargs="*", default=PRIMES)
    args = parser.parse_args()
    for i, p in enumerate(args.primes):
        row = rank_row(p, verify=args.verify)
        if i == 0:
            print(*row.keys())
        print(*row.values(), flush=True)


if __name__ == "__main__":
    main()
