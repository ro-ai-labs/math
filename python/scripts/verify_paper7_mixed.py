"""Exact mixed square tests in the Hecke algebra of Paper 07.

The inputs are binary theta series and weight-two Hecke recurrences.
No period, L-value, or quaternionic ideal computation is used.
"""

from itertools import combinations, product
from math import gcd, prod

from flint import fmpq_mat, fmpz_mat, fmpz_poly
from sympy import factorint

from ecdlp_barriers.fricke_simultaneous import _hecke, _pivots, _signed, _trace
from verify_paper7_class_derivative import ordered_theta


def projectors(p, M, primes, signs, h, bound, rows):
    """Return P and P'(z) times each spectral coefficient at T_2=z mod P."""
    # The trace generates the active space under good Hecke operators.
    trace, E = _trace(p, h, 2 * bound**2)
    source = _signed(trace, E, M, primes, signs, 2 * bound**2)
    translates = [_hecke(source, n, 2 * bound) for n in range(1, bound + 1)
                  if gcd(n, p * M) == 1]
    piv = _pivots([r[:bound] for r in translates])
    basis = fmpz_mat([translates[j][:bound] for j in piv])
    images = [_hecke([0] + translates[j], 2, bound) for j in piv]
    columns = _pivots(basis.transpose().tolist())

    def restrict(matrix):
        return fmpz_mat([[r[j] for j in columns] for r in matrix.tolist()]).transpose()

    def coordinates(vectors):
        mat = fmpz_mat(vectors)
        sol = restrict(basis).solve(restrict(mat)).transpose()
        if sol * basis != mat:
            raise ArithmeticError("Outside trace space at Sturm precision")
        return sol

    op = coordinates(images)
    coeff = coordinates(rows)
    cp = op.charpoly()
    if any(v.denominator != 1 for v in cp.coeffs()):
        raise ArithmeticError("Nonintegral polynomial")
    P = fmpz_poly([v.numerator for v in cp.coeffs()])
    if P.gcd(P.derivative()).degree() != 0:
        raise ArithmeticError("T_2 must have simple spectrum for this check")

    first = fmpq_mat([[r[0]] for r in basis.tolist()])
    # First coefficients of the powers of T_2 acting on every input.
    moments = []
    for _ in range(P.degree()):
        vals = (coeff * first).entries()
        if any(v.denominator != 1 for v in vals):
            raise ArithmeticError("Nonintegral moment")
        moments.append([v.numerator for v in vals])
        first = op * first
    # Substitute T_2 into (P(T)-P(z))/(T-z), then read a_1.
    polynomials = [fmpz_poly(P.coeffs()[j+1:]) for j in range(P.degree())]
    return P, [sum(x * a for x, a in zip(polynomials, vec)) for vec in zip(*moments)]


def cyclic_product(left, right, P):
    """Multiply modulo P(z) and 1 + x + ... + x^(h-1), h prime."""
    h = len(left)
    result = [sum(left[i] * right[(j-i) % h] for i in range(h)) % P
              for j in range(h)]
    return [x - result[-1] for x in result]


def check(p, M, signs):
    primes = tuple(sorted(factorint(M)))
    bound = (p+1) * prod(q+1 for q in primes) // 6
    # In all test fields the class of a prime above two generates C.
    ts = ordered_theta(p, 2, bound)
    d, h = len(ts)-1, 2*len(ts)-1
    _, E = _trace(p, h, bound)

    def signed(a, b):
        return _signed(a, b, M, primes, signs, bound)

    single = [signed(t, E) for t in ts]
    mixed = [[signed(t, u) for u in ts] for t in ts]

    def index(j):
        return min(j % h, -j % h)

    def reduce_row(block):
        if any(r[0] != block[-1][0] for r in block):
            raise ArithmeticError("Noncuspidal product")
        return [[a-b for a, b in zip(r[1:], block[-1][1:])] for r in block]

    # Work in powers of zeta_h. The forms are 2 S_rho and 2^(r+1) G.
    data = {}
    for i in range(1, d+1):
        inv = pow(i, -1, h)
        data[i] = reduce_row([single[index(j*inv)] for j in range(h)])
    for i, j in combinations(range(1, d+1), 2):
        a, b = (i+j)*pow(2, -1, h), (i-j)*pow(2, -1, h)
        block = [[0]*(bound+1) for _ in range(h)]
        for u, w in product(range(h), repeat=2):
            r = block[(a*u+b*w) % h]
            for k, x in enumerate(mixed[index(u)][index(w)]):
                r[k] += x
        data[i, j] = reduce_row(block)

    P, values = projectors(p, M, primes, signs, h, bound,
                           [row for rows in data.values() for row in rows])
    out = {key: values[h*i:h*(i+1)] for i, key in enumerate(data)}
    for i, j in combinations(range(1, d+1), 2):
        lhs = cyclic_product(out[i, j], out[i, j], P)
        rhs = cyclic_product(out[i], out[j], P)
        if lhs != rhs or not any(lhs):
            raise ArithmeticError(f"Mixed period identity failed for {(p,M,signs,i,j)}")
    return P.degree(), d*(d-1)//2


def main():
    count = 0
    for p, M, dims in [(47, 1, [4]), (47, 5, [7, 5]), (151, 3, [11, 8]),
                       (103, 15, [12, 9, 9, 13])]:
        for signs, expected in zip(product((-1, 1), repeat=len(factorint(M))), dims, strict=True):
            dim, pairs = check(p, M, signs)
            if dim != expected:
                raise ArithmeticError("Unexpected active dimension")
            print(p, M, signs, dim, "rows,", pairs, "pairs", flush=True)
            count += dim * pairs
    print(count, "mixed square identities checked by exact spectral projection.")


if __name__ == "__main__":
    main()
