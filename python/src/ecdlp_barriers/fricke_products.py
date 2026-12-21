"""Paper 07. Exact and mod-2 tests for signed Fricke products at level pM.

For all choices of signs at the inert prime factors of a squarefree M,
compare the products against (1 + w p V_p) S_2(M) at the weight-two
Sturm bound, where w = (-1)^(omega(M)+1). At odd M also adjoin T_2
of every product. Saturating the old rows after truncation tests against
every integral vector in their rational span, even before imposing
integrality on later coefficients.
"""

import argparse
from functools import lru_cache
from itertools import product
from math import gcd, prod

from flint import fmpz_mat, fmpz_poly, nmod_mat
from sympy import factorint, isprime

from .fricke_rank import _dual, reduced_forms, theta
from .prime_winding import _plus_quotient


def _rank(rows, mod2=False):
    if not rows:
        return 0
    if mod2:
        return nmod_mat([[int(x) % 2 for x in row] for row in rows], 2).rank()
    return fmpz_mat(rows).rank()


def _saturate(rows):
    """Saturate the row span in the full coefficient lattice by column HNF."""
    if not rows:
        return []
    A = fmpz_mat(rows)
    n = A.nrows()
    # The first n rows of H are a basis of the column lattice of A.
    # In that basis the columns generate Z^n, so the resulting rows
    # are saturated and have the same rational span.
    H = A.transpose().hnf()
    G = fmpz_mat(H.tolist()[:n]).transpose()
    S, denominator = G.solve(A).numer_denom()
    if denominator != 1 or G*S != A or _rank(S.tolist(), mod2=True) != n:
        raise ArithmeticError("Oldspace saturation failed")
    return S.tolist()


def _manin(M):
    """Manin dual at squarefree level M and genus from the elliptic-point counts."""
    units = [u for u in range(1, M) if gcd(u, M) == 1]
    positions, rows = {}, []
    for c in range(M):
        for d in range(M):
            if (c, d) in positions or gcd(c, d, M) != 1:
                continue
            for u in units:
                positions[c*u % M, d*u % M] = len(rows)
            rows.append((c, d))

    def index(c, d):
        return positions[c % M, d % M]

    lookup, size = _plus_quotient(rows, index)
    relations = []
    e2 = e3 = 0
    for i, (c, d) in enumerate(rows):
        e2 += int(i == index(d, -c))
        e3 += int(i == index(d, -c-d))
        row = [0]*size
        for a, b in ((c, d), (d, -c-d), (-c-d, c)):
            col, sign = lookup[index(a, b)]
            row[col] += sign
        if any(row):
            relations.append(row)
    cusps = 2**len(factorint(M))
    genus, rem = divmod(12 + len(rows) - 3*e2 - 4*e3 - 6*cusps, 12)
    dual = _dual(relations, size)
    if rem or dual.ncols() != genus + cusps - 1:
        raise ArithmeticError("Inconsistent relative plus dimension")
    return genus, lookup, index, dual


def _cusp_rows(M, bound, index_M):
    """Get integral q-series spanning S_2(M) over Q through the requested bound."""
    if M == 1:
        return []
    genus, lookup, index, dual = _manin(M)
    if not genus:
        return []
    size = dual.nrows()

    def add_path(total, b, d, direction):
        r, s, sign = 1, 0, 1
        while d:
            q, rem = divmod(b, d)
            r, s = s, r + q*s
            i, factor = lookup[index(sign*r, s)]
            total[i] += direction*factor
            b, d, sign = d, rem, -sign

    # For gcd(x,M)=1 the cusps 0 and 1/x are equivalent. Pairing
    # T_n{0,1/x} with any plus dual gives the coefficients of a cusp
    # form. Include all upper triangular representatives also for n>=M.
    @lru_cache(maxsize=None)
    def paths(d, x, a):
        total = [0]*size
        for b in range(d):
            add_path(total, b, d, 1)
            add_path(total, a + b*x, d*x, -1)
        return total

    def hecke(n, x):
        # Replacing a by a+x permutes the terms modulo a translation by 1.
        terms = [paths(n//a, x, a % x) for a in range(1, n + 1)
                 if n % a == 0 and gcd(a, M) == 1]
        return [sum(col) for col in zip(*terms)]

    short = index_M//6
    selected, pivots = [], []
    for x in range(2, M):
        if gcd(x, M) != 1:
            continue
        vectors = fmpz_mat([hecke(n, x) for n in range(1, short + 1)])
        for k, row in enumerate((vectors*dual).transpose().tolist()):
            if _rank(pivots + [row]) > len(pivots):
                pivots.append(row)
                selected.append((x, k))
        if len(pivots) == genus:
            break
    if len(pivots) != genus:
        raise ArithmeticError(f"Closed paths do not span S_2({M})")
    result = []
    for x in sorted({x for x, _ in selected}):
        vectors = fmpz_mat([hecke(n, x) for n in range(1, bound + 1)])
        series = (vectors*dual).transpose().tolist()
        result.extend(series[k] for y, k in selected if x == y)
    if [row[:short] for row in result] != pivots:
        raise ArithmeticError("Cusp series extension failed")
    return result


def _theta_basis(p, bound):
    """Use one half-difference per nonprincipal inverse pair."""
    forms = list(reduced_forms(p))
    series = [theta(Q, bound) for Q in forms]
    twice_E = [sum(col) for col in zip(*series)]
    check = [len(forms)] + [0]*bound
    for d in range(1, bound + 1):
        chi = pow(d, (p - 1)//2, p)
        if chi == p - 1:
            chi = -1
        for n in range(d, bound + 1, d):
            check[n] += 2*chi
    if twice_E != check:
        raise ArithmeticError("Theta sum differs from the Eisenstein expansion")
    basis = []
    for (_, b, _), row in zip(forms[1:], series[1:]):
        if b > 0:
            diff = [u-v for u, v in zip(row, series[0])]
            if any(x % 2 for x in diff):
                raise ArithmeticError("Nonintegral theta half-difference")
            basis.append([x//2 for x in diff])
    if len(forms) != 2*len(basis) + 1 or _rank(basis, mod2=True) != len(basis):
        raise ArithmeticError("Incorrect mod-2 theta dimension")
    return basis, twice_E


def _dilate(row, b):
    """Substitute q^b in a polynomial including its constant coefficient."""
    coeffs = [0]*len(row)
    coeffs[::b] = row[:(len(row)-1)//b + 1]
    return fmpz_poly(coeffs)


def product_ranks(p, M):
    """Check all signs by exact ranks and by saturated reduction modulo 2."""
    if p <= 3 or p % 4 != 3 or not isprime(p):
        raise ValueError("Expected a prime p > 3 congruent to 3 modulo 4")
    if M < 1:
        raise ValueError("Expected a positive squarefree auxiliary level")
    factors = factorint(M)
    primes = tuple(sorted(int(t) for t in factors))
    if any(v != 1 for v in factors.values()) or any(pow(t, (p-1)//2, p) != p-1 for t in primes):
        raise ValueError("Expected a squarefree product of inert primes")
    index_M = prod(t + 1 for t in primes)
    bound = (p + 1)*index_M//6
    odd = M % 2 == 1
    length = 2*bound if odd else bound
    basis, twice_E = _theta_basis(p, length)
    d = len(basis)
    w = (-1)**(len(primes) + 1)
    old = _saturate([[x + (w*p*row[n//p - 1] if n % p == 0 else 0)
                      for n, x in enumerate(row, 1)]
                     for row in _cusp_rows(M, bound, index_M)])
    genus = len(old)

    # A product row has the factor 2 absorbed in the Eisenstein factor.
    divisors = [prod(t for t, bit in zip(primes, mask) if bit)
                for mask in product((0, 1), repeat=len(primes))]
    terms = {}
    for b in divisors:
        E = _dilate(twice_E, M//b)
        terms[b] = [_dilate(h, b).mul_low(E, length + 1) for h in basis]
    for signs in product((-1, 1), repeat=len(primes)):
        weights = {b: prod(-e for t, e in zip(primes, signs) if b % t == 0)
                   for b in divisors}
        products, translates = [], []
        for j in range(d):
            F = sum((weights[b]*terms[b][j] for b in divisors), fmpz_poly())
            products.append([F[n] for n in range(1, bound + 1)])
            if odd:
                translates.append([F[2*n] + (2*F[n//2] if n % 2 == 0 else 0)
                                   for n in range(1, bound + 1)])
        for mod2 in (False, True):
            if _rank(old + products, mod2) != genus + d:
                raise ArithmeticError(f"Product rank failure at {(p, M, signs, mod2)}")
            if odd and _rank(old + products + translates, mod2) != genus + 2*d:
                raise ArithmeticError(f"Doubling failure at {(p, M, signs, mod2)}")
    return dict(p=p, M=M, d=d, sturm_bound=bound, old_dimension=genus,
                signs=len(divisors), rank=d, rank_mod2=d,
                doubled_rank=2*d if odd else None, doubled_mod2=2*d if odd else None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("levels", nargs="+", type=int)
    args = parser.parse_args()
    for M in args.levels:
        print(product_ranks(args.p, M), flush=True)
