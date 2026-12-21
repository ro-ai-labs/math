"""Paper 07, Section 4.6. Simultaneous nonvanishing for prime class number.

Work in the quotient by (1 + delta*p*V_p) S_2(M) at the weight-two
Sturm bound. The Hecke translates of the sum of all the columns span
exactly the active newforms, because their coefficients are nonnegative.
All ranks and characteristic polynomials are computed over Q. Reductions
modulo the class number only test ramification of the Hecke fields.
"""

from math import gcd, prod

from flint import fmpz_mat, fmpz_poly, nmod_mat, nmod_poly
from sympy import divisors, factorint, isprime, nextprime

from .fricke_products import _cusp_rows, _dilate
from .fricke_rank import reduced_forms, theta


def _trace(p, h, stop):
    """Trace of a nontrivial class theta series and twice E, including constants."""
    principal = theta((1, 1, (p+1)//4), stop)
    E = [h] + [0]*stop
    signs = [pow(j, (p-1)//2, p) for j in range(p)]
    for d in range(1, stop+1):
        a = signs[d % p]
        if a:
            val = 2 if a == 1 else -2
            for n in range(d, stop+1, d):
                E[n] += val
    # Character orthogonality with inverse pairs counted once.
    diff = [h*x-y for x, y in zip(principal, E)]
    if any(v % 4 for v in diff):
        raise ArithmeticError("Nonintegral class trace")
    return [v//4 for v in diff], E


def _signed(H, E, M, primes, signs, stop):
    """Apply the signed product map S_eta to H, with E already doubled."""
    terms = fmpz_poly()
    for b in divisors(M):
        weight = prod(-e for t, e in zip(primes, signs) if b % t == 0)
        terms += weight*_dilate(H, b).mul_low(_dilate(E, M//b), stop+1)
    return [int(x) for x in terms.coeffs()] + [0]*(stop-terms.degree())


def _hecke(row, n, bound):
    """T_n in weight two for n prime to the level. Drop the constant term."""
    u = [0]*bound
    for d in divisors(n):
        k = n//d
        for m in range(1, bound//d+1):
            u[d*m-1] += d*row[k*m]
    return u


def _pivots(rows):
    """Find independent row indices and verify the full rank over Q."""
    A = fmpz_mat(rows)
    rank = A.rank()
    for prime in (65521, 65519, 65497):
        echelon, r = nmod_mat(A.transpose(), prime).rref()
        if r == rank:
            return [next(i for i, x in enumerate(row) if x)
                    for row in echelon.tolist()[:r]]
    raise ArithmeticError("Rational rank not attained by trial primes")


def _polynomial(old, basis, images):
    """Characteristic polynomial on the quotient by the old rows."""
    source = old + basis
    piv = _pivots(fmpz_mat(source).transpose().tolist())
    if len(piv) != len(source):
        raise ArithmeticError("Source rank mismatch")

    def restrict(rows):
        return fmpz_mat([[row[j] for j in piv] for row in rows]).transpose()

    U = restrict(source).solve(restrict(images)).transpose()
    if U*fmpz_mat(source) != fmpz_mat(images):
        raise ArithmeticError("Hecke action failed at Sturm bound")
    poly = type(U)([row[len(old):] for row in U.tolist()]).charpoly()
    if any(a.denominator != 1 for a in poly.coeffs()):
        raise ArithmeticError("Nonintegral characteristic polynomial")
    return fmpz_poly([a.numerator for a in poly.coeffs()])


def _simple_degrees(poly, h):
    """Count simple roots mod h, then use individual rational factors."""
    def simple(g):
        red = nmod_poly([int(a % h) for a in g.coeffs()], h)
        return sum(f.degree() for f, m in red.factor()[1] if m == 1)

    lower = sum(g.degree() for g, m in poly.factor()[1] if m == 1 and simple(g))
    return simple(poly), lower


def _moments(p, M, h, primes, signs, split, power, stop):
    """Yield Tr(x^i S_eta(h_rho)) for i=0,...,power and x=a_split(h_rho)."""
    if not isprime(split) or pow(split, (p-1)//2, p) != 1:
        raise ValueError("Expected a split prime")
    H, E = _trace(p, h, stop*split**power)
    if H[split] != -1:
        raise ValueError("Expected a nonprincipal prime class")
    E = E[:stop+1]
    for i in range(power+1):
        yield _signed(H[:stop+1], E, M, primes, signs, stop)
        if i < power:
            # Weight one, chi(split) = 1. Act before taking signed products.
            H = [H[split*n] + (H[n//split] if n % split == 0 else 0)
                 for n in range((len(H)-1)//split+1)]


def _support_rank(p, M, h, primes, signs, split, old, ns, bound):
    """Restrict scalars by pairing the power basis with its trace dual."""
    d = (h-1)//2
    blocks = [[_hecke(row, n, bound) for n in ns] for row in
              _moments(p, M, h, primes, signs, split, 2*d-2, bound*max(ns))]
    rows = []
    for i in range(d):
        rows.extend([0]*(bound*i) + row + [0]*(bound*(d-1-i)) for row in old)
        rows.extend([a for j in range(d) for a in blocks[i+j][r]]
                    for r in range(len(ns)))
    return fmpz_mat(rows).rank() - d*len(old)


def simultaneous(p, M, signs, split=None):
    """Return certificates for one sign choice in increasing order of t | M.

    The default result gives a lower bound on the number of simultaneous
    rows. If the bound is inconclusive, supply a small split nonprincipal
    prime to compute the exact single-column support. The extra calculation
    uses coefficients through split**(h-3) times the largest Hecke index
    times the Sturm bound and is intended for small h.
    """
    if p <= 3 or p % 4 != 3 or not isprime(p) or M < 1:
        raise ValueError("Invalid p or M")
    h = len(list(reduced_forms(p)))
    if h < 5 or not isprime(h):
        raise ValueError("Expected prime class number at least five")
    fac = factorint(M)
    primes = tuple(sorted(int(t) for t in fac))
    if any(v != 1 for v in fac.values()) or any(pow(t, (p-1)//2, p) != p-1 for t in primes):
        raise ValueError("M must be a squarefree product of inert primes")
    if len(signs) != len(primes) or any(t not in (-1, 1) for t in signs):
        raise ValueError("Expected one sign per auxiliary prime")
    mindex = prod(t+1 for t in primes)
    bound = (p+1)*mindex//6
    delta = (-1)**(len(primes)+1)
    old = [[a + (delta*p*r[j//p-1] if j % p == 0 else 0)
            for j, a in enumerate(r, 1)] for r in _cusp_rows(M, bound, mindex)]
    good = [n for n in range(1, bound+1) if gcd(n, p*M) == 1]

    def source(stop):
        H, E = _trace(p, h, stop)
        row = _signed(H, E, M, primes, signs, stop)
        if row[0] != 0 or row[1] != h*((h-1)//2):
            raise ArithmeticError("Invalid trace")
        return row

    row = source(bound*bound)
    translates = [_hecke(row, n, bound) for n in good]
    piv = _pivots(old + translates)
    if piv[:len(old)] != list(range(len(old))):
        raise ArithmeticError("Oldspace rank mismatch")
    idx = [j-len(old) for j in piv[len(old):]]
    basis = [translates[j] for j in idx]
    ns = [good[j] for j in idx]
    dim = len(basis)
    d = (h-1)//2
    if dim < (1 + M % 2)*d:
        raise ArithmeticError("Active space below theoretical bound")

    q = 2
    while p*M % q == 0:
        q = int(nextprime(q))
    stop = q*max(ns)*bound
    if len(row) <= stop:
        row = source(stop)
    images = []
    for n in ns:
        u = _hecke(row, q*n, bound)
        if n % q == 0:
            u = [a + q*b for a, b in zip(u, _hecke(row, n//q, bound))]
        images.append(u)
    poly = _polynomial(old, basis, images)
    simple, lower = _simple_degrees(poly, h)
    result = dict(p=p, M=M, h=h, signs=signs, bound=bound, dim=dim, q=q,
                  simple=simple, lower=lower, polynomial=poly)
    if lower == dim:
        result["support"] = dim
    elif split is not None:
        rank = _support_rank(p, M, h, primes, signs, split, old, ns, bound)
        support, rem = divmod(rank, d)
        if rem or not lower <= support <= dim:
            raise ArithmeticError("Inconsistent single-column dimension")
        result.update(split=split, trace_rank=rank, support=support)
    return result
