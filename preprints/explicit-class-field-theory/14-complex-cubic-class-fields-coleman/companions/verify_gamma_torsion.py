"""Finite residue and jump ranks, and a theta check for gamma_torsion.tex.

Run python3 -BO verify_gamma_torsion.py with python-flint 0.9.0.
Sparse elimination modulo a prime gives lower bounds on complementary
ranks over Q. For the one-period jumps we also sample the first derivative.
The finite checks do not prove analytic uniqueness, independence at all
derivative orders, or algebraicity at the cubic point.
"""

from itertools import product
from math import gcd, isqrt

from flint import acb, arb, ctx, fmpz


P = 1000003


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def odd_pair(n, indices):
    v = tuple(i % n for i in indices)
    neg = tuple(-i % n for i in indices)
    return min(v, neg), (1 if v < neg else -1 if neg < v else 0)


def sparse_add(row, key, value):
    z = (row.get(key, 0) + value) % P
    if z:
        row[key] = z
    else:
        row.pop(key, None)


def insert(pivots, row):
    while row:
        pivot = min(row)
        factor = row[pivot]
        if pivot not in pivots:
            scale = pow(factor, -1, P)
            pivots[pivot] = {k: scale*x % P for k, x in row.items()}
            return
        for k, x in pivots[pivot].items():
            sparse_add(row, k, -factor*x)


def distribution_rank(n, primes, dim):
    """Rank of the transformed distribution relations on odd arrays."""
    pivots = {}
    for p in primes:
        d = n//p
        for i, *vector in product(range(d), repeat=dim):
            # There are p positive lifts and p^(dim-1) negative lifts.
            row = {}
            scaled = tuple(p*x for x in vector)
            for j in range(p):
                key, sign = odd_pair(n, (i+j*d, *scaled))
                sparse_add(row, key, p**(dim-1)*sign)
            for lifts in product(range(p), repeat=dim-1):
                lifted = tuple(x+j*d for x, j in zip(vector, lifts))
                key, sign = odd_pair(n, (p*i, *lifted))
                sparse_add(row, key, -sign)
            insert(pivots, row)
    return len(pivots)


def quotient_bound(n, primes, dim):
    jordan = n**dim
    for p in primes:
        jordan -= jordan//(p**dim)
    target = jordan//2 if n > 2 else 0
    size = (n**dim-gcd(n, 2)**dim)//2
    upper = size-distribution_rank(n, primes, dim)
    require(upper == target, ("distribution", n, dim, target, upper))
    return upper


def divisors(k):
    for d in range(1, isqrt(k)+1):
        if k % d == 0:
            yield d
            if d*d != k:
                yield k//d


def axis_ranks(n, target):
    """Sample T_C(k,1) and the two blocks with weights 1 and k/N."""
    jumps, jets = {}, {}
    inverse_n = pow(n, -1, P)
    for k in range(1, 16*n*n+1):
        row = {}
        for m in divisors(k):
            key, sign = odd_pair(n, (k//m, m))
            sparse_add(row, key, sign*pow(m, -1, P))
        jet = {(0, key): value for key, value in row.items()}
        for key, value in row.items():
            sparse_add(jet, (1, key), value*k*inverse_n)
        insert(jumps, row)
        insert(jets, jet)
        if len(jumps) >= target and len(jets) >= 2*target:
            break
    require(len(jumps) == target, ("axis jumps", n, target, len(jumps)))
    require(len(jets) == 2*target, ("axis jets", n, 2*target, len(jets)))
    return len(jumps), len(jets), k


def residue_ranks(limit=16):
    require(fmpz(P).is_prime() and P > 16*limit**2, "modular prime")
    for n in range(2, limit+1):
        primes = [p for p in range(2, n+1) if n % p == 0 and fmpz(p).is_prime()]
        target = quotient_bound(n, primes, 3)
        directions = [(s, h) for s, h in product(range(n), repeat=2)
                      if gcd(gcd(s, h), n) == 1]
        pivots = {}
        for k in range(1, n**2+1):
            factors = [(d, pow(d, -2, P)) for d in divisors(k)]
            for s, h in directions:
                row = {}
                for d, coeff in factors:
                    key, sign = odd_pair(n, (k//d, d*s, d*h))
                    sparse_add(row, key, coeff*sign)
                insert(pivots, row)
            if len(pivots) >= target:
                break
        require(len(pivots) == target, ("residue", n, target, len(pivots)))
        jumps, jets, last = axis_ranks(n, quotient_bound(n, primes, 2))
        combined = len(pivots)+jumps
        if n == 11:
            require((len(pivots), jumps, combined) == (665, 60, 725),
                    ("level eleven", len(pivots), jumps, combined))
        print(f"PASS N={n} mixed {len(pivots)} through k={k}, "
              f"axis {jumps} and jets {jets} through k={last}, "
              f"sum of mixed and axis ranks {combined}.")


def multiplier_check():
    """Evaluate the two full rectangles and the q-side theta formula."""
    ctx.prec = 192
    real = arb(2)/3
    for _ in range(6):
        real -= (real**3+real-1)/(3*real**2+1)
    real += arb(0, abs(real**3+real-1))
    require(real.lower()**3+real.lower() < 1 < real.upper()**3+real.upper(),
            "cubic root bracket")
    theta = acb(-real/2, (1/real-real**2/4).sqrt())
    z = (2+theta)/11
    w = (5*z-1)/(11*z-2)
    q, r = ((2*y).exp_pi_i() for y in (z, w))
    u = arb(2)/3
    require(abs(q) < u and abs(r) < u, "nome bound")
    terms = 256
    # Each gamma log or symmetric single-axis log has absolute tail
    # bounded by twice the geometric remainder divided by (1-u)^2.
    tail = 2*u**(terms+1)/((terms+1)*(1-u)**3)

    def enclose(value):
        return value+acb(arb(0, tail), arb(0, tail))

    def gamma(j):
        return enclose(sum(((2*m*j*acb(1)/11).exp_pi_i()*q**m
                            -(-2*m*j*acb(1)/11).exp_pi_i()*r**m)
                           /(m*(1-q**m)*(1-r**m)) for m in range(1, terms+1)))

    def axis(j):
        return enclose(sum(2*(2*m*j*arb(1)/11).cos_pi()*q**m/(m*(1-q**m))
                           for m in range(1, terms+1)))
    for j in range(1, 11):
        x = arb(j)/11
        lhs = gamma(j)+gamma(-j)
        rhs = ((-1)**(j+1)*(2*(x*j+(z-w)/12)).exp_pi_i()
               *(2*x).sin_pi()/x.sin_pi()*(axis(j)-axis(2*j)-lhs).exp())
        require(abs(rhs-1) < arb("1e-40"), ("theta multiplier", j, rhs))
    print("PASS all ten theta multipliers at the cubic point to relative error < 1e-40.")


if __name__ == "__main__":
    residue_ranks()
    multiplier_check()
