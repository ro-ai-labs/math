"""Prime saturation for the real cyclotomic unit in octahedral_periods.tex.

Run python3 -B verify_real_saturation.py with python-flint 0.9.0.
Test primitive Phi_d relations at odd primes p != 3 and a fourth-power
obstruction at 2. The index bounds and the prime 3 are handled on paper.
"""

from argparse import ArgumentParser
from collections import Counter
from math import gcd, isqrt

from flint import nmod, nmod_poly


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def primes(bound):
    sieve = bytearray([1]) * (bound + 1)
    for r in range(2, isqrt(bound) + 1):
        if sieve[r]:
            sieve[r*r::r] = bytes((bound - r*r)//r + 1)
    return (p for p in range(2, bound + 1) if sieve[p])


def factor_support(k):
    factors = set()
    r = 2
    while r*r <= k:
        if k % r == 0:
            factors.add(r)
            while k % r == 0:
                k //= r
        r += 1
    if k > 1:
        factors.add(k)
    return factors


def eligible(d, bound, limit):
    for p in primes(limit):
        if p in (2, 3):
            continue
        f = next(i for i in range(1, d) if pow(p, i, d) == 1)
        if p**f <= bound:
            yield p, f


def relations(d, p, f):
    """Check that the factors all have degree ord_d(p) and give Phi_d."""
    x = nmod_poly([0, 1], p)
    phi = x**(2*d//3) + x**(d//3) + 1
    _, factors = phi.factor()
    test = nmod_poly([1], p)
    rows = []
    for g, e in factors:
        require(g.degree() == f and int(g[f]) == 1 and e == 1, "factor degree")
        test *= g
        quotient, rem = divmod(x**d-1, g)
        require(not rem, "factor division")
        rows.append(tuple(map(int, quotient.coeffs())))
    require(test == phi and len(set(rows))*f == 2*d//3, "missing factors")
    return rows


def reductions(C, p):
    """Produce proved primes ell and primitive C-th roots in F_ell."""
    for k in range(2, 100_001, 2):
        n = C*p*k
        ell = n+1
        if pow(2, n, ell) != 1:
            continue
        divisors = {3, 11, 31, p} | factor_support(k)
        for base in range(2, 514):
            if pow(base, n, ell) != 1:
                break
            if any(pow(base, n//r, ell) == 1 for r in divisors):
                continue
            # This unit has order ell-1, which proves primality.
            z = pow(base, n//C, ell)
            require(pow(z, C, ell) == 1 and
                    all(pow(z, C//r, ell) != 1 for r in (3, 11, 31)), "root order")
            yield ell, z
            break


def eta(a):
    """Quadratic character of discriminant 341."""
    if gcd(a, 341) != 1:
        return 0
    return 1 if (pow(a, 5, 11) == 1) == (pow(a, 15, 31) == 1) else -1


HALF = [eta(i) for i in range(1, 171)]


def evaluate(d, ell, z):
    """All shifts of W/tau W, with z the specified primitive (341*3*d)-th root.

    Write z = x*y with x of order 341 and y of order R = 3*d by CRT.
    Group the norm factors by signs in each CRT component. For a mod 341
    and b = 2**j mod R the four factors for (+/-a, +/-b) multiply to
    (y**b + y**(-b) - x**a - x**(-a))**2.
    """
    R = 3*d
    x = pow(z, R*pow(R, -1, 341), ell)
    y = pow(z, 341*pow(341, -1, R), ell)
    require(x*y % ell == z and pow(x, 341, ell) == pow(y, R, ell) == 1, "CRT")
    polys = {s: nmod_poly([1], ell) for s in (-1, 1)}
    trace = (x + pow(x, -1, ell)) % ell
    prev, now = 2, trace
    for sign in HALF:
        if sign:
            polys[sign] *= nmod_poly([-now, 1], ell)
        prev, now = now, (trace*now - prev) % ell
    require(all(poly.degree() == 75 for poly in polys.values()), "coset cardinalities")

    t = (y + pow(y, -1, ell)) % ell
    u = []
    for _ in range(d):
        u.append(int((polys[1](t)/polys[-1](t))**2))
        t = (t*t - 2) % ell
    require(all(u), "a unit reduced to zero")
    # Independent trace check. The base norm is epsilon^(-4),
    # epsilon = (277 + 15*sqrt(341))/2 has trace 277 and norm 1.
    v = 1
    for a in u:
        v = v*a % ell
    require((v + pow(v, -1, ell) - ((277**2-2)**2-2)) % ell == 0, "base norm")
    return u


def dyadic():
    for d, ell, z in ((3, 122761, 98248), (9, 441937, 116355), (27, 441937, 302635)):
        C = 341*3*d
        require(ell % (8*C) == 1 and all(ell % i for i in range(2, isqrt(ell)+1)),
                "dyadic test prime")
        require(pow(z, C, ell) == 1 and all(pow(z, C//r, ell) != 1 for r in (3, 11, 31)),
                "dyadic root order")
        values = evaluate(d, ell, z)
        v = values[0] * pow(values[d//3], -1, ell) % ell
        require(pow(v, (ell-1)//4, ell) == ell-1, "fourth-power obstruction")
    print("Fourth powers up to sign excluded at d=3,9,27.")


def survives(row, residues):
    require(len(row) <= len(residues), "relation length")
    y = 1
    for a, b in zip(row, residues):
        y *= b**a
    return y == 1


def check_layer(d, bound, limit):
    counts = Counter()
    maps = 0
    tests = 0
    largest = 0
    for p, f in eligible(d, bound, limit):
        rows = relations(d, p, f)
        counts[f] += 1
        tests += len(rows)
        for ell, z in reductions(341*3*d, p):
            maps += 1
            largest = max(largest, ell)
            values = evaluate(d, ell, z)
            residues = [nmod(v, ell)**((ell-1)//p) for v in values]
            rows = [row for row in rows if survives(row, residues)]
            if not rows:
                break
        require(not rows, f"unresolved relation at d={d}, p={p}")
    if d != 27 or limit == 4_000_000:
        expected = {3: (1, 2), 9: (70, 409), 27: (31617, 425030)}
        require((sum(counts.values()), tests) == expected[d], "sieve coverage")
    print(f"d={d}, bound={bound}, eligible primes by factor degree {dict(sorted(counts.items()))}")
    print(f"PASS. Excluded {tests} relations for {sum(counts.values())} primes"
          f" using {maps} reductions, largest ell={largest}.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=4_000_000, help="prime bound at d=27")
    args = parser.parse_args()
    dyadic()
    check_layer(3, 8, 8)
    check_layer(9, 2749, 2749)
    check_layer(27, 15_700_000_000_000, args.limit)


if __name__ == "__main__":
    main()
