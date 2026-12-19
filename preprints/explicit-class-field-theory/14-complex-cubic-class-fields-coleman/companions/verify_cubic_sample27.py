#!/usr/bin/env python3
"""Signed cubic samples through conductor 27, using the norm lift in section 7."""
from itertools import product
from math import gcd

from flint import acb, arb, ctx, fmpz_poly

from verify_cubic_ray_kernel import check, flatten


# In characters of orders (9,9,2), the first two are the cubes of the last two.
ORDERS = (3, 3, 2, 9, 9)
LIFTS = ((76, 2, 2, -11, -5, 7), (3, -6, -9, 2, 2, -6),
         (76, -3, -6, -7, 8, -13))
G = list(product(range(9), range(9), range(2)))
ONE = (0, 0, 0)


def inputs(theta, z):
    def cubic(t):
        k = (250+46*theta+146*theta**2+(33+20*theta+4*theta**2)*t)/81
        return (theta**2-theta*t**2)*k**3

    def lift(t, j):
        A, B, C = LIFTS
        if j == 3:
            raw = (1+theta*t)/(1+theta/t)
            coeffs = [x+theta*y for x, y in zip(A, B)]
        else:
            raw = t
            coeffs = C
        scale = sum(c*t**k for k, c in enumerate(coeffs))/81
        return raw*scale**9

    return [
        {k: cubic(z**(3*k)) for k in (1, 2)},
        {k: z**(3*k)*((1-2*z**(3*k))/3)**3 for k in (1, 2)},
        {1: -3*((1+2*theta)/4)**2},
        *[{k: lift(z**k, j) for k in range(9) if gcd(k, 9) == 1} for j in (3, 4)]
    ]


def coefficients(data, n, N):
    roots = {k: flatten(u, n, N) for k, u in data.items()}
    row = []
    for a in range(n):
        term = acb(1)
        for k, root in roots.items():
            term *= root**((a*pow(k, -1, n)) % n)
        row.append(term)
    return row


def sample_weights(precision):
    ctx.prec = precision
    theta, = [z for z, m in fmpz_poly([-1, 1, 0, 1]).complex_roots() if z.imag > 0]
    z = (acb(0, 2*arb.pi()/9)).exp()
    data = inputs(theta, z)
    for i, limit in ((3, 233), (4, 94)):
        check(all(abs(t-1) < arb(limit)/1000 for t in data[i].values()), "ninth powers", i)
    weights = {ONE: acb(1)}
    for j in range(1, 6):
        N = 16+4*j+4*sum((n-1).bit_length() for n in ORDERS[:j])
        rows = [coefficients(data[i], ORDERS[i], N) for i in range(j)]
        factors = [range(n) if i < j else (0,) for i, n in enumerate(ORDERS)]
        fibres = {}
        for a in product(*factors):
            label = ((3*a[0]+a[3]) % 9, (3*a[1]+a[4]) % 9, a[2])
            term = acb(1)
            for i in range(j):
                term *= rows[i][a[i]]
            fibres.setdefault(label, []).append(term)
        check(len(fibres) == (3, 9, 18, 54, 162)[j-1], "size", j)
        check(all(len(v) == (1, 1, 1, 3, 9)[j-1] for v in fibres.values()), "fibre", j)
        err = arb(0)
        for a, terms in fibres.items():
            if a in weights:
                continue
            # Every new character has a nontrivial 3-part except at j=3.
            # At j=3 there is no redundancy, so the trivial-factor reset is exact.
            value = sum(terms)/len(terms)
            err += abs(value-1)
            weights[a] = value / ((2 if a[2] else 3)**N)
        check(err < arb(2)**(-10-j), "stage error", j)
        print("stage", j, "precision", N, "order", len(weights))

    return z, weights


def main():
    z, weights = sample_weights(3072)

    def orbit(g, level):
        return sum(w*z**((a*g[0]+b*g[1]) % 9)*(-1)**(c*g[2])
                   for (a, b, c), w in weights.items() if not (a % level or b % level))

    x = {g: orbit(g, 1) for g in G}
    check(sum(x.values()).contains(162), "sum of relative conjugates")
    lower = arb(10)**-497
    check(abs(x[7, 8, 0]-x[7, 5, 0]) < arb(10)**-496, 'close pair')
    for i, g in enumerate(G):
        for h in G[:i]:
            check(abs(x[g]-x[h]) > lower, "collision", g, h)
    for g in product(range(3), range(3), range(2)):
        traced = sum(x[a, b, c] for a, b, c in G if (a % 3, b % 3, c) == g)
        check(traced.overlaps(9*orbit(g, 3)), "trace to nine", g)
    sample = x[ONE]
    increment = abs(sample-orbit(ONE, 3))
    check(arb(6098)/10**23 < increment < arb(6099)/10**23, "increment")
    print("H(27)", sample.str(60))
    print("change from H(9)", increment.str(12))
    print("PASS 162 conjugates and 18 labelled traces at signed level 27")


if __name__ == "__main__":
    main()
