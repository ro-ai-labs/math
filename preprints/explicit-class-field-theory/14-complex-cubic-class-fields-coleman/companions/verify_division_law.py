#!/usr/bin/env python3
"""Signed quadratic division law, with raw unit fillings. Run python3 -IBO."""
from functools import lru_cache
from itertools import combinations
from math import gcd, prod


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


Q = 420
ROOTS = (-1, 3, 5, 7)
D = tuple(prod(x for i, x in enumerate(ROOTS) if mask >> i & 1)
          for mask in range(16))
LIFTS = (2, 3, 5, 7, 11, 13, 4, 6, 12, 22, 35, 77)


def unit_word(a):
    # Evaluate all words from prime symbols on a positive integer prime to Q.
    out = [1]*len(D)
    p = 3
    while a != 1:
        if p*p > a:
            p = a
        if a % p:
            p += 2
            continue
        a //= p
        for i, d in enumerate(D):
            r = pow(d, (p-1)//2, p)
            check(r in (1, p-1), "symbol", d, p)
            out[i] *= 1 if r == 1 else -1
    return tuple(out)


UNITS = {a: unit_word(a) for a in range(1, Q) if gcd(a, Q) == 1}


@lru_cache(None)
def fillings(r, t):
    # The entire word uses a single simultaneous filling.
    lifts = [row for a, row in UNITS.items() if a % r == t]
    n = len(lifts)
    check(n, "empty fibre", r, t)
    sums = tuple(map(sum, zip(*lifts)))
    check(all(v % n == 0 for v in sums), "nonintegral average")
    return tuple(v//n for v in sums)


@lru_cache(None)
def primes(m):
    ps = []
    p = 2
    while m > 1:
        if m % p:
            p += 1
            continue
        ps.append(p)
        while m % p == 0:
            m //= p
    return tuple(ps)


def subsets(ps):
    for k in range(len(ps)+1):
        yield from combinations(ps, k)


@lru_cache(None)
def scale(ps):
    return prod(p-1 for p in ps)


@lru_cache(None)
def raw(ps, r, t):
    # r=gcd(m,Q). Deleting p-powers commutes with taking this gcd.
    # Return both endpoints multiplied by the common scale.
    zero = tuple(scale(ps)*v for v in fillings(r, t))
    one = [0]*len(D)
    for J in subsets(ps):
        h = r
        for p in J:
            while h % p == 0:
                h //= p
        c = scale(ps)//scale(J)
        for T in subsets(J):
            v = fillings(h, (t*prod(T)) % h)
            k = (-1)**len(T)*c
            for i, vi in enumerate(v):
                one[i] += k*vi
    return zero, tuple(one)


# Independent conductor formula, used only for comparison.
def character(d, t):
    if gcd(t, abs(d)) != 1 or (d % 4 == 3 and t % 2 == 0):
        return 0
    z = -1 if d % 4 == 3 and t % 4 == 3 else 1
    for p in (3, 5, 7):
        if d % p == 0:
            z *= 1 if pow(t, (p-1)//2, p) == 1 else -1
    return z


@lru_cache(None)
def compare(ps, r, t):
    zero, one = raw(ps, r, t)
    for i, d in enumerate(D):
        f = abs(d) if d % 4 == 1 else 4*abs(d)
        x = character(d, t) if r % f == 0 else 0
        y = x*prod(p-1 if f % p == 0 else p-character(d, p) for p in ps)
        check((zero[i], one[i]) == (scale(ps)*x, y), "Euler", d, ps, r, t)
    return zero, one


def value(m, t):
    check(gcd(m, t) == 1, "not reduced", m, t)
    r = gcd(m, Q)
    return compare(primes(m), r, t % r)


def main():
    check(len(UNITS) == 96 and len(set(UNITS.values())) == 16, "word coverage")
    tests = points = 0
    for m in range(1, Q+1):
        if Q % m:
            continue
        for t in range(1, m+1):
            if gcd(t, m) != 1:
                continue
            points += 1
            target = value(m, t)[1]
            for a in LIFTS:
                common = scale(primes(a*m))
                sums = [0]*len(D)
                for k in range(a):
                    b = t+k*m
                    g = gcd(b, a*m)
                    n = a*m//g
                    row = value(n, b//g)[1]
                    factor = common//scale(primes(n))
                    for i, z in enumerate(row):
                        sums[i] += factor*z
                check(sums == [a*(common//scale(primes(m)))*z for z in target],
                      "division", t, m, a)
                tests += len(D)
    # Character for -1 on the three lifts of 1/4.
    rows = [value(12, 1), value(12, 5), value(4, 3)]
    for s, expected in enumerate(((1, 1, -1), (2, 2, -1))):
        check([v[s][1] for v in rows] == [2*expected[0], 2*expected[1], expected[2]],
              "sign example", s)
    print("PASS", points, "points,", tests, "division identities at s=1")
    print("PASS", compare.cache_info().currsize*len(D), "Euler comparisons per endpoint")
    print("PASS negative control at 1/4 for -1 and a=3: means 1/3 at s=0, 1 at s=1")


if __name__ == "__main__":
    main()
