#!/usr/bin/env python3
"""Exact quadratic weighted lifts. Run python3 -IBO alongside verify_division_law.py."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import gcd, lcm, prod
from pathlib import Path
from runpy import run_path


base = run_path(str(Path(__file__).with_name("verify_division_law.py")))
Q, D = base["Q"], base["D"]
primes, fillings, character = base["primes"], base["fillings"], base["character"]
check = base["check"]
PARAMS = (0, 1, 2, 4)                # b = 2*s
PRIMES = (2, 3, 5, 7, 11, 13)


@lru_cache(None)
def scale(m):
    return prod(2*(p-1) for p in primes(m))


@lru_cache(None)
def raw(ps, r, t, b):
    # The unprocessed primes are ps. A retained prime stays in the filling
    # modulus r. Deleting it also removes every power of it from r.
    if not ps:
        return fillings(r, t)
    p, tail = ps[0], ps[1:]
    h = r
    while h % p == 0:
        h //= p
    keep = raw(tail, r, t, b)
    drop = raw(tail, h, t % h, b)
    shift = raw(tail, h, p*t % h, b)
    return tuple(2*(p-1)*x+b*(y-z) for x, y, z in zip(keep, drop, shift))


@lru_cache(None)
def compare(ps, r, t, b):
    row = raw(ps, r, t, b)
    if b in (0, 2):
        endpoint = base["raw"](ps, r, t)[b//2]
        check(row == tuple(v << len(ps) for v in endpoint), "endpoint")
    for d, z in zip(D, row):
        f = abs(d) if d % 4 == 1 else 4*abs(d)
        want = 0
        if r % f == 0:
            want = character(d, t)*prod(
                2*(p-1)+(b*(1-character(d, p)) if f % p else 0) for p in ps)
        check(z == want, "Euler", d, ps, r, t, b)
    return row


def value(t, m, b):
    r = gcd(m, Q)
    return compare(primes(m), r, t % r, b)


def lifts(t, m, a):
    for k in range(a):
        u = t+k*m
        g = gcd(u, a*m)
        yield u//g, a*m//g


def step(t, m, p, b):
    den = p if m % p == 0 else 2*(p-1)+b
    for u, n in lifts(t, m, p):
        num = 1 if m % p == 0 else (b if n == m else 2)
        yield u, n, num, den


def prime_tests():
    count = 0
    for m in range(1, Q+1):
        if Q % m:
            continue
        for t in range(m):
            if gcd(t, m) != 1:
                continue
            for b in PARAMS:
                target = value(t, m, b)
                for p in PRIMES:
                    S = [0]*len(D)
                    mass = 0
                    for u, n, num, den in step(t, m, p, b):
                        mass += num
                        factor = num*(scale(m*p)//scale(n))
                        for i, z in enumerate(value(u, n, b)):
                            S[i] += factor*z
                    k = den*(scale(m*p)//scale(m))
                    check(mass == den and S == [k*z for z in target], "lift", t, m, p, b)
                    count += len(D)
    return count


def iterate(t, m, order, b):
    law = {(t, m): F(1)}
    for p in order:
        new = {}
        for (u, n), weight in law.items():
            for v, r, num, den in step(u, n, p, b):
                new[v, r] = weight*F(num, den)
        check(len(new) == p*len(law), "distinct lifts")
        law = new
    return law


def direct(m, n, order, b):
    # n is the final reduced denominator. Read off the first step at
    # which each prime enters the denominator, independently of the rest.
    w = F(1)
    for p in set(order):
        e = order.count(p)
        if m % p == 0:
            w /= p**e
            continue
        j, x = 0, n
        while x % p == 0:
            x //= p
            j += 1
        den = 2*(p-1)+b
        w *= F(b, den)**(e-j)
        if j:
            w *= F(2, den*p**(j-1))
    return w


def composite_tests():
    count = tests = 0
    for t, m in ((0, 1), (3, 4), (1, 5), (5, 12), (37, 105), (17, 420)):
        for order in ((2, 3), (2, 2, 3), (2, 3, 3), (2, 2, 2), (5, 7),
                      (2, 2, 11), (7, 11), (3, 3, 5, 5)):
            for b in PARAMS:
                expected = {(u, n): direct(m, n, order, b)
                            for u, n in lifts(t, m, prod(order))}
                check(sum(expected.values()) == 1, "composite mass")
                common = lcm(scale(m), *(w.denominator*scale(n)
                                         for (_, n), w in expected.items()))
                sums = [0]*len(D)
                for (u, n), w in expected.items():
                    factor = w.numerator*(common//(w.denominator*scale(n)))
                    for i, z in enumerate(value(u, n, b)):
                        sums[i] += factor*z
                check(sums == [(common//scale(m))*z for z in value(t, m, b)],
                      "composite mean", t, m, order, b)
                tests += len(D)
                for perm in set(permutations(order)):
                    check(iterate(t, m, perm, b) == expected, "order", t, m, perm, b)
                    count += 1
    print("PASS", tests, "weighted composite identities")
    return count


def moments():
    count = 0
    for d, m, order in ((-1, 4, (3, 5, 7, 11)), (-3, 3, (2, 5, 7, 11))):
        i = D.index(d)
        for b in PARAMS:
            means = []
            for t in range(1, m):
                if gcd(t, m) == 1:
                    law = iterate(t, m, order, b)
                    means.append(sum(w*F(abs(value(u, n, b)[i]), scale(n))
                                     for (u, n), w in law.items()))
            want = prod(1+F(b*(1-character(d, p)), 2*(p-1)+b) for p in order)
            check(sum(means)/len(means) == want and all(x == want for x in means),
                  "first absolute moment", d, order, b)
            count += 1
            print("  d =", d, "a =", prod(order), "s =", F(b, 2), "moment =", want)
    return count


if __name__ == "__main__":
    print("PASS", prime_tests(), "weighted prime identities")
    print("PASS", composite_tests(), "ordered laws against the direct formula")
    print("PASS", moments(), "first absolute moments")
    print("PASS", compare.cache_info().currsize*len(D), "Euler evaluations")
