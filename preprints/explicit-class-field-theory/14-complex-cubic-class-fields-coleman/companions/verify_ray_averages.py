#!/usr/bin/env python3
"""Finite arithmetic averages over Q. Run with python3 -IBO, no dependencies."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, gcd, prod


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


# An oversized period, not the least common conductor. Coordinates are
# (residue prime, prime power). The input list consists of d*q^2.
PLACES = ((2, 8), (3, 3), (5, 5), (7, 7), (11, 11))
Q = prod(q for p, q in PLACES)
DATA = ((-1, Fraction(1)), (3, Fraction(1, 2)), (5, Fraction(1, 2)),
        (15, Fraction(1, 4)), (7, Fraction(3, 8)))
WORDS = range(1 << len(DATA))


def signs(mask, x):
    return (-1)**((mask & x).bit_count() % 2)


def pattern(a):
    # Compute the word of local signs by factoring the positive integer a.
    # No conductor or primitive character tables enter this step.
    bits, p = 0, 3
    while a != 1:
        if p*p > a:
            p = a
        if a % p:
            p += 2
            continue
        a //= p
        for i, (d, q) in enumerate(DATA):
            u = d*q.numerator**2*pow(q.denominator, -2, p) % p
            r = pow(u, (p-1)//2, p)
            check(r in (1, p-1), "symbol", p, i)
            if r == p-1:
                bits ^= 1 << i
    return bits


def normalized(j, d, q):
    if d == -1:
        return q
    t, n = 1-d*q*q, 16+8*j
    f = sum(comb(2*k, k)*(t/4)**k for k in range(n+1))
    check(f > 0 and abs(1-(1-t)*f*f) <= abs(t)**(n+1), "binomial", j, d)
    return q*f


def radical(mask):
    d = prod(d for i, (d, _) in enumerate(DATA) if mask >> i & 1)
    r = prod(p for p in (3, 5, 7) if d % (p*p) == 0)
    return d//(r*r), r


def project(units):
    # First method: direct product and translation averages in sign tuples.
    # A dict encodes sum_d v[d] sqrt(d), taking positive or positive imaginary roots.
    old = {1}
    image = {y: {1: Fraction(1)} for y in set(units.values())}
    for j in range(1, len(DATA)+1):
        mask = (1 << j)-1
        counts = Counter(y & mask for y in units.values())
        kernel = Counter({y: n for y, n in counts.items() if not (y & (mask >> 1))})
        check(len(set(counts.values())) == 1, "uniform image", j)
        check(all((y ^ h) in counts for y in counts for h in kernel), "translations")
        q = [normalized(j, d, z) for d, z in DATA[:j]]
        raw = {}
        for y in counts:
            v = {1: Fraction(1)}
            for i, (e, _) in enumerate(DATA[:j]):
                new = defaultdict(Fraction)
                for d, x in v.items():
                    r = gcd(d, e)
                    new[d] += x/2
                    new[d*e//(r*r)] += x*signs(1 << i, y)*q[i]*r/2
                v = new
            raw[y] = v

        # Second method: retain exponent tuples whose radical is new.
        expected = defaultdict(Fraction)
        for word in range(1 << j):
            d, r = radical(word)
            if d not in old:
                expected[d] += r*prod(z for i, z in enumerate(q) if word >> i & 1)/(1 << j)
        reduced = {y: {} for y in counts}
        for y, v in raw.items():
            for d, x in v.items():
                avg = sum(n*raw[y ^ h][d] for h, n in kernel.items())/sum(kernel.values())
                dword = next(w for w in range(1 << j) if radical(w)[0] == d)
                check(x-avg == signs(dword, y)*expected.get(d, 0), "project", j, y, d)
                if x != avg:
                    reduced[y][d] = x-avg
        for y in image:
            check(not image[y].keys() & reduced[y & mask].keys(), "repeat", y)
            image[y].update(reduced[y & mask])
        old.update(expected)
        check(len(old) == len(counts), "image", j)
        print("stage", j, "patterns", len(counts), "kernel", len(kernel),
              "new characters", len(expected))
    check(len(image[0]) == 16 and all(z > 0 for z in image[0].values()), "coverage")
    B = max(z.denominator for v in image.values() for z in v.values())
    check(not (B & (B-1)) and all(B % z.denominator == 0 for v in image.values()
                                 for z in v.values()), "dyadic")
    return {y: {d: int(B*z) for d, z in v.items()} for y, v in image.items()}


def extend(units, image):
    # For each missing-coordinate pattern, group all independent unit fillings
    # by the resulting sign tuples. All these counts are computed before
    # introducing any primitive conductor.
    table = defaultdict(Counter)
    for x, y in units.items():
        for mask in range(1 << len(PLACES)):
            key = tuple(x % q if mask >> j & 1 else 0
                        for j, (p, q) in enumerate(PLACES))
            table[key][y] += 1
    index = {radical(w)[0]: w for w in WORDS}
    avgs = {}
    for key, counts in table.items():
        n = sum(counts.values())
        check(n == prod(q-q//p for z, (p, q) in zip(key, PLACES) if not z), "fillings")
        row = []
        for word in WORDS:
            a = sum(ny*signs(word, y) for y, ny in counts.items())
            check(a % n == 0, "extension", key, word)
            row.append(a//n)
        # Extend the projected product independently, one radical at a time.
        for d, z in image[0].items():
            val = sum(k*image[y][d] for y, k in counts.items())
            check(val == n*z*row[index[d]], "projected filling", key, d)
        avgs[key] = row
    return [avgs[tuple(x % q if x % p else 0 for p, q in PLACES)] for x in range(Q)]


# Independent comparison by primitive quadratic discriminants and reciprocity.
def conductor(d):
    return abs(d) if d % 4 == 1 else 4*abs(d)


def primitive(d, x):
    if gcd(x, conductor(d)) != 1:
        return 0
    z = -1 if d % 4 == 3 and x % 4 == 3 else 1
    for p in (3, 5, 7):
        if d % p == 0 and pow(x, (p-1)//2, p) == p-1:
            z = -z
    return z


def main():
    units = {a: pattern(a) for a in range(1, Q) if gcd(a, Q) == 1}
    check(len(units) == 1920 and units[Q-1] == 1, "sign")
    image = project(units)
    ext = extend(units, image)
    T = image[0]
    # Removing a local coordinate must average the product as a whole.
    check(ext[2][1] == ext[2][2] == 0 and ext[2][3] == -1, "correlation at 2")
    check(ext[0][14] == 1 and all(ext[11]), "redundancy and spare prime")

    divs = [m for m in range(1, Q+1) if Q % m == 0]
    averaged = generator_tests = 0
    for word in WORDS:
        d = radical(word)[0]
        f = conductor(d)
        check(Q % f == 0 and d in T, "conductor support")
        col = [row[word] for row in ext]
        check(all(z == primitive(d, x) for x, z in enumerate(col)), "primitive", word)
        for m in divs:
            # One full translation period for every g mod m, including nonunits.
            sums = [sum(col[g::m]) for g in range(m)]
            for g, a in enumerate(sums):
                target = Q//m*primitive(d, g) if m % f == 0 else 0
                check(a == target, "signed mean", word, m, g)
                check(a+sums[-g % m] == (2*target if d > 0 else 0), "unsigned mean", word, m, g)
                generator_tests += gcd(g, m) == 1
                averaged += 1
    print("PASS", Q, "residues,", len(WORDS)*Q, "word values,", len(divs), "moduli")
    print("PASS", averaged, "means per sign choice, including", generator_tests, "unit labels")
    print("Surviving signed/unsigned characters at g=1:")
    index = {radical(w)[0]: w for w in WORDS}
    for m in (1, 3, 4, 8, 11, 12, 105, 420, Q):
        a = [sum(row) for row in zip(*ext[1 % m::m])]
        b = [sum(row) for row in zip(*ext[-1 % m::m])]
        print(m, sum(bool(a[w]) for w in index.values()),
              sum(bool(a[w]+b[w]) for w in index.values()))


if __name__ == "__main__":
    main()
