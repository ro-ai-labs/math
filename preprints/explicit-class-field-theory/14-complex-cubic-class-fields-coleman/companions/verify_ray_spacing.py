#!/usr/bin/env python3
"""A finite choice of separated coefficients on all signed level-27 quotients."""
from math import gcd, isqrt

from flint import acb, arb
from verify_cubic_sample27 import G, ONE, sample_weights

MODULI = (9, 9, 2)


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def add(a, b):
    return tuple((i+j) % n for i, j, n in zip(a, b, MODULI))


def scale(a, k):
    return tuple(k*i % n for i, n in zip(a, MODULI))


def phase(a, g):
    return (2*(a[0]*g[0]+a[1]*g[1])+9*a[2]*g[2]) % 18


def cyclic_groups():
    groups = {}
    for a in G[1:]:
        C = frozenset(scale(a, i) for i in range(18))
        groups.setdefault(C, a)  # least generating triple, lexicographically
    return groups


def all_groups(cyclic):
    # Generate the 3-primary subgroups by at most two cyclic generators.
    trivial = frozenset({ONE})
    odd = [trivial] + [C for C in cyclic if len(C) % 2]
    base = {frozenset(add(a, b) for a in A for b in B) for A in odd for B in odd}
    groups = base | {A | {add(a, (0, 0, 1)) for a in A} for A in base}
    check(len(groups) == 46 and sum(len(Y)**2 for Y in groups) == 52835, "subgroups")
    return groups


def main():
    _, damped = sample_weights(256)
    raw = {ONE: acb(1)}
    for (a, b, c), v in damped.items():
        if (a, b, c) == ONE:
            continue
        N = 88 if b % 3 else 68 if a % 3 else 48 if c else 40 if b else 28
        raw[a, b, c] = v*((2 if c else 3)**N)
    check(sum(abs(t-1) for t in raw.values()) < arb(10)**-18, "raw error")

    cyclic = cyclic_groups()
    groups = all_groups(cyclic)
    M = 1+sum(len(Y)**2 for Y in groups)
    E = (acb(0, arb.pi()/9)).exp()
    roots = [E**i for i in range(18)]
    coeff = {ONE: acb(1)}
    t = 0
    peak = 0
    for C, a in cyclic.items():
        n = len(C)
        B = 16*n*M
        p = 2 if n % 2 == 0 else 3
        D = 1
        while D < 128*len(G)*B:
            D *= p
        peak = max(peak, D)
        digits = []
        for j in range(n):
            t += 1
            digits.append(isqrt(2*(M*t**3)**2) % M)
        for i in range(n):
            if gcd(i, n) != 1:
                continue
            u = scale(a, i)
            q = (B+sum(k*roots[(i*j*(18//n)) % 18] for j, k in enumerate(digits)))/D
            check(u not in coeff and q.real > abs(q.imag), "weight", u)
            coeff[u] = raw[u]*q
    check(len(coeff) == len(G), "partition")

    # A row for each character subgroup, indexed by distinct restrictions of g.
    rows = {}
    count = 0
    bounds = []
    for Y in groups:
        keys = sorted(Y)
        row = {}
        for g in G:
            tag = tuple(phase(a, g) for a in keys)
            if tag not in row:
                x = sum(coeff[a]*roots[i] for a, i in zip(keys, tag))
                for y in row.values():
                    gap = abs(x-y)
                    check(gap > arb(1)/(20*peak), "gap", len(Y), g)
                    bounds.append(gap)
                    count += 1
                row[tag] = x
        check(len(row) == len(Y), "dual size")
        rows[Y] = row
    check(sum(rows[frozenset(G)].values()).contains(162), "sum")
    check(peak == 2**39 and count == 25939, "comparison count or denominator")
    check(all(gap > arb(2309)/10**13 for gap in bounds), "certified lower bound")
    check(any(gap < arb(2310)/10**13 for gap in bounds), "certified upper bound")
    print("M =", M, "largest denominator =", peak)
    print("minimum spacing across quotients", min(bounds).str(15))
    print("PASS", len(groups), "quotients,", count, "label pairs")


if __name__ == "__main__":
    main()
