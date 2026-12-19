#!/usr/bin/env python3
"""Check all exceptional projective actions of the Artin induction paper.

Phases are additive exponents modulo m. A point has a zero first
exponent, which chooses one representative of its projective line.
"""

from itertools import combinations, permutations, product
from math import comb, factorial, gcd


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def project(x, m):
    return tuple((a - x[0]) % m for a in x)


def act(g, x, m):
    p, e = g
    return project(tuple(x[p[i]] + e[i] for i in range(len(x))), m)


def verify(d, m, size, expected):
    identity = tuple(range(d))
    perms = list(permutations(identity))
    points = [(0,) + z for z in product(range(m), repeat=d - 1)]
    diagonals = [project(x, m) for x in product(range(m), repeat=d)
                 if sum(x) % m == 0]
    group = list(product(perms, sorted(set(diagonals))))
    require(len(group) == size, (d, m, "projective order"))

    orbits = {tuple(sorted({act(g, x, m) for g in group})) for x in points}
    require(len(orbits) == expected, "orbit count")
    require(all(len(s) == (4 if (d, m) == (3, 2) else d) for s in orbits),
            "system sizes")
    require(sum(map(len, orbits)) == len(points), "partition")
    actions = [tuple(p for p, _ in group)]
    for s in sorted(orbits):
        actions.append(tuple(tuple(s.index(act(g, x, m)) for x in s) for g in group))

    for action in actions:
        n = len(action[0])
        require(len(set(action)) == factorial(n), "symmetric image")
        moved = [sum(i != j for i, j in enumerate(p)) for p in action]
        for k, (p, z) in enumerate(group):
            pair = [i for i in identity if p[i] != i]
            if len(pair) != 2:
                continue
            rest = {z[i] for i in identity if p[i] == i}
            if len(rest) == 1 and (sum(z[i] for i in pair) - 2 * min(rest)) % m == 0:
                require(moved[k] == 2, "one complex place")
    for a, b in combinations(actions, 2):
        require(len(set(zip(a, b))) == size, "joint projective faithfulness")
        require(len({(p[0], q[0]) for p, q in zip(a, b)}) == len(a[0]) * len(b[0]),
                "transitive on pairs")
    extra = (identity, (1,) + (0,) * (d - 1))
    stable = sum({act(extra, x, m) for x in s} == set(s) for s in orbits)
    require(stable == (1 if gcd(d, m) == 1 else 0), "larger projective image")

    # The four-point permutation character equals one plus the cubic trace.
    if (d, m) == (3, 2):
        for p in perms:
            for z in product(range(2), repeat=3):
                if sum(z) % 2:
                    continue
                trace = sum((-1) ** z[i] for i in identity if p[i] == i)
                fixed = sum(act((p, z), x, 2) == x for x in points)
                require(fixed == 1 + trace, "quartic transfer")
    print(f"d={d} m={m}, projective order {size}, systems {[len(a[0]) for a in actions]}")


def check_quartic():
    # Multiplication by a = 5 - 2t + t^2 in Q[t]/(t^3 + t - 1).
    def mul_t(v):
        a, b, c = v
        return (c, a - c, b)

    def mul_a(v):
        w = mul_t(v)
        return tuple(5 * i - 2 * j + k for i, j, k in zip(v, w, mul_t(w)))

    basis = [tuple(int(i == j) for j in range(3)) for i in range(3)]
    A = [mul_a(v) for v in basis]
    require(tuple(2 * i + j for i, j in zip(A[0], mul_t(A[0]))) == (11, 0, 0),
            "radicand")
    trace = sum(A[i][i] for i in range(3))
    tr2 = sum(mul_a(A[i])[i] for i in range(3))
    # Since N(2+t) = 11, N(a) = 11^2.
    b = -11
    coeff = [2 * tr2 - trace**2, -8 * b, -2 * trace, 0, 1]
    require(coeff == [-95, 88, -26, 0, 1], "resolvent polynomial")
    shifted = [sum(comb(j, k) * 2**k * coeff[j] for j in range(k, 5))
               for k in range(5)]
    require(shifted == [16 * i for i in (-2, 5, -5, 2, 1)], "quartic shift")


if __name__ == "__main__":
    verify(3, 2, 24, 1)
    verify(3, 3, 18, 3)
    verify(4, 2, 96, 2)
    check_quartic()
    print("PASS projective actions and the quartic transfer")
