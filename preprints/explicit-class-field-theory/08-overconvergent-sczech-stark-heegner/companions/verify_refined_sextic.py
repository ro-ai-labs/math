#!/usr/bin/env python3
"""Verify the finite inequalities of refined_sextic.tex and refined_power.tex.

The geometric bounds on individual mixed degrees and the lattice estimates
are inputs from the proofs. All comparisons below use integers or fractions.
"""

from fractions import Fraction as Q
from math import comb, isqrt


def lower_bounds(h, *entries):
    """Propagate integral log-concavity from (index, lower bound) pairs."""
    b = [0] * (h + 1)
    for j, value in entries:
        b[j] = max(b[j], value)
    indices = [j for j, value in enumerate(b) if value]
    for j in range(min(indices), max(indices)):
        b[j] = max(1, b[j])
    while True:
        old = b[:]
        for j in range(1, h):
            product = b[j - 1] * b[j + 1]
            b[j] = max(b[j], 1 + isqrt(product - 1) if product else 0)
        if b == old:
            return b


def cases(h):
    """Yield (lower multidegrees, chosen u, table entry L)."""
    if h == 1:
        yield [2, 1], Q(0), Q(2)
        yield [0, 16], Q(1, 2), Q(8)
        return
    if h == 6:
        top = [comb(4, j - 1) * 2 ** (5 - j) for j in range(1, 6)]
        yield [0] + top + [0], Q(1, 2), Q(591, 32)
        return

    start = (0, max(3, 2 ** (h - 1)))
    rows = [
        lower_bounds(h, start, (h, 2)),
        lower_bounds(h, start, (h, 1), (h - 1, 8)),
        lower_bounds(h, start, (h - 1, 1), (h - 2, 8)),
        lower_bounds(h, start, (h - 1, 5), (h - 2, 4)),
        lower_bounds(h, (1, 16), (2, 32), (h - 1, 1)),
        lower_bounds(h, (1, 32), (h - 1, 1)),
    ]
    for b in rows:
        if h == 2:
            if not b[0]:
                yield b, Q(1, 2), Q(16)
            elif b[2]:
                yield b, Q(2, 3), Q(23, 9)
            else:
                yield b, Q(0), Q(4)
        elif h in (3, 4):
            yield b, Q(1, 2), Q(27 if h == 3 else 45, 8)
        elif b[0]:
            yield b, Q(0), Q(16)
        else:
            yield b, Q(1, 3), Q(410, 27)


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def verify():
    gamma = Q(1, 38)
    box = 1 - gamma
    delta = (
        (351, 313, 301, 275, 243, 243),
        (351, 280, 277, 253, 242, 224),
    )
    count = 0
    for h in range(1, 7):
        for b, u, lower in cases(h):
            require(0 <= u <= 1 and (3 * u - 2) / 6 <= 0, "monotonicity in P")
            degree = sum(
                comb(h, j) * value * u**j * (1 - u) ** (h - j)
                for j, value in enumerate(b)
            )
            require(degree >= lower, (b, u, degree, lower))
            for v, thresholds in enumerate(delta):
                first = 2 * box / 6 - 2 * gamma * v
                second = box + gamma - 2 * box / 3
                require((first, second) == (Q(37 - 6 * v, 114), Q(40, 114)), "height exponents")
                w = u * first + (1 - u) * second
                cutoff = Q(thresholds[h - 1], 1000)
                require(cutoff**h * lower >= (Q(h + 1, h) * w) ** h, (h, b, u, v))
            count += 1
    print(f"{count} mixed degree cases and {2 * count} endpoint checks passed")

    for v, thresholds in enumerate(delta):
        require(sorted(thresholds, reverse=True) == list(thresholds), "thresholds in descending order")
        require(sum(thresholds) == 1726 - 99 * v, "interpolation sum")
        ideals = 6 * gamma + 3 * (v + Q(1, 100)) * 2 * gamma
        require(ideals == Q(3 + 3 * v, 19) + Q(3, 1900), "short ideal count")
        margin = 2 * box - ideals - Q(sum(thresholds), 1000)
        require(margin >= Q(3, 1000), "margin before epsilon losses")
        require(margin - Q(1, 1000) >= Q(1, 500), "claimed uniform saving")
        print(f"v = {v}, margin before small powers = {margin}")

    main = 6 * gamma + 2 * box
    require(12 * gamma + Q(3, 2) - main == -Q(11, 38), "collision exponent")
    require(main / 6 == Q(20, 57) > Q(11, 32), "final exponent")
    print(f"Collision proportion exponent in B = -11/38, count exponent in X = {main / 6}")


if __name__ == "__main__":
    verify()
