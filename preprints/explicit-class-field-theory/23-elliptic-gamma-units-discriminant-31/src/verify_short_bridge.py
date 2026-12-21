#!/usr/bin/env python3
"""Check the four conductor-edge triangles by integer arithmetic.

Run with python3 -IBO verify_short_bridge.py. No external modules.
"""

from itertools import product
from math import gcd


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return (b * z - c * y, c * x - a * z, a * y - b * x)


def det(rows):
    a, b, c = rows
    return dot(a, cross(b, c))


def primitive_negative(v):
    divisor = gcd(*v)
    return tuple(-x // divisor for x in v)


def row_times_matrix(row, matrix):
    return tuple(dot(row, col) for col in zip(*matrix))


def linear(weights, columns):
    return tuple(dot(weights, row) for row in zip(*columns))


def mul(u, v):
    # theta^3 = 1 - theta and theta^4 = theta - theta^2
    a, b, c = u
    x, y, z = v
    v3, v4 = b * z + c * y, c * z
    return a * x + v3, a * y + b * x - v3 + v4, a * z + b * y + c * x - v4


def power(u, n):
    out = (1, 0, 0)
    for _ in range(n):
        out = mul(out, u)
    return out


def minus(u, v):
    return tuple(x - y for x, y in zip(u, v))


def check_edges():
    one, theta, theta2 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    theta_inv = (1, 0, 1)
    basis = (one, theta, theta2)
    require(mul(theta, theta_inv) == one, "inverse unit")
    require(mul((2, 1, 0), DELTA) == (11, 0, 0), "conductor period")
    require(all((x - 9 * y) % 11 == 0 for x, y in zip(mul(theta, DELTA), DELTA)),
            "theta on labels")
    square_labels = sorted(3 * pow(9, -k, 11) % 11 for k in range(-4, 1))
    require(square_labels == sorted({j * j % 11 for j in range(1, 11)}),
            "path covers squares once")
    require(sorted(square_labels + [-h % 11 for h in square_labels]) == list(range(1, 11)),
            "opposite labels cover nonsquares once")

    A = (-1, -2, 1)
    rows = {}
    for k in range(-4, 2):
        multiplier = power(theta, -k) if k <= 0 else theta_inv
        rows[k] = tuple(dot(A, mul(multiplier, e)) for e in basis)
    alpha, beta = (-1, 0, 0), (2, -1, 0)
    old = (alpha, beta, DELTA)
    require(det(old) == 1, "positive old basis")
    require(tuple(tuple(dot(rows[i], v) for v in old) for i in (0, 1)) == (one, theta),
            "dual old rows")

    scale = mul(minus(one, theta), DELTA)
    require(all((x - 3 * y) % 11 == 0 for x, y in zip(scale, DELTA)), "scaled labels")
    T11 = minus(power(theta, 5), one)
    S11 = minus(one, power(theta_inv, 5))
    C = ((4, -1, 0), (-6, 2, -1), (3, -1, 0))
    require(det(C) == -1, "scaled basis determinant")
    for x, col in zip(((11, 0, 0), T11, S11), zip(*C)):
        require(mul(scale, x) == tuple(11 * y for y in col), "scaled basis")
    require(row_times_matrix(rows[-4], C) == (0, -1, 0), "first transported row")
    require(row_times_matrix(rows[1], C) == (0, 0, 1), "last transported row")
    return rows


DELTA = (5, -2, 1)
# Determinant, step triple, labelled points, signed defect, zero-sum primitive.
TABLE = (
    (-22, (1, 3, 2), (0, 2, 7, 8), -2, (1, -2, -6, 0, -6, -2, 1, 3, 4, 4, 3)),
    (-11, (1, 10, 7), (0,), 0, (0, -1, 2, 9, 9, 2, -1, 0, -6, -8, -6)),
    (-11, (9, 10, 8), (0,), 1, (-1, -3, -4, -4, -3, -1, 2, 6, 0, 6, 2)),
    (-11, (10, 2, 6), (0,), 3, (-3, 1, 0, 5, 5, 0, 1, -3, -1, -4, -1)),
)


def check_cone(k, rows):
    expected_det, steps, points, expected_defect, F = TABLE[k + 4]
    require(det(rows) == expected_det < 0, "row determinant")
    rays = tuple(primitive_negative(cross(rows[(i + 1) % 3], rows[(i + 2) % 3]))
                 for i in range(3))
    for ray, h in zip(rays, steps):
        require(all((x - h * y) % 11 == 0 for x, y in zip(ray, DELTA)) and h % 11,
                "primitive ray label")
    index, rem = divmod(abs(det(rays)), 121)
    require(rem == 0 and index == len(points), "divided-ray index")

    # Box coordinates are multiples of 1/index by the adjugate formula.
    # A point x belongs to M + Z Delta/11 iff 11x is integral and
    # congruent to a scalar multiple of Delta modulo 11.
    labels = []
    for u in product(range(index), repeat=3):
        v = linear(u, rays)
        if any(x % index for x in v):
            continue
        h = (v[2] // index) % 11
        if all((x // index - h * y) % 11 == 0 for x, y in zip(v, DELTA)):
            if any(u):
                require(index == 4 and sorted(u) == [0, 2, 2], "half-sum point")
            labels.append(h)
    require(tuple(sorted(labels)) == points, "box labels")
    require(sum(F) == 0, "table normalization")
    f = F
    for h in steps:
        f = tuple(f[t] - f[(t + h) % 11] for t in range(11))
    require(f == tuple(11 * ((t == 3) - (t == 8)) for t in range(11)), "finite differences")
    defect = -sum(F[t] for t in labels)
    require(defect == expected_defect, "signed defect")
    print(f"k={k}, steps {steps}, labels {points}, signed defect {defect}")
    return defect


def check():
    rows = check_edges()
    total = sum(check_cone(k, (rows[k], rows[k + 1], rows[1])) for k in range(-4, 0))
    require(total == 2, "conductor edge logarithm")
    print("PASS: D + G(T+a) - G(T-a) = 2 * (2 pi i/11)")


if __name__ == "__main__":
    check()
