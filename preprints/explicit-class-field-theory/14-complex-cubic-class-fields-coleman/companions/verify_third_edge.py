#!/usr/bin/env python3
"""Verify the cone and phase tables of cubic_gamma_value.tex by integer arithmetic."""

from itertools import product
from math import gcd


def require(condition):
    if not condition:
        raise ArithmeticError("cone certificate failed")


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def mv(A, b):
    return tuple(dot(row, b) for row in A)


def vm(a, B):
    return tuple(dot(a, col) for col in zip(*B))


def mm(A, B):
    return tuple(vm(row, B) for row in A)


def scale(c, A):
    return tuple(tuple(c * x for x in row) for row in A)


def add(A, B):
    return tuple(tuple(x + y for x, y in zip(a, b)) for a, b in zip(A, B))


def det(A):
    (a, b, c), (d, e, f), (g, h, i) = A
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
X = ((0, 0, 1), (1, 0, -1), (0, 1, 0))  # multiplication by theta
L = ((11, -2, -3), (0, 1, -2), (0, 1, -3))  # columns 11, 11T, 11S
R = ((10, -3, 1), (33, -10, 4), (11, -4, 3))
G = ((1, 0, -1), (0, 0, -1), (-11, 1, 5))
A = (0, -1, 0)
B = (0, 0, 1)
C = ((55, -19, 7), (22, -6, 3))
D = ((-22, 7, -1), (-11, 3, -1))
V = (
    ((-7, -1, -1), (-22, 0, 0), (0, 22, 0)),
    ((-10, -7, -1), (-33, 0, 0), (-11, 55, 22)),
    ((-3, -1, -1), (-11, 0, 0), (0, 11, 0)),
    ((-3, -3, -1), (-11, 0, 0), (0, 22, 11)),
)
N = (
    (1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1),
    (2, 2, 3, 3, 3, 2, 3, 3, 1, 3, 2),
    (1,) + (0,) * 10,
    (1,) + (0,) * 10,
)
Y = (
    (-40, -117, -29, 92, 114, 26, 59, 81, -40, -73, -29),
    (-17, -50, 16, 104, 137, 38, 93, 104, -6, -72, -50),
    (-43, -54, -10, 12, 56, 45, 23, 34, 1, -32, -21),
    (-43, 12, -10, -54, 56, 12, -10, 45, -10, 1, 12),
)


def check_matrices():
    x5 = mm(mm(X, X), mm(X, mm(X, X)))
    unit = add(R, scale(-1, I))
    require(det(L) == -11 and det(G) == det(unit) == 1 and det(R) == 3)
    require(mm(L, unit) == mm(X, L))
    require(mm(mm(x5, L), G) == L)
    require(mv(R, (-1, 1, 1)) == (-12, -39, -12))
    one, t, s = tuple(zip(*L))
    require(one == (11, 0, 0) and mv(x5, s) == t)
    require(t == tuple(x - y for x, y in zip(mv(x5, (1, 0, 0)), (1, 0, 0))))
    for M, a in ((G, 1), (R, -1), (mm(unit, unit), 4)):
        require(tuple(u % 11 for u in mv(M, (1, 0, 0))) == (a % 11, 0, 0))
    require(vm(A, G) == B)
    require(vm(C[0], R) == tuple(3 * x for x in A))
    require(vm(A, mm(unit, unit)) == C[1])
    require(tuple(vm(row, G) for row in C) == D)


def check_box(i, rows):
    rays = V[i]
    require(det(rows) == (22, -99, 11, -11)[i])
    require(all(gcd(*v) == 1 for v in zip(*rays)))
    for j, row in enumerate(mm(rows, rays)):
        require(row[j] > 0 and sum(x != 0 for x in row) == 1)
    require(all(x % 11 == 0 for row in rays[1:] for x in row))
    scaled = (rays[0],) + tuple(tuple(x // 11 for x in r) for r in rays[1:])
    size = abs(det(scaled))
    require(size == (4, 27, 1, 1)[i])
    n = [0] * 11
    for t in product(range(size), repeat=3):
        v = mv(scaled, t)
        if all(x % size == 0 for x in v):
            n[(v[0] // size) % 11] += 1
    require(sum(n) == size and tuple(n) == N[i])
    y = Y[i]
    require(sum(y) == 11 * size)
    for h in rays[0]:
        require(h % 11)
        y = tuple(y[j] - y[(j - h) % 11] for j in range(11))
    require(y == tuple(121 * u - 11 * size for u in n))
    print(f"Triangle {i+1}, size {size}, steps {tuple(x % 11 for x in rays[0])}, OK")


def poly(j):
    return 3 * j**3 + 8 * j**2 + 9 * j


def check_phases():
    m = (0, -4, -2, 1, 0, 1, -1, 0, -1, 2, 4)
    l = (0, 6, 0, -6, 0, -3, -3, 1, -1, 3, 3)
    for j in range(11):
        z = tuple(y[sign * j] - y[0] for y, sign in zip(Y, (-1, -1, 1, 1)))
        require(z[1] - z[0] == 11 * m[j] and z[3] - z[2] == 11 * l[j])
        require((m[j] - j**3 - 6 * j) % 11 == 0)
        require((l[j] - poly(4 * j) + poly(j)) % 11 == 0)
        require((m[j] - poly(j) + poly(-j) + 5 * j**3 + j) % 11 == 0)
    require({pow(4, i, 11) for i in range(5)} == {1, 3, 4, 5, 9})
    require([(-5 * j**3 - j) % 11 for j in range(1, 6)] == [5, 2, 5, 6, 8])
    print(f"Third translate {m}, square multiplier {l}, OK")


if __name__ == "__main__":
    check_matrices()
    for k in range(2):
        check_box(2 * k, (A, B, D[k]))
        check_box(2 * k + 1, (A, D[k], C[k]))
    check_phases()
