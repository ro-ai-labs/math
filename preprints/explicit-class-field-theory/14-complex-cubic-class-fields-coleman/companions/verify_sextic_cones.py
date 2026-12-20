#!/usr/bin/env python3
"""Integer cone certificates for the nineteen labels and the seventh translates.

Run with python3 -IBO verify_sextic_cones.py. No external modules.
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
    return b * z - c * y, c * x - a * z, a * y - b * x


def det(rows):
    a, b, c = rows
    return dot(a, cross(b, c))


def rm(row, matrix):
    return tuple(dot(row, col) for col in zip(*matrix))


def mv(matrix, col):
    return tuple(dot(row, col) for row in matrix)


def mm(A, B):
    return tuple(rm(row, B) for row in A)


def add(A, B, k=1):
    return tuple(tuple(x + k * y for x, y in zip(a, b)) for a, b in zip(A, B))


def power(A, n):
    out = I
    for _ in range(n):
        out = mm(out, A)
    return out


I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
X = ((0, 0, 1), (1, 0, 1), (0, 1, 0))  # multiplication by beta
C = ((19, -4, -1), (0, 1, -4), (0, 1, -3))  # columns 19,19T,19S
L = ((1, -1, 0), (19, -8, 1), (0, -1, 0))
B = ((4, -1, 0), (19, -5, 1), (0, -1, 3))
A, D = (0, -1, 0), (0, 0, 1)
U = (4, 1, 1)
ROWS = (((57, -12, 4), (-19, 4, -1)), ((19, -2, 2), (-19, 2, 5)))
STEPS = ((15, 18, 18), (15, 15, 18), (17, 5, 18), (17, 17, 5))
POINTS = (((0,), (13,), (11,), (9,)), ((0,), (12,), (10,), (8,)),
          ((0,),), ((0, 0, 1, 2, 3, 4, 18),))


def check_lattice():
    X9 = power(X, 9)
    one, t, s = tuple(zip(*C))
    require(det(C) == 19 and one == (19, 0, 0), "period basis")
    require(mv(X9, t) == s, "lambda*S=T")
    require(s == tuple(x - y for x, y in zip(I[0], mv(X9, I[0]))), "19S")
    require(mm(X9, mm(C, L)) == C and det(L) == 1, "lambda matrix")
    require(mm(C, B) == mm(power(X, 4), C) and det(B) == 1, "beta^4 matrix")
    require(rm(D, L) == A, "endpoint")
    require(all((x + y) % 7 == 0 for x, y in zip(mv(L, U), U)), "lambda takes U to -U")
    require(dot(A, U) == -1 and dot(ROWS[0][0], U) == 220, "connecting edge avoids walls")
    for (c, d), M, r, h, k in zip(ROWS, (B, add(L, I)), (1, 7), (4, 2), (2, 0)):
        require(det(M) == r, "index")
        require(rm(c, M) == (0, -r, 0) and rm(d, M) == (0, 0, r), "row transport")
        require(rm(d, L) == c, "transported endpoint")
        for N, vec, scale in ((19, I[0], h), (7, U, k)):
            require(all((x - scale * y) % N == 0 for x, y in zip(mv(M, vec), vec)),
                    "torsion labels")


def points(W, k):
    # W[0,1)^3 intersect ((76,1,1)*k/7 + Z^3).
    # All coefficient denominators divide 7*abs(det(W)).
    index = abs(det(W))
    denominator = 7 * index
    shift = (76 * k, k, k)
    out = []
    for u in product(range(denominator), repeat=3):
        v = tuple(x - index * y for x, y in zip(mv(W, u), shift))
        if all(x % denominator == 0 for x in v):
            out.append((v[0] // denominator) % 19)
            if len(out) == index:
                break  # a half-open translated fundamental domain has exactly index points
    require(len(out) == index, "box index")
    return tuple(sorted(out))


def inverse19(steps, j):
    # Solve product(1-P^h) F=19(delta_j-delta_0), with F of mean zero.
    F = [19 * ((t == j) - (t == 0)) for t in range(19)]
    for h in steps:
        v = [0] * 19
        for i in range(18):
            v[(i + 1) * h % 19] = v[i * h % 19] - F[i * h % 19]
        mean, rem = divmod(sum(v), 19)
        require(not rem and v[-h] == F[-h], "integer inverse")
        F = [x - mean for x in v]
    return F


def cone(i, rows):
    require(det(rows) == (19, -19, 19, -133)[i], "orientation")
    sign = -1 if det(rows) > 0 else 1  # beta is in the lower half-plane
    rays = []
    for j in range(3):
        v = cross(rows[(j + 1) % 3], rows[(j + 2) % 3])
        v = tuple(-sign * x // gcd(*v) for x in v)
        require(dot(v, rows[j]) > 0, "positive ray")
        rays.append(v)
    steps = tuple(v[0] % 19 for v in rays)
    require(steps == STEPS[i] and all(x % 19 == 0 for v in rays for x in v[1:]),
            "step labels")
    W = tuple(tuple(x // c for x in row) for row, c in zip(zip(*rays), (1, 19, 19)))
    fs = [inverse19(steps, j) for j in range(19)]
    out = []
    for k, expected in enumerate(POINTS[i]):
        ts = points(W, 2 * k)
        require(ts == expected, "translated box")
        out.append([sign * sum(f[t] for t in ts) for f in fs])
    print(f"Cone {i + 1}: steps {steps}, boxes {POINTS[i]}, OK")
    return out


def p(j):
    return 13 * j**3 + 14 * j**2 + 12 * j


def q(k, j):
    return 7 * j**3 + (0, 18, 2, 13)[k] * j


def check():
    check_lattice()
    require({pow(4, i, 19) for i in range(9)} == {j * j % 19 for j in range(1, 19)},
            "square generator")
    for i, (c, d) in enumerate(ROWS):
        left = cone(2 * i, (A, D, d))
        right = cone(2 * i + 1, (A, d, c))
        for k, (f, g) in enumerate(zip(left, right)):
            for j in range(19):
                r = (4 if i == 0 else 2) * j % 19
                direct = f[r] + g[r]
                opposite = f[-r] + g[-r]
                if i == 0 and k == 0:
                    require((direct - p(j) + p(4 * j)) % 19 == 0, "E comparison")
                    require((p(j) + p(-j) - 9 * j * j) % 19 == 0, "E reflection")
                elif i == 0:
                    k2 = min(2 * k % 7, -2 * k % 7)
                    require((direct - opposite - q(k, j) + q(k2, 4 * j)) % 19 == 0,
                            "W comparison")
                else:
                    require((direct - 6 * j**3 - 15 * j**2 - 2 * j) % 19 == 0,
                            "distribution")
                    require((direct + p(2 * j) - p(j) - sum(q(t, j) for t in (1, 2, 3)))
                            % 19 == 0, "phase cancellation")
    print("PASS: E, W and the product comparison at all nineteen labels.")


if __name__ == "__main__":
    check()
