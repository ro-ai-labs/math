"""Exact nineteenth-root exponents from two triangles at the prime 2311.

Run with python3 -BO verify_period_three_phases.py. The only imported
local data are integer arithmetic and the period basis in verify_sextic_cones.
"""

from collections import Counter
from math import gcd

from verify_sextic_cones import (
    A, C, D, I, L, X, add, cross, det, dot, inverse19, mm, mv, require, rm,
)

Q, N, P = 19, 109, 2311
M = ((-360, 84, -25), (-1596, 371, -109), (-475, 109, -26))
J = range(Q)


def orbit(k):
    return tuple(k*45**j % N for j in range(3))


def shifts(k):
    # z_k in basis 1/19,T,S multiplied by 109.
    return (19*k, -44*k % N, 44*45**2*k % N)


def check_input():
    b = add(add(I, X, 16), mm(X, X), -9)
    require(mm(C, M) == mm(b, C) and det(M) == P, "anchor matrix")
    require((1+16*6-9*36) % Q == (1+16*26-9*26**2) % N == 1, "residues")
    require(all(P % i for i in range(2, 50)), "prime norm")
    b2 = add(add(tuple(tuple(-8*y for y in row) for row in I), X, -9), mm(X, X), 16)
    require(det(b2) == 2351 and all(2351 % i for i in range(2, 50)), "second prime")
    require((-8-9*6+16*36) % Q == (-8-9*26+16*26**2) % N == 1, "second residues")
    d = add(add(I, L), mm(L, L))
    z = (1, 65, 47)
    require(det(d) == N and mv(d, z) == (3*N, 18*N, 4*N), "d and dz")
    require(all((x-45*y) % N == 0 for x, y in zip(mv(L, z), z)), "transport of z")
    c5 = add(add(mm(d, L), I), mm(mm(L, L), mm(L, L)))
    require(det(c5) == 16531 and (det(c5)-1)//5 == 3306, "period-five count")
    require(rm(D, L) == A and mm(L, M) == mm(M, L), "transport")


def box_data(W):
    """Integer representatives of det(W)*W^(-1) Z^3 modulo |det(W)|."""
    n = abs(det(W))
    sign = 1 if det(W) > 0 else -1
    cols = list(zip(*W))
    adj = tuple(tuple(sign*x for x in cross(cols[i-2], cols[i-1])) for i in range(3))
    require(mm(W, adj) == tuple(tuple(n*x for x in row) for row in I), "adjugate")
    reps = [(0, 0, 0)]
    known = set(reps)
    for rep in reps:
        for step in zip(*adj):
            nxt = tuple((x+y) % n for x, y in zip(rep, step))
            if nxt not in known:
                reps.append(nxt)
                known.add(nxt)
    require(len(reps) == n, "full box")
    return n, adj, reps


def triangle(rows, expected):
    sign = -1 if det(rows) > 0 else 1
    rays = []
    for i in range(3):
        v = cross(rows[i-2], rows[i-1])
        v = tuple(-sign*x//gcd(*v) for x in v)
        require(dot(v, rows[i]) > 0 and v[0] % Q and not any(x % Q for x in v[1:]),
                "positive primitive ray")
        rays.append(v)
    steps = tuple(v[0] % Q for v in rays)
    W = tuple(tuple(x//d for x in row) for row, d in zip(zip(*rays), (1, Q, Q)))
    n, adj, reps = box_data(W)
    print("Triangle", det(rows), steps, n)
    require((det(rows), steps, n) == expected, "orientation, steps and index")
    fs = [inverse19(steps, t) for t in J]
    table = []
    for k in range(N):
        shift = shifts(k)
        delta = mv(adj, shift)
        labels = Counter()
        for u in reps:
            point = tuple((N*x+y) % (N*n) for x, y in zip(u, delta))
            # W(point/(N*n)) - shift/N is integral by construction.
            t, rem = divmod(dot(W[0], point)-n*shift[0], N*n)
            require(not rem, "integral label")
            labels[t % Q] += 1
        table.append([sign*sum(count*f[t] for t, count in labels.items()) % Q for f in fs])
    return table


def phases():
    check_input()
    c, d = rm(A, M), rm(D, M)
    left = triangle((A, D, c), (-1596, (4, 5, 1), 1008))
    right = triangle((D, d, c), (2261, (12, 4, 5), 2023))
    out = {}
    for k in sorted({min(orbit(k)) for k in range(1, N)}):
        row = tuple(P*pow(P-1, -1, Q)*sum(left[j][t]+right[j][t] for j in orbit(k)) % Q
                    for t in J)
        l = (row[1]-row[-1]-2*(-39))*10 % Q
        m = (row[1]+row[-1])*10 % Q
        require(row == tuple((l*t+m*t*t-39*t**3) % Q for t in J), ("cubic", k, row))
        out[k] = l, m, row[1]
    require(tuple(v[2] for v in out.values()) == (
        5, 1, 5, 15, 15, 1, 15, 13, 1, 13, 5, 3,
        3, 3, 8, 11, 2, 9, 10, 17, 14, 12, 4, 12,
        6, 5, 13, 14, 11, 4, 12, 0, 11, 7, 18, 3), "phase table")
    for k, (l, m, r) in out.items():
        a, b, _ = out[min(orbit(-k))]
        require((a-l) % Q == (b+m) % Q == 0, "reflection")
    return out


if __name__ == "__main__":
    print(phases())
