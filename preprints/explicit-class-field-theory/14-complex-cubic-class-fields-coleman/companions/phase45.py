"""Exact period-four and period-five root-of-unity exponents, standard library only.

Run python3 -IBO phase45.py 4 or python3 -IBO phase45.py 5.
Rows give k, l_k, m_k, r_k in order of least positive lambda orbit representative.
Here r_k=l_k+m_k-13*n mod 19 and U(k,t)=zeta^(l_k t + m_k t^2 - 13*n t^3) R_n(k w,t).
"""

from math import gcd, isqrt

Q, P = 19, 59
J = range(Q)
I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
X = ((0, 0, 1), (1, 0, 1), (0, 1, 0))  # beta in the power basis
C = ((19, -4, -1), (0, 1, -4), (0, 1, -3))  # columns 19,19T,19S
L = ((1, -1, 0), (19, -8, 1), (0, -1, 0))  # lambda on 1,T,S
R, D = (0, -1, 0), (0, 0, 1)
# N, lambda, beta, N*w, anchor multiplier, anchor period, second multiplier, second period
DATA = {
    4: (1295, 993, 642, (26, 108, 129), 304, 12, 936, 6),
    5: (16531, 11355, 6584, (-246, -655, 859), 5178, 60, 8400, 60),
}
BOXES = {
    4: ((1, (-10, -1, 1), (-108, 129, -457)),
        (1, (-21, 10, 1), (129, 366, -457))),
    5: ((1, (-10, -1, 1), (655, 859, 2735)),
        (1, (-21, 10, 1), (859, 1063, 2735))),
}
UNIT_BOXES = {
    4: ((-1, (-5, -1, -1), (-108, 129, -83)),
        (1, (14, -5, -1), (129, 279, -83))),
    5: ((-1, (-5, -1, -1), (655, 859, 540)),
        (1, (14, -5, -1), (859, 3232, 540))),
}


def check(test, name):
    if not test:
        raise ArithmeticError(name)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z-c*y, c*x-a*z, a*y-b*x


def det(m):
    return dot(m[0], cross(m[1], m[2]))


def mv(m, v):
    return tuple(dot(row, v) for row in m)


def mm(m, n):
    return tuple(tuple(dot(row, col) for col in zip(*n)) for row in m)


def add(m, n, k=1):
    return tuple(tuple(x + k*y for x, y in zip(row, other)) for row, other in zip(m, n))


def power(m, n):
    p = I
    for _ in range(n):
        p = mm(p, m)
    return p


def orbit(n, k):
    # Keep every shift even when the minimal period is smaller.
    N, A = DATA[n][:2]
    return tuple(k * pow(A, i, N) % N for i in range(n))


def check_input(n):
    N, A, B, W, H, e, H2, e2 = DATA[n]
    check(det(C) == Q and det(L) == 1 and mm(power(X, 9), mm(C, L)) == C, "basis")
    cols = list(zip(*C))
    check(cols[1] == (-4, 1, 1) and mv(power(X, 9), cols[1]) == cols[2], "T,S")
    check(tuple(dot(D, col) for col in zip(*L)) == R, "row transport")
    cn = I
    for _ in range(1, n):
        cn = add(I, mm(L, cn))
    check(det(cn) == N and mv(cn, W) == (0, N, 0), "Cn*w=T")
    check(all(gcd(t, N) == 1 for t in W[1:]), "no nonconstant walls")
    y = mv(C, W)
    for m, scalar in ((X, B), (power(X, 4), A+3)):
        check(all((u-scalar*v) % N == 0 for u, v in zip(mv(m, y), y)), "beta action")
    check(all((u-A*v) % N == 0 for u, v in zip(mv(L, W), W)), "lambda action")
    check(pow(A, n, N) == 1 and pow(B, 9, N)*A % N == 1, "orbit periods")
    check((6**3-6-1) % Q == 0 and len({pow(6, i, Q) for i in range(9)}) == 9
          and pow(6, 9, Q) == 1, "square labels")
    anchor = add(add(I, I), L, -1)
    unit = add(L, I, 3)
    check(mm(C, unit) == mm(power(X, 4), C) and pow(6, 4, Q) == 4, "beta^4")
    check(det(anchor) == P and (2-A) % N == H and (2-pow(6, -9, Q)) % Q == 1,
          "first auxiliary")
    second = add(add(add(I, I, 5), X, 2), power(X, 2), -1)
    check(det(second) == 167 and (6+2*B-B*B) % N == H2 and (6+2*6-36) % Q == 1,
          "second auxiliary")
    for p in (P, 167):
        check(all(p % z for z in range(2, isqrt(p)+1)), "prime norm")
    check(pow(H, e, N) == 1 and pow(P, e, Q) == {4: 11, 5: 7}[n], "first period")
    check(pow(H2, e2, N) == 1 and pow(167, e2, Q) == 11, "second period")
    return anchor, unit


def box(n, rows):
    W = DATA[n][3]
    sign = -1 if det(rows) > 0 else 1
    rays = []
    for i in range(3):
        v = cross(rows[i-2], rows[i-1])
        v = tuple(-sign*x//gcd(*v) for x in v)
        check(dot(v, rows[i]) > 0 and v[0] % Q and not any(x % Q for x in v[1:]),
              "positive primitive ray")
        rays.append(v)
    matrix = tuple(tuple(x//d for x in row) for row, d in zip(zip(*rays), (1, Q, Q)))
    check(abs(det(matrix)) == 1, "unimodular box")
    cols = list(zip(*matrix))
    inv = tuple(tuple(x//det(matrix) for x in cross(cols[i-2], cols[i-1])) for i in range(3))
    check(mm(matrix, inv) == I, "inverse")
    return sign, matrix[0], mv(inv, (Q*W[0], W[1], W[2]))


def inverse19(steps, t):
    """Mean-zero solution of product(1-P^h) F = 19(delta_t-delta_0)."""
    f = [Q * ((i == t) - (i == 0)) for i in J]
    for h in steps:
        v = [0] * Q
        for i in range(Q - 1):
            v[(i + 1) * h % Q] = v[i * h % Q] - f[i * h % Q]
        mean, rem = divmod(sum(v), Q)
        check(not rem and v[-h] == f[-h], "integer inverse")
        f = [x - mean for x in v]
    return f


def comparison(n, m, expected):
    N = DATA[n][0]
    c = tuple(-x for x in m[1])
    d = m[2]
    boxes = box(n, (R, D, c)), box(n, (D, d, c))
    check(boxes == expected, "two oriented boxes")
    single = [[0] * Q for _ in range(N)]
    for sign, steps, v in boxes:
        f = [inverse19(tuple(x % Q for x in steps), t) for t in J]
        for k in range(N):
            # -W_0 floor(W_0^(-1) k*w) in lattice coordinates (1/19,T,S).
            u = -sum(h * (x * k // N) for h, x in zip(steps, v)) % Q
            for t in J:
                single[k][t] += sign*f[t][u]
    return {k: tuple(sum(single[v][t] for v in orbit(n, k)) % Q for t in J)
            for k in sorted({min(orbit(n, k)) for k in range(N)})}


def phase_table(n=4):
    N, A, B, W, H, e, H2, e2 = DATA[n]
    anchor, unit = check_input(n)
    defects = comparison(n, anchor, BOXES[n])
    beta4 = comparison(n, unit, UNIT_BOXES[n])
    weights = [pow(P, e-i, Q) * pow(P**e-1, -1, Q) % Q for i in range(e)]
    reps = [min(orbit(n, k)) for k in range(N)]
    out, rows = {}, {}
    for k in defects:
        shifts = [(a, defects[reps[k * pow(H, i, N) % N]]) for i, a in enumerate(weights)]
        row = tuple(sum(a * v[t] for a, v in shifts) % Q for t in J)
        l = (row[1] - row[-1] + 26*n)*10 % Q
        m = (row[1] + row[-1])*10 % Q
        check(row == tuple((l*t + m*t*t - 13*n*t**3) % Q for t in J), ("cubic", k, row))
        rows[k] = row
        if k:
            out[k] = l, m, row[1]
    check(rows[0] == tuple(-n*(13*t**3+14*t*t+12*t) % Q for t in J), "constant orbit")
    for k, row in rows.items():
        anchor_row = rows[reps[H*k % N]]
        unit_row = rows[reps[(A+3)*k % N]]
        neg_row = rows[reps[-k]]
        for t in J:
            check((P*row[t] - anchor_row[t] - P*defects[k][t]) % Q == 0, "anchor")
            check((row[t] - unit_row[4*t % Q] - beta4[k][t]) % Q == 0, "unit transport")
            if k:
                check((row[t] + neg_row[-t]) % Q == 0, "reflection")
    short = [k for k in out if len(set(orbit(n, k))) < n]
    check((len(out), short) == {4: (325, [185,370,555]), 5: (3306, [])}[n], "orbit count")
    return out


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("period", type=int, choices=(4, 5))
    for k, row in phase_table(parser.parse_args().period).items():
        print(k, *row)
