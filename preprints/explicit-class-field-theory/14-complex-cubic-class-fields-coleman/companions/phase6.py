"""Period-six phases by the two shifted cone comparisons.

Run python3 -BO phase6.py. The main routine returns the exponent g_k(1)
indexed by k modulo 206773, with no omission of shorter periods.
"""
from itertools import product
from math import gcd, isqrt

import numpy as np

from phase45 import D, R, inverse19
from formula_orbit import (BETA, C, I, L, PARAMS, Q, RESIDUE, UNIT_POWER, X,
                           cross, det, mm, mv, power, require as check)

PERIOD = 6
N, NW, B, A, _ = PARAMS[PERIOD]
J = range(Q)
W = (NW[0]*Q, NW[1], NW[2])
M = tuple(tuple(-9*a+3*b+4*c for a, b, c in zip(x, y, z))
          for x, y, z in zip(I, BETA, power(BETA, 2)))
P, H = det(M), (-9+3*B+4*B**2) % N
E = next(i for i in range(1, N) if pow(H, i, N) in
         {pow(A, j, N) for j in range(PERIOD)})


def boxes(rows):
    sign = -1 if det(rows) > 0 else 1
    rays = []
    for i in range(3):
        v = cross(rows[i-2], rows[i-1])
        v = tuple(-sign*x//gcd(*v) for x in v)
        check(sum(x*y for x, y in zip(v, rows[i])) > 0 and
              v[0] % Q and not any(x % Q for x in v[1:]), "primitive rays")
        rays.append((v[0], v[1]//Q, v[2]//Q))
    mat = tuple(zip(*rays))
    h = mat[0]
    index = abs(det(mat))
    check(0 < index < 32 and N < 2**18, "box and shift bounds")
    # adj = index times inverse
    adj = tuple(tuple(-sign*x for x in cross(rays[i-2], rays[i-1])) for i in range(3))
    check(mm(adj, mat) == tuple(tuple(index*x for x in row) for row in I), "adjugate")
    v = mv(adj, W)
    reps = [r for r in product(range(index), repeat=3) if all(
        x % index == 0 for x in mv(mat, r))]
    check(len(reps) == index, "coset count")
    check(max(map(abs, v)) < 1 << 28 and max(map(abs, h)) < 1 << 12, "integer range")
    k = np.arange(N, dtype=np.int64)
    hist = np.zeros((N, Q), dtype=np.int64)
    for r in reps:
        u = mv(mat, r)[0]//index
        u -= sum(a*((b*k+c*N)//(index*N)) for a, b, c in zip(h, v, r))
        hist[k, u % Q] += 1
    F = np.array([inverse19(tuple(x % Q for x in h), t) for t in J], dtype=np.int64)
    check(abs(F).max() < 1 << 20, "solution bound")
    return sign*(hist@F.T) % Q


def defects(m):
    c = tuple(-x for x in m[1])
    d = m[2]
    single = boxes((R, D, c))+boxes((D, d, c))
    k = np.arange(N, dtype=np.int64)
    return sum(single[k*pow(A, r, N) % N] for r in range(PERIOD)) % Q


def phase6():
    check(P == 223 and E == 135 and Q == 19 and UNIT_POWER == 9, "parameters")
    bmat = tuple(tuple(-9*a+3*b+4*c for a, b, c in zip(x, y, z))
                 for x, y, z in zip(I, X, power(X, 2)))
    check(det(M) == P and mm(C, M) == mm(bmat, C), "anchor")
    check(all(P % d for d in range(2, isqrt(P)+1)) and (-9+3*RESIDUE+4*RESIDUE**2) % Q == 1, "anchor prime")
    check(pow(H, E, N) in {pow(A, j, N) for j in range(PERIOD)} and
          pow(P, E, Q) == Q-1, "anchor orbit")
    k = np.arange(N, dtype=np.int64)
    defect = defects(M)
    rows = np.zeros_like(defect)
    for j in range(E):
        rows += (pow(P, E-j, Q)*pow(P**E-1, -1, Q) % Q)*defect[k*pow(H, j, N) % N]
    rows %= Q
    t = np.arange(Q, dtype=np.int64)
    cubic = 13*PERIOD
    l = (rows[:, 1]-rows[:, -1]+2*cubic)*pow(2, -1, Q) % Q
    m = (rows[:, 1]+rows[:, -1])*pow(2, -1, Q) % Q
    check((rows == (l[:, None]*t + m[:, None]*t**2-cubic*t**3) % Q).all(), "cubic")
    check((rows[0] == -6*(13*t**3+14*t**2+12*t) % Q).all(), "constant")
    check((rows[k*A % N] == rows).all(), "orbits")
    check(((P*rows-rows[k*H % N]-P*defect) % Q == 0).all(), "anchor comparison")
    check(((rows[1:]+rows[-k[1:]][:, -t]) % Q == 0).all(), "reflection")
    for x, h, p, s in [(2, 2-A, 59, -1), (3, 3+A, 1, 1)]:
        mtx = tuple(tuple(x*a+s*b for a, b in zip(u, v)) for u, v in zip(I, L))
        dd = defects(mtx)
        rhs = rows[k*h % N][:, t*(1 if p == 59 else 4) % Q]
        check(((p*rows-rhs-p*dd) % Q == 0).all(), "other comparison")
    print("PASS 206773 phases from 7+28 boxes, two independent comparisons")
    return rows[:,1].copy()


if __name__ == "__main__":
    phase6()
