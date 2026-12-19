#!/usr/bin/env python3
"""
Exact characteristic-zero (Q and Q(i)) verification of the finite degree-0
cohomology spectra in Proposition 3.1 for Gamma_0'(N) cap Gamma_0''(3) and
full cellular cohomology H^0, H^1, H^2 for Gamma_0'(N) at N = 11 (chi_{-11})
and N = 13 (chi_4).

Verifies:
  - On Gamma_0'(N): exact cellular cochain ranks (D0, D1, D2), D1*D0 = 0,
    D2*D1 = 0, dim H^0 = 0, dim H^1 = 0 (confirming ker(delta^1) = im(delta^0)
    directly in Theorem 2.1), and dim H^2 = 3 (N = 11), 4 (N = 13).
  - On Gamma_0'(N) cap Gamma_0''(3):
    * Total / surviving cell counts and counts of orbits with 3 | |Stab|,
    * Boundary preservation D2 * D1 = 0, D2 * U = 0, U(im D1) <= im D1,
      D2 * T0 = 0, T0(im D1) <= im D1, and T0^2 = 13 * T0 on H^2,
    * Exact ranks of D1, D2, dim H^2, rank(T0), nullity(T0),
      dim ker(U - 1), dim ker((U - 1)^2), dim(ker(U - 1) cap ker(T0)),
      and rank([T0; T0 * U]) proving ker(T0) is not U-stable at either level.
"""

import math
import os
import sys
import time
import numpy as np
from sympy import QQ_I as K

if not __debug__:
    raise RuntimeError("Run verify_spectra.py with assertions enabled (do not pass -O).")

HERE = os.path.dirname(os.path.abspath(__file__))
SRC_DIR = os.path.join(HERE, "src")
sys.path.insert(0, SRC_DIR)

import sl3_ultrafast_up as su
import sl3_g0dbl_u3_probe as gp


def echelon(rows):
    pivots = {}
    for row in rows:
        d = {i: x for i, x in enumerate(row) if x}
        while d:
            k = min(d)
            if k not in pivots:
                pivots[k] = {i: x / d[k] for i, x in d.items()}
                break
            c = d[k]
            for i, x in pivots[k].items():
                a = d.get(i, K.zero) - c * x
                if a:
                    d[i] = a
                else:
                    d.pop(i, None)
    return pivots


def null_basis(pivots, n):
    for j in range(n):
        if j in pivots:
            continue
        v = [K.zero] * n
        v[j] = K.one
        for k in sorted(pivots, reverse=True):
            v[k] = -sum((a * v[i] for i, a in pivots[k].items() if v[i]), K.zero)
        yield v


def to_int_mat(rows):
    d = math.lcm(*(int(t.denominator) for row in rows for a in row for t in (a.x, a.y)))
    return (
        np.array([[int(a.x * d) for a in row] for row in rows], dtype=object),
        np.array([[int(a.y * d) for a in row] for row in rows], dtype=object),
        d,
    )


def to_gauss(A):
    r, im, d = A
    return np.array(
        [[K(int(re), int(i_)) / d for re, i_ in zip(ar, ai)] for ar, ai in zip(r, im)],
        dtype=object,
    )


def mat_mul_c(A, B):
    a, b, d = A
    c, e, f = B
    return a @ c - b @ e, a @ e + b @ c, d * f


def assert_zero(A):
    assert not np.any(A[0]) and not np.any(A[1])


def transpose_c(A):
    return A[0].T, A[1].T, A[2]


def verify_level(N, pack):
    t0 = time.time()
    chi_tab_13 = [
        (0, 0), (1, 0), (0, 1), (1, 0), (-1, 0), (0, 1), (0, 1),
        (0, -1), (0, -1), (1, 0), (-1, 0), (0, -1), (-1, 0),
    ]

    def chi(a):
        return (gp.chi_odd_quad(a, N), 0) if N == 11 else chi_tab_13[a % 13]

    def cos(g):
        return gp.canon_mod_N(g[0], N)[0], gp.coset_G0dbl3(g)

    gens = [
        ((1, 1, 0), (0, 1, 0), (0, 0, 1)),
        ((0, 0, 1), (1, 0, 0), (0, 1, 0)),
        ((0, 1, 0), (-1, 0, 0), (0, 0, 1)),
    ]
    reps = {cos(su.I3): su.I3}
    queue = [su.I3]
    while queue:
        g = queue.pop()
        for h in gens:
            a = su.mat_mul(g, h)
            key = cos(a)
            if key not in reps:
                reps[key] = a
                queue.append(a)
    assert len(reps) == (1 + N + N * N) * 13
    tr_reps = [g for (row, _), g in reps.items() if row == (1, 0, 0)]
    assert len(tr_reps) == 13

    cells, lookup, counts = {}, {}, {}
    for k in [6, 5, 4, 3]:
        cells[k] = []
        total, mult3 = 0, 0
        for typ, (rep, stab) in enumerate(su.ORBITS[k]):
            for hkey, h in reps.items():
                if (k, typ, hkey) in lookup:
                    continue
                total += 1
                cell = su.act_cell(k, h, rep)[0]
                hs = [su.mat_mul(h, s) for s in stab]
                fix = [su.mat_mul(a, su.mat_inv_sl3(h)) for a in hs if cos(a) == hkey]
                mult3 += int(len(fix) % 3 == 0)
                survives = all(chi(a[0][0]) == (su.act_cell(k, a, cell)[1], 0) for a in fix)
                idx = None
                if survives:
                    idx = len(cells[k])
                    cells[k].append(cell)
                for a in hs:
                    lookup[k, typ, cos(a)] = (idx, su.mat_inv_sl3(a), su.act_cell(k, a, rep)[1])
        counts[6 - k] = (total, len(cells[k]), mult3)

    def decode(k, typ, g, sign):
        j, hinv, s = lookup[k, typ, cos(g)]
        a = sum(g[0][l] * hinv[l][0] for l in range(3))
        u, v = chi(a)
        return j, s * sign * u, s * sign * v

    def empty(m, n, d=1):
        return np.zeros((m, n), dtype=object), np.zeros((m, n), dtype=object), d

    def differential(k, bdry):
        A = empty(len(cells[k]), len(cells[k + 1]))
        for i, cell in enumerate(cells[k]):
            for face, c in bdry(cell).items():
                assert int(c) == c
                j, u, v = decode(k + 1, *su.canon_rep(k + 1, face))
                if j is not None:
                    A[0][i, j] += int(c) * u
                    A[1][i, j] += int(c) * v
        return A

    D1 = differential(4, lambda f: su.partial_W2({f: 1}))
    D2 = differential(3, su.partial_W3_single)
    assert_zero(mat_mul_c(D2, D1))
    n = len(cells[4])
    A_ech = echelon(to_gauss(D2))
    free = [j for j in range(n) if j not in A_ech]
    B_ech = echelon(to_gauss(D1)[free, :].T)
    dual = []
    for row in null_basis(B_ech, len(free)):
        a = [K.zero] * n
        for j, c in zip(free, row):
            a[j] = c
        dual.append(a)
    basis = [v for j, v in enumerate(null_basis(A_ech, n)) if j not in B_ech]
    L, R = to_int_mat(dual), transpose_c(to_int_mat(basis))
    h = len(basis)
    assert np.array_equal(to_gauss(mat_mul_c(L, R)), np.eye(h, dtype=int) * K.one)
    assert_zero(mat_mul_c(D2, R))
    assert_zero(mat_mul_c(L, D1))

    tau = pack["tau_2"]
    den = math.lcm(*(c.denominator for orbit in tau for chain in orbit for c in chain.values()))
    canon = [
        [[(*su.canon_rep(4, f), int(den * c)) for f, c in chain.items() if c] for chain in orbit]
        for orbit in tau
    ]
    U, T = empty(n, n, den), empty(n, n)
    for i, cell in enumerate(cells[4]):
        typ, g, _ = su.canon_rep(4, cell)
        ix, s = pack["cell_to_orb3"][4][typ, gp.coset_G0dbl3(g)]
        _, a, rep, _ = pack["orbits_3"][4][ix]
        g3 = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(a, s)))
        img, sign = su.act_cell(4, g3, rep)
        assert img == cell
        for r, chain in enumerate(canon[ix]):
            _, gr = gp.hecke_action_U3dbl(g3, r)
            for typ2, b, t, c in chain:
                j, u, v = decode(4, typ2, su.mat_mul(gr, b), t * sign)
                if j is not None:
                    U[0][i, j] += c * u
                    U[1][i, j] += c * v
        for a in tr_reps:
            c, t = su.act_cell(4, a, cell)
            j, u, v = decode(4, *su.canon_rep(4, c))
            w, y = chi(a[0][0])
            if j is not None:
                T[0][i, j] += t * (u * w + v * y)
                T[1][i, j] += t * (v * w - u * y)

    def induced(op):
        M = mat_mul_c(op, D1)
        assert_zero(mat_mul_c(D2, M))
        assert_zero(mat_mul_c(L, M))
        X = mat_mul_c(op, R)
        assert_zero(mat_mul_c(D2, X))
        return to_gauss(mat_mul_c(L, X))

    u, t = induced(U), induced(T)
    assert not np.any(t @ t - 13 * t)
    a = u - np.eye(h, dtype=int) * K.one
    rank = lambda m: len(echelon(m))
    res = {
        "N": N,
        "faces_total": counts[2][0],
        "faces_surviving": counts[2][1],
        "faces_3div_stab": counts[2][2],
        "cells3_total": counts[3][0],
        "cells3_surviving": counts[3][1],
        "rank_D1": len(B_ech),
        "rank_D2": len(A_ech),
        "dim_H2": h,
        "rank_T0": rank(t),
        "nullity_T0": h - rank(t),
        "dim_ker_U_minus_1": h - rank(a),
        "dim_ker_U_minus_1_sq": h - rank(a @ a),
        "dim_joint_ker": h - rank(np.vstack([a, t])),
        "rank_T0_T0U": rank(np.vstack([t, t @ u])),
        "elapsed_sec": round(time.time() - t0, 2),
    }
    print(f"PASS N={N} exact char-0 spectrum: {res}", flush=True)
    return res


def verify_level_G0prime(N):
    """Exact char-0 cellular cohomology H^0, H^1, H^2 of Gamma_0'(N) with twist chi."""
    t0 = time.time()
    chi_tab_13 = [
        (0, 0), (1, 0), (0, 1), (1, 0), (-1, 0), (0, 1), (0, 1),
        (0, -1), (0, -1), (1, 0), (-1, 0), (0, -1), (-1, 0),
    ]

    def chi(a):
        return (gp.chi_odd_quad(a, N), 0) if N == 11 else chi_tab_13[a % 13]

    def cos(g):
        return gp.canon_mod_N(g[0], N)[0]

    gens = [
        ((1, 1, 0), (0, 1, 0), (0, 0, 1)),
        ((0, 0, 1), (1, 0, 0), (0, 1, 0)),
        ((0, 1, 0), (-1, 0, 0), (0, 0, 1)),
    ]
    reps = {cos(su.I3): su.I3}
    queue = [su.I3]
    while queue:
        g = queue.pop()
        for h in gens:
            a = su.mat_mul(g, h)
            key = cos(a)
            if key not in reps:
                reps[key] = a
                queue.append(a)
    assert len(reps) == 1 + N + N * N

    cells, lookup, counts = {}, {}, {}
    for k in [6, 5, 4, 3]:
        cells[k] = []
        total = 0
        for typ, (rep, stab) in enumerate(su.ORBITS[k]):
            for hkey, h in reps.items():
                if (k, typ, hkey) in lookup:
                    continue
                total += 1
                cell = su.act_cell(k, h, rep)[0]
                hs = [su.mat_mul(h, s) for s in stab]
                fix = [su.mat_mul(a, su.mat_inv_sl3(h)) for a in hs if cos(a) == hkey]
                survives = all(chi(a[0][0]) == (su.act_cell(k, a, cell)[1], 0) for a in fix)
                idx = None
                if survives:
                    idx = len(cells[k])
                    cells[k].append(cell)
                for a in hs:
                    lookup[k, typ, cos(a)] = (idx, su.mat_inv_sl3(a), su.act_cell(k, a, rep)[1])
        counts[6 - k] = (total, len(cells[k]))

    def decode(k, typ, g, sign):
        j, hinv, s = lookup[k, typ, cos(g)]
        a = sum(g[0][l] * hinv[l][0] for l in range(3))
        u, v = chi(a)
        return j, s * sign * u, s * sign * v

    def empty(m, n, d=1):
        return np.zeros((m, n), dtype=object), np.zeros((m, n), dtype=object), d

    def differential(k, bdry):
        A = empty(len(cells[k]), len(cells[k + 1]))
        for i, cell in enumerate(cells[k]):
            for face, c in bdry(cell).items():
                assert int(c) == c
                j, u, v = decode(k + 1, *su.canon_rep(k + 1, face))
                if j is not None:
                    A[0][i, j] += int(c) * u
                    A[1][i, j] += int(c) * v
        return A

    D0 = differential(5, lambda e: su.partial_W1({e: 1}))
    D1 = differential(4, lambda f: su.partial_W2({f: 1}))
    D2 = differential(3, su.partial_W3_single)
    assert_zero(mat_mul_c(D1, D0))
    assert_zero(mat_mul_c(D2, D1))

    r0 = len(echelon(to_gauss(D0)))
    r1 = len(echelon(to_gauss(D1)))
    r2 = len(echelon(to_gauss(D2)))
    c0, c1, c2, c3 = len(cells[6]), len(cells[5]), len(cells[4]), len(cells[3])
    dim_H0 = c0 - r0
    dim_H1 = (c1 - r1) - r0
    dim_H2 = (c2 - r2) - r1
    res = {
        "N": N,
        "index_SL3": len(reps),
        "dim_C0": c0, "dim_C1": c1, "dim_C2": c2, "dim_C3": c3,
        "rank_D0": r0, "rank_D1": r1, "rank_D2": r2,
        "dim_H0": dim_H0, "dim_H1": dim_H1, "dim_H2": dim_H2,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    print(f"PASS Gamma_0'({N}) exact char-0 cohomology: {res}", flush=True)
    return res


def main():
    expected_g0 = {
        11: dict(index_SL3=133, dim_H0=0, dim_H1=0, dim_H2=3),
        13: dict(index_SL3=183, dim_H0=0, dim_H1=0, dim_H2=4),
    }
    for N in (11, 13):
        got_g0 = verify_level_G0prime(N)
        for k, v in expected_g0[N].items():
            assert got_g0[k] == v, f"Gamma_0'({N}) mismatch key={k}: got {got_g0[k]}, expected {v}"

    pack = gp.build_or_load_G0dbl_p3()
    expected = {
        11: dict(faces_total=280, faces_surviving=247, faces_3div_stab=4, cells3_total=97,
                 rank_D1=157, rank_D2=79, dim_H2=11, rank_T0=3, nullity_T0=8,
                 dim_ker_U_minus_1=1, dim_ker_U_minus_1_sq=1, dim_joint_ker=1, rank_T0_T0U=4),
        13: dict(faces_total=374, faces_surviving=335, faces_3div_stab=8, cells3_total=129,
                 rank_D1=213, rank_D2=108, dim_H2=14, rank_T0=4, nullity_T0=10,
                 dim_ker_U_minus_1=1, dim_ker_U_minus_1_sq=1, dim_joint_ker=1, rank_T0_T0U=6),
    }
    for N in (11, 13):
        got = verify_level(N, pack)
        for k, v in expected[N].items():
            assert got[k] == v, f"Mismatch at N={N} key={k}: got {got[k]}, expected {v}"
    print("ALL CHARACTERISTIC-ZERO SPECTRAL CHECKS PASSED (Gamma_0'(N) and Gamma_0'(N) cap Gamma_0''(3) at N=11, 13)!")


if __name__ == "__main__":
    main()
