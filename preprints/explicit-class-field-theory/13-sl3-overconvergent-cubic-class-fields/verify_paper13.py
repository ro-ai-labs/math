#!/usr/bin/env python3
"""
Standalone Verification Suite for Paper 13:
  "Computational Construction of Overconvergent Rigid Analytic 2-Cocycles
   for Congruence Subgroups of SL_3(Z) and Explicit Quadratic and
   Cyclic-Quartic Class Fields of Non-Galois Totally Real Cubic Fields"

Modes:
  python3 verify_paper13.py                 # Fast (~10 s) exact verification + targeted replay
                                            # compared strictly against immutable reference JSON.
  python3 verify_paper13.py --uniform-blind # Also runs the field-agnostic uniform common-box
                                            # quartic blind search across all 3 N=13 fields (~3 min):
                                            # 2 rotations mod Z[i]^x ({1, 1+i}) x 44 signed divisor pairs.
  python3 verify_paper13.py --write-ref     # Regenerate results/paper13_reference_summary.json.

All algebraic field-membership certificates (alpha * gamma^2 - T^2 + 4 = 0),
irreducibility checks, unit-circle trace root counts, SNF lattice indices,
and multiplicative unit relations are verified by EXACT symbolic arithmetic over Q.
"""

import argparse
import ctypes
import json
import math
import os
import sys
import time
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

if not __debug__:
    raise RuntimeError("Run verify_paper13.py with assertions enabled (do not pass -O).")

HERE = os.path.dirname(os.path.abspath(__file__))
SRC_DIR = os.path.join(HERE, "src")
RES_DIR = os.path.join(HERE, "results")
os.makedirs(RES_DIR, exist_ok=True)
sys.path.insert(0, SRC_DIR)

REF_PATH = os.path.join(RES_DIR, "paper13_reference_summary.json")


def v3_int(x, cap=24):
    if x == 0:
        return cap
    v = 0
    while x % 3 == 0 and v < cap:
        v += 1
        x //= 3
    return v


def z3i_mul(a, b, mod):
    return ((a[0] * b[0] - a[1] * b[1]) % mod, (a[0] * b[1] + a[1] * b[0]) % mod)


def z3i_inv_unit(a, mod):
    nrm = (a[0] * a[0] + a[1] * a[1]) % mod
    inrm = pow(nrm, -1, mod)
    return ((a[0] * inrm) % mod, ((-a[1]) * inrm) % mod)


def lll_int(B):
    B = [list(r) for r in B]
    n = len(B)
    m = len(B[0])
    def dot(u, v): return sum(a * b for a, b in zip(u, v))
    def gs(M):
        O = []
        mu = [[0.0] * n for _ in range(n)]
        for i in range(n):
            v = [float(x) for x in M[i]]
            for j in range(i):
                d = dot(O[j], O[j])
                mu[i][j] = dot(M[i], O[j]) / d if d > 1e-30 else 0.0
                v = [v[k] - mu[i][j] * O[j][k] for k in range(m)]
            O.append(v)
        return O, mu
    k = 1
    while k < n:
        O, mu = gs(B)
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q != 0:
                B[k] = [B[k][i] - q * B[j][i] for i in range(m)]
                O, mu = gs(B)
        if dot(O[k], O[k]) >= (0.75 - mu[k][k - 1] ** 2) * dot(O[k - 1], O[k - 1]):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    return B


def make_q27_arith(a_c, b_c, c_c, m_def=3 ** 20):
    def qmul(u, v, m=m_def):
        c0 = u[0] * v[0]
        c1 = u[0] * v[1] + u[1] * v[0]
        c2 = u[0] * v[2] + u[1] * v[1] + u[2] * v[0]
        c3 = u[1] * v[2] + u[2] * v[1]
        c4 = u[2] * v[2]
        return (
            (c0 - c_c * c3 + a_c * c_c * c4) % m,
            (c1 - b_c * c3 + (a_c * b_c - c_c) * c4) % m,
            (c2 - a_c * c3 + (a_c * a_c - b_c) * c4) % m,
        )
    def qadd(u, v, m=m_def): return ((u[0] + v[0]) % m, (u[1] + v[1]) % m, (u[2] + v[2]) % m)
    def qsub(u, v, m=m_def): return ((u[0] - v[0]) % m, (u[1] - v[1]) % m, (u[2] - v[2]) % m)
    def qscale(k, u, m=m_def): return ((k * u[0]) % m, (k * u[1]) % m, (k * u[2]) % m)
    def qpow(u, e, m=m_def):
        r = (1, 0, 0)
        b = u
        while e:
            if e & 1:
                r = qmul(r, b, m)
            b = qmul(b, b, m)
            e >>= 1
        return r
    def qinv(u, m=m_def):
        c0 = u
        c1 = qmul(u, (0, 1, 0), m)
        c2 = qmul(u, (0, 0, 1), m)
        M = [[c0[r], c1[r], c2[r]] for r in range(3)]
        det = (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        ) % m
        id_ = pow(det, -1, m)
        return (
            ((M[1][1] * M[2][2] - M[1][2] * M[2][1]) * id_) % m,
            ((M[1][2] * M[2][0] - M[1][0] * M[2][2]) * id_) % m,
            ((M[1][0] * M[2][1] - M[1][1] * M[2][0]) * id_) % m,
        )
    sx = qpow((0, 1, 0), 3, 3)
    for k in range(1, 22):
        mk = 3 ** k
        s2 = qmul(sx, sx, mk)
        s3 = qmul(s2, sx, mk)
        fv = qadd(s3, qadd(qscale(a_c, s2, mk), qadd(qscale(b_c, sx, mk), (c_c % mk, 0, 0), mk), mk), mk)
        dfv = qadd(qscale(3, s2, mk), qadd(qscale(2 * a_c, sx, mk), (b_c % mk, 0, 0), mk), mk)
        sx = qsub(sx, qmul(fv, qinv(dfv, mk), mk), mk)
    def sig(u, m=m_def):
        sm = tuple(z % m for z in sx)
        s2m = qmul(sm, sm, m)
        return qadd((u[0] % m, 0, 0), qadd(qscale(u[1], sm, m), qscale(u[2], s2m, m), m), m)
    def log3(u, m_out):
        mh = m_out * (3 ** 5)
        w = qpow(u, 26, mh)
        t = qsub(w, (1, 0, 0), mh)
        acc = (0, 0, 0)
        tp = t
        for k in range(1, 45):
            vk = 0
            kk = k
            while kk % 3 == 0:
                vk += 1
                kk //= 3
            term = tuple(((z // (3 ** vk)) * pow(kk, -1, mh)) % mh for z in tp)
            acc = qadd(acc, term, mh) if k % 2 == 1 else qsub(acc, term, mh)
            tp = qmul(tp, t, mh)
        return tuple((z * pow(26, -1, m_out)) % m_out for z in acc)
    def exp3(z_in, m_out):
        assert all(c % 3 == 0 for c in z_in)
        mh = m_out * (3 ** 7)
        z = tuple(x % mh for x in z_in)
        acc = (1, 0, 0)
        zp = (1, 0, 0)
        fac = 1
        for k in range(1, 36):
            zp = qmul(zp, z, mh)
            fac *= k
            vf = 0
            ff = fac
            while ff % 3 == 0:
                vf += 1
                ff //= 3
            term = tuple(((c // (3 ** vf)) * pow(ff, -1, mh)) % mh for c in zp)
            acc = qadd(acc, term, mh)
        return tuple(x % m_out for x in acc)
    def teich_pows(m_out, v_steps=15):
        g = next(
            (r0, r1, r2)
            for r0 in range(3)
            for r1 in range(3)
            for r2 in range(3)
            if (r0, r1, r2) != (0, 0, 0)
            and qpow((r0, r1, r2), 13, 3) != (1, 0, 0)
            and qpow((r0, r1, r2), 2, 3) != (1, 0, 0)
        )
        zt = g
        for _ in range(v_steps):
            zt = qpow(zt, 27, m_out)
        assert qpow(zt, 26, m_out) == (1, 0, 0)
        pows = [(1, 0, 0)]
        for _ in range(12):
            pows.append(qmul(pows[-1], zt, m_out))
        return pows
    return qmul, qadd, qsub, qscale, qpow, qinv, sig, log3, exp3, teich_pows


def verify_c_engine():
    print("\n[1/4] Verifying C+OpenMP distribution action & Z_3[i] LU kernels (M=10,14; mod 3^22, 3^24)...")
    so_path = os.path.join(SRC_DIR, "libsl3_fast_mod3k.so")
    assert os.path.exists(so_path), f"Missing {so_path}; compile src/sl3_fast_mod3k.c first"
    LIB = ctypes.CDLL(so_path)
    cp = lambda a: a.ctypes.data_as(ctypes.c_void_p)
    MOD24 = 3 ** 24
    test_mat = ((1, 3, -6), (2, 1, 3), (-1, 6, 4))

    for M_deg in (10, 14):
        pairs = [(i, j) for d in range(M_deg) for i in range(d + 1) for j in [d - i]]
        D = len(pairs)
        pi = np.array([r for r, s in pairs], dtype=np.int32)
        pj = np.array([s for r, s in pairs], dtype=np.int32)
        pgrid = np.full((M_deg, M_deg), -1, dtype=np.int32)
        for idx, (r, s) in enumerate(pairs):
            pgrid[r, s] = idx
        m9 = np.array([[test_mat[r][c] % MOD24 for r in range(3) for c in range(3)]], dtype=np.uint64)
        ia = np.array([pow(test_mat[0][0] % MOD24, -1, MOD24)], dtype=np.uint64)
        A_c = np.zeros((1, D, D), dtype=np.uint64)
        LIB.build_A_batch_mod3k(
            ctypes.c_int(1), cp(m9), cp(ia), ctypes.c_int(M_deg), ctypes.c_int(D),
            cp(pi), cp(pj), cp(pgrid), ctypes.c_uint64(MOD24), cp(A_c)
        )
        def poly_mul(p, q):
            out = np.zeros((M_deg, M_deg), dtype=object)
            for i in range(M_deg):
                for j in range(M_deg - i):
                    if p[i, j] == 0:
                        continue
                    for a in range(M_deg - i - j):
                        for b in range(M_deg - i - j - a):
                            if q[a, b]:
                                out[i + a, j + b] = (out[i + a, j + b] + p[i, j] * q[a, b]) % MOD24
            return out
        def poly_inv(L):
            i0 = pow(int(L[0, 0]), -1, MOD24)
            U = np.zeros((M_deg, M_deg), dtype=object)
            for i in range(M_deg):
                for j in range(M_deg - i):
                    if (i, j) != (0, 0):
                        U[i, j] = (-L[i, j] * i0) % MOD24
            acc = np.zeros((M_deg, M_deg), dtype=object)
            acc[0, 0] = 1
            cur = acc.copy()
            for _ in range(1, M_deg):
                cur = poly_mul(cur, U)
                acc = (acc + cur) % MOD24
            return (acc * i0) % MOD24
        Ls = []
        for k in range(3):
            P = np.zeros((M_deg, M_deg), dtype=object)
            P[0, 0] = test_mat[k][0] % MOD24
            P[1, 0] = test_mat[k][1] % MOD24
            P[0, 1] = test_mat[k][2] % MOD24
            Ls.append(P)
        invL0 = poly_inv(Ls[0])
        Q1 = poly_mul(Ls[1], invL0)
        Q2 = poly_mul(Ls[2], invL0)
        Q1p = [np.zeros((M_deg, M_deg), dtype=object) for _ in range(M_deg)]
        Q2p = [np.zeros((M_deg, M_deg), dtype=object) for _ in range(M_deg)]
        Q1p[0][0, 0] = 1
        Q2p[0][0, 0] = 1
        for k in range(1, M_deg):
            Q1p[k] = poly_mul(Q1p[k - 1], Q1)
            Q2p[k] = poly_mul(Q2p[k - 1], Q2)
        max_diff = 0
        for row, (i, j) in enumerate(pairs):
            P = poly_mul(Q1p[i], Q2p[j])
            for col, (r, s) in enumerate(pairs):
                d = (int(A_c[0, row, col]) - int(P[r, s])) % MOD24
                if d != 0:
                    max_diff = max(max_diff, d)
        assert max_diff == 0, f"C vs Python mismatch at M={M_deg}: max_diff={max_diff}"

    # Verify Z_3[i] LU factor/solve at BOTH 3^22 (fallback path with 10^5, 10^6 operands) and 3^24 (Barrett path)
    for K_lu in (22, 24):
        mod = 3 ** K_lu
        N_lu = 4
        Ar = np.array([[100001, 1000000, 7, 13], [100000, 1000003, 19, 29],
                       [3, 5, 100007, 11], [2, 100000, 9, 100009]], dtype=np.uint64) % mod
        Ai = np.array([[100000, 1000000, 2, 5], [100000, 1000001, 3, 7],
                       [1, 4, 100000, 17], [8, 1000000, 6, 100003]], dtype=np.uint64) % mod
        xr_t = np.array([100000, 1000000, 1234567, 9876543], dtype=np.uint64) % mod
        xi_t = np.array([1000000, 100000, 7654321, 1111111], dtype=np.uint64) % mod
        br = np.array([sum(int(Ar[r, c]) * int(xr_t[c]) - int(Ai[r, c]) * int(xi_t[c]) for c in range(N_lu)) % mod for r in range(N_lu)], dtype=np.uint64)
        bi = np.array([sum(int(Ar[r, c]) * int(xi_t[c]) + int(Ai[r, c]) * int(xr_t[c]) for c in range(N_lu)) % mod for r in range(N_lu)], dtype=np.uint64)
        Ur, Ui = Ar.copy(), Ai.copy()
        pr = np.zeros(N_lu, dtype=np.int32)
        pv = np.zeros(N_lu, dtype=np.int32)
        ir = np.zeros(N_lu, dtype=np.uint64)
        ii = np.zeros(N_lu, dtype=np.uint64)
        rc = LIB.lu_factor_complex_mod3k(N_lu, K_lu, ctypes.c_uint64(mod), cp(Ur), cp(Ui), cp(pr), cp(pv), cp(ir), cp(ii))
        assert rc >= 0
        xr = np.zeros(N_lu, dtype=np.uint64)
        xi = np.zeros(N_lu, dtype=np.uint64)
        rc2 = LIB.lu_solve_complex_mod3k(N_lu, K_lu, ctypes.c_uint64(mod), cp(Ur), cp(Ui), cp(pr), cp(pv), cp(ir), cp(ii), cp(br), cp(bi), cp(xr), cp(xi))
        assert rc2 == 0 and np.array_equal(xr, xr_t) and np.array_equal(xi, xi_t)
    assert LIB.lu_factor_complex_mod3k(4, 24, ctypes.c_uint64(MOD24 + 1), cp(Ur), cp(Ui), cp(pr), cp(pv), cp(ir), cp(ii)) == -2

    print("  PASS: C+OpenMP action exact at M=10 (D=55) and M=14 (D=105) mod 3^24; LU exact at 3^22 and 3^24.")
    return {"tested_M": [10, 14], "tested_D": [55, 105], "mod": "3^24", "max_diff": 0, "lu_tested_K": [22, 24]}


def verify_quadratic_N11():
    print("\n[2/4] Verifying N = 11 (chi_{-11}, M_deg = 14) exact algebraic replay & 4-for-4 blind degree-6 synthesis...")
    C_PHI = 339926
    fields_N11 = [
        {"name": "D = 469",  "abc": (-2, -4,  1), "r11": 6, "mult":  1, "u_an": (1006776, 674775, 433005),
         "delta": (0, -4, -3),  "piA": (-6, -3, 1), "piB": (1, 1, 0), "trace_sign": 1},
        {"name": "D = 733",  "abc": (-3, -7, -2), "r11": 1, "mult": -1, "u_an": (478755, 1245369, 260343),
         "delta": (1, 2, -3),   "piA": (-2, -5, 3), "piB": (0, 1, 0), "trace_sign": -1},
        {"name": "D = 1300", "abc": (-3, -7, -1), "r11": 3, "mult":  1, "u_an": (1361136, 415707, 322785),
         "delta": (-1, -6, -4), "piA": (0, -2, 1),  "piB": (1, 0, 0), "trace_sign": -1},
        {"name": "D = 1264", "abc": (-3, -4,  4), "r11": 6, "mult":  4, "u_an": (1300431, 1064589, 708048),
         "delta": (-7, -3, 1),  "piA": (-4, -1, 1), "piB": (0, 1, 0), "trace_sign": 1},
    ]
    # Exact verification of D = 1264 = 2^2 * 316 unit-square subgroup (index 4 in O_{316,1}^x, index 1 in O_{316,+}^x)
    x_s, Y_s, z_s = sp.symbols("x Y z")
    f1264 = x_s ** 3 - 3 * x_s ** 2 - 4 * x_s + 4
    a_316 = (x_s ** 2 - x_s) / 2
    assert sp.rem(sp.expand(a_316 ** 2), f1264, x_s) == 2 * x_s ** 2 - 1
    assert sp.rem(sp.expand((a_316 - 2) ** 2), f1264, x_s) == 2 * x_s + 3
    assert sp.resultant(f1264, a_316, x_s) == -1 and sp.resultant(f1264, a_316 - 2, x_s) == 1
    assert sp.discriminant(sp.resultant(f1264, z_s - (a_316 + x_s), x_s), z_s) == 316

    m13, m12, m10, mod_q = 3 ** 13, 3 ** 12, 3 ** 10, 3 ** 20
    out_recs = []
    for fld in fields_N11:
        a_c, b_c, c_c = fld["abc"]
        qmul, qadd, qsub, qscale, qpow, qinv, sig, log3, exp3, teich_pows = make_q27_arith(a_c, b_c, c_c)
        dm3 = tuple(z % 3 for z in fld["delta"])
        sq = next((r0, r1, r2) for r0 in range(3) for r1 in range(3) for r2 in range(3) if qmul((r0, r1, r2), (r0, r1, r2), 3) == dm3)
        for k in range(1, 21):
            mk = 3 ** k
            sq = qsub(sq, qmul(qsub(qmul(sq, sq, mk), tuple(z % mk for z in fld["delta"]), mk), qinv(qscale(2, sq, mk), mk), mk), mk)
        Bsq = qmul(fld["piB"], sq, mod_q)
        p1 = qadd(fld["piA"], Bsq, mod_q)
        p2 = qsub(fld["piA"], Bsq, mod_q)
        if all(z % 3 == 0 for z in p2):
            p1, p2 = p2, p1
        p1u = tuple((z // 3) % mod_q for z in p1)
        rat = qmul(qmul(p1u, qinv(sig(p1u, mod_q), mod_q), mod_q), qinv(qmul(p2, qinv(sig(p2, mod_q), mod_q), mod_q), mod_q), mod_q)
        alg = log3(rat, m13)
        c_exact = (fld["mult"] * C_PHI) % m13
        err = qsub(fld["u_an"], qscale(c_exact, alg, m13), m13)
        vs = [v3_int(x, 13) for x in err]
        assert min(vs) >= 12, f"Zero-cal failed on {fld['name']}: {vs}"

        # Blind synthesis mod 3^10 (uses ONLY u_an, c_exact, and f_K)
        inv_C = pow(c_exact % m12, -1, m12)
        X = qscale(inv_C, tuple(z % m12 for z in fld["u_an"]), m12)
        num_L = qadd(qscale(2, X, m12), sig(X, m12), m12)
        assert all(z % 3 == 0 for z in num_L)
        L0 = tuple((z // 3) % m10 for z in num_L)
        L0 = ((L0[0] - (L0[0] % 3)) % m10, L0[1], L0[2])
        u0 = exp3(L0, m10)
        z_pows = teich_pows(m10)
        hits = []
        for kt in range(13):
            w = qmul(z_pows[kt], u0, m10)
            wi = qinv(w, m10)
            nvec = ((w[1] * wi[2] - w[2] * wi[1]) % m10, (w[2] * wi[0] - w[0] * wi[2]) % m10, (w[0] * wi[1] - w[1] * wi[0]) % m10)
            piv = next((idx for idx in range(3) if nvec[idx] % 3 != 0), None)
            if piv is None:
                continue
            inv_p = pow(nvec[piv], -1, m10)
            rows = []
            for j in range(3):
                r = [0, 0, 0]
                if j == piv:
                    r[piv] = m10
                else:
                    r[j] = 1
                    r[piv] = (-nvec[j] * inv_p) % m10
                rows.append(r)
            B_lll = lll_int(rows)
            for c1 in range(-2, 3):
                for c2 in range(-2, 3):
                    for c3 in range(-1, 2):
                        if c1 == c2 == c3 == 0:
                            continue
                        cand = [c1 * B_lll[0][i] + c2 * B_lll[1][i] + c3 * B_lll[2][i] for i in range(3)]
                        if max(abs(z) for z in cand) > 200:
                            continue
                        o1, o2 = [j for j in range(3) if j != piv]
                        det = (w[o1] * wi[o2] - w[o2] * wi[o1]) % m10
                        if det % 3 == 0:
                            continue
                        id_ = pow(det, -1, m10)
                        a_s = ((cand[o1] * wi[o2] - cand[o2] * wi[o1]) * id_) % m10
                        b_s = ((w[o1] * cand[o2] - w[o2] * cand[o1]) * id_) % m10
                        ab = (a_s * b_s) % m10
                        for d in (1, 2):
                            if ab == (9 * d * d) % m10:
                                g_all = math.gcd(math.gcd(abs(cand[0]), abs(cand[1])), math.gcd(abs(cand[2]), d))
                                if g_all > 1:
                                    continue
                                if cand[0] < 0 or (cand[0] == 0 and cand[1] < 0):
                                    cand = [-z for z in cand]
                                h = (kt, d, tuple(cand))
                                if h not in hits:
                                    hits.append(h)
        assert len(hits) == 1, f"Expected 1 sign-normalized hit on {fld['name']}, got {len(hits)}"
        kt, d, cand = hits[0]
        f_s = x_s ** 3 + a_c * x_s ** 2 + b_c * x_s + c_c
        C_s = cand[0] + cand[1] * x_s + cand[2] * x_s ** 2
        de_s = fld["delta"][0] + fld["delta"][1] * x_s + fld["delta"][2] * x_s ** 2
        A_s = fld["piA"][0] + fld["piA"][1] * x_s + fld["piA"][2] * x_s ** 2
        B_s = fld["piB"][0] + fld["piB"][1] * x_s + fld["piB"][2] * x_s ** 2
        # Exact symbolic trace relation for (A + B*sqrt(delta)) / (A - B*sqrt(delta))
        assert sp.rem(sp.expand(C_s * (A_s ** 2 - de_s * B_s ** 2) - fld["trace_sign"] * 2 * (3 * d) * (A_s ** 2 + de_s * B_s ** 2)), f_s, x_s) == 0
        # Exact integer norm N(9*d^2*(T^2 - 4)) via resultant (zero floating-point determinant!)
        N_scaled = int(sp.resultant(f_s, C_s ** 2 - 4 * (3 * d) ** 2, x_s))
        assert N_scaled < 0
        sf_abs = math.prod(p for p, e in sp.factorint(abs(N_scaled)).items() if e % 2 == 1)
        sf_N = -int(sf_abs)
        assert sf_N == -11 and int(sp.resultant(f_s, de_s, x_s)) == -11
        # Exact primitive polynomial, irreducibility, and exact real-root count of trace in (-2, 2)
        P6 = sp.resultant(f_s, (3 * d) * (Y_s ** 2 + 1) - C_s * Y_s, x_s)
        P6p = sp.Poly(sp.expand(P6), Y_s).primitive()[1]
        if P6p.LC() < 0:
            P6p = -P6p
        assert P6p.degree() == 6 and P6p.LC() == 27 and P6p.is_irreducible
        tr_poly = sp.Poly(sp.resultant(f_s, (3 * d) * z_s - C_s, x_s), z_s)
        assert tr_poly.count_roots(-2, 2) == 3  # exact algebraic proof all 6 roots lie on |Y| = 1

        print(f"  PASS {fld['name']:8s} | err_v3={vs} | 1 hit T={cand}/{3*d} | N(9(T^2-4))={N_scaled} (sf={sf_N}) | exact unit-circle & irred")
        out_recs.append({
            "field": fld["name"], "abc": list(fld["abc"]), "r11": fld["r11"],
            "u_an_mod_3_13": list(fld["u_an"]), "zero_cal_err_v3": vs,
            "blind_hits": len(hits), "T_num": list(cand), "T_den": 3 * d,
            "N_scaled_disc": N_scaled, "sf_disc_norm": sf_N,
            "trace_sign_vs_alg": fld["trace_sign"], "LC": int(P6p.LC()),
            "P6_poly": str(P6p.as_expr()),
        })
    return out_recs


def verify_quartic_N13(run_uniform_blind=False):
    print("\n[3/4] Verifying N = 13 (chi_4, Z_3[i]-valued, M_deg = 14) exact symbolic certs, SNF indices & synthesis...")
    m18, m14, m11, m10 = 3 ** 18, 3 ** 14, 3 ** 11, 3 ** 10
    fac_prim = z3i_mul((48 % m14, 8 % m14), z3i_inv_unit((2 % m14, (-3) % m14), m14), m14)
    x_to_y_229 = lambda vx, m: ((vx[0] - vx[1] + vx[2]) % m, (-2 * vx[1] + 3 * vx[2]) % m, (vx[1] + 2 * vx[2]) % m)

    # Exact det = -1/23 Z-basis of O_{K2}[theta_0] + Z*eta on D = 11401 (replacing row 11 = x^2*w*theta_0 by eta)
    eta_23 = [192, -16, -16, -24, 2, 2, -96, 8, 8, 12, -1, -1]
    B_OH_11401 = [eta_23 if j == 11 else [23 if i == j else 0 for i in range(12)] for j in range(12)]
    assert abs(int(sp.Matrix(B_OH_11401).det())) == 23 ** 11  # det(B_OH_11401 / 23) = +-1/23!
    pi_11401_true_coords = [-402, 31, 32, 51, -4, -4, 192, -17, -16, 4, 4, 48]

    inv_m2_5 = z3i_inv_unit((-2 % m14, 5 % m14), m14)
    tc_11821 = z3i_mul((0, 2), inv_m2_5, m14)

    quartic_fields = [
        {
            "name": "D = 11401 (13*877, max order)", "abc": (-1, -14, 1), "r13_x": 12, "r13_y": 12,
            "Ir_c": (6687141, 12522504, 360786), "Ii_c": (1589919, 10000773, 10870839),
            "delta": (0, 1, 1), "s_w": (1, 0, 1), "al0": (7, -107, -45), "al1": (0, 8, 4),
            "g_norm": (2, -1, 0), "th_tr": (0, 0, 1),
            "target_2": (1, 1, 1), "factor_label": "(1+i)/2", "x_to_y": None,
            "alg_spec": ("single", pi_11401_true_coords, B_OH_11401, 23),
            "replay_al": (1, -1), "replay_ep": (2, 1), "expected_snf_exp": 28,
            "cert_num": [808, 17, -98, -814, -51, 64], "cert_den": 207, "expected_LC": 3 ** 9,
            "expected_rel": "u = v^(-1)",
        },
        {
            "name": "D = 11821 (PRIME, unram-13)", "abc": (-3, -13, 2), "r13_x": 10, "r13_y": 10,
            "Ir_c": (4744911, 13064559, 12822381), "Ii_c": (5976951, 9874338, 11350350),
            "delta": (3, 1, 0), "s_w": (1, 0, 1), "al0": (-7, -32, -12), "al1": (8, 4, 0),
            "g_norm": (1, -5, 0), "th_tr": (1, 0, 0),
            "target_2": (tc_11821[0], tc_11821[1], 1), "factor_label": "i (via u = -v^(-2)*tau(v)^5)", "x_to_y": None,
            "alg_spec": ("combo", [
                (-2, [-1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
                (-7, [8, 18, -4, 24, 1, -1, -18, -8, 2, -43, -8, 3]),
                ( 6, [0, 0, 1, -2, 0, 0, -2, 8, -1, -8, -4, 1]),
            ]),
            "replay_al": (0, -1), "replay_ep": (-3, 2), "expected_snf_exp": 32,
            "cert_num": [1122, -1149, 137, 1192, 526, -137], "cert_den": 2403, "expected_LC": 3 ** 15,
            "expected_rel": "u = -v^(-2) * tau(v)^5",
        },
        {
            "name": "D = 11221 (7^2*229, ring class)", "abc": (-4, 0, 1), "r13_x": 1, "r13_y": 5,
            "x_in_y": "-1 - 2*y + y^2",
            "Ir_c": (12416400, 10987059, 5976321), "Ii_c": (4368810, 5194863, 12906810),
            "delta": (5, -8, 4), "s_w": (1, 0, 0), "al0": (-12, -17, 4), "al1": (8, 12, -4),
            "g_norm": (4, 7, -2), "th_tr": (0, 0, 1),
            "target_2": (1, -1, -1), "factor_label": "(1-i)/2 for u = tau(v_fund)/v_fund (-1 for v_fund; v_old = -v_fund/tau(v_fund))", "x_to_y": x_to_y_229,
            "alg_spec": ("single", [1, 0, -2, 0, 2, 0, 0, 1, 0, -1, 0, 0], None, 1),
            "replay_al": (1, 1), "replay_ep": (1, -1), "expected_snf_exp": 24,
            "cert_num": [2, -4, 1, 0, -4, 1], "cert_den": 3, "expected_LC": 3 ** 6,
            "expected_rel": "u = -v^(-1)",
            "v_fund_spec": {
                "T_num": [1, -8, 2, 2, 3, -1], "d_val": 3, "div": [0, -1],
                "cert_num": [0, 1, 0, -1, -4, 1], "cert_den": 3, "LC": 27,
            },
        },
    ]

    x_s, w_s, Y_s, z_s = sp.symbols("x w Y z")
    COMMON_ALS = [(1, 0), (1, 1)]
    COMMON_EPS = [(e1, e2) for e1 in range(-3, 4) for e2 in range(-3, 4) if 1 <= abs(e1) + abs(e2) <= 5]

    out_recs = []
    for qf in quartic_fields:
        a_c, b_c, c_c = qf["abc"]
        qmul, qadd, qsub, qscale, qpow, qinv, sig, log3, exp3, teich_pows = make_q27_arith(a_c, b_c, c_c)
        Ir = tuple(z % m14 for z in qf["Ir_c"])
        Ii = tuple(z % m14 for z in qf["Ii_c"])
        if qf["x_to_y"] is not None:
            Ir = qf["x_to_y"](Ir, m14)
            Ii = qf["x_to_y"](Ii, m14)
        cp_v = ((Ir[1] * Ii[2] - Ir[2] * Ii[1]) % m14, (Ir[2] * Ii[0] - Ir[0] * Ii[2]) % m14, (Ir[0] * Ii[1] - Ir[1] * Ii[0]) % m14)
        v_cp = min(v3_int(z, 14) for z in cp_v)
        assert v_cp == 2

        # Exact Q_27 embeddings of O_{K2}[theta]
        inv2 = pow(2, -1, m18)
        sd = next((r0, r1, r2) for r0 in range(3) for r1 in range(3) for r2 in range(3)
                  if qmul((r0, r1, r2), (r0, r1, r2), 3) == tuple(z % 3 for z in qf["delta"]))
        for k in range(1, 19):
            mk = 3 ** k
            sd = qsub(sd, qmul(qsub(qmul(sd, sd, mk), tuple(z % mk for z in qf["delta"]), mk), qinv(qscale(2, sd, mk), mk), mk), mk)
        w_q = qscale(inv2, qadd(qf["s_w"], sd, m18), m18)
        wp_q = qsub(qf["s_w"], w_q, m18)
        def lift_sq(val_q):
            r = next((r0, r1, r2) for r0 in range(3) for r1 in range(3) for r2 in range(3)
                     if qmul((r0, r1, r2), (r0, r1, r2), 3) == tuple(z % 3 for z in val_q))
            for k in range(1, 19):
                mk = 3 ** k
                r = qsub(r, qmul(qsub(qmul(r, r, mk), tuple(z % mk for z in val_q), mk), qinv(qscale(2, r, mk), mk), mk), mk)
            return r
        th_q = qscale(inv2, qadd(qf["th_tr"], lift_sq(qadd(qf["al0"], qmul(qf["al1"], w_q, m18), m18)), m18), m18)
        thp_q = qscale(inv2, qadd(qf["th_tr"], lift_sq(qadd(qf["al0"], qmul(qf["al1"], wp_q, m18), m18)), m18), m18)
        th_b = qsub(qf["th_tr"], th_q, m18)
        thp_b = qsub(qf["th_tr"], thp_q, m18)
        def emb(wv, thv):
            return [
                (1, 0, 0), (0, 1, 0), (0, 0, 1), wv, qmul((0, 1, 0), wv, m18), qmul((0, 0, 1), wv, m18),
                thv, qmul((0, 1, 0), thv, m18), qmul((0, 0, 1), thv, m18), qmul(wv, thv, m18),
                qmul((0, 1, 0), qmul(wv, thv, m18), m18), qmul((0, 0, 1), qmul(wv, thv, m18), m18),
            ]
        e1, e1b, e2, e2b = emb(w_q, th_q), emb(w_q, th_b), emb(wp_q, thp_q), emb(wp_q, thp_b)
        v3v = lambda u: min(v3_int(z, 18) for z in u)
        up = lambda u: tuple((z // (3 ** v3v(u))) % m14 for z in u)
        if qf["alg_spec"][0] == "single":
            _, ci, B_OH, den = qf["alg_spec"]
            id_ = pow(den, -1, m18)
            def ev(eb):
                if B_OH is None:
                    return tuple(sum(ci[j] * eb[j][t] for j in range(12)) % m18 for t in range(3))
                acc = [0, 0, 0]
                for i in range(12):
                    if ci[i]:
                        for j in range(12):
                            if B_OH[i][j]:
                                for t in range(3):
                                    acc[t] += ci[i] * B_OH[i][j] * eb[j][t]
                return tuple((z * id_) % m18 for z in acc)
            u1 = qmul(up(ev(e1)), qinv(up(ev(e1b)), m14), m14)
            u2 = qmul(up(ev(e2)), qinv(up(ev(e2b)), m14), m14)
            L1 = log3(qmul(u1, qinv(sig(u1, m14), m14), m14), m14)
            L2 = log3(qmul(u2, qinv(sig(u2, m14), m14), m14), m14)
        else:
            L1 = [0, 0, 0]
            L2 = [0, 0, 0]
            for coeff, ci in qf["alg_spec"][1]:
                ev = lambda eb: tuple(sum(ci[j] * eb[j][t] for j in range(12)) % m18 for t in range(3))
                u1 = qmul(up(ev(e1)), qinv(up(ev(e1b)), m14), m14)
                u2 = qmul(up(ev(e2)), qinv(up(ev(e2b)), m14), m14)
                l1 = log3(qmul(u1, qinv(sig(u1, m14), m14), m14), m14)
                l2 = log3(qmul(u2, qinv(sig(u2, m14), m14), m14), m14)
                for t in range(3):
                    L1[t] = (L1[t] + coeff * l1[t]) % m14
                    L2[t] = (L2[t] + coeff * l2[t]) % m14
            L1, L2 = tuple(L1), tuple(L2)

        Pr = tuple((2 * (fac_prim[0] * Ir[j] - fac_prim[1] * Ii[j])) % m14 for j in range(3))
        Pi = tuple((2 * (fac_prim[0] * Ii[j] + fac_prim[1] * Ir[j])) % m14 for j in range(3))
        tr, ti, sgn = qf["target_2"]
        Qr = tuple((tr * L1[j] - sgn * ti * L2[j]) % m14 for j in range(3))
        Qi = tuple((ti * L1[j] + sgn * tr * L2[j]) % m14 for j in range(3))
        er = [v3_int((Pr[j] - Qr[j]) % m14, 14) for j in range(3)]
        ei = [v3_int((Pi[j] - Qi[j]) % m14, 14) for j in range(3)]
        assert min(er) >= 11 and min(ei) >= 11, f"Quartic conformal check failed on {qf['name']}: Re={er}, Im={ei}"

        # Shared helpers for exact symbolic K_2 / H_13 certification
        f_s = x_s ** 3 + a_c * x_s ** 2 + b_c * x_s + c_c
        base_poly = lambda v: v[0] + v[1] * x_s + v[2] * x_s ** 2
        ext_poly = lambda v: base_poly(v[:3]) + base_poly(v[3:]) * w_s
        sw_s = base_poly(qf["s_w"])
        d_s = base_poly(qf["delta"])
        h_s = w_s ** 2 - sw_s * w_s + sp.rem(sp.expand((sw_s ** 2 - d_s) / 4), f_s, x_s)
        al_s = base_poly(qf["al0"]) + base_poly(qf["al1"]) * w_s
        g_s = base_poly(qf["g_norm"])
        th_s = base_poly(qf["th_tr"])
        def red1(a): return sp.rem(sp.expand(a), f_s, x_s)
        def norm1(a): return sp.resultant(f_s, a, x_s)
        def red2(a):
            t = sp.rem(sp.expand(a), h_s, w_s)
            return red1(t.coeff(w_s, 0)) + w_s * red1(t.coeff(w_s, 1))
        def norm2(a): return red1(sp.resultant(h_s, a, w_s))
        def inv2(a): return red2(a.subs(w_s, sw_s - w_s) * sp.invert(norm2(a), f_s, x_s))
        assert red1(norm2(al_s) - d_s * g_s ** 2) == 0
        assert sp.Poly(red2((al_s - th_s ** 2) / 4), x_s, w_s).domain == sp.ZZ

        e_w1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), tuple(z % m10 for z in w_q),
                qmul((0, 1, 0), tuple(z % m10 for z in w_q), m10), qmul((0, 0, 1), tuple(z % m10 for z in w_q), m10)]
        e_w2 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), tuple(z % m10 for z in wp_q),
                qmul((0, 1, 0), tuple(z % m10 for z in wp_q), m10), qmul((0, 0, 1), tuple(z % m10 for z in wp_q), m10)]
        z_pows = teich_pows(m10)

        def refine_1eq(B_cur, eq_vec, mod_e, do_lll=True):
            vals = [sum(B_cur[i][j] * eq_vec[j] for j in range(6)) % mod_e for i in range(6)]
            best_i, best_v = -1, 99
            for i in range(6):
                if vals[i] % mod_e == 0:
                    continue
                v = v3_int(vals[i], 30)
                if v < best_v:
                    best_v, best_i = v, i
            if best_i == -1:
                return B_cur
            pv = 3 ** best_v
            m_eff = mod_e // pv
            invp = pow((vals[best_i] // pv) % m_eff, -1, m_eff)
            B_new = []
            for i in range(6):
                if i == best_i:
                    B_new.append([m_eff * x for x in B_cur[i]])
                else:
                    q = ((vals[i] // pv) * invp) % m_eff
                    if q > m_eff // 2:
                        q -= m_eff
                    B_new.append([B_cur[i][j] - q * B_cur[best_i][j] for j in range(6)])
            return lll_int(B_new) if do_lll else B_new

        def search_box(als_list, eps_list):
            found = []
            seen_polys = {}
            for al_rot in als_list:
                sc = z3i_mul((fac_prim[0] % m11, fac_prim[1] % m11), (al_rot[0] % m11, al_rot[1] % m11), m11)
                X1 = tuple((sc[0] * Ir[j] - sc[1] * Ii[j]) % m11 for j in range(3))
                X2 = tuple((sc[0] * Ii[j] + sc[1] * Ir[j]) % m11 for j in range(3))
                num1 = qadd(qscale(2, X1, m11), sig(X1, m11), m11)
                num2 = qadd(qscale(2, X2, m11), sig(X2, m11), m11)
                if not (all(z % 3 == 0 for z in num1) and all(z % 3 == 0 for z in num2)):
                    continue
                L1b = tuple((z // 3) % m10 for z in num1)
                L2b = tuple((z // 3) % m10 for z in num2)
                L1b = ((L1b[0] - (L1b[0] % 3)) % m10, L1b[1], L1b[2])
                L2b = ((L2b[0] - (L2b[0] % 3)) % m10, L2b[1], L2b[2])
                u10, u20 = exp3(L1b, m10), exp3(L2b, m10)
                w1s, wi1s, n1s, w2s, wi2s, n2s = [], [], [], [], [], []
                for k in range(13):
                    w1 = qmul(z_pows[k], u10, m10); wi1 = qinv(w1, m10)
                    n1 = ((w1[1] * wi1[2] - w1[2] * wi1[1]) % m10, (w1[2] * wi1[0] - w1[0] * wi1[2]) % m10, (w1[0] * wi1[1] - w1[1] * wi1[0]) % m10)
                    w1s.append(w1); wi1s.append(wi1); n1s.append(n1)
                    w2 = qmul(z_pows[k], u20, m10); wi2 = qinv(w2, m10)
                    n2 = ((w2[1] * wi2[2] - w2[2] * wi2[1]) % m10, (w2[2] * wi2[0] - w2[0] * wi2[2]) % m10, (w2[0] * wi2[1] - w2[1] * wi2[0]) % m10)
                    w2s.append(w2); wi2s.append(wi2); n2s.append(n2)
                for k1 in range(13):
                    n1, w1, wi1 = n1s[k1], w1s[k1], wi1s[k1]
                    if all(z % 3 == 0 for z in n1):
                        continue
                    r1 = [sum(n1[j] * e_w1[c][j] for j in range(3)) % m10 for c in range(6)]
                    B1 = refine_1eq([[1 if i == j else 0 for j in range(6)] for i in range(6)], r1, m10, do_lll=True)
                    for k2 in range(13):
                        n2, w2, wi2 = n2s[k2], w2s[k2], wi2s[k2]
                        if all(z % 3 == 0 for z in n2):
                            continue
                        r2 = [sum(n2[j] * e_w2[c][j] for j in range(3)) % m10 for c in range(6)]
                        B_base = refine_1eq(B1, r2, m10, do_lll=True)
                        for e1_t, e2_t in eps_list:
                            em = max(abs(e1_t), abs(e2_t))
                            d_val = 3 ** em
                            B_c = B_base
                            for ew, v_dom, ae in [(e_w1, wi1 if e1_t > 0 else w1, abs(e1_t)), (e_w2, wi2 if e2_t > 0 else w2, abs(e2_t))]:
                                if em > ae:
                                    md = 3 ** (em - ae)
                                    for j in range(3):
                                        B_c = refine_1eq(B_c, [ew[c][j] % md for c in range(6)], md, do_lll=False)
                                if ae > 0:
                                    mc = 3 ** (em + ae)
                                    j0 = next(j for j in range(3) if v_dom[j] % 3 != 0)
                                    for j in range(3):
                                        if j != j0:
                                            B_c = refine_1eq(B_c, [(v_dom[j0] * ew[c][j] - v_dom[j] * ew[c][j0]) % mc for c in range(6)], mc, do_lll=False)
                            B_c = lll_int(B_c)
                            if max(abs(x) for x in B_c[0]) > 400 and max(abs(x) for x in B_c[1]) > 400:
                                continue
                            for c0 in (-1, 0, 1):
                                for c1 in (-1, 0, 1):
                                    if c0 == c1 == 0:
                                        continue
                                    vec = [c0 * B_c[0][j] + c1 * B_c[1][j] for j in range(6)]
                                    if max(abs(x) for x in vec) > 200 or all(x == 0 for x in vec[3:]):
                                        continue
                                    if d_val > 1 and all(x % 3 == 0 for x in vec):
                                        continue
                                    T1 = tuple(sum(vec[c] * e_w1[c][j] for c in range(6)) % m10 for j in range(3))
                                    T2 = tuple(sum(vec[c] * e_w2[c][j] for c in range(6)) % m10 for j in range(3))
                                    def sab(T, w, wi):
                                        for o1, o2 in ((0, 1), (0, 2), (1, 2)):
                                            det = (w[o1] * wi[o2] - w[o2] * wi[o1]) % m10
                                            if det % 3 != 0:
                                                id_ = pow(det, -1, m10)
                                                a_ = ((T[o1] * wi[o2] - T[o2] * wi[o1]) * id_) % m10
                                                b_ = ((w[o1] * T[o2] - w[o2] * T[o1]) * id_) % m10
                                                if all((a_ * w[j] + b_ * wi[j] - T[j]) % m10 == 0 for j in range(3)):
                                                    return (a_ * b_) % m10
                                        return None
                                    ab1, ab2 = sab(T1, w1, wi1), sab(T2, w2, wi2)
                                    if ab1 is not None and ab2 is not None and ab1 == ab2 == (d_val * d_val) % m10:
                                        vn = tuple(vec) if next(x for x in vec if x != 0) > 0 else tuple(-x for x in vec)
                                        T_sym = ext_poly(vn) / d_val
                                        tr_poly = sp.Poly(norm1(sp.resultant(h_s, (2 * d_val) * (z_s - T_sym), w_s)), z_s)
                                        if tr_poly.count_roots(-2, 2) == 6:
                                            raw_P12 = norm1(sp.resultant(h_s, (2 * d_val) * (Y_s ** 2 - T_sym * Y_s + 1), w_s))
                                            P12p = sp.Poly(sp.expand(raw_P12), Y_s).primitive()[1]
                                            if P12p.LC() < 0:
                                                P12p = -P12p
                                            assert P12p.degree() == 12 and P12p.is_irreducible
                                            pkey = str(P12p.as_expr())
                                            if pkey not in seen_polys:
                                                seen_polys[pkey] = True
                                                found.append((vn, d_val, P12p, (k1, k2), al_rot, (e1_t, e2_t), (w1, wi1, n1, w2, wi2, n2)))
            return found

        # Targeted fast replay (explicitly scoped to the recorded (rotation, divisor))
        hits = search_box([qf["replay_al"]], [qf["replay_ep"]])
        assert len(hits) == 1, f"Expected 1 replay hit on {qf['name']}, got {len(hits)}"
        vn, d_val, P12p, kpair, _, (e1_t, e2_t), (w1, wi1, n1, w2, wi2, n2) = hits[0]
        assert int(P12p.LC()) == qf["expected_LC"]

        # Exact SNF verification of lattice index 3^(2k + 4E) -> 3^28, 3^32, 3^24
        E_max = max(abs(e1_t), abs(e2_t))
        rows_snf, mods_snf = [], []
        def add_cong(vec6, b_exp):
            if b_exp > 0:
                rows_snf.append([int(z) % (3 ** b_exp) for z in vec6])
                mods_snf.append(3 ** b_exp)
        for ew, nv, vv, e_v in [(e_w1, n1, wi1 if e1_t > 0 else w1, e1_t), (e_w2, n2, wi2 if e2_t > 0 else w2, e2_t)]:
            add_cong([sum(nv[j] * ew[c][j] for j in range(3)) for c in range(6)], 10)
            for j in range(3):
                add_cong([ew[c][j] for c in range(6)], E_max - abs(e_v))
            if abs(e_v) > 0:
                j0 = next(j for j in range(3) if vv[j] % 3 != 0)
                for j in range(3):
                    if j != j0:
                        add_cong([vv[j0] * ew[c][j] - vv[j] * ew[c][j0] for c in range(6)], E_max + abs(e_v))
        M_snf = sp.Matrix(rows_snf)
        S_snf = smith_normal_form(M_snf.row_join(sp.diag(*mods_snf)), domain=sp.ZZ)
        lat_idx = math.prod(mods_snf) // abs(math.prod(int(S_snf[j, j]) for j in range(len(mods_snf))))
        assert lat_idx == 3 ** qf["expected_snf_exp"], f"SNF index mismatch on {qf['name']}: {lat_idx}"

        # EXACT SYMBOLIC polynomial square-root certificate: alpha * gamma^2 - T^2 + 4 == 0 in K_2!
        T_sym = ext_poly(vn) / d_val
        cert_sym = ext_poly(qf["cert_num"]) / qf["cert_den"]
        assert red2(al_s * cert_sym ** 2 - T_sym ** 2 + 4) == 0, f"Exact symbolic square cert failed on {qf['name']}"

        # EXACT SYMBOLIC multiplicative unit relation in H_13 = K_2(sqrt(alpha))
        def multH(p, q): return (red2(p[0] * q[0] + al_s * p[1] * q[1]), red2(p[0] * q[1] + p[1] * q[0]))
        def barH(p): return (p[0], -p[1])
        def powH(p, k):
            if k < 0:
                return powH(barH(p), -k)
            r, b = (1, 0), p
            while k:
                if k & 1:
                    r = multH(r, b)
                b = multH(b, b)
                k >>= 1
            return r
        def elem_from_ci(ci, B_OH=None, den=1):
            if B_OH is not None:
                raw = [sp.Rational(sum(ci[i] * B_OH[i][j] for i in range(12)), den) for j in range(12)]
            else:
                raw = [sp.Integer(z) for z in ci]
            ab, bc = ext_poly(raw[:6]), ext_poly(raw[6:])
            return (red2(ab + th_s * bc / 2), bc / 2)

        v_sym = (T_sym / 2, cert_sym / 2)
        assert multH(v_sym, barH(v_sym)) == (1, 0)
        if qf["alg_spec"][0] == "single":
            _, ci, B_OH, den = qf["alg_spec"]
            pi_sym = elem_from_ci(ci, B_OH, den)
            sgn_rel = 1 if qf["expected_LC"] == 3 ** 9 else -1
            assert all(red2(a - sgn_rel * b) == 0 for a, b in zip(multH(barH(pi_sym), barH(v_sym)), pi_sym))
        else:
            pi_sym = (1, 0)
            for coeff, ci in qf["alg_spec"][1]:
                pi_sym = multH(pi_sym, powH(elem_from_ci(ci), coeff))
            tau_v = (red2(v_sym[0].subs(w_s, sw_s - w_s)), red2(v_sym[1].subs(w_s, sw_s - w_s) * g_s * (2 * w_s - sw_s) * inv2(al_s)))
            assert multH(tau_v, barH(tau_v)) == (1, 0)
            target_u = multH(powH(v_sym, -2), powH(tau_v, 5))
            assert all(red2(a + b) == 0 for a, b in zip(multH(barH(pi_sym), target_u), pi_sym))

        # Verify newly discovered fundamental unit v_fund (LC = 27) on D = 11221
        v_fund_rec = None
        if "v_fund_spec" in qf:
            vf = qf["v_fund_spec"]
            T_f = ext_poly(vf["T_num"]) / vf["d_val"]
            gam_f = ext_poly(vf["cert_num"]) / vf["cert_den"]
            assert red2(al_s * gam_f ** 2 - T_f ** 2 + 4) == 0
            P12_f = sp.Poly(norm1(sp.resultant(h_s, (2 * vf["d_val"]) * (Y_s ** 2 - T_f * Y_s + 1), w_s)), Y_s).primitive()[1]
            if P12_f.LC() < 0:
                P12_f = -P12_f
            assert P12_f.degree() == 12 and P12_f.LC() == vf["LC"] and P12_f.is_irreducible
            assert sp.Poly(norm1(sp.resultant(h_s, (2 * vf["d_val"]) * (z_s - T_f), w_s)), z_s).count_roots(-2, 2) == 6
            vf_sym = (T_f / 2, gam_f / 2)
            tau_vf = (red2(vf_sym[0].subs(w_s, sw_s - w_s)), red2(vf_sym[1].subs(w_s, sw_s - w_s) * g_s * (2 * w_s - sw_s) * inv2(al_s)))
            prod_vf = multH(vf_sym, barH(tau_vf))
            assert all(red2(a + b) == 0 for a, b in zip(prod_vf, v_sym))  # v_old = -v_fund * tau(v_fund)^(-1)
            v_fund_rec = {
                "T_num": vf["T_num"], "d_val": vf["d_val"], "div": vf["div"], "LC": int(P12_f.LC()),
                "H13_sqrt_cert_num": vf["cert_num"], "H13_sqrt_cert_den": vf["cert_den"],
                "exact_rel_to_v_old": "v_old = -v_fund * tau(v_fund)^(-1)",
                "P12_poly": str(P12_f.as_expr()),
            }

        uniform_polys = None
        if run_uniform_blind:
            t_u = time.time()
            def canon_sign(P_obj):
                P_neg = sp.Poly(sp.expand(P_obj.as_expr().subs(Y_s, -Y_s)), Y_s)
                s1, s2 = str(P_obj.as_expr()), str(P_neg.as_expr())
                return min(s1, s2)
            uhits = search_box(COMMON_ALS, COMMON_EPS)
            uniform_polys = sorted({canon_sign(h[2]) for h in uhits})
            expected_objs = [P12p] + ([P12_f] if v_fund_rec else [])
            expected_u = sorted({canon_sign(p) for p in expected_objs})
            assert uniform_polys == expected_u, f"Uniform blind mismatch on {qf['name']}: got {len(uniform_polys)} hits"
            print(f"       UNIFORM COMMON-BOX BLIND SEARCH ({len(COMMON_ALS)} rots x {len(COMMON_EPS)} divs): {len(uniform_polys)} exact hit(s) (mod Y <-> -Y) in {time.time()-t_u:.1f}s!", flush=True)

        print(f"  PASS {qf['name']:32s} | Re={er} Im={ei} | SNF=3^{qf['expected_snf_exp']} | LC={P12p.LC()} | exact sym cert & {qf['expected_rel']}")
        rec = {
            "field": qf["name"], "abc": list(qf["abc"]), "r13_x": qf["r13_x"], "r13_y": qf["r13_y"],
            "Ir_c_mod_3_15": list(qf["Ir_c"]), "Ii_c_mod_3_15": list(qf["Ii_c"]),
            "rank2_v3_cross": v_cp, "zero_cal_factor": qf["factor_label"],
            "zero_cal_err_v3_re": er, "zero_cal_err_v3_im": ei,
            "replay_div": [e1_t, e2_t], "d_val": d_val, "snf_lattice_exponent": qf["expected_snf_exp"],
            "C_vec": list(vn[:3]), "D_vec": list(vn[3:]), "k_Teich": list(kpair),
            "LC": int(P12p.LC()), "exact_unit_circle_roots": 12,
            "H13_sqrt_cert_num": qf["cert_num"], "H13_sqrt_cert_den": qf["cert_den"],
            "exact_symbolic_square_residual": 0, "exact_unit_relation": qf["expected_rel"],
            "P12_poly": str(P12p.as_expr()),
        }
        if "x_in_y" in qf:
            rec["x_in_y"] = qf["x_in_y"]
        if v_fund_rec is not None:
            rec["v_fund_discovered_by_uniform_search"] = v_fund_rec
        if uniform_polys is not None:
            rec["uniform_blind_hit_count"] = len(uniform_polys)
        out_recs.append(rec)
    return out_recs


def main():
    ap = argparse.ArgumentParser(description="Verify Paper 13 C kernels, algebraic certificates, and synthesis.")
    ap.add_argument("--uniform-blind", action="store_true", help="Run field-agnostic uniform common-box quartic blind search (~3 min).")
    ap.add_argument("--write-ref", action="store_true", help="Write immutable reference JSON results/paper13_reference_summary.json.")
    args = ap.parse_args()

    t0 = time.time()
    c_res = verify_c_engine()
    n11_res = verify_quadratic_N11()
    n13_res = verify_quartic_N13(run_uniform_blind=args.uniform_blind)
    summary = {
        "c_engine_check": c_res,
        "quadratic_N11_deg6": n11_res,
        "quartic_N13_deg12": n13_res,
    }
    elapsed = round(time.time() - t0, 2)

    if args.write_ref:
        ref_out = json.loads(json.dumps(summary))
        for rec in ref_out["quartic_N13_deg12"]:
            rec.pop("uniform_blind_hit_count", None)
        with open(REF_PATH, "w") as f:
            json.dump(ref_out, f, indent=2)
        print(f"\n[4/4] ALL CHECKS PASSED in {elapsed}s! Wrote immutable reference {REF_PATH}.")
    else:
        assert os.path.exists(REF_PATH), f"Missing reference file {REF_PATH}; run with --write-ref first."
        ref = json.load(open(REF_PATH))
        # Strip optional uniform_blind_hit_count if comparing default vs uniform run
        comp = json.loads(json.dumps(summary))
        for rec in comp["quartic_N13_deg12"]:
            rec.pop("uniform_blind_hit_count", None)
        assert comp == ref, "VERIFICATION FAILURE: regenerated data differs from immutable reference JSON!"
        print(f"\n[4/4] ALL CHECKS PASSED (exact match against immutable {os.path.basename(REF_PATH)}) in {elapsed}s!")


if __name__ == "__main__":
    main()
