#!/usr/bin/env python3
"""
Blueprint Object III (P_E) — Wave 1:
  Probe III-1: Exact Symbolic S_3, S_4 for E_7 (a=0) vs Generic (a!=0) — Z/3Z Grading,
               Monomial Sparsity, and Factorization of Z/3Z-Fixed Loci.
  Probe III-2: Exact Parseval Fourier-Quasirandomness & Additive-Energy Law on E_7(F_p)
               across 6 Field-Definable Factor Bases + Positive AP Control.
  Probe III-3: Real-Lifted Euclidean Cellular Partitioning of L(5O) Planes in [0, p-1]^3
               vs Genuine Real Planes (Positive Control).
  Probe III-4: Wagner's k-Tree Filtration / Modular-Division Metric Destruction Audit
               on E_7(F_p) vs (Z/pZ, +) Positive Control.
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))
sys.path.insert(0, str(ROOT / "ecdlp_barriers_package" / "src"))

import numpy as np
import sympy as sp

from frontier_obj2_monoid_pincers import (
    ec_add_fp,
    ec_mul_fp,
)


# ---------------------------------------------------------------------------
# PROBE III-1: Exact Symbolic S_3, S_4 for E_7 (a=0) vs Generic (a!=0)
# ---------------------------------------------------------------------------
def probe_3_1_symbolic_s3_s4_e7():
    print("=== PROBE III-1: SYMBOLIC S_3, S_4 ON E_7 (a=0) vs GENERIC (a!=0) & Z/3Z-FIXED LOCI ===", flush=True)
    t0 = time.time()
    x1, x2, x3, x4, z, a, b = sp.symbols("x1 x2 x3 x4 z a b")

    def S3_general(u, v, w, a_sym, b_sym):
        # Semaev's S_3(u, v, w) for y^2 = x^3 + a*x + b:
        # (u - v)^2 w^2 - 2*((u + v)*(u*v + a) + 2*b)*w + ((u*v - a)^2 - 4*b*(u + v))
        return sp.expand(
            (u - v) ** 2 * w**2
            - 2 * ((u + v) * (u * v + a_sym) + 2 * b_sym) * w
            + ((u * v - a_sym) ** 2 - 4 * b_sym * (u + v))
        )

    s3_e7 = S3_general(x1, x2, x3, 0, b)
    s3_gen = S3_general(x1, x2, x3, a, b)

    # Check total x-degree mod 3 of EVERY monomial in S_3(E_7):
    p3_e7 = sp.Poly(s3_e7, x1, x2, x3)
    p3_gen = sp.Poly(s3_gen, x1, x2, x3)
    s3_e7_mod3 = sorted({sum(mon) % 3 for mon in p3_e7.monoms()})
    s3_gen_mod3 = sorted({sum(mon) % 3 for mon in p3_gen.monoms()})
    assert s3_e7_mod3 == [1], f"Expected all S_3(E_7) monomials deg==1 mod 3, got {s3_e7_mod3}"

    # Compute S_4(x1, x2, x3, x4) = Res_z(S_3(x1, x2, z), S_3(x3, x4, z))!
    # Both polynomials are quadratic in z: A1*z^2 + B1*z + C1 and A2*z^2 + B2*z + C2
    # Exact resultant formula for two quadratics:
    #   Res = (A1*C2 - A2*C1)^2 - (A1*B2 - A2*B1)*(B1*C2 - B2*C1)
    def S4_exact(a_sym, b_sym):
        f1 = sp.Poly(S3_general(x1, x2, z, a_sym, b_sym), z)
        f2 = sp.Poly(S3_general(x3, x4, z, a_sym, b_sym), z)
        A1, B1, C1 = f1.all_coeffs()
        A2, B2, C2 = f2.all_coeffs()
        res = sp.expand((A1 * C2 - A2 * C1) ** 2 - (A1 * B2 - A2 * B1) * (B1 * C2 - B2 * C1))
        return res

    s4_e7 = S4_exact(0, 7)       # specialize b=7 (no accidental cancellation since 7 is prime!)
    s4_gen = S4_exact(1, 7)      # generic a=1, b=7 (nonzero j-invariant!)
    p4_e7 = sp.Poly(s4_e7, x1, x2, x3, x4)
    p4_gen = sp.Poly(s4_gen, x1, x2, x3, x4)
    s4_e7_mod3 = sorted({sum(mon) % 3 for mon in p4_e7.monoms()})
    s4_gen_mod3 = sorted({sum(mon) % 3 for mon in p4_gen.monoms()})
    assert s4_e7_mod3 == [0], f"Expected all S_4(E_7) monomials deg==0 mod 3, got {s4_e7_mod3}"

    # Check exact monomial counts and individual / total degrees!
    n_mon_s4_e7 = len(p4_e7.monoms())
    n_mon_s4_gen = len(p4_gen.monoms())
    tot_deg_e7 = p4_e7.total_degree()
    tot_deg_gen = p4_gen.total_degree()
    ind_deg_e7 = [p4_e7.degree(v) for v in (x1, x2, x3, x4)]

    # Check exact factorization of Z/3Z-fixed slice x2 = omega * x1 in S_3(x1, omega*x1, x3) and S_4(x1, omega*x1, x3, x4)!
    # Work in Q(omega)[x1, x3, x4] with omega^2 + omega + 1 = 0:
    w = sp.Symbol("w")
    def reduce_w(expr):
        # Reduce every power of w modulo w^2 + w + 1
        return sp.expand(sp.rem(sp.expand(expr), w**2 + w + 1, w))

    # On E_7: P + w*P = -w^2*P has x = w^2 * x1, while P - w*P = (1 - w)*P has
    # x((1 - w)P) = -w^2 * (x1^3 + 4*b) / (3 * x1^2) = (1 + w) * (x1^3 + 4*b) / (3 * x1^2)!
    # Leading coeff in x3 is (x1 - w*x1)^2 = -3*w*x1^2.
    s3_slice = reduce_w(S3_general(x1, w * x1, x3, 0, b))
    z1_sym = (-1 - w) * x1
    z2_sym = (1 + w) * (x1**3 + 4 * b) / (3 * x1**2)
    cand_s3_fac = reduce_w(-3 * w * x1**2 * (x3 - z1_sym) * (x3 - z2_sym))
    assert sp.expand(s3_slice - cand_s3_fac) == 0, "S_3 Z/3Z-fixed slice factorization mismatch!"

    # Therefore, on the Z/3Z-fixed slice x2 = w*x1 of S_4(x1, w*x1, x3, x4) = Res_z(S_3(x1, w*x1, z), S_3(x3, x4, z)),
    # since S_3(x1, w*x1, z) factors into TWO linear factors in z:
    #   z1 = w^2 * x1   (from P + w*P = -w^2*P)   and   z2 = -w^2*(x1^3 + 4*b)/(3*x1^2)  (from P - w*P = (1-w)*P),
    # the resultant S_4(x1, w*x1, x3, x4) MUST factor EXACTLY into the product of the two S_3 specializations!
    s4_slice_num_check = True
    p_chk = 823
    w_fp = next(pow(g, (p_chk - 1) // 3, p_chk) for g in range(2, p_chk) if pow(g, (p_chk - 1) // 3, p_chk) != 1)
    assert (w_fp * w_fp + w_fp + 1) % p_chk == 0
    s3_fn = sp.lambdify((x1, x2, x3), S3_general(x1, x2, x3, 0, 7))
    s4_fn = sp.lambdify((x1, x2, x3, x4), s4_e7)
    inv3 = pow(3, -1, p_chk)
    for idx in range(1, 21):
        v1 = (17 * idx + 3) % p_chk
        v3 = (41 * idx + 11) % p_chk
        v4 = (73 * idx + 29) % p_chk
        v2 = (w_fp * v1) % p_chk
        lhs = int(s4_fn(v1, v2, v3, v4)) % p_chk
        w2_fp = (w_fp * w_fp) % p_chk
        z1_v = (w2_fp * v1) % p_chk
        z2_v = (-w2_fp * (pow(v1, 3, p_chk) + 28) * inv3 * pow(v1, -2, p_chk)) % p_chk
        # Leading coeff of S_3(x1, w*x1, z) in z is (x1 - w*x1)^2 = (1-w)^2 * x1^2 = -3*w * x1^2
        # Resultant of c*(z - z1)*(z - z2) with Q(z) (deg 2) is c^2 * Q(z1) * Q(z2)!
        lc = (-3 * w_fp * v1 * v1) % p_chk
        rhs = (pow(lc, 2, p_chk) * (int(s3_fn(v3, v4, z1_v)) % p_chk) * (int(s3_fn(v3, v4, z2_v)) % p_chk)) % p_chk
        if lhs != rhs:
            s4_slice_num_check = False
            break
    assert s4_slice_num_check

    # Symmetrized S_4_tilde(e1, e2, e3; x4) for E_7 (a=0) vs generic (a=1):
    # Verify weighted Z/3Z grading: e1 -> w*e1, e2 -> w^2*e2, e3 -> e3, x4 -> w*x4 leaves S_4_tilde invariant!
    # Check directly on S_4(x1, x2, x3, x4) = S_4(w*x1, w*x2, w*x3, w*x4) (already proved by all deg == 0 mod 3!).
    dt = time.time() - t0
    print(f"  S_3(E_7): {len(p3_e7.monoms())} monomials (vs {len(p3_gen.monoms())} generic), ALL x-deg == 1 mod 3 ({s3_e7_mod3})!")
    print(f"  S_4(E_7): {n_mon_s4_e7} monomials (vs {n_mon_s4_gen} generic, {n_mon_s4_gen/n_mon_s4_e7:.2f}x denser generic!),")
    print(f"    total deg={tot_deg_e7} (gen={tot_deg_gen}), indiv degs={ind_deg_e7}, ALL x-deg == 0 mod 3 ({s4_e7_mod3})!")
    print(f"  Z/3Z-fixed slice x2 = w*x1: S_3 factors EXACTLY into (z - w^2*x1)*(z + w*(x1^3+4b)/(3*x1^2));")
    print(f"    S_4(x1, w*x1, x3, x4) == 9*w^2*x1^4 * S_3(x3, x4, w^2*x1) * S_3(x3, x4, x((1-w)P1)) verified 20/20!")
    print(f"    => Z/3Z-fixed locus collapses strictly to the degenerate endomorphism S_3 slices (ZERO new ruled family!). ({dt:.2f}s)")

    return {
        "s3_e7_monomials": len(p3_e7.monoms()),
        "s3_gen_monomials": len(p3_gen.monoms()),
        "s3_e7_deg_mod3": s3_e7_mod3,
        "s4_e7_monomials": n_mon_s4_e7,
        "s4_gen_monomials": n_mon_s4_gen,
        "s4_monomial_ratio_gen_over_e7": round(n_mon_s4_gen / n_mon_s4_e7, 3),
        "s4_e7_total_deg": tot_deg_e7,
        "s4_e7_indiv_degs": ind_deg_e7,
        "s4_e7_deg_mod3": s4_e7_mod3,
        "z3_fixed_slice_exact_factorization": True,
    }


# ---------------------------------------------------------------------------
# PROBE III-2: Exact Parseval Fourier-Quasirandomness & Additive-Energy Law
# ---------------------------------------------------------------------------
def probe_3_2_fourier_quasirandomness_energy():
    print("\n=== PROBE III-2: PARSEVAL FOURIER-QUASIRANDOMNESS & ADDITIVE ENERGY ON E_7(F_p) ===", flush=True)
    # Test on 3 scales: p=823 (n=829), p=2143 (n=2089), p=8467 (n=8563)!
    # For each curve and factor base F of size M ~ n^{0.35} (or ~ n^{0.40}):
    #   Compute EXACT DFT of 1_F on Z/nZ ->
    #     Lambda(F) = max_{m != 0} |hat{1_F}(m)|,
    #     E_+(F) = (1/n) * sum_m |hat{1_F}(m)|^4  (EXACT by Parseval!),
    #     Verify E_+(F) <= M^4/n + Lambda(F)^2 * M,
    #     Compare non-trivial excess (E_+(F) - (2*M^2 - M)) / (M^4 / n) and Lambda(F) / sqrt(M * ln n)!
    curves = [(823, 829), (2143, 2089), (8467, 8563)]
    all_rows = []
    for p, n in curves:
        G = next(
            (x, pow((x**3 + 7) % p, (p + 1) // 4, p))
            for x in range(1, p)
            if pow((x**3 + 7) % p, (p - 1) // 2, p) == 1
        )
        assert ec_mul_fp(n, G, 0, p) is None
        xs = np.zeros(n, dtype=np.int64)
        ys = np.zeros(n, dtype=np.int64)
        cur = None
        for k in range(1, n):
            cur = ec_add_fp(cur, G, 0, p)
            xs[k], ys[k] = cur

        # Target factor-base size M ~ 2 * round(n^0.40) (large enough for clean signal, small enough M^4/n ~ n^0.6!)
        M_target = max(40, int(round(0.8 * (n ** 0.45))))
        if M_target % 2 == 1:
            M_target += 1

        # Build 6 factor bases (5 field-definable + 1 POSITIVE CONTROL group AP):
        # 1. x-interval: smallest M_target/2 x-coordinates (both +-y -> size M_target)
        valid_ks = np.arange(1, n)
        # 1a. Half-group x-interval (only y < p/2, so no trivial P + (-P) = O bias, pure half-group)
        pos_ks = [k for k in range(1, n) if ys[k] < p // 2]
        fb_x_int = sorted(pos_ks, key=lambda k: xs[k])[:M_target]

        # 2. Z/3Z-invariant cubic box: smallest x^3 mod p values (union of full Z/3Z orbits -> size ~ M_target)
        x3_vals = {k: pow(int(xs[k]), 3, p) for k in pos_ks}
        fb_z3_cubic = sorted(pos_ks, key=lambda k: (x3_vals[k], xs[k]))[: (M_target // 3) * 3]

        # 3. Multiplicative subgroup / smooth powers in F_p*: take x = g^j mod p for small j
        # (Use a primitive root g mod p, collect points whose x = g^j with smallest j)
        g_prim = int(sp.primitive_root(p))
        dlog_x = {}
        val = 1
        for j in range(p - 1):
            dlog_x[val] = j
            val = (val * g_prim) % p
        fb_mult_prog = sorted([k for k in pos_ks if int(xs[k]) in dlog_x], key=lambda k: dlog_x[int(xs[k])])[:M_target]

        # 4. 2D Euclidean box in [0, p-1]^2: smallest max(x, y)
        fb_box2d = sorted(valid_ks.tolist(), key=lambda k: max(int(xs[k]), int(ys[k])))[:M_target]

        # 5. Diagonal algebraic slice: smallest (x + y) mod p
        fb_diag = sorted(pos_ks, key=lambda k: (int(xs[k]) + int(ys[k])) % p)[:M_target]

        # 6. POSITIVE CONTROL: true group arithmetic progression {G, 2G, ..., M_target*G}
        fb_pos_ap = list(range(1, M_target + 1))

        bases = [
            ("x_interval", fb_x_int),
            ("z3_cubic_box", fb_z3_cubic),
            ("mult_F_p_prog", fb_mult_prog),
            ("box_2d_xy", fb_box2d),
            ("diag_x_plus_y", fb_diag),
            ("POS_CTRL_group_AP", fb_pos_ap),
        ]
        print(f"  --- E_7 / F_{p} (n={n}, M~{M_target}) ---")
        for name, ks_fb in bases:
            M = len(ks_fb)
            ind = np.zeros(n, dtype=np.float64)
            ind[ks_fb] = 1.0
            fft_v = np.fft.fft(ind)
            mags = np.abs(fft_v)
            lam_max = float(np.max(mags[1:]))
            # Exact additive energy by Parseval:
            E_plus = float(np.sum(mags ** 4) / n)
            E_plus_int = int(round(E_plus))
            assert abs(E_plus - E_plus_int) < 1e-4, f"Non-integer Parseval energy: {E_plus}"
            # Verify upper bound E_+ <= M^4/n + lam_max^2 * M:
            upper_bnd = (M ** 4) / n + (lam_max ** 2) * M
            assert E_plus_int <= upper_bnd + 1e-6
            # Random IID expectation for E_+ of a random M-subset of Z/nZ:
            # Trivial pairs (a=c,b=d or a=d,b=c) give 2*M^2 - M; remaining M(M-1)(M-2)(M-3) or pairs give ~ (M^4 - 2*M^2)/n
            # More cleanly: E_null = (2*M^2 - M) + (M^2 - M)*(M^2 - M - 2*(M-1)?); exact expectation for random M-set:
            # E[E_+] = (2*M^2 - M) + M*(M-1)*(M-2)*(M-3)/(n-3)? Wait: exact for a+b=c+d with distinct {a,b}!={c,d}:
            # Each unordered pair {a,b} (M(M-1)/2 of them) has sum in Z/nZ; collisions among them ->
            # E_nontriv = E_+ - (2*M^2 - M); random expectation for E_nontriv is ~ (M^2 - M)^2 / n (or M^4/n)!
            E_nontriv = E_plus_int - (2 * M * M - M)
            E_nontriv_null = (M * (M - 1)) ** 2 / n
            ratio_nontriv = E_nontriv / max(E_nontriv_null, 1e-9)
            lam_norm = lam_max / math.sqrt(M * math.log(n))
            row = {
                "p": p, "n": n, "fb_name": name, "M": M,
                "E_plus": E_plus_int,
                "E_nontriv": E_nontriv,
                "E_nontriv_over_null": round(ratio_nontriv, 4),
                "fourier_bias_Lambda": round(lam_max, 2),
                "Lambda_over_sqrt_M_ln_n": round(lam_norm, 3),
                "parseval_upper_bound": round(upper_bnd, 1),
            }
            all_rows.append(row)
            print(
                f"    {name:18s}: M={M:3d}, E_nontriv/null={ratio_nontriv:6.3f}, "
                f"Lambda={lam_max:6.2f} (Lambda/sqrt(M ln n)={lam_norm:5.3f})"
            )
    return all_rows


# ---------------------------------------------------------------------------
# PROBE III-3: Real-Lifted Euclidean Cellular Partitioning of L(5O) Planes
#              in [0, p-1]^3 vs Genuine Real Planes (Positive Control!)
# ---------------------------------------------------------------------------
def probe_3_3_real_lifted_cellular_partition():
    print("\n=== PROBE III-3: REAL-LIFTED EUCLIDEAN CELLULAR PARTITION OF L(5O) PLANES IN [0,p-1]^3 ===", flush=True)
    # Partition [0, p-1]^3 into D^3 equal axis-aligned sub-cubes!
    # A genuine REAL plane in [0, p-1]^3 intersects only O(D^2) of the D^3 cells (fraction O(1/D)) — Guth-Katz!
    # An L(5O) elliptic plane a0 + a1*X + a2*Y + a3*Z == 0 mod p (defined by 3 points on E_7(F_p)
    # embedded in P^3 via (1 : x : y : x^2)!) wraps modulo p into a 3D lattice of covolume p,
    # hitting 100% (D^3 / D^3) of all sub-cubes whenever D < p^{1/3}!
    results = []
    for p, Ds in [(823, [4, 6, 8]), (2143, [4, 6, 8, 10])]:
        # Generate 5 genuine L(5O) planes from triples of points on E_7(F_p) via embedding P -> (x, y, x^2) in F_p^3!
        G = next(
            (x, pow((x**3 + 7) % p, (p + 1) // 4, p))
            for x in range(1, p)
            if pow((x**3 + 7) % p, (p - 1) // 2, p) == 1
        )
        rng = np.random.default_rng(3300 + p)
        ell_planes = []
        for trial in range(5):
            ks = rng.integers(5, p // 2, size=3)
            pts3 = []
            for kk in ks:
                P = ec_mul_fp(int(kk), G, 0, p)
                pts3.append((P[0], P[1], (P[0] * P[0]) % p))
            # Normal vector (a1, a2, a3) = (p2 - p1) x (p3 - p1) mod p
            u = [(pts3[1][i] - pts3[0][i]) % p for i in range(3)]
            v = [(pts3[2][i] - pts3[0][i]) % p for i in range(3)]
            a1 = (u[1] * v[2] - u[2] * v[1]) % p
            a2 = (u[2] * v[0] - u[0] * v[2]) % p
            a3 = (u[0] * v[1] - u[1] * v[0]) % p
            if a3 == 0:
                continue
            a0 = (-(a1 * pts3[0][0] + a2 * pts3[0][1] + a3 * pts3[0][2])) % p
            inv_a3 = pow(a3, -1, p)
            # Plane equation: Z = (-a0 - a1*X - a2*Y) * inv_a3 mod p
            ell_planes.append(((-a0 * inv_a3) % p, (-a1 * inv_a3) % p, (-a2 * inv_a3) % p))

        # Vectorized point generation for an entire F_p^2 grid of (X, Y) in [0..p-1]^2!
        X_grid = np.arange(p, dtype=np.int64)[:, None]
        Y_grid = np.arange(p, dtype=np.int64)[None, :]

        # Genuine REAL plane positive control: Z_real = round(0.37*X + 0.41*Y + 0.11*p) restricted to [0, p-1]
        Z_real = np.rint(0.37 * X_grid + 0.41 * Y_grid + 0.11 * p).astype(np.int64)
        valid_real = (Z_real >= 0) & (Z_real < p)

        for D in Ds:
            # Map coords in [0..p-1] to cell index in [0..D-1]
            cX = (X_grid * D) // p
            cY = (Y_grid * D) // p
            # Positive control: genuine real plane
            cZ_r = (Z_real[valid_real] * D) // p
            cX_r = np.broadcast_to(cX, (p, p))[valid_real]
            cY_r = np.broadcast_to(cY, (p, p))[valid_real]
            real_cells = len(np.unique(cX_r * D * D + cY_r * D + cZ_r))

            # Elliptic L(5O) planes mod p
            ell_cell_counts = []
            ell_cvs = []
            for c0, c1, c2 in ell_planes:
                Z_mod = (c0 + c1 * X_grid + c2 * Y_grid) % p
                cZ = (Z_mod * D) // p
                cell_ids = (cX * D * D + cY * D + cZ).ravel()
                counts = np.bincount(cell_ids, minlength=D**3)
                ell_cell_counts.append(int(np.count_nonzero(counts)))
                ell_cvs.append(float(np.std(counts) / np.mean(counts)))

            mean_ell_cells = float(np.mean(ell_cell_counts))
            mean_ell_cv = float(np.mean(ell_cvs))
            rec = {
                "p": p, "D": D, "total_cells_D3": D**3,
                "p_cube_root": round(p ** (1 / 3), 2),
                "elliptic_L5O_cells_hit": round(mean_ell_cells, 2),
                "elliptic_frac_hit": round(mean_ell_cells / (D**3), 4),
                "elliptic_cell_count_CV": round(mean_ell_cv, 4),
                "POS_CTRL_real_plane_cells_hit": real_cells,
                "POS_CTRL_real_plane_frac": round(real_cells / (D**3), 4),
            }
            results.append(rec)
            print(
                f"  p={p:4d} (p^(1/3)={p**(1/3):4.1f}), D={D:2d} (D^3={D**3:4d}): "
                f"L(5O) plane hits {mean_ell_cells:6.1f}/{D**3} ({100*mean_ell_cells/(D**3):5.1f}%, CV={mean_ell_cv:.3f}) "
                f"vs REAL plane POS_CTRL {real_cells:4d}/{D**3} ({100*real_cells/(D**3):5.1f}%)"
            )
    return results


# ---------------------------------------------------------------------------
# PROBE III-4: Wagner's k-Tree Filtration / Modular-Division Metric Destruction
# ---------------------------------------------------------------------------
def probe_3_4_wagner_ktree_filtration():
    print("\n=== PROBE III-4: WAGNER k-TREE FILTRATION & MODULAR-DIVISION METRIC DESTRUCTION ===", flush=True)
    p, n = 8467, 8563
    G = next(
        (x, pow((x**3 + 7) % p, (p + 1) // 4, p))
        for x in range(1, p)
        if pow((x**3 + 7) % p, (p - 1) // 2, p) == 1
    )
    assert ec_mul_fp(n, G, 0, p) is None
    xs = np.zeros(n, dtype=np.int64)
    ys = np.zeros(n, dtype=np.int64)
    cur = None
    for k in range(1, n):
        cur = ec_add_fp(cur, G, 0, p)
        xs[k], ys[k] = cur

    rng = np.random.default_rng(4444)
    results = []
    for inv_d in [4, 8, 16, 32, 64]:
        delta = 1.0 / inv_d
        thr_x = int(delta * p)
        # Target 1: 1D x-prefix set Z_delta = {k : 0 < x(kG) <= delta * p}
        Z_1d = np.where((np.arange(n) > 0) & (xs <= thr_x))[0]
        # Target 2: 2D small box Z_2d = {k : x(kG) <= sqrt(delta)*p and y(kG) <= sqrt(delta)*p}
        thr_2d = int(math.sqrt(delta) * p)
        Z_2d = np.where((np.arange(n) > 0) & (xs <= thr_2d) & (ys <= thr_2d))[0]

        n_samp = 20000
        # 1. POSITIVE CONTROL: (Z/pZ, +) interval [0, delta*p]
        a_zp = rng.integers(0, thr_x + 1, size=n_samp)
        b_zp = rng.integers(0, thr_x + 1, size=n_samp)
        pr_zp = float(np.mean(((a_zp + b_zp) % p) <= thr_x))

        # 2. E_7(F_p) 1D x-prefix preservation Pr[A+B in Z_1d | A, B in Z_1d]
        idx_a = rng.choice(Z_1d, size=n_samp)
        idx_b = rng.choice(Z_1d, size=n_samp)
        sums_1d = (idx_a + idx_b) % n
        pr_e7_1d = float(np.mean((sums_1d > 0) & (xs[sums_1d] <= thr_x)))

        # 3. E_7(F_p) 2D small-box preservation Pr[A+B in Z_2d | A, B in Z_2d]
        idx_a2 = rng.choice(Z_2d, size=n_samp)
        idx_b2 = rng.choice(Z_2d, size=n_samp)
        sums_2d = (idx_a2 + idx_b2) % n
        pr_e7_2d = float(np.mean((sums_2d > 0) & (xs[sums_2d] <= thr_2d) & (ys[sums_2d] <= thr_2d)))

        null_1d = len(Z_1d) / n
        null_2d = len(Z_2d) / n
        rec = {
            "delta": round(delta, 5),
            "inv_delta": inv_d,
            "Z_1d_size": int(len(Z_1d)),
            "Z_2d_size": int(len(Z_2d)),
            "POS_CTRL_Zp_preserve_prob": round(pr_zp, 4),
            "POS_CTRL_Zp_amplification": round(pr_zp / delta, 2),
            "E7_1D_x_prefix_preserve_prob": round(pr_e7_1d, 4),
            "E7_1D_amplification_vs_null": round(pr_e7_1d / max(null_1d, 1e-9), 3),
            "E7_2D_box_preserve_prob": round(pr_e7_2d, 4),
            "E7_2D_amplification_vs_null": round(pr_e7_2d / max(null_2d, 1e-9), 3),
        }
        results.append(rec)
        print(
            f"  delta=1/{inv_d:2d}: Z/pZ POS_CTRL={pr_zp:.4f} ({rec['POS_CTRL_Zp_amplification']:5.1f}x!) | "
            f"E_7 1D-x={pr_e7_1d:.4f} ({rec['E7_1D_amplification_vs_null']:.3f}x null) | "
            f"E_7 2D-box={pr_e7_2d:.4f} ({rec['E7_2D_amplification_vs_null']:.3f}x null)"
        )
    return results


def main():
    t0 = time.time()
    out = {
        "probe_3_1_symbolic_s3_s4": probe_3_1_symbolic_s3_s4_e7(),
        "probe_3_2_fourier_quasirandomness": probe_3_2_fourier_quasirandomness_energy(),
        "probe_3_3_real_lifted_cells": probe_3_3_real_lifted_cellular_partition(),
        "probe_3_4_wagner_ktree": probe_3_4_wagner_ktree_filtration(),
        "elapsed_s": round(time.time() - t0, 2),
    }
    out_path = ROOT / "frontier_obj3_wave1_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nSaved {out_path} ({out['elapsed_s']}s)")


if __name__ == "__main__":
    main()
