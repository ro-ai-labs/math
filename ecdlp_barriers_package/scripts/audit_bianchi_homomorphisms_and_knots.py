#!/usr/bin/env python3
"""Certified deterministic audit for v3.0.2:
  1. Pure-algebraic E_{-4}[2(1+i)] Sczech cocycle tables cross-checked against 42-digit
     direct complex-analytic elliptic sums (30/30 pairs, < 1e-35), plus 42-digit
     exceptional-row verification of the corrected scalar Sczech 1-cocycle C_M(x).
  2. Unconditional Schreier-Lemma group-theoretic proofs on Gamma(2(1+i)) <| SL_2(Z[i])
     and Gamma(2*theta) <| SL_2(Z[omega]):
       - K_{-4}(a, c) in Z for all coprime a == c == 1 (mod 2);
       - 4-term Figure-Eight Knot (4_1) linking-number formula;
       - Whitehead Link (5_1^2) 2-term, 4+3-term, and 4+5-term linking-number formulas;
       - 2-term M_3-symmetric Borromean Rings (6_2^3) 3-component linking-number formula;
       - 2-basis lower-shear closed-form certification for K_+(-1, c), K_+(+/-i, c).
  3. Exact rational cusp boundary-rank certificates:
       - Gamma(2*theta) (20 cusps): J_{-3} at (2, 1) has rank 20/20;
       - Gamma(2(1+i)) (12 cusps): odd K_{-4} classes have rank 9/12; broader weighted
         W_{128} family has rank 12/12.
  4. 300/300 out-of-sample random hyperbolic words across 4_1, 5_1^2, 6_2^3 + multi-scale
     O(log ||gamma||) exact bit-length of gamma^m vs pure Euclidean divisions.
  5. 256-bit Gaussian K_{-4} reciprocity benchmark + exhaustive K_+(k, c) extremality
     census across all 196 primary Gaussian moduli 1 < N(c) <= 500 (43,688 coprime pairs).
  6. O(ln^2 n) Mixed Weight-2 Variance proof verification:
     exact integer-arithmetic radial supremum max_r sup_{T <= 400} |S_r(T)| = 51/49,
     exact (g, h, x, y) bijection, and mixed fourth-moment scaling across all 9
     shifted/unshifted (g, h) channels.

By default, runs all checks and prints results without overwriting tracked files in
results/. Pass --write-certified to regenerate results/bianchi_homomorphisms_and_knots_audit.json
deterministically (all wall-clock timings are printed to stdout and excluded from JSON).
"""
from __future__ import annotations

import argparse
import json
import math
import os
import random
import sys
import time
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from ecdlp_barriers.arithmetic import (
    count_points_fp,
    eisenstein_mul,
    eisenstein_norm,
    find_e7_curves,
    weierstrass_setup,
)
from ecdlp_barriers.bianchi_knots import (
    BR_A,
    BR_B,
    BR_C,
    BR_M3,
    E_I,
    FIG8_X,
    FIG8_Y,
    G_I,
    WL_X,
    WL_Y,
    borromean_rings_linking_numbers,
    certify_cusp_boundary_ranks,
    certify_figure_eight_schreier_theorem,
    certify_gaussian_schreier_theorems,
    emat_inv,
    emat_mul,
    emat_pow,
    eval_k_neg4_cocycle,
    eval_k_plus_cocycle,
    eval_w_scz_gaussian_128,
    figure_eight_linking_number,
    figure_eight_linking_number_detailed,
    gauss_add,
    gauss_canon8,
    gauss_egcd,
    gauss_mul,
    gauss_norm,
    gauss_sub,
    gmat_inv,
    gmat_mod8,
    gmat_mul,
    gmat_pow,
    whitehead_link_linking_numbers,
)
from ecdlp_barriers.reciprocity import eisenstein_gcd


def _direct_analytic_k4_crosscheck() -> dict:
    mp.mp.dps = 42
    q_nome = mp.exp(-mp.pi)

    def th1(z):
        return mp.jtheta(1, mp.pi * z, q_nome)

    def th1p(z):
        return mp.pi * mp.jtheta(1, mp.pi * z, q_nome, 1)

    def is_zero(z):
        return abs(z.real - mp.nint(z.real)) < mp.mpf("1e-28") and abs(z.imag - mp.nint(z.imag)) < mp.mpf("1e-28")

    def Z_std(z):
        if is_zero(z):
            return mp.mpc(0)
        return th1p(z) / th1(z) + mp.pi * (z - mp.conj(z))

    U = mp.mpc("0.25", "-0.25")

    def fU(z):
        return mp.mpf("0.5") * Z_std(z - U) + mp.mpf("0.5") * Z_std(z + U) - Z_std(z)

    def direct_K(a, c):
        ac, cc = mp.mpc(a[0], a[1]), mp.mpc(c[0], c[1])
        nc = gauss_norm(c)
        pts = {}
        lim = int(mp.ceil(mp.sqrt(nc))) + 2
        for x in range(-lim, lim + 1):
            for y in range(-lim, lim + 1):
                z = mp.mpc(x, y) / cc
                key = (round(float(z.real - mp.floor(z.real)) * 1e9) % 10**9,
                       round(float(z.imag - mp.floor(z.imag)) * 1e9) % 10**9)
                if key not in pts:
                    pts[key] = z
        assert len(pts) == nc
        s = mp.mpc(0)
        for P in pts.values():
            if is_zero(P):
                continue
            s += (
                fU(ac * P) / fU(P)
                - mp.mpf("0.5") * fU(ac * (P + U)) / fU(P + U)
                - mp.mpf("0.5") * fU(ac * (P - U)) / fU(P - U)
            )
        return s / (4 * 1j * cc)

    pairs = [
        ((3, 0), (3, 2)), ((5, 2), (1, 4)), ((1, 2), (3, 4)), ((-1, 2), (5, 4)),
        ((3, 4), (7, 2)), ((1, 4), (3, 2)), ((3, 2), (5, 4)), ((5, 0), (1, 4)),
        ((7, 2), (3, 4)), ((3, 2), (1, 4)), ((5, 4), (3, 2)), ((-3, 2), (5, 2)),
        ((1, 0), (3, 2)), ((-1, 0), (5, 4)), ((5, 2), (3, 4)), ((-5, 2), (3, 4)),
        ((3, 0), (1, 4)), ((3, 0), (5, 2)), ((1, 2), (5, 2)), ((7, 0), (3, 2)),
        ((5, 2), (3, 2)), ((-1, 4), (3, 2)), ((3, -2), (5, 4)), ((1, -2), (3, 4)),
        ((5, -2), (1, 4)), ((3, 2), (7, 4)), ((7, 4), (5, 2)), ((9, 2), (3, 4)),
        ((7, -2), (5, 4)), ((11, 2), (3, 2)), ((9, 4), (5, 2)), ((13, 2), (5, 4)),
    ]
    max_diff = mp.mpf(0)
    checked = 0
    for a, c in pairs:
        if gauss_norm(gauss_egcd(a, c)[0]) != 1:
            continue
        kv, _ = eval_k_neg4_cocycle(a, c)
        diff = abs(mp.mpc(kv, 0) - direct_K(a, c))
        if diff > max_diff:
            max_diff = diff
        checked += 1
        if checked >= 30:
            break
    assert checked == 30 and float(max_diff) < 1e-35

    # Exceptional-row check for the corrected scalar Sczech 1-cocycle C_M(x) on E_{-4}:
    # Test M = T_1 S = [[1, -1], [1, 0]] and S T_1 = [[0, -1], [1, 1]] at exceptional rows
    # (u, v) = (0, 1/2), (0, (1-i)/4), (1/2, 0), ((1-i)/4, 0) against generator composition.
    def wp_star(z):
        if is_zero(z):
            return mp.mpc(0)
        t0 = th1(z)
        t1 = th1p(z)
        t2 = (mp.pi ** 2) * mp.jtheta(1, mp.pi * z, q_nome, 2)
        return -(t2 * t0 - t1 * t1) / (t0 * t0) + (mp.pi ** 2) * mp.jtheta(1, 0, q_nome, 3) / (3 * mp.jtheta(1, 0, q_nome, 1))

    def F2_std(z):
        if is_zero(z):
            return mp.mpc(0)
        return mp.mpf("0.5") * (Z_std(z) ** 2 - wp_star(z))

    def C_gen_S(u, v):
        return Z_std(u) * Z_std(v)

    def C_gen_Tq(q, u, v):
        if not is_zero(u):
            return -mp.conj(q) * F2_std(u)
        if not is_zero(v):
            return -q * wp_star(v)
        return mp.mpc(0)

    def C_corrected(a, b, c, d, u, v):
        Up = a * u + c * v
        Vp = b * u + d * v
        val = -mp.conj(a / c) * F2_std(u) - mp.conj(d / c) * F2_std(Up)
        # c = 1 here so unique fiber point t = u
        val += (Z_std(a * u + v) * Z_std(u)) / c
        if is_zero(u):
            val -= (a / c) * wp_star(v)
        if is_zero(Up):
            val -= (d / c) * wp_star(Vp)
        return val

    exc_max_diff = mp.mpf(0)
    exc_rows = [
        (mp.mpc(0), mp.mpc("0.5", 0)),
        (mp.mpc(0), U),
        (mp.mpc("0.5", 0), mp.mpc(0)),
        (U, mp.mpc(0)),
        (mp.mpc("0.5", "0.5"), U),
        (U, mp.mpc("0.25", "0.25")),
    ]
    for u, v in exc_rows:
        # T_1 * S = [[1, -1], [1, 0]]
        lhs = C_corrected(mp.mpc(1), mp.mpc(-1), mp.mpc(1), mp.mpc(0), u, v)
        rhs = C_gen_Tq(mp.mpc(1), u, v) + C_gen_S(u, u + v)
        exc_max_diff = max(exc_max_diff, abs(lhs - rhs))
        # S * T_1 = [[0, -1], [1, 1]]
        lhs2 = C_corrected(mp.mpc(0), mp.mpc(-1), mp.mpc(1), mp.mpc(1), u, v)
        rhs2 = C_gen_S(u, v) + C_gen_Tq(mp.mpc(1), v, -u)
        exc_max_diff = max(exc_max_diff, abs(lhs2 - rhs2))
    assert float(exc_max_diff) < 1e-35

    # Two-basis conjugated-shear proof check of Proposition 6.4 closed forms:
    # For H = M_eta(1), z = eta*(c - 1), N_z = H L_z H^{-1} in Gamma(2(1+i)),
    # M_eta(c) = N_z H gives W(M_eta(c)) = W(N_z) + W(H), while W(H) = W(L_z) = 0.
    two_basis_ok = 0
    for eta in ((-1, 0), (0, 1), (0, -1)):
        eta_inv = (eta[0], -eta[1])
        H = (((1, 0), gauss_sub(eta_inv, (1, 0))), ((1, 0), eta_inv))
        H_inv = gmat_inv(H)
        w_H = eval_w_scz_gaussian_128(H, (1, 0), (1, 0))
        assert w_H == (0, 0)
        for c in ((1, 0), (5, 0), (3, 2)):
            a = gauss_add(eta, gauss_mul(gauss_sub((1, 0), eta), c))
            M_c = ((a, gauss_sub(eta_inv, (1, 0))), (c, eta_inv))
            z = gauss_mul(eta, gauss_sub(c, (1, 0)))
            L_z = (((1, 0), (0, 0)), (z, (1, 0)))
            N_z = gmat_mul(gmat_mul(H, L_z), H_inv)
            assert gmat_mod8(N_z) == G_I
            assert gmat_mul(N_z, H) == M_c
            assert eval_w_scz_gaussian_128(L_z, (1, 0), (1, 0)) == (0, 0)
            w_N = eval_w_scz_gaussian_128(N_z, (1, 0), (1, 0))
            w = eval_w_scz_gaussian_128(M_c, (1, 0), (1, 0))
            assert w == gauss_add(w_N, w_H)
            assert w[1] == 0 and (w[0] & 127) == 0
            r, s = c
            exp_val = {(-1, 0): s // 2, (0, 1): (r - s - 1) // 4, (0, -1): (-r - s + 1) // 4}[eta]
            assert w[0] // 128 == exp_val
            two_basis_ok += 1
    assert two_basis_ok == 9

    return dict(
        pairs_checked=checked,
        max_analytic_diff_lt_1e35=bool(float(max_diff) < 1e-35),
        max_analytic_diff_order=f"{float(max_diff):.2e}",
        exceptional_row_cocycle_checks=len(exc_rows) * 2,
        exceptional_row_max_diff_lt_1e35=bool(float(exc_max_diff) < 1e-35),
        two_basis_closed_form_checks=f"{two_basis_ok}/9",
    )


def _random_hyperbolic_checks_and_scaling() -> dict:
    rng = random.Random(3000)

    # 100 random words per link (300 total)
    f8_ok = wl_ok = br_ok = 0
    f8_gens = [(FIG8_X, 1), (emat_inv(FIG8_X), -1), (FIG8_Y, 1), (emat_inv(FIG8_Y), -1)]
    for _ in range(100):
        M = E_I
        lk = 0
        for _ in range(rng.randint(6, 30)):
            g, sgn = rng.choice(f8_gens)
            M = emat_mul(M, g)
            lk += sgn
        rec, _, _ = figure_eight_linking_number(M)
        assert rec == lk
        f8_ok += 1

    wl_gens = [(WL_X, 0, 1), (gmat_inv(WL_X), 0, -1), (WL_Y, 1, 1), (gmat_inv(WL_Y), 1, -1)]
    for _ in range(100):
        M = G_I
        exps = [0, 0]
        for _ in range(rng.randint(6, 30)):
            g, idx, sgn = rng.choice(wl_gens)
            M = gmat_mul(M, g)
            exps[idx] += sgn
        rec2, _, _ = whitehead_link_linking_numbers(M, use_2term=True)
        rec3, _, _ = whitehead_link_linking_numbers(M, use_2term=False, use_3term_y=True)
        rec5, _, _ = whitehead_link_linking_numbers(M, use_2term=False, use_3term_y=False)
        assert rec2 == rec3 == rec5 == (exps[0], exps[1])
        wl_ok += 1

    br_gens = [
        (BR_A, 0, 1), (gmat_inv(BR_A), 0, -1),
        (BR_B, 1, 1), (gmat_inv(BR_B), 1, -1),
        (BR_C, 2, 1), (gmat_inv(BR_C), 2, -1),
    ]
    for _ in range(100):
        M = G_I
        exps = [0, 0, 0]
        for _ in range(rng.randint(6, 30)):
            g, idx, sgn = rng.choice(br_gens)
            M = gmat_mul(M, g)
            exps[idx] += sgn
        rec, _, _ = borromean_rings_linking_numbers(M)
        assert rec == (exps[0], exps[1], exps[2])
        br_ok += 1

    # Multi-scale O(log ||gamma||) scaling benchmark (word lengths 16..512)
    lengths = [16, 32, 64, 128, 256, 384, 512]
    scaling = {"figure_eight": [], "whitehead_link": [], "borromean_rings": []}

    def max_bits_mat(M):
        return max(abs(M[i][j][k]).bit_length() for i in range(2) for j in range(2) for k in range(2))

    for L in lengths:
        # Build non-cancelling random words for smooth bit-length growth
        # Figure-Eight
        M = E_I
        lk = 0
        prev = -1
        for _ in range(L):
            choices = [idx for idx in range(4) if (prev == -1 or (idx ^ 1) != prev)]
            idx = rng.choice(choices)
            prev = idx
            g, sgn = f8_gens[idx]
            M = emat_mul(M, g)
            lk += sgn
        bits = max_bits_mat(M)
        t0 = time.perf_counter()
        rec, m_ord, f8_stats = figure_eight_linking_number_detailed(M)
        ms = (time.perf_counter() - t0) * 1000.0
        assert rec == lk
        pow_bits = max_bits_mat(emat_pow(M, m_ord))
        scaling["figure_eight"].append(dict(
            word_len=L,
            bits=bits,
            order_m=m_ord,
            pow_bits=pow_bits,
            euc_divisions=f8_stats["total_divisions"],
            core_divisions=f8_stats["core_divisions"],
            gcd_divisions=f8_stats["gcd_divisions"],
            euc_iterations=f8_stats["iterations"],
            lk=rec,
        ))
        print(
            f"       fig8  L={L:3d}: bits={bits:3d}, m={m_ord:2d}, pow_bits={pow_bits:4d}, "
            f"divs={f8_stats['total_divisions']:5d} (core={f8_stats['core_divisions']:4d}, "
            f"gcd={f8_stats['gcd_divisions']:4d}, iters={f8_stats['iterations']:4d}), {ms:6.2f} ms"
        )

        # Whitehead Link (2-term pure-K_{-4} evaluator)
        M = G_I
        exps = [0, 0]
        prev = -1
        for _ in range(L):
            choices = [idx for idx in range(4) if (prev == -1 or (idx ^ 1) != prev)]
            idx = rng.choice(choices)
            prev = idx
            g, comp, sgn = wl_gens[idx]
            M = gmat_mul(M, g)
            exps[comp] += sgn
        bits = max_bits_mat(M)
        t0 = time.perf_counter()
        rec, m_ord, steps = whitehead_link_linking_numbers(M, use_2term=True)
        ms = (time.perf_counter() - t0) * 1000.0
        assert rec == (exps[0], exps[1])
        pow_bits = max_bits_mat(gmat_pow(M, m_ord))
        scaling["whitehead_link"].append(dict(
            word_len=L, bits=bits, order_m=m_ord, pow_bits=pow_bits, euc_divisions=steps, lk=list(rec)
        ))
        print(f"       wl    L={L:3d}: bits={bits:3d}, m={m_ord:2d}, pow_bits={pow_bits:4d}, divs={steps:5d}, {ms:6.2f} ms")

        # Borromean Rings
        M = G_I
        exps3 = [0, 0, 0]
        prev = -1
        for _ in range(L):
            choices = [idx for idx in range(6) if (prev == -1 or (idx ^ 1) != prev)]
            idx = rng.choice(choices)
            prev = idx
            g, comp, sgn = br_gens[idx]
            M = gmat_mul(M, g)
            exps3[comp] += sgn
        bits = max_bits_mat(M)
        t0 = time.perf_counter()
        rec3, m_ord, steps = borromean_rings_linking_numbers(M)
        ms = (time.perf_counter() - t0) * 1000.0
        assert rec3 == (exps3[0], exps3[1], exps3[2])
        pow_bits = max_bits_mat(gmat_pow(M, m_ord))
        scaling["borromean_rings"].append(dict(
            word_len=L, bits=bits, order_m=m_ord, pow_bits=pow_bits, euc_divisions=steps, lk=list(rec3)
        ))
        print(f"       br    L={L:3d}: bits={bits:3d}, m={m_ord:2d}, pow_bits={pow_bits:4d}, divs={steps:5d}, {ms:6.2f} ms")

    return dict(
        out_of_sample_exact=dict(figure_eight=f"{f8_ok}/100", whitehead_link=f"{wl_ok}/100", borromean_rings=f"{br_ok}/100"),
        bit_length_definition="1 + floor(log2 H) for max absolute integer coordinate H",
        scaling=scaling,
    )


def _k4_extremality_and_256bit_audit() -> dict:
    # 1. Exhaustive census on all 196 primary moduli 1 < N(c) <= 500
    t0 = time.perf_counter()
    moduli = []
    for cr in range(-25, 26):
        for ci in range(-25, 26):
            c = (cr, ci)
            nc = gauss_norm(c)
            if 1 < nc <= 500 and gauss_canon8(c) == (1, 0):
                moduli.append((nc, c))
    moduli.sort()

    total_pairs = 0
    violations = 0
    strict_match = 0
    max_ratio = 0.0
    envelope_points = []
    for nc, c in moduli:
        cr, ci = c
        bound_c = max(abs(ci) // 2, abs(cr - ci - 1) // 4, abs(cr + ci - 1) // 4)
        g0 = math.gcd(abs(cr), abs(ci))
        c_max = 0
        for y in range(g0):
            for x in range(nc // g0):
                k = (x, y)
                if k == (0, 0) or gauss_norm(gauss_egcd(k, c)[0]) != 1:
                    continue
                kv, _ = eval_k_plus_cocycle(k, c)
                total_pairs += 1
                ak = abs(kv)
                if ak > c_max:
                    c_max = ak
        if c_max > bound_c:
            violations += 1
        if c_max == bound_c:
            strict_match += 1
        ratio = c_max / math.sqrt(nc)
        if ratio > max_ratio:
            max_ratio = ratio
        envelope_points.append([nc, c_max, bound_c, round(ratio, 6)])
    census_s = round(time.perf_counter() - t0, 3)

    # 1b. Verify Proposition 6.4 conjugated-shear identity W(M_eta(c)) = W(H L_z H^{-1}) + W(H)
    #     and exact primary closed forms across all 196 primary moduli x 3 units = 588/588 pairs
    prop64_ok = 0
    for eta in ((-1, 0), (0, 1), (0, -1)):
        eta_inv = (eta[0], -eta[1])
        H = (((1, 0), gauss_sub(eta_inv, (1, 0))), ((1, 0), eta_inv))
        H_inv = gmat_inv(H)
        w_H = eval_w_scz_gaussian_128(H, (1, 0), (1, 0))
        assert w_H == (0, 0)
        for _, c in moduli:
            cr, ci = c
            a = gauss_add(eta, gauss_mul(gauss_sub((1, 0), eta), c))
            M_c = ((a, gauss_sub(eta_inv, (1, 0))), (c, eta_inv))
            z = gauss_mul(eta, gauss_sub(c, (1, 0)))
            L_z = (((1, 0), (0, 0)), (z, (1, 0)))
            N_z = gmat_mul(gmat_mul(H, L_z), H_inv)
            assert gmat_mod8(N_z) == G_I
            assert gmat_mul(N_z, H) == M_c
            w_N = eval_w_scz_gaussian_128(N_z, (1, 0), (1, 0))
            w_M = eval_w_scz_gaussian_128(M_c, (1, 0), (1, 0))
            assert w_M == gauss_add(w_N, w_H)
            exp_val = {(-1, 0): ci // 2, (0, 1): (cr - ci - 1) // 4, (0, -1): (-cr - ci + 1) // 4}[eta]
            assert w_M == (128 * exp_val, 0)
            prop64_ok += 1
    assert prop64_ok == 3 * len(moduli) == 588

    # 2. 256-bit Gaussian reciprocity benchmark (20 random coprime odd pairs)
    rng = random.Random(2564)
    rec_ok = 0
    steps_list = []
    t1 = time.perf_counter()
    while rec_ok < 20:
        a = (rng.getrandbits(128) | 1, rng.getrandbits(128) & ~1)
        c = (rng.getrandbits(128) | 1, rng.getrandbits(128) & ~1)
        if gauss_norm(gauss_egcd(a, c)[0]) != 1:
            continue
        k1, st1 = eval_k_neg4_cocycle(a, c)
        k2, st2 = eval_k_neg4_cocycle(c, a)
        assert k1 + k2 == 0
        steps_list.append(st1)
        rec_ok += 1
    avg_ms_256 = (time.perf_counter() - t1) * 1000.0 / (2 * rec_ok)

    assert len(moduli) == 196
    assert total_pairs == 43688
    assert violations == 0
    assert strict_match == len(moduli)
    print(f"     [timing] K_+ census elapsed={census_s}s, 256-bit avg={avg_ms_256:.3f} ms/eval")

    return dict(
        primary_moduli_count=len(moduli),
        total_coprime_pairs=total_pairs,
        bound_violations=violations,
        exact_envelope_matches=strict_match,
        prop64_conjugated_shear_checks=f"{prop64_ok}/588",
        max_abs_K_over_sqrtN=round(max_ratio, 6),
        reciprocity_256bit_pairs=f"{rec_ok}/20",
        reciprocity_256bit_avg_steps=round(sum(steps_list) / len(steps_list), 2),
        reciprocity_256bit_max_steps=max(steps_list),
        envelope_points=envelope_points,
    )


def _mixed_weight2_variance_audit() -> dict:
    # 1. Exact integer-arithmetic radial supremum max_r sup_{T <= 400} |S_r(T)| = 51/49
    #    across all 12 classes mod 2*theta (combining with the analytic tail bound < 0.036
    #    for T > 400 establishes max_r sup_{T > 0} |S_r(T)| = 51/49 < 1.041).
    from fractions import Fraction

    T_lim = 400
    N_max = T_lim * T_lim
    SCALE = 10**18
    by_cls_norm: dict[tuple[int, int, int], dict[int, list[int]]] = {}
    lim = int(T_lim * 2 / math.sqrt(3.0)) + 2
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            if a == 0 and b == 0:
                continue
            nz = a * a - a * b + b * b
            if nz <= N_max:
                # z = a + b*w => bar(z) = (a - b) - b*w => bar(z)^2 = ((a-b)^2 - b^2) + (-2(a-b)b + b^2)*w
                # Wait: (u + v*w)^2 = (u^2 - v^2) + (2uv - v^2)*w with u = a - b, v = -b
                u, v = a - b, -b
                c0 = u * u - v * v
                c1 = 2 * u * v - v * v
                key = (a & 1, b & 1, (a + b) % 3)
                slot = by_cls_norm.setdefault(key, {}).get(nz)
                if slot is None:
                    by_cls_norm[key][nz] = [c0, c1]
                else:
                    slot[0] += c0
                    slot[1] += c1

    max_Sr_num = 0
    max_Sr_end_num = 0
    even_max_Sr = 0
    exact_51_49_hits = 0
    bound = Fraction(51, 49)
    end_cap = Fraction(984, 1000)

    def strictly_below(s0: int, s1: int, shell_norm_bound: int, cap: Fraction) -> bool:
        """Rigorous pure-integer check of |S_r| < cap accounting for floor truncation.
        After summing shells up to norm N, at most N floor operations occur per coordinate
        (each erring by < 1/SCALE); since |omega| = 1, total error is strictly < 2*N/SCALE.
        """
        margin = cap.numerator * SCALE - 2 * shell_norm_bound * cap.denominator
        if margin <= 0:
            return False
        return (s0 * s0 - s0 * s1 + s1 * s1) * (cap.denominator * cap.denominator) < margin * margin

    assert len(by_cls_norm) == 12
    for key, norms in sorted(by_cls_norm.items()):
        if key[0] == 0 and key[1] == 0:
            for c0, c1 in norms.values():
                if c0 != 0 or c1 != 0:
                    even_max_Sr += 1
            continue
        s0_scaled = 0
        s1_scaled = 0
        cls_max_sq = 0
        for nz in sorted(norms):
            c0, c1 = norms[nz]
            d = nz * nz
            s0_scaled += (c0 * SCALE) // d
            s1_scaled += (c1 * SCALE) // d
            n_sq = s0_scaled * s0_scaled - s0_scaled * s1_scaled + s1_scaled * s1_scaled
            if n_sq > cls_max_sq:
                cls_max_sq = n_sq
            if not strictly_below(s0_scaled, s1_scaled, nz, bound):
                # Only exact attainment of the 51/49 supremum at norm 7 can exceed the strict margin
                assert nz == 7
                ex_s0 = sum(Fraction(norms[m][0], m * m) for m in norms if m <= 7)
                ex_s1 = sum(Fraction(norms[m][1], m * m) for m in norms if m <= 7)
                assert ex_s0 * ex_s0 - ex_s0 * ex_s1 + ex_s1 * ex_s1 == bound * bound
                exact_51_49_hits += 1
        assert strictly_below(s0_scaled, s1_scaled, N_max, end_cap)
        end_sq = s0_scaled * s0_scaled - s0_scaled * s1_scaled + s1_scaled * s1_scaled
        max_Sr_num = max(max_Sr_num, cls_max_sq)
        max_Sr_end_num = max(max_Sr_end_num, end_sq)

    # Exact rational analytic tail bound for all T > 400 (R = T / |2*theta| > 115)
    assert N_max > 12 * 115 * 115
    q_rad = Fraction(229, 2)
    tail_bound = (
        Fraction(2 * 16 * 115) / (q_rad * q_rad)
        + Fraction(17) * (Fraction(1) / (q_rad * q_rad) + Fraction(1) / q_rad)
    ) / 12
    assert even_max_Sr == 0
    assert exact_51_49_hits == 6
    assert tail_bound < Fraction(36, 1000)
    assert end_cap + tail_bound < bound
    assert bound < Fraction(1041, 1000)
    max_Sr = math.sqrt(max_Sr_num) / SCALE
    max_Sr_T400 = math.sqrt(max_Sr_end_num) / SCALE
    s3_2 = math.sqrt(3.0) / 2.0
    omega = complex(-0.5, s3_2)

    # 2. Exact (g in S1, h != 0, gcd(x,y)=1) bijection check on N <= 16
    box = [
        (a, b)
        for a in range(-6, 7)
        for b in range(-6, 7)
        if (a, b) != (0, 0) and eisenstein_norm((a, b)) <= 16
    ]
    by_prod: dict[tuple[int, int], int] = {}
    for z1 in box:
        for w2 in box:
            p = eisenstein_mul(z1, w2)
            by_prod[p] = by_prod.get(p, 0) + 1
    direct_cnt = sum(c * c for c in by_prod.values())
    s1_box = [z for z in box if z[0] > z[1] >= 0]
    bij_cnt = 0
    for g in s1_box:
        for x in box:
            if eisenstein_norm(eisenstein_mul(g, x)) > 16:
                continue
            for y in box:
                if eisenstein_norm(eisenstein_mul(g, y)) > 16:
                    continue
                if eisenstein_norm(eisenstein_gcd(x, y)) != 1:
                    continue
                for h in box:
                    if eisenstein_norm(eisenstein_mul(h, x)) <= 16 and eisenstein_norm(eisenstein_mul(h, y)) <= 16:
                        bij_cnt += 1
    assert direct_cnt == bij_cnt

    # 3. 4-piece mixed L^4 scaling vs unmixed L^4 across prime-order E_7 curves
    _, _, _, c0_mp, _ = weierstrass_setup(-3, 0, 7, dps=50)
    c0_c = complex(c0_mp)
    q_th = -1j * math.exp(-math.pi * s3_2)
    B_std = 2.0 * math.pi / math.sqrt(3.0)

    def eval_Z_h(u_arr):
        u = u_arr - np.round(u_arr.imag / s3_2) * omega
        u = u - np.round(u.real)
        for sh in (1.0, -1.0, omega, -omega, 1 + omega, -1 - omega):
            m = np.abs(u - sh) < np.abs(u)
            u[m] -= sh
        v = math.pi * u
        t0a = np.zeros_like(v)
        t1a = np.zeros_like(v)
        t2a = np.zeros_like(v)
        t3a = np.zeros_like(v)
        for k in range(8):
            co = ((-1) ** k) * (q_th ** (k * (k + 1)))
            fr = 2 * k + 1
            sv, cv = np.sin(fr * v), np.cos(fr * v)
            t0a += co * sv
            t1a += co * fr * cv
            t2a += co * (-(fr**2)) * sv
            t3a += co * (-(fr**3)) * cv
        pi = math.pi
        Zv = pi * (t1a / t0a) + B_std * (u - np.conj(u))
        wp1 = -(pi**2) * (t2a * t0a - t1a * t1a) / (t0a * t0a) + c0_c
        dwp1 = -(pi**3) * (t3a * t0a * t0a - 3 * t2a * t1a * t0a + 2 * t1a**3) / (t0a**3)
        hv = wp1 / (dwp1 / 2.0)
        return u, Zv, hv

    def smooth_bump(r, delta):
        out = np.zeros_like(r)
        out[r <= 0.5 * delta] = 1.0
        mid = (r > 0.5 * delta) & (r < delta)
        t = (r[mid] - 0.5 * delta) / (0.5 * delta)
        e1 = np.exp(-1.0 / (1.0 - t))
        e2 = np.exp(-1.0 / t)
        out[mid] = e1 / (e1 + e2)
        return out

    T_pts = (0.5, 0.5 * omega, 0.5 * (1.0 + omega))
    expected_five = [(211, 199), (823, 829), (2143, 2089), (8467, 8563), (32503, 32839)]
    curve_rows = []
    found_five = find_e7_curves([ep for ep, _ in expected_five])
    assert len(found_five) == len(expected_five)
    for (p, n, al), (exp_p, exp_n) in zip(found_five, expected_five):
        assert p == exp_p and n == exp_n
        assert eisenstein_norm(al) == n
        assert count_points_fp(0, 7, p) == n
        alpha = al[0] + al[1] * omega
        P_arr = np.arange(1, n, dtype=np.float64) / alpha
        u_vor, Zv, hv = eval_Z_h(P_arr)
        delta = 0.25 * (n ** -0.25)
        phi_Z = smooth_bump(np.abs(u_vor), delta)
        dist_T = np.full_like(np.abs(u_vor), 10.0)
        for Tp in T_pts:
            d = u_vor - Tp
            d = d - np.round(d.imag / s3_2) * omega
            d = d - np.round(d.real)
            for sh in (1.0, -1.0, omega, -omega, 1 + omega, -1 - omega):
                m = np.abs(d - sh) < np.abs(d)
                d[m] -= sh
            dist_T = np.minimum(dist_T, np.abs(d))
        phi_h = smooth_bump(dist_T, delta)
        g_root = int(sp.primitive_root(n))
        N = n - 1
        pows = np.empty(N, dtype=np.int64)
        cur = 1
        for s in range(N):
            pows[s] = cur
            cur = (cur * g_root) % n

        def mft(vec):
            full = np.zeros(n, dtype=np.complex128)
            full[1:] = vec
            return np.fft.fft(full[pows])

        def rev(F):
            R = np.empty_like(F)
            R[0] = F[0]
            R[1:] = F[N - 1 : 0 : -1]
            return R

        AZ, BZ = mft(Zv * phi_Z), mft(Zv * (1.0 - phi_Z))
        Ah, Bh = rev(mft(hv * phi_h)), rev(mft(hv * (1.0 - phi_h)))
        ln = math.log(n)
        sc2 = (n ** 2) * (ln ** 2)
        sc4 = (n ** 2) * (ln ** 4)
        curve_rows.append(dict(
            p=p, n=n, alpha=list(al), ln_n=round(ln, 4),
            AA_over_n2ln2=round(float(np.mean(np.abs(AZ)**2 * np.abs(Ah)**2)) / sc2, 5),
            AB_over_n2ln2=round(float(np.mean(np.abs(AZ)**2 * np.abs(Bh)**2)) / sc2, 5),
            BA_over_n2ln2=round(float(np.mean(np.abs(BZ)**2 * np.abs(Ah)**2)) / sc2, 5),
            BB_over_n2ln2=round(float(np.mean(np.abs(BZ)**2 * np.abs(Bh)**2)) / sc2, 5),
            mixed_total_over_n2ln2=round(float(np.mean(np.abs(AZ + BZ)**2 * np.abs(Ah + Bh)**2)) / sc2, 5),
            unmixed_Z4_over_n2ln4=round(float(np.mean(np.abs(AZ + BZ)**4)) / sc4, 5),
            unmixed_Z4_over_n2ln2=round(float(np.mean(np.abs(AZ + BZ)**4)) / sc2, 4),
        ))

    # Also verify all 9 shifted/unshifted (g, h) in {Z, Z+U1, Z-U1} x {h, h(+U1), h(-U1)}
    # on the exact curve (p = 8467, n = 8563)
    U1_std = (1.0 - omega) / 3.0
    all_9_channels_n8563 = {}
    p9, n9, al9 = find_e7_curves([8467])[0]
    assert p9 == 8467 and n9 == 8563 and eisenstein_norm(al9) == n9 and count_points_fp(0, 7, p9) == n9
    alpha9 = al9[0] + al9[1] * omega
    P_arr9 = np.arange(1, n9, dtype=np.float64) / alpha9
    g_root9 = int(sp.primitive_root(n9))
    N9 = n9 - 1
    pows9 = np.empty(N9, dtype=np.int64)
    cur = 1
    for s in range(N9):
        pows9[s] = cur
        cur = (cur * g_root9) % n9

    def mft9(vec):
        full = np.zeros(n9, dtype=np.complex128)
        full[1:] = vec
        return np.fft.fft(full[pows9])

    def rev9(F):
        R = np.empty_like(F)
        R[0] = F[0]
        R[1:] = F[N9 - 1 : 0 : -1]
        return R

    shifts = [("0", 0.0), ("+U1", U1_std), ("-U1", -U1_std)]
    Z_mfts = {}
    h_mfts = {}
    for lbl, sh in shifts:
        _, Zs, hs = eval_Z_h(P_arr9 + sh)
        Z_mfts[lbl] = mft9(Zs)
        h_mfts[lbl] = rev9(mft9(hs))
    sc2_9 = (n9 ** 2) * (math.log(n9) ** 2)
    for lg, Zf in Z_mfts.items():
        for lh, hf in h_mfts.items():
            all_9_channels_n8563[f"Z({lg})*h({lh})"] = round(
                float(np.mean(np.abs(Zf) ** 2 * np.abs(hf) ** 2)) / sc2_9, 5
            )

    return dict(
        exact_radial_sup_T400="51/49",
        exact_radial_sup_T400_float=round(max_Sr, 9),
        exact_radial_end_T400_max=round(max_Sr_T400, 6),
        exact_radial_51_49_classes=exact_51_49_hits,
        exact_integer_truncation_certified=True,
        analytic_tail_bound_exact=f"{tail_bound.numerator}/{tail_bound.denominator}",
        analytic_tail_bound_float=round(float(tail_bound), 8),
        even_classes_nonzero_shells=even_max_Sr,
        bijection_N16_direct=direct_cnt,
        bijection_N16_ghxy=bij_cnt,
        four_piece_curves=curve_rows,
        all_9_shifted_channels_n8563_curve=dict(p=p9, n=n9, alpha=list(al9)),
        all_9_shifted_channels_n8563_over_n2ln2=all_9_channels_n8563,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Run certified deterministic Bianchi/knots & variance audit.")
    parser.add_argument(
        "--write-certified",
        action="store_true",
        help="Write deterministic JSON to results/bianchi_homomorphisms_and_knots_audit.json.",
    )
    parser.add_argument("--out", type=Path, default=None, help="Optional custom output JSON path.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    print("[1/6] Cross-checking pure-algebraic E_{-4}[2(1+i)] cocycle tables & corrected scalar C_M(x) at 42 digits...")
    analytic = _direct_analytic_k4_crosscheck()
    print("  ->", analytic)

    print("[2/6] Running unconditional Schreier-Lemma certificates (Gamma(2(1+i)) and Gamma(2*theta))...")
    schreier_g = certify_gaussian_schreier_theorems()
    schreier_e = certify_figure_eight_schreier_theorem()
    assert schreier_g["k4_integrality_schreier_fails"] == 0
    assert schreier_g["k4_integrality_odd_rep_fails"] == 0
    assert schreier_g["borromean_conjugation_fails"] == 0
    assert schreier_g["whitehead_conjugation_fails"] == 0
    assert schreier_e["fig8_conjugation_fails"] == 0
    print("  -> Gaussian Schreier:", schreier_g)
    print("  -> Eisenstein Schreier:", schreier_e)

    print("[3/6] Computing exact rational cusp boundary-rank certificates...")
    cusp_ranks = certify_cusp_boundary_ranks()
    assert cusp_ranks["eisenstein_j_at_2_1_rank"] == 20
    assert cusp_ranks["gaussian_k4_at_1_1_rank"] == 9
    assert cusp_ranks["gaussian_all_odd_classes_rank"] == 9
    assert cusp_ranks["gaussian_full_w_i1_rank"] == 12
    assert cusp_ranks["gaussian_odd_plus_im_wi1_rank"] == 12
    print("  -> Cusp boundary ranks:", cusp_ranks)

    print("[4/6] Running 300/300 random hyperbolic word checks + O(log ||gamma||) scaling benchmarks...")
    knots = _random_hyperbolic_checks_and_scaling()
    print("  -> Out-of-sample:", knots["out_of_sample_exact"])

    print("[5/6] Running exhaustive K_+(k, c) extremality census (1 < N(c) <= 500) + 256-bit reciprocity...")
    k4_audit = _k4_extremality_and_256bit_audit()
    assert k4_audit["primary_moduli_count"] == 196
    assert k4_audit["total_coprime_pairs"] == 43688
    assert k4_audit["bound_violations"] == 0
    assert k4_audit["exact_envelope_matches"] == 196
    print(f"  -> {k4_audit['total_coprime_pairs']} pairs across {k4_audit['primary_moduli_count']} moduli, matches={k4_audit['exact_envelope_matches']}/196, violations={k4_audit['bound_violations']}, max/sqrtN={k4_audit['max_abs_K_over_sqrtN']}")

    print("[6/6] Running O(ln^2 n) Mixed Weight-2 Variance proof verification (radial 51/49 + 9 channels)...")
    var_audit = _mixed_weight2_variance_audit()
    print(f"  -> exact sup_{{T<=400}} |S_r|={var_audit['exact_radial_sup_T400']} (end={var_audit['exact_radial_end_T400_max']}), bijection={var_audit['bijection_N16_direct']}, 9-channel range=[{min(var_audit['all_9_shifted_channels_n8563_over_n2ln2'].values())}, {max(var_audit['all_9_shifted_channels_n8563_over_n2ln2'].values())}]")

    out = dict(
        version="3.0.2",
        analytic_e4_crosscheck=analytic,
        gaussian_schreier_certificate=schreier_g,
        eisenstein_schreier_certificate=schreier_e,
        cusp_boundary_ranks=cusp_ranks,
        hyperbolic_links_verification=knots,
        k4_extremality_and_256bit=k4_audit,
        mixed_weight2_variance_proof=var_audit,
    )
    elapsed = round(time.perf_counter() - t0, 2)
    target = (ROOT / "results" / "bianchi_homomorphisms_and_knots_audit.json") if args.write_certified else args.out
    if target is not None:
        with open(target, "w", encoding="utf-8") as f:
            json.dump(out, f, indent=2)
        print(f"\nSaved deterministic certified audit to {target} (elapsed {elapsed}s).")
    else:
        print(f"\nAll audit checks passed deterministically in {elapsed}s (no tracked files modified; pass --write-certified to update JSON).")


if __name__ == "__main__":
    main()
