#!/usr/bin/env python3
"""Deterministic checks for Paper 03, Linking Numbers from Holonomy and Integral Sczech Characters.

Numerical comparisons and seeded samples are regression checks. Exact finite calculations
cover the Schreier generators, Smith forms, residue classes and quotient transitions.
  1. Universal G_2*-corrected Sczech 1-cocycle theorem across 6 curves:
     D = -7, -8, -11 (h = 1), D = -15 (h = 2), D = -23 (h = 3), and non-CM tau = sqrt(2)/7 + 1.3i,
     covering generic rows, nonzero exceptional rows, and the origin row (O, O) at 42 digits.
  2. Pure-algebraic E_{-7}[2*tau_7] tables cross-checked against 45-digit Jacobi-theta sums
     (20/20 admissible pairs) plus 256-bit O_{-7} reciprocity (20/20 pairs).
  3. Unconditional Schreier-Lemma certificates on Gamma(2*tau_7) <| SL_2(O_{-7}) (288 cosets,
     178 Schreier gens, 18/18 pure-Eisenstein cusp & H^1 rank with ker(partial) = 0) and on
     Gamma(2*theta) <| SL_2(Z[omega]) (1,440 cosets, 886 Schreier gens, 6_2^2 conjugation).
  4. Out-of-sample 200/200 random words + multi-scale O(log ||gamma||) scaling benchmarks
     (L = 16..512) for Link 6_2^2 = S(10, 3) and Link 6_3^2 = S(12, 5).
  5. Conjugated-shear proofs & full primary audit (1 < N(c) <= 250) of K_{-7,+}(-1, c) = s*tau_7
     and K_{-7,+}(2, c) = 0, plus exhaustive height-envelope census for 1 < N(c) <= 100.
  6. Universal Gaussian unipotent quasi-periodicity (all 8 classes mod 2(1+i), 240/240 random
     checks) and unconditional Schreier proof of imaginary-branch integrality K_{-4}(a, c) in i*Z.

Default execution is a dry run (leaves tracked results/ files completely unchanged); pass
--write-certified to regenerate results/universal_sczech_and_two_bridge_audit.json, or
--out PATH to save to a custom file.
"""
from __future__ import annotations

import argparse
import json
import math
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import mpmath as mp

from ecdlp_barriers.bianchi_knots import (
    E_I,
    G_I,
    emat_inv,
    emat_mul,
    eval_k_plus_cocycle,
    gauss_add,
    gauss_egcd,
    gauss_mul,
    gauss_norm,
    gmat_mod8,
)
from ecdlp_barriers.universal_sczech import (
    L622_X,
    L622_Y,
    L632_X,
    L632_Y,
    O7_I,
    certify_6_2_2_schreier_theorem,
    certify_gaussian_imaginary_branch_and_unipotent,
    certify_link_transversals,
    certify_o7_cusp_boundary_ranks,
    certify_o7_schreier_theorems,
    eval_k_neg4_imaginary_cocycle,
    eval_k_neg7_cocycle,
    eval_k_neg7_plus,
    eval_w_scz_o7_896,
    gaussian_unipotent_shift_matrix,
    link_6_2_2_linking_numbers_detailed,
    link_6_2_2_linking_numbers_direct,
    link_6_3_2_linking_numbers,
    link_6_3_2_linking_numbers_direct,
    m7_inv,
    m7_mod8,
    m7_mul,
    o7_add,
    o7_canon8,
    o7_divmod_nearest,
    o7_egcd,
    o7_mul,
    o7_neg,
    o7_norm,
    o7_sub,
)


def _exact_bit_length_int(n: int) -> int:
    return 1 if n == 0 else int(n).bit_length()


def _mat_height_bits_e(M) -> int:
    h = max(max(abs(x[0]), abs(x[1])) for row in M for x in row)
    return _exact_bit_length_int(h)


def _mat_height_bits_o7(M) -> int:
    h = max(max(abs(x[0]), abs(x[1])) for row in M for x in row)
    return _exact_bit_length_int(h)


def _universal_g2star_sczech_audit() -> dict:
    """[1/6] Verify universal G_2*-corrected Sczech 1-cocycle theorem at 42 digits across
    D = -7, -8, -11 (h=1), D = -15 (h=2), D = -23 (h=3), and non-CM tau = sqrt(2)/7 + 1.3i."""
    mp.mp.dps = 42

    def audit_one_curve(label: str, tau_val, mats: list) -> dict:
        q = mp.exp(2j * mp.pi * tau_val)

        def th1(z):
            return 2 * (q ** (mp.mpf(1) / 8)) * sum(
                ((-1) ** n) * (q ** (mp.mpf(n * (n + 1)) / 2)) * mp.sin((2 * n + 1) * mp.pi * z)
                for n in range(18)
            )

        def th1p(z):
            return 2 * (q ** (mp.mpf(1) / 8)) * sum(
                ((-1) ** n) * (q ** (mp.mpf(n * (n + 1)) / 2)) * ((2 * n + 1) * mp.pi) * mp.cos((2 * n + 1) * mp.pi * z)
                for n in range(18)
            )

        def th1pp(z):
            return 2 * (q ** (mp.mpf(1) / 8)) * sum(
                ((-1) ** n) * (q ** (mp.mpf(n * (n + 1)) / 2)) * (-(((2 * n + 1) * mp.pi) ** 2)) * mp.sin((2 * n + 1) * mp.pi * z)
                for n in range(18)
            )

        def th1ppp(z):
            return 2 * (q ** (mp.mpf(1) / 8)) * sum(
                ((-1) ** n) * (q ** (mp.mpf(n * (n + 1)) / 2)) * (-(((2 * n + 1) * mp.pi) ** 3)) * mp.cos((2 * n + 1) * mp.pi * z)
                for n in range(18)
            )

        eta1 = -th1ppp(0) / (3 * th1p(0))
        B = mp.pi / mp.im(tau_val)
        G2s = B - eta1

        def is0(z):
            y = mp.im(z) / mp.im(tau_val)
            x = mp.re(z) - y * mp.re(tau_val)
            return abs(x - mp.nint(x)) < 1e-18 and abs(y - mp.nint(y)) < 1e-18

        def red_lam(z):
            y = mp.im(z) / mp.im(tau_val)
            x = mp.re(z) - y * mp.re(tau_val)
            return (x - mp.nint(x)) + (y - mp.nint(y)) * tau_val

        def Z(z):
            if is0(z):
                return mp.mpc(0)
            zr = red_lam(z)
            return th1p(zr) / th1(zr) + B * (zr - mp.conj(zr))

        def wp(z):
            if is0(z):
                return mp.mpc(0)
            zr = red_lam(z)
            t0, t1, t2 = th1(zr), th1p(zr), th1pp(zr)
            return -(t2 * t0 - t1 * t1) / (t0 * t0) - eta1

        def F2(z):
            if is0(z):
                return mp.mpc(0)
            zv = Z(z)
            return (zv * zv - wp(z)) / 2

        def Phi(M, u, v):
            a, b = mp.mpc(M[0][0]), mp.mpc(M[0][1])
            c, d = mp.mpc(M[1][0]), mp.mpc(M[1][1])
            if abs(c) < 1e-20:
                q_s = b / d
                res = -mp.conj(q_s) * F2(u)
                if is0(u):
                    res -= q_s * wp(v) - (q_s - mp.conj(q_s)) * G2s
                return res
            Up = a * u + c * v
            Vp = b * u + d * v
            res = -mp.conj(a / c) * F2(u) - mp.conj(d / c) * F2(Up)
            if is0(u):
                res -= (a / c) * wp(v) - (a / c - mp.conj(a / c)) * G2s
            if is0(Up):
                res -= (d / c) * wp(Vp) - (d / c - mp.conj(d / c)) * G2s
            nc = int(mp.nint(abs(c) ** 2))
            pts = []
            for m1 in range(-nc, nc + 1):
                for m2 in range(-nc, nc + 1):
                    t = (u + m1 + m2 * tau_val) / c
                    y = mp.im(t) / mp.im(tau_val)
                    x = mp.re(t) - y * mp.re(tau_val)
                    xr = x - mp.floor(x + mp.mpf("1e-12"))
                    yr = y - mp.floor(y + mp.mpf("1e-12"))
                    key = (int(mp.nint(xr * 10**9)), int(mp.nint(yr * 10**9)))
                    if key not in [p[0] for p in pts]:
                        pts.append((key, xr + yr * tau_val))
                    if len(pts) == nc:
                        break
                if len(pts) == nc:
                    break
            assert len(pts) == nc
            for _, t in pts:
                res += Z(a * t + v) * Z(t) / c
            return res

        def mmul(A, B):
            return (
                (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
                (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
            )

        rows = [
            (mp.mpc(0), mp.mpc(0)),
            (mp.mpc(0), mp.mpf("0.5")),
            (mp.mpf("0.5"), mp.mpc(0)),
            (mp.mpf("0.17") + mp.mpf("0.29") * tau_val, mp.mpf("0.41") + mp.mpf("0.13") * tau_val),
        ]
        checks = 0
        max_err = 0.0
        origin_max_abs = 0.0
        for M in mats:
            origin_max_abs = max(origin_max_abs, float(abs(Phi(M, mp.mpc(0), mp.mpc(0)))))
            for N in mats:
                MN = mmul(M, N)
                for u, v in rows:
                    Up = M[0][0] * u + M[1][0] * v
                    Vp = M[0][1] * u + M[1][1] * v
                    err = float(abs(Phi(MN, u, v) - (Phi(M, u, v) + Phi(N, Up, Vp))))
                    max_err = max(max_err, err)
                    checks += 1
        assert max_err < 1e-34, f"{label} cocycle failure: {max_err}"
        return {
            "label": label,
            "checks": checks,
            "abs_G2_star": round(float(abs(G2s)), 8),
            "origin_max_abs_Phi": round(origin_max_abs, 8),
            "max_cocycle_err": float(f"{max_err:.3e}"),
        }

    t7 = (1 + 1j * mp.sqrt(7)) / 2
    t8 = 1j * mp.sqrt(2)
    t11 = (1 + 1j * mp.sqrt(11)) / 2
    t15 = (1 + 1j * mp.sqrt(15)) / 2
    t23 = (1 + 1j * mp.sqrt(23)) / 2
    tnc = mp.mpc(mp.sqrt(2) / 7, "1.3")

    curves = [
        audit_one_curve("D=-7 (h=1)", t7, [((1, t7), (0, 1)), ((0, -1), (1, 0)), ((1, 1), (t7, 1 + t7)), ((2, 1), (1, 1))]),
        audit_one_curve("D=-8 (h=1)", t8, [((1, t8), (0, 1)), ((0, -1), (1, 0)), ((1, 1), (t8, 1 + t8)), ((2, 1), (1, 1))]),
        audit_one_curve("D=-11 (h=1)", t11, [((1, t11), (0, 1)), ((0, -1), (1, 0)), ((1, 1), (1, 2)), ((2, 1), (1, 1))]),
        audit_one_curve("D=-15 (h=2)", t15, [((1, t15), (0, 1)), ((0, -1), (1, 0)), ((1, 1), (1, 2)), ((2, 1), (1, 1))]),
        audit_one_curve("D=-23 (h=3)", t23, [((1, t23), (0, 1)), ((0, -1), (1, 0)), ((1, 1), (1, 2)), ((2, 1), (1, 1))]),
        audit_one_curve("non-CM tau=sqrt(2)/7+1.3i", tnc, [((1, 2), (0, 1)), ((0, -1), (1, 0)), ((2, 1), (1, 1)), ((1, -1), (1, 0))]),
    ]
    return {
        "dps": 42,
        "curves_tested": len(curves),
        "total_cocycle_checks": sum(c["checks"] for c in curves),
        "global_max_err": float(f"{max(c['max_cocycle_err'] for c in curves):.3e}"),
        "curves": curves,
    }


def _direct_analytic_e7_and_256bit_audit() -> dict:
    """[2/6] Cross-check pure-integer K_{-7}(a, c) against 45-digit Jacobi theta on 20 pairs
    and benchmark 256-bit O_{-7} zero-constant reciprocity on 20 random pairs."""
    mp.mp.dps = 45
    tau = (1 + 1j * mp.sqrt(7)) / 2
    q = mp.exp(2j * mp.pi * tau)

    def th1(z):
        return 2 * (q ** (mp.mpf(1) / 8)) * sum(
            ((-1) ** n) * (q ** (mp.mpf(n * (n + 1)) / 2)) * mp.sin((2 * n + 1) * mp.pi * z)
            for n in range(20)
        )

    def th1p(z):
        return 2 * (q ** (mp.mpf(1) / 8)) * sum(
            ((-1) ** n) * (q ** (mp.mpf(n * (n + 1)) / 2)) * ((2 * n + 1) * mp.pi) * mp.cos((2 * n + 1) * mp.pi * z)
            for n in range(20)
        )

    B = mp.pi / mp.im(tau)

    def red_lam(z):
        y = mp.im(z) / mp.im(tau)
        x = mp.re(z) - y * mp.re(tau)
        return (x - mp.nint(x)) + (y - mp.nint(y)) * tau

    def Z(z):
        zr = red_lam(z)
        return th1p(zr) / th1(zr) + B * (zr - mp.conj(zr))

    U = (1 + tau) / (2 * tau)
    fU = lambda z: (Z(z + U) + Z(z - U) - 2 * Z(z)) / 2

    def direct_k7(a, c):
        ac = a[0] + a[1] * tau
        cc = c[0] + c[1] * tau
        nc = o7_norm(c)
        seen = set()
        for x in range(-nc, nc + 1):
            for y in range(-nc, nc + 1):
                _, r = o7_divmod_nearest((x, y), c)
                if r != (0, 0):
                    seen.add(r)
                if len(seen) == nc - 1:
                    break
            if len(seen) == nc - 1:
                break
        assert len(seen) == nc - 1
        tot = mp.mpc(0)
        for r in seen:
            P = (r[0] + r[1] * tau) / cc
            Ra = lambda Q: fU(ac * Q) / fU(Q)
            tot += Ra(P) - (Ra(P + U) + Ra(P - U)) / 2
        return tot / cc

    # Pick 20 deterministic admissible coprime pairs with small norms
    rng = random.Random(31001)
    pairs = []
    while len(pairs) < 20:
        a = (rng.randint(-5, 5), rng.randint(-4, 4))
        c = (rng.randint(-4, 4), rng.randint(-3, 3))
        if c == (0, 0) or o7_norm(c) > 25 or o7_norm(c) <= 1 or (o7_norm(c) & 1) == 0:
            continue
        if o7_canon8(o7_mul(a, (1, 1))) not in ((1, 1), (3, 1)):
            continue
        g, _, _ = o7_egcd(a, c)
        if o7_norm(g) == 1 and (a, c) not in pairs:
            pairs.append((a, c))

    max_err = 0.0
    for a, c in pairs:
        k_int, _ = eval_k_neg7_cocycle(a, c)
        k_an = direct_k7(a, c)
        err = float(abs((k_int[0] + k_int[1] * tau) - k_an))
        max_err = max(max_err, err)
    assert max_err < 1e-40

    # 256-bit O_{-7} reciprocity benchmark (20 random pairs)
    rng256 = random.Random(31002)
    rec_ok = 0
    max_divs = 0
    max_bound = 0
    max_ratio = 0.0
    for _ in range(20):
        while True:
            a = (rng256.getrandbits(126) * 4 + 1, rng256.getrandbits(126) * 2)
            c = (rng256.getrandbits(126) * 4 + 1, rng256.getrandbits(126) * 2)
            g, _, _ = o7_egcd(a, c)
            if o7_norm(g) == 1:
                break
        k1, d1 = eval_k_neg7_cocycle(a, c)
        k2, d2 = eval_k_neg7_cocycle(c, a)
        assert o7_add(k1, k2) == (0, 0)
        rec_ok += 1
        bnd = int(math.log(o7_norm(c), 7.0 / 4.0)) + 1
        assert d1 <= bnd
        max_divs = max(max_divs, d1, d2)
        max_bound = max(max_bound, bnd)
        max_ratio = max(max_ratio, d1 / math.log2(o7_norm(c)))

    return {
        "analytic_theta_dps": 45,
        "analytic_pairs_checked": len(pairs),
        "analytic_max_err": float(f"{max_err:.3e}"),
        "reciprocity_256bit_pairs": rec_ok,
        "reciprocity_256bit_max_divs": max_divs,
        "reciprocity_256bit_theoretical_max_bound": max_bound,
        "reciprocity_256bit_max_divs_over_log2_norm": round(max_ratio, 4),
    }


def _two_bridge_links_audit() -> dict:
    """[4/6] Out-of-sample 200/200 random words + multi-scale O(log ||gamma||) scaling
    benchmarks (L = 16..512) for Link 6_2^2 = S(10, 3) and Link 6_3^2 = S(12, 5)."""
    rng = random.Random(31003)

    # 1. 200/200 random words for 6_2^2
    gens62 = [(L622_X, 0, 1), (emat_inv(L622_X), 0, -1), (L622_Y, 1, 1), (emat_inv(L622_Y), 1, -1)]
    ok62 = 0
    for _ in range(200):
        M = E_I
        exps = [0, 0]
        for _ in range(rng.randint(8, 28)):
            g, idx, sgn = rng.choice(gens62)
            M = emat_mul(M, g)
            exps[idx] += sgn
        lks, _m, _st = link_6_2_2_linking_numbers_detailed(M)
        assert link_6_2_2_linking_numbers_direct(M)[0] == lks
        assert lks == tuple(exps)
        ok62 += 1

    # 2. 200/200 random words for 6_3^2
    gens63 = [(L632_X, 0, 1), (m7_inv(L632_X), 0, -1), (L632_Y, 1, 1), (m7_inv(L632_Y), 1, -1)]
    ok63 = 0
    for _ in range(200):
        M = O7_I
        exps = [0, 0]
        for _ in range(rng.randint(8, 28)):
            g, idx, sgn = rng.choice(gens63)
            M = m7_mul(M, g)
            exps[idx] += sgn
        lks, _m, _d = link_6_3_2_linking_numbers(M)
        assert link_6_3_2_linking_numbers_direct(M)[0] == lks
        assert lks == tuple(exps)
        ok63 += 1

    # 3. Multi-scale O(log ||gamma||) benchmarks L = 16, 32, 64, 128, 256, 512
    lengths = [16, 32, 64, 128, 256, 512]
    scale_62 = []
    scale_63 = []
    rng_s = random.Random(31004)
    for L in lengths:
        # Build non-backtracking word of exact length L for 6_2^2
        M62 = E_I
        ex62 = [0, 0]
        last = -1
        for _ in range(L):
            choices = [i for i in range(4) if i != (last ^ 1)]
            ci = rng_s.choice(choices)
            last = ci
            g, idx, sgn = gens62[ci]
            M62 = emat_mul(M62, g)
            ex62[idx] += sgn
        lks62, m62, st62 = link_6_2_2_linking_numbers_detailed(M62)
        vec62, direct62 = link_6_2_2_linking_numbers_direct(M62)
        assert lks62 == tuple(ex62) == vec62
        # Compute exact bit length of M62^m62
        P62 = M62
        for _ in range(m62 - 1):
            P62 = emat_mul(P62, M62)
        b_raw62 = _mat_height_bits_e(M62)
        b_pow62 = _mat_height_bits_e(P62)
        scale_62.append({
            "word_len": L,
            "bits_raw": b_raw62,
            "bits_pow_m": b_pow62,
            "power_m": m62,
            "lk": list(lks62),
            "iterations": st62["iterations"],
            "core_divisions": st62["core_divisions"],
            "gcd_divisions": st62["gcd_divisions"],
            "direct_divisions": direct62,
            "total_divisions": st62["total_divisions"],
            "divs_per_pow_bit": round(st62["total_divisions"] / max(1, b_pow62), 3),
        })

        # Build non-backtracking word of exact length L for 6_3^2
        M63 = O7_I
        ex63 = [0, 0]
        last = -1
        for _ in range(L):
            choices = [i for i in range(4) if i != (last ^ 1)]
            ci = rng_s.choice(choices)
            last = ci
            g, idx, sgn = gens63[ci]
            M63 = m7_mul(M63, g)
            ex63[idx] += sgn
        lks63, m63, divs63 = link_6_3_2_linking_numbers(M63)
        vec63, direct63 = link_6_3_2_linking_numbers_direct(M63)
        assert lks63 == tuple(ex63) == vec63
        P63 = M63
        for _ in range(m63 - 1):
            P63 = m7_mul(P63, M63)
        b_raw63 = _mat_height_bits_o7(M63)
        b_pow63 = _mat_height_bits_o7(P63)
        scale_63.append({
            "word_len": L,
            "bits_raw": b_raw63,
            "bits_pow_m": b_pow63,
            "power_m": m63,
            "lk": list(lks63),
            "direct_divisions": direct63,
            "total_divisions": divs63,
            "divs_per_pow_bit": round(divs63 / max(1, b_pow63), 3),
        })

    return {
        "transversals": certify_link_transversals(),
        "out_of_sample_exact": {"link_6_2_2": f"{ok62}/200", "link_6_3_2": f"{ok63}/200"},
        "scaling_6_2_2": scale_62,
        "scaling_6_3_2": scale_63,
    }


def _primary_k7_audit() -> dict:
    """[5/6] Certify conjugated-shear proofs of K_{-7,+}(-1, c) = s*tau_7 and K_{-7,+}(2, c) = 0,
    verify across all primary 1 < N(c) <= 250, and run exhaustive height census for 1 < N(c) <= 100."""
    H = (((1, 0), (-2, 0)), ((1, 0), (-1, 0)))
    H_inv = m7_inv(H)
    w_H = eval_w_scz_o7_896(H, (1, 0), (1, 0))
    assert w_H == (0, 0)

    # Basis check for M_{-1}(c) = (H L_{1-c} H^{-1}) H
    m1_basis = {}
    for label, c_b in (("c=5", (5, 0)), ("c=1+2tau7", (1, 2))):
        L = (((1, 0), (0, 0)), (o7_sub((1, 0), c_b), (1, 0)))
        N = m7_mul(m7_mul(H, L), H_inv)
        assert m7_mod8(N) == O7_I
        w = eval_w_scz_o7_896(N, (1, 0), (1, 0))
        m1_basis[label] = [w[0] // 896, w[1] // 896]
    assert m1_basis["c=5"] == [0, 0] and m1_basis["c=1+2tau7"] == [0, 2]

    # Basis + 4 base-residue check for M_2(1 + 2q) = (H1 T_{-q'} H1^{-1}) M_2(1 + 2r)
    H1 = (((-1, 0), (-1, 0)), ((1, 0), (0, 0)))
    H1_inv = m7_inv(H1)
    m2_basis = {}
    for label, qp in (("q'=4", (4, 0)), ("q'=2tau7", (0, 2))):
        Tmq = (((1, 0), o7_neg(qp)), ((0, 0), (1, 0)))
        N = m7_mul(m7_mul(H1, Tmq), H1_inv)
        assert m7_mod8(N) == O7_I
        w = eval_w_scz_o7_896(N, (1, 0), (1, 0))
        m2_basis[label] = [w[0] // 896, w[1] // 896]
    assert m2_basis["q'=4"] == [0, 0] and m2_basis["q'=2tau7"] == [0, 0]

    m2_base_residues = {}
    for label, rv in (("r=0", (0, 0)), ("r=2", (2, 0)), ("r=tau7", (0, 1)), ("r=2+tau7", (2, 1))):
        M2r = (
            (o7_sub((1, 0), o7_mul((2, 0), rv)), o7_sub(rv, (1, 0))),
            (o7_add((1, 0), o7_mul((2, 0), rv)), o7_neg(rv)),
        )
        w = eval_w_scz_o7_896(M2r, (1, 0), (1, 0))
        m2_base_residues[label] = [w[0] // 896, w[1] // 896]
        assert w == (0, 0)

    # Full primary sweep 1 < N(c) <= 250
    prim_250 = []
    for r in range(-23, 26, 4):
        for s in range(-14, 16, 2):
            c = (r, s)
            if 1 < o7_norm(c) <= 250:
                prim_250.append(c)
    prim_250.sort(key=lambda z: (o7_norm(z), z))

    shear_ok = 0
    m1_ok = 0
    k2_ok = 0
    for c in prim_250:
        km1, _ = eval_k_neg7_plus(-1, c)
        k2, _ = eval_k_neg7_plus(2, c)
        assert km1 == (0, c[1])
        assert k2 == (0, 0)
        m1_ok += 1
        k2_ok += 1
        L = (((1, 0), (0, 0)), (o7_sub((1, 0), c), (1, 0)))
        N = m7_mul(m7_mul(H, L), H_inv)
        M_m1 = ((o7_sub(o7_mul((2, 0), c), (1, 0)), (-2, 0)), (c, (-1, 0)))
        assert eval_w_scz_o7_896(M_m1, (1, 0), (1, 0)) == eval_w_scz_o7_896(N, (1, 0), (1, 0))
        shear_ok += 1

    # Exhaustive census of K_{-7,+}(k, c) across primary 1 < N(c) <= 100
    prim_100 = [c for c in prim_250 if o7_norm(c) <= 100]
    total_coprime = 0
    max_norm_ratio = 0.0
    max_example = None
    for c in prim_100:
        nc = o7_norm(c)
        # Enumerate all reduced residue classes mod c
        seen = set()
        for x in range(-nc, nc + 1):
            for y in range(-nc, nc + 1):
                _, r = o7_divmod_nearest((x, y), c)
                if r != (0, 0):
                    seen.add(r)
                if len(seen) == nc - 1:
                    break
            if len(seen) == nc - 1:
                break
        for r in seen:
            g, _, _ = o7_egcd(r, c)
            if o7_norm(g) != 1:
                continue
            kv, _ = eval_k_neg7_plus(r, c)
            total_coprime += 1
            ratio = math.sqrt(o7_norm(kv) / nc)
            if ratio > max_norm_ratio:
                max_norm_ratio = ratio
                max_example = {"c": list(c), "N_c": nc, "k": list(r), "K": list(kv), "abs_K_over_sqrtN": round(ratio, 6)}

    return {
        "m1_conjugated_shear_basis": m1_basis,
        "m2_conjugated_shear_basis": m2_basis,
        "m2_four_base_residues": m2_base_residues,
        "primary_moduli_le_250": len(prim_250),
        "conjugated_shear_verified": f"{shear_ok}/{len(prim_250)}",
        "km1_closed_form_verified": f"{m1_ok}/{len(prim_250)}",
        "k2_vanishing_verified": f"{k2_ok}/{len(prim_250)}",
        "exhaustive_census_le_100": {
            "primary_moduli": len(prim_100),
            "coprime_pairs": total_coprime,
            "max_abs_K_over_sqrtN": round(max_norm_ratio, 6),
            "max_example": max_example,
        },
    }


def _gaussian_unipotent_and_imaginary_audit() -> dict:
    """[6/6] Certify universal Gaussian unipotent quasi-periodicity (240/240 random checks)
    and imaginary-branch integrality + reciprocity (50/50 pairs)."""
    gcert = certify_gaussian_imaginary_branch_and_unipotent()
    assert gcert["imaginary_schreier_fails"] == 0
    assert gcert["imaginary_reciprocity_schreier_fails"] == 0
    assert gcert["imaginary_rep_fails"] == 0
    assert gcert["imaginary_reciprocity_rep_fails"] == 0

    # 240/240 random checks of K_+(r, c + 2(1+i)rq) - K_+(r, c) across all 8 classes mod 2(1+i)
    rng = random.Random(31005)
    expected_fn = {
        (0, 0): lambda q: 0,
        (1, 0): lambda q: 0,
        (2, 0): lambda q: 0,
        (3, 0): lambda q: -(q[0] + q[1]),
        (0, 1): lambda q: -q[0],
        (1, 1): lambda q: 0,
        (2, 1): lambda q: -q[1],
        (3, 1): lambda q: 0,
    }
    uni_ok = 0
    for v in (0, 1):
        for u in (0, 1, 2, 3):
            cls = (u, v)
            cnt = 0
            while cnt < 30:
                # pick random r in class cls (mod 2(1+i)), random primary c coprime to r, random q
                r = gauss_add(cls, gauss_mul((2, 2), (rng.randint(-2, 2), rng.randint(-2, 2))))
                if r == (0, 0):
                    continue
                q = (rng.randint(-3, 3), rng.randint(-3, 3))
                if q == (0, 0):
                    continue
                # Primary c = 1 + 2(1+i)*z
                z = (rng.randint(-4, 4), rng.randint(-4, 4))
                c = gauss_add((1, 0), gauss_mul((2, 2), z))
                if c == (1, 0):
                    continue
                g, _, _ = gauss_egcd(r, c)
                if gauss_norm(g) != 1:
                    continue
                c2 = gauss_add(c, gauss_mul(gauss_mul((2, 2), r), q))
                if c2 == (0, 0):
                    continue
                k1, _ = eval_k_plus_cocycle(r, c)
                k2, _ = eval_k_plus_cocycle(r, c2)
                assert k2 - k1 == expected_fn[cls](q)
                cnt += 1
                uni_ok += 1

    # 50/50 random imaginary-branch reciprocity checks: K_{-4}(a, c) + K_{-4}(-ic, ia) = 0
    imag_rec_ok = 0
    while imag_rec_ok < 50:
        a = (2 * rng.randint(-15, 15) + 1, 2 * rng.randint(-15, 15))
        c = (2 * rng.randint(-15, 15), 2 * rng.randint(-15, 15) + 1)
        g, _, _ = gauss_egcd(a, c)
        if gauss_norm(g) != 1:
            continue
        m1, _ = eval_k_neg4_imaginary_cocycle(a, c)
        m2, _ = eval_k_neg4_imaginary_cocycle(gauss_mul((0, -1), c), gauss_mul((0, 1), a))
        assert m1 + m2 == 0
        imag_rec_ok += 1

    return {
        "schreier_and_basis": gcert,
        "unipotent_random_checks": f"{uni_ok}/240",
        "imaginary_reciprocity_checks": f"{imag_rec_ok}/50",
    }


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run the audit with assertions enabled")
    parser = argparse.ArgumentParser(description="Run deterministic certified Paper 3 audit.")
    parser.add_argument(
        "--write-certified",
        action="store_true",
        help="Write deterministic JSON to results/universal_sczech_and_two_bridge_audit.json.",
    )
    parser.add_argument("--out", type=Path, default=None, help="Optional custom output JSON path.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    print("[1/6] Auditing universal G_2*-corrected Sczech 1-cocycle across 6 curves (h=1,2,3 & non-CM) at 42 digits...")
    univ = _universal_g2star_sczech_audit()
    print(f"  -> {univ['total_cocycle_checks']} checks across {univ['curves_tested']} curves, global_max_err={univ['global_max_err']}")

    print("[2/6] Cross-checking pure-integer K_{-7} vs 45-digit Jacobi theta & 256-bit O_{-7} reciprocity...")
    e7_an = _direct_analytic_e7_and_256bit_audit()
    print("  ->", e7_an)

    print("[3/6] Running unconditional Schreier-Lemma & 18/18 pure-Eisenstein cusp-boundary certificates...")
    sch_o7 = certify_o7_schreier_theorems()
    cusp_o7 = certify_o7_cusp_boundary_ranks()
    sch_622 = certify_6_2_2_schreier_theorem()
    assert sch_o7["k7_integrality_schreier_fails"] == 0
    assert sch_o7["k7_integrality_admissible_rep_fails"] == 0
    assert sch_o7["link_6_3_2_conjugation_fails"] == 0
    assert cusp_o7["cusp_boundary_rank"] == 18 and cusp_o7["full_h1_rank_on_schreier"] == 18
    assert sch_622["link_6_2_2_conjugation_fails"] == 0
    assert sch_622["link_6_2_2_phi_X_on_X6_Y2"] == [6, 0]
    assert sch_o7["link_6_3_2_phi_X_on_X4_Y2"] == [4, 0]
    print("  -> O_{-7} Schreier:", sch_o7)
    print("  -> O_{-7} Cusp/H^1:", cusp_o7)
    print("  -> 6_2^2 Schreier:", sch_622)

    print("[4/6] Running 200/200 random words + L=16..512 scaling benchmarks for 6_2^2 and 6_3^2...")
    links = _two_bridge_links_audit()
    print("  -> Transversal checks:", links["transversals"])
    print("  -> Out-of-sample:", links["out_of_sample_exact"])
    print("  -> 6_2^2 L=512:", links["scaling_6_2_2"][-1])
    print("  -> 6_3^2 L=512:", links["scaling_6_3_2"][-1])

    print("[5/6] Certifying conjugated-shear primary closed forms & exhaustive height census for K_{-7,+}...")
    prim7 = _primary_k7_audit()
    print("  -> Primary <=250:", prim7["conjugated_shear_verified"], prim7["km1_closed_form_verified"], prim7["k2_vanishing_verified"])
    print("  -> Census <=100:", prim7["exhaustive_census_le_100"])

    print("[6/6] Certifying universal Gaussian unipotent quasi-periodicity & imaginary-branch integrality...")
    g_uni = _gaussian_unipotent_and_imaginary_audit()
    print("  -> Unipotent:", g_uni["unipotent_random_checks"], "| Imaginary reciprocity:", g_uni["imaginary_reciprocity_checks"])

    out = {
        "version": "3.1.0",
        "universal_g2star_sczech_cocycle": univ,
        "analytic_e7_and_256bit_reciprocity": e7_an,
        "o7_schreier_certificate": sch_o7,
        "o7_cusp_and_h1_certificate": cusp_o7,
        "link_6_2_2_schreier_certificate": sch_622,
        "two_bridge_links_verification": links,
        "primary_k7_and_census": prim7,
        "gaussian_unipotent_and_imaginary_branch": g_uni,
    }
    elapsed = round(time.perf_counter() - t0, 2)
    target = (ROOT / "results" / "universal_sczech_and_two_bridge_audit.json") if args.write_certified else args.out
    if target is not None:
        with open(target, "w", encoding="utf-8") as f:
            json.dump(out, f, indent=2)
        print(f"\nSaved deterministic certified audit to {target} (elapsed {elapsed}s).")
    else:
        print(f"\nAll Paper 3 audit checks passed deterministically in {elapsed}s (dry run; no tracked files modified).")


if __name__ == "__main__":
    main()
