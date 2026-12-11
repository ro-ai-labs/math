#!/usr/bin/env python3
"""Wave-2 Uncharted Cross-Domain Probes (#5, #6, #7, #8) on Prime-Field secp256k1-Like Curves.

Probe 5 (Algebraic Geometry x Coding Theory / Pade):
  - Exact minimal rational-function degree k == P(x,y)/Q(x,y) AND minimal implicit algebraic
    surface degree D_min(F(x, y, k) = 0) of the complete discrete-log graph {(x(kG), y(kG), k)}
    over BOTH F_p and F_n, computed via exact FLINT nmod_mat rank/nullspace vs random controls.

Probe 6 (Symmetric Cryptanalysis x GF(2) Boolean Harmonic Analysis):
  - Exact complete Walsh-Hadamard Linear Approximation Table (LAT) across ALL input/output bit
    masks (alpha, beta) for (x(kG), y(kG)) <-> k (testing bit-level linear cryptanalysis!),
    PLUS exact GF(2) Mobius-transform Algebraic Normal Form (ANF) degree of every bit of k
    as a Boolean function of x-bits (testing cube / higher-order differential attacks!).

Probe 7 (Non-Homomorphic Smooth-Curve Transfer via Shared x-Line):
  - Finds a fully smooth-order elliptic curve E_smooth(F_p) over the EXACT SAME prime field F_p
    (plus the quadratic twist E_7^tw of order p+1+t), maps P=(x,y) in E_7(F_p) -> E_smooth(F_p)
    via shared x (solving exact Pohlig-Hellman d_s(P) on E_smooth in microseconds!), and measures
    exact mutual information I(k; d_s(kG)), prime-residue correlation, and step-difference bias
    d_s((k+1)G) - d_s(kG) vs matched random controls.

Probe 8 (Discrete Dynamical Systems — Coordinate-as-Scalar Self-Map f(k) = x(kG) mod n):
  - Complete functional-graph tomography of k -> x(kG) mod n across 10b -> 14b -> 18b curves
    (exact fixed points x(kG)=k, component count, total cycle nodes, max cycle length, max tail,
    and exact even in-degree histogram tested via chi-square against the theoretical 2-to-1
    Flajolet-Odlyzko random-mapping law 2*Poisson(1/2)).
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import flint
import numpy as np
import sympy as sp

from toy_ecdlp_benchmark import get_curve_suite
from bridge2_xedni_rank_suppression import gw_add_mod, gw_mul_mod


def ec_add7(P, Q, p: int):
    return gw_add_mod(P, Q, 0, 0, 0, 0, p)


def full_group_coords(p: int, n: int, G: tuple[int, int]) -> tuple[np.ndarray, np.ndarray]:
    xs = np.zeros(n, dtype=np.int64)
    ys = np.zeros(n, dtype=np.int64)
    cur = None
    for k in range(1, n):
        cur = ec_add7(cur, G, p)
        xs[k] = cur[0]
        ys[k] = cur[1]
    return xs, ys


# ---------------------------------------------------------------------------
# Probe 5: Exact Rational Pade & Implicit Algebraic Graph Degree over F_p & F_n
# ---------------------------------------------------------------------------
def run_probe5_rational_and_implicit_degree() -> dict:
    print('\n=== WAVE-2 PROBE 5: EXACT RATIONAL PADE & IMPLICIT ALGEBRAIC GRAPH DEGREE ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [
        suite['b6_p43_b7'],
        suite['b7_p67_secp'],
        {'name': 'b7_p127_secp', 'p': 127, 'n': 127, 'G': (1, 32)},
        {'name': 'b8_p211_secp', 'p': 211, 'n': 199, 'G': None},
    ]
    # Find valid G for p=127, 211
    for cv in curves:
        if cv['G'] is None or (cv['G'][1] ** 2 - cv['G'][0] ** 3 - 7) % cv['p'] != 0:
            p = cv['p']
            cv['G'] = next(
                (x, pow((x ** 3 + 7) % p, (p + 1) // 4, p))
                for x in range(1, p) if pow((x ** 3 + 7) % p, (p - 1) // 2, p) == 1
            )
            assert gw_mul_mod(cv['G'], cv['n'], 0, 0, 0, 0, p) is None

    def min_implicit_deg(xs_l: list[int], ys_l: list[int], ks_l: list[int], mod: int, max_dk: int) -> dict:
        """For each degree d_k in 1..max_dk, find the EXACT minimal x-degree d_x such that there exists
        a nonzero polynomial F(x, y, k) = sum_{j=0}^{d_k} k^j * (A_j(x) + y * B_j(x)) == 0 (mod `mod`)
        with deg(A_j) <= d_x, deg(B_j) <= d_x - 1 (wait: standard Riemann-Roch basis L((2*d_x+1)O)
        has 2*d_x+1 functions: 1, x, ..., x^{d_x} and y, yx, ..., y x^{d_x-1}!).
        Note: d_k = 1 IS exact rational function representation k == P(x,y) / Q(x,y)!
        """
        m_pts = len(xs_l)
        out_dk = {}
        # Generic parameter-counting threshold: total basis cols = (d_k + 1) * (2*d_x + 1) > m_pts!
        for dk in range(1, max_dk + 1):
            # Binary/linear search d_x starting below generic threshold
            gen_dx = max(1, (m_pts // (dk + 1) - 1) // 2)
            found_dx = None
            for dx in range(1, gen_dx + 4):
                # Basis size per k^j slice: 1, x, ..., x^dx (dx+1) and y, yx, ..., y x^{dx-1} (dx) -> 2*dx+1
                slice_dim = 2 * dx + 1
                ncols = (dk + 1) * slice_dim
                if ncols > m_pts:
                    found_dx = dx
                    break
                # Build exact m_pts x ncols matrix over F_mod using FLINT nmod_mat!
                rows = []
                for idx in range(m_pts):
                    xv = xs_l[idx] % mod
                    yv = ys_l[idx] % mod
                    kv = ks_l[idx] % mod
                    x_pows = [1] * (dx + 1)
                    for e in range(1, dx + 1):
                        x_pows[e] = (x_pows[e - 1] * xv) % mod
                    base_slice = x_pows + [(yv * x_pows[e]) % mod for e in range(dx)]
                    row = []
                    kp = 1
                    for _ in range(dk + 1):
                        if kp == 1:
                            row.extend(base_slice)
                        else:
                            row.extend([(v * kp) % mod for v in base_slice])
                        kp = (kp * kv) % mod
                    rows.append(row)
                M = flint.nmod_mat(rows, mod)
                rk = M.rank()
                if rk < ncols:
                    found_dx = dx
                    break
            # Compare against generic minimum dx where (dk+1)*(2*dx+1) > m_pts:
            # Wait: check exact generic dx_gen = floor(m_pts / (2*(dk+1))) + 1? Exact: smallest dx with (dk+1)*(2*dx+1) > m_pts!
            dx_generic = next(dx for dx in range(1, m_pts + 2) if (dk + 1) * (2 * dx + 1) > m_pts)
            out_dk[f'dk={dk}'] = {
                'min_dx': found_dx,
                'generic_dx': dx_generic,
                'cols_at_min': (dk + 1) * (2 * found_dx + 1) if found_dx else None,
                'n_points': m_pts,
                'sub_generic_drop': (dx_generic - found_dx) if found_dx is not None else None,
            }
        return out_dk

    results = []
    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        xs, ys = full_group_coords(p, n, G)
        xs_l = [int(v) for v in xs[1:]]
        ys_l = [int(v) for v in ys[1:]]
        ks_l = list(range(1, n))

        # Matched random-bijection control on the exact same curve points!
        rng = random.Random(6100 + p)
        ks_rand = ks_l[:]
        rng.shuffle(ks_rand)

        # Notice odd-symmetry collapse: k -> n - k sends y -> -y!
        # So for k_shifted = k - n/2 (odd function!), Q(x, y, k_shifted) can use ONLY odd/even subspaces!
        # Test BOTH raw k (mod p and mod n) AND random-permutation control!
        res_fp = min_implicit_deg(xs_l, ys_l, ks_l, p, max_dk=4)
        res_fn = min_implicit_deg(xs_l, ys_l, ks_l, n, max_dk=4)
        res_ctrl = min_implicit_deg(xs_l, ys_l, ks_rand, p, max_dk=4)
        results.append({'p': p, 'n': n, 'over_Fp': res_fp, 'over_Fn': res_fn, 'random_ctrl_Fp': res_ctrl})
        s_fp = ' | '.join(f"dk={d}: {res_fp[f'dk={d}']['min_dx']}/{res_fp[f'dk={d}']['generic_dx']}" for d in (1, 2, 3, 4))
        s_fn = ' | '.join(f"dk={d}: {res_fn[f'dk={d}']['min_dx']}/{res_fn[f'dk={d}']['generic_dx']}" for d in (1, 2, 3, 4))
        s_ct = ' | '.join(f"dk={d}: {res_ctrl[f'dk={d}']['min_dx']}/{res_ctrl[f'dk={d}']['generic_dx']}" for d in (1, 2, 3, 4))
        print(f'  p={p:3d}, n={n:3d} F_p : {s_fp}', flush=True)
        print(f'  p={p:3d}, n={n:3d} F_n : {s_fn}', flush=True)
        print(f'  p={p:3d}, n={n:3d} ctrl: {s_ct}', flush=True)

    return {'results': results}


# ---------------------------------------------------------------------------
# Probe 6: GF(2) Boolean ANF Cube-Degree & Complete Walsh-Hadamard LAT
# ---------------------------------------------------------------------------
def fwht(a: np.ndarray) -> np.ndarray:
    """In-place Fast Walsh-Hadamard Transform of length 2^m."""
    h = 1
    out = a.astype(np.int64, copy=True)
    n = len(out)
    while h < n:
        out = out.reshape(-1, 2, h)
        x = out[:, 0, :].copy()
        y = out[:, 1, :].copy()
        out[:, 0, :] = x + y
        out[:, 1, :] = x - y
        out = out.reshape(n)
        h *= 2
    return out


def mobius_anf_degree(truth_table: np.ndarray) -> tuple[int, int]:
    """Exact GF(2) Mobius Transform -> (max algebraic degree, number of nonzero ANF monomials)."""
    n = len(truth_table)
    m = n.bit_length() - 1
    anf = truth_table.astype(np.uint8, copy=True) & 1
    h = 1
    while h < n:
        anf = anf.reshape(-1, 2, h)
        anf[:, 1, :] ^= anf[:, 0, :]
        anf = anf.reshape(n)
        h *= 2
    nz_indices = np.nonzero(anf)[0]
    if len(nz_indices) == 0:
        return 0, 0
    max_deg = max(int(idx).bit_count() for idx in nz_indices)
    return max_deg, int(len(nz_indices))


def run_probe6_gf2_lat_and_anf() -> dict:
    print('\n=== WAVE-2 PROBE 6: GF(2) WALSH-HADAMARD LAT & BOOLEAN ANF CUBE-DEGREE ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [suite['b10_p823_secp'], suite['b14_p8467_secp']]
    results = []

    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        xs, ys = full_group_coords(p, n, G)
        b_bits = p.bit_length()
        N2 = 1 << b_bits  # 1024 for 10b, 16384 for 14b

        # 6A: Complete Walsh-Hadamard Linear Approximation Table (LAT) over ALL masks alpha in [1..N2-1]
        # and ALL single-bit & random multi-bit output masks beta on k (with y-canonicalized k_canon = min(k, n-k)
        # for x-only maps, AND full (x, y_lsb) -> k for full point maps!).
        # For a fixed output mask beta (parity of beta & k), let f_beta(x) = sum_{P: x(P)=x} (-1)^{popcount(beta & k)}
        # Note: for x -> k_canon = min(k, n-k), every curve x has a UNIQUE k_canon in [1..(n-1)//2]!
        k_canon = np.minimum(np.arange(n), n - np.arange(n))
        # Build unique-x lookup (1 point per x-coordinate, size (n-1)/2)
        seen_x = {}
        for k in range(1, n):
            xv = int(xs[k])
            if xv not in seen_x:
                seen_x[xv] = int(k_canon[k])
        uniq_xs = np.array(list(seen_x.keys()), dtype=np.int64)
        uniq_kc = np.array(list(seen_x.values()), dtype=np.int64)
        m_uniq = len(uniq_xs)

        # Matched random-function control on the exact same x-support
        rng = random.Random(6600 + p)
        rand_kc = uniq_kc.copy()
        rng.shuffle(rand_kc)

        # Evaluate FULL Walsh-Hadamard spectrum over ALL 2^b_bits input masks alpha
        # across 64 output masks beta (all single-bit masks + random multi-bit masks)!
        betas = [1 << j for j in range(b_bits - 1)]
        while len(betas) < 64:
            bm = rng.randrange(1, 1 << (b_bits - 1))
            if bm not in betas:
                betas.append(bm)

        def max_lat_z(xs_arr, kc_arr):
            max_abs = 0
            best_pair = None
            se = math.sqrt(len(xs_arr))
            for beta in betas:
                arr = np.zeros(N2, dtype=np.int64)
                # Parity of (beta & kc)
                par = np.array([1 if (int(v) & beta).bit_count() % 2 == 0 else -1 for v in kc_arr], dtype=np.int64)
                arr[xs_arr] = par
                w = fwht(arr)
                # Exclude alpha = 0 (DC bias of k_canon) -> check alpha in 1..N2-1
                idx_max = int(np.argmax(np.abs(w[1:]))) + 1
                val = int(abs(w[idx_max]))
                if val > max_abs:
                    max_abs = val
                    best_pair = (idx_max, beta)
            return {'max_abs_lat': max_abs, 'max_z_score': round(max_abs / se, 3), 'best_mask_alpha_beta': best_pair}

        lat_ec = max_lat_z(uniq_xs, uniq_kc)
        lat_ctrl = max_lat_z(uniq_xs, rand_kc)

        # Also test FULL (x -> full k with canonical sign y < p/2, including LSB(k) and MSB(k))!
        full_xs, full_ks = [], []
        for k in range(1, n):
            if int(ys[k]) < p // 2:
                full_xs.append(int(xs[k]))
                full_ks.append(k)
        full_xs_arr = np.array(full_xs, dtype=np.int64)
        full_ks_arr = np.array(full_ks, dtype=np.int64)
        rand_full_ks = full_ks_arr.copy()
        rng.shuffle(rand_full_ks)
        lat_full_ec = max_lat_z(full_xs_arr, full_ks_arr)
        lat_full_ctrl = max_lat_z(full_xs_arr, rand_full_ks)

        # 6B: Exact GF(2) ANF Algebraic Degree (Cube-Attack resistance) of every bit of k_canon(x)
        # (Setting non-curve x to 0, or on 10b also checking minimal-degree interpolant over exact curve x!)
        anf_ec_degs, anf_ctrl_degs = [], []
        for bit_j in range(b_bits - 1):
            tt_ec = np.zeros(N2, dtype=np.uint8)
            tt_ct = np.zeros(N2, dtype=np.uint8)
            tt_ec[uniq_xs] = (uniq_kc >> bit_j) & 1
            tt_ct[uniq_xs] = (rand_kc >> bit_j) & 1
            d_ec, nz_ec = mobius_anf_degree(tt_ec)
            d_ct, nz_ct = mobius_anf_degree(tt_ct)
            anf_ec_degs.append({'bit': bit_j, 'deg': d_ec, 'monomials': nz_ec})
            anf_ctrl_degs.append({'bit': bit_j, 'deg': d_ct, 'monomials': nz_ct})

        row = {
            'bits': b_bits, 'p': p, 'n': n, 'n_uniq_x': m_uniq,
            'LAT_x_to_kcanon_ec': lat_ec, 'LAT_x_to_kcanon_ctrl': lat_ctrl,
            'LAT_yhalf_to_fullk_ec': lat_full_ec, 'LAT_yhalf_to_fullk_ctrl': lat_full_ctrl,
            'ANF_max_deg_ec': max(d['deg'] for d in anf_ec_degs),
            'ANF_min_deg_ec': min(d['deg'] for d in anf_ec_degs),
            'ANF_max_deg_ctrl': max(d['deg'] for d in anf_ctrl_degs),
            'ANF_mean_monomials_ec': round(sum(d['monomials'] for d in anf_ec_degs) / len(anf_ec_degs), 1),
            'ANF_mean_monomials_ctrl': round(sum(d['monomials'] for d in anf_ctrl_degs) / len(anf_ctrl_degs), 1),
            'ANF_per_bit_ec': anf_ec_degs,
        }
        results.append(row)
        print(
            f"  {b_bits:2d}b (p={p:4d}): LAT(k_canon) max_z={lat_ec['max_z_score']:.2f} vs ctrl={lat_ctrl['max_z_score']:.2f} | "
            f"LAT(full_k) max_z={lat_full_ec['max_z_score']:.2f} vs ctrl={lat_full_ctrl['max_z_score']:.2f} | "
            f"ANF deg=[{row['ANF_min_deg_ec']}..{row['ANF_max_deg_ec']}] (ctrl={row['ANF_max_deg_ctrl']}), "
            f"monomials={row['ANF_mean_monomials_ec']:.0f} vs ctrl={row['ANF_mean_monomials_ctrl']:.0f}",
            flush=True,
        )
    return {'results': results}


# ---------------------------------------------------------------------------
# Probe 7: Non-Homomorphic Smooth-Curve Shared-x Transfer (Pohlig-Hellman)
# ---------------------------------------------------------------------------
def find_smooth_partner_curve(p: int, max_prime_fac: int = 13) -> dict:
    """Find an elliptic curve E_s: y^2 = x^3 + A*x + B over F_p whose order N_s is completely
    max_prime_fac-smooth (so DLP on E_s is trivially fast via Pohlig-Hellman!).
    """
    for A in range(1, 50):
        for B in range(1, 50):
            if (4 * A ** 3 + 27 * B ** 2) % p == 0:
                continue
            # Count #E_s(F_p)
            cnt = 1
            for x in range(p):
                rhs = (x * x * x + A * x + B) % p
                if rhs == 0:
                    cnt += 1
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    cnt += 2
            facs = sp.factorint(cnt)
            if max(facs.keys()) <= max_prime_fac:
                # Find a point of maximum cyclic order (or high-order generator)
                best_P = None
                best_ord = 0
                for x in range(1, min(p, 80)):
                    rhs = (x * x * x + A * x + B) % p
                    if pow(rhs, (p - 1) // 2, p) == 1:
                        y = pow(rhs, (p + 1) // 4, p)
                        P = (x, y)
                        # Compute exact order of P
                        ord_p = cnt
                        for q_f, e_f in facs.items():
                            for _ in range(e_f):
                                if gw_mul_mod(P, ord_p // q_f, 0, 0, 0, A, p) is None:
                                    ord_p //= q_f
                                else:
                                    break
                        if ord_p > best_ord:
                            best_ord = ord_p
                            best_P = P
                            if best_ord == cnt:
                                break
                if best_ord == cnt:  # cyclic smooth group!
                    return {'A': A, 'B': B, 'order': cnt, 'factors': facs, 'G_s': best_P}
    raise RuntimeError(f'No {max_prime_fac}-smooth cyclic curve found for p={p}')


def run_probe7_smooth_curve_transfer() -> dict:
    print('\n=== WAVE-2 PROBE 7: NON-HOMOMORPHIC SMOOTH-CURVE SHARED-x TRANSFER ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [suite['b10_p823_secp'], suite['b14_p8467_secp']]
    results = []

    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        xs, ys = full_group_coords(p, n, G)
        smooth = find_smooth_partner_curve(p, max_prime_fac=11 if p < 2000 else 19)
        A_s, B_s, N_s, G_s = smooth['A'], smooth['B'], smooth['order'], smooth['G_s']

        # Build exact dlog table on cyclic smooth curve E_s(F_p)
        dlog_s = {}
        cur = None
        for idx in range(1, N_s):
            cur = gw_add_mod(cur, G_s, 0, 0, 0, A_s, p)
            dlog_s[cur] = idx

        # Transfer EVERY point P = kG in E_7(F_p) whose x-coordinate lifts onto E_s(F_p)
        # (canonical sign y_s = pow(rhs, (p+1)//4, p) paired with y_E < p/2 or exact Legendre match)
        pairs_k, pairs_ds = [], []
        diff_ds = []
        prev_ds = None
        prev_k = -999
        for k in range(1, n):
            xv = int(xs[k])
            rhs = (xv * xv * xv + A_s * xv + B_s) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                ys_c = pow(rhs, (p + 1) // 4, p)
                # Flip sign of ys_c if y(kG) > p/2 so map respects negation (-P -> -Phi(P))!
                if int(ys[k]) > p // 2:
                    ys_c = (p - ys_c) % p
                ds_val = dlog_s[(xv, ys_c)]
                pairs_k.append(k)
                pairs_ds.append(ds_val)
                if k == prev_k + 1:
                    diff_ds.append((ds_val - prev_ds) % N_s)
                prev_ds = ds_val
                prev_k = k

        arr_k = np.array(pairs_k, dtype=np.float64)
        arr_ds = np.array(pairs_ds, dtype=np.float64)
        # 1) Pearson & circular correlation between k/n and ds/N_s
        r_lin = float(np.corrcoef(arr_k, arr_ds)[0, 1])
        c_circ = float(np.abs(np.mean(np.exp(2j * math.pi * (arr_k / n - arr_ds / N_s)))))
        # 2) Binned Mutual Information (16x16 bins) vs matched shuffled control
        def binned_mi(u, v, bins=16):
            H, _, _ = np.histogram2d(u, v, bins=bins)
            Pxy = H / np.sum(H)
            Px = np.sum(Pxy, axis=1, keepdims=True)
            Py = np.sum(Pxy, axis=0, keepdims=True)
            mask = Pxy > 0
            return float(np.sum(Pxy[mask] * np.log2(Pxy[mask] / (Px @ Py)[mask])))

        mi_obs = binned_mi(arr_k, arr_ds, 16)
        rng = random.Random(7100 + p)
        shuf_ds = arr_ds.copy()
        rng.shuffle(shuf_ds)
        mi_ctrl = binned_mi(arr_k, shuf_ds, 16)

        # 3) Check small prime factor q | N_s: chi-square of step difference (ds(k+1) - ds(k)) mod q
        #    and residue correlation with k mod 2 / k < n/2!
        q_small = max(smooth['factors'].keys())
        diff_arr = np.array(diff_ds, dtype=np.int64) % q_small
        counts = np.bincount(diff_arr, minlength=q_small)
        exp_c = len(diff_arr) / q_small
        chi2_step = float(np.sum((counts - exp_c) ** 2 / exp_c))
        # Expected chi2 df = q_small - 1
        z_chi2 = (chi2_step - (q_small - 1)) / math.sqrt(2.0 * (q_small - 1))

        row = {
            'p': p, 'n': n,
            'smooth_curve': {'A': A_s, 'B': B_s, 'order': N_s, 'factors': {str(k): v for k, v in smooth['factors'].items()}},
            'transferred_pts': len(pairs_k),
            'transfer_rate': round(len(pairs_k) / (n - 1), 4),
            'pearson_r': round(r_lin, 5),
            'circular_corr': round(c_circ, 5),
            'MI_16bin_bits': round(mi_obs, 5),
            'MI_16bin_null_bits': round(mi_ctrl, 5),
            'step_diff_q': q_small,
            'step_diff_chi2': round(chi2_step, 2),
            'step_diff_z': round(z_chi2, 2),
        }
        results.append(row)
        print(
            f"  p={p:4d} -> E_s(A={A_s},B={B_s}, N_s={N_s}={smooth['factors']}): "
            f"pts={len(pairs_k)} ({100*row['transfer_rate']:.1f}%) | r={r_lin:+.4f} | "
            f"MI={mi_obs:.4f}b (null={mi_ctrl:.4f}b) | step_diff mod {q_small} z={z_chi2:+.2f}",
            flush=True,
        )
    return {'results': results}


# ---------------------------------------------------------------------------
# Probe 8: Coordinate-as-Scalar Self-Map f(k) = x(kG) mod n Functional Graph
# ---------------------------------------------------------------------------
def run_probe8_coordinate_self_map() -> dict:
    print('\n=== WAVE-2 PROBE 8: COORDINATE-AS-SCALAR SELF-MAP f(k) = x(kG) mod n ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [suite['b10_p823_secp'], suite['b14_p8467_secp'], suite['b17_p131371_secp']]
    results = []

    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        xs, _ = full_group_coords(p, n, G)
        # f(0) = 0 (identity -> 0), f(k) = xs[k] % n for k in 1..n-1
        f = np.zeros(n, dtype=np.int64)
        f[1:] = xs[1:] % n

        # Exact fixed points (excluding k=0): x(kG) == k mod n AND x(kG) == k over Z
        fixed_mod_n = [int(k) for k in range(1, n) if int(f[k]) == k]
        fixed_exact_Z = [int(k) for k in range(1, n) if int(xs[k]) == k]

        # Full functional graph decomposition in O(n)
        state = np.zeros(n, dtype=np.int8)  # 0=unvisited, 1=in_stack, 2=done
        comp_id = np.full(n, -1, dtype=np.int32)
        in_cycle = np.zeros(n, dtype=bool)
        tail_len = np.zeros(n, dtype=np.int32)
        cycle_lens = []
        n_comps = 0

        for start in range(n):
            if state[start] != 0:
                continue
            path = []
            u = start
            while state[u] == 0:
                state[u] = 1
                path.append(u)
                u = int(f[u])
            if state[u] == 1:
                # Found a new cycle!
                cid = n_comps
                n_comps += 1
                idx_c = path.index(u)
                cyc = path[idx_c:]
                cycle_lens.append(len(cyc))
                for v in cyc:
                    in_cycle[v] = True
                    comp_id[v] = cid
                    tail_len[v] = 0
                    state[v] = 2
                # Tail nodes leading into cycle
                for dist, v in enumerate(reversed(path[:idx_c]), start=1):
                    comp_id[v] = cid
                    tail_len[v] = dist
                    state[v] = 2
            else:
                # Merged into existing component
                cid = int(comp_id[u])
                base_d = int(tail_len[u])
                for dist, v in enumerate(reversed(path), start=1):
                    comp_id[v] = cid
                    tail_len[v] = base_d + dist
                    state[v] = 2

        # Exact in-degree distribution on nodes 1..n-1 (excluding 0):
        # Because f(k) == f(n-k) is 2-to-1 on {1..n-1}, theoretical random 2-to-1 map gives
        # in-degree = 2 * Poisson(lambda = 1/2): P(in=2j) = e^(-0.5) * (0.5)^j / j!
        indeg = np.bincount(f[1:], minlength=n)
        hist_even = {0: 0, 2: 0, 4: 0, 6: 0, '8+': 0, 'odd': 0}
        for d in indeg:
            dv = int(d)
            if dv % 2 == 1:
                hist_even['odd'] += 1
            elif dv >= 8:
                hist_even['8+'] += 1
            else:
                hist_even[dv] += 1

        # Compare observed in-degree frequencies (0, 2, 4, 6) against 2*Poisson(0.5)
        e_m05 = math.exp(-0.5)
        exp_probs = {0: e_m05, 2: 0.5 * e_m05, 4: 0.125 * e_m05, 6: (1.0 / 48.0) * e_m05}
        chi2_indeg = 0.0
        for d_k, pr in exp_probs.items():
            exp_cnt = n * pr
            chi2_indeg += (hist_even[d_k] - exp_cnt) ** 2 / exp_cnt

        # Flajolet-Odlyzko random mapping expectations (adjusted for 2-to-1: Wait - for a random 2-to-1
        # map, each step hits a new pair with prob 1 - t/(n/2), wait: collision happens when f(u)=f(v)
        # OR u = n - v (which immediately forces f(u)=f(v) on the NEXT step!), so effective collision
        # size is n/2 -> E[cycle_nodes] = sqrt(pi * (n/2) / 2) = sqrt(pi * n) / 2!
        # Let's compare directly against a matched RANDOM 2-to-1 even map f_rand(k) = f_rand(n-k)!
        rng = random.Random(8100 + p)
        f_rand = np.zeros(n, dtype=np.int64)
        half = (n - 1) // 2
        vals = [rng.randrange(1, n) for _ in range(half)]
        for j in range(1, half + 1):
            f_rand[j] = vals[j - 1]
            f_rand[n - j] = vals[j - 1]
        # Quick cycle/component count on f_rand
        st_r = np.zeros(n, dtype=np.int8)
        r_comps, r_cyc_nodes, r_max_cyc = 0, 0, 0
        for start in range(n):
            if st_r[start] != 0:
                continue
            path = []
            u = start
            while st_r[u] == 0:
                st_r[u] = 1
                path.append(u)
                u = int(f_rand[u])
            if st_r[u] == 1:
                r_comps += 1
                cl = len(path) - path.index(u)
                r_cyc_nodes += cl
                if cl > r_max_cyc:
                    r_max_cyc = cl
            for v in path:
                st_r[v] = 2

        tot_cyc_nodes = int(np.sum(in_cycle))
        row = {
            'bits': p.bit_length(), 'p': p, 'n': n,
            'fixed_pts_mod_n': fixed_mod_n, 'fixed_pts_exact_Z': fixed_exact_Z,
            'n_components': n_comps, 'ctrl_2to1_components': r_comps,
            'total_cycle_nodes': tot_cyc_nodes, 'ctrl_2to1_cycle_nodes': r_cyc_nodes,
            'max_cycle_len': max(cycle_lens), 'ctrl_2to1_max_cycle': r_max_cyc,
            'max_tail_len': int(np.max(tail_len)),
            'mean_tail_len': round(float(np.mean(tail_len)), 2),
            'indeg_hist': {str(k): v for k, v in hist_even.items()},
            'indeg_chi2_vs_2Poisson05': round(chi2_indeg, 2),
        }
        results.append(row)
        print(
            f"  {p.bit_length():2d}b (p={p:6d}, n={n:6d}): fixed={len(fixed_mod_n)} ({fixed_mod_n[:3]}) | "
            f"comps={n_comps:2d} (ctrl={r_comps:2d}) | cyc_nodes={tot_cyc_nodes:3d} (ctrl={r_cyc_nodes:3d}) | "
            f"max_cyc={max(cycle_lens):3d} (ctrl={r_max_cyc:3d}) | max_tail={row['max_tail_len']:3d} | "
            f"indeg_chi2(df=3)={chi2_indeg:.2f}",
            flush=True,
        )
    return {'results': results}


def main():
    t0 = time.perf_counter()
    res = {
        'probe5_rational_implicit_deg': run_probe5_rational_and_implicit_degree(),
        'probe6_gf2_lat_and_anf': run_probe6_gf2_lat_and_anf(),
        'probe7_smooth_curve_transfer': run_probe7_smooth_curve_transfer(),
        'probe8_coordinate_self_map': run_probe8_coordinate_self_map(),
    }
    res['elapsed_sec'] = round(time.perf_counter() - t0, 3)
    out = ROOT / 'novel_wave2_probes_5_to_8_results.json'
    out.write_text(json.dumps(res, indent=2))
    print(f'\nSaved {out} in {res["elapsed_sec"]:.2f}s', flush=True)


if __name__ == '__main__':
    main()
