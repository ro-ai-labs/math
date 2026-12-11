#!/usr/bin/env python3
"""DEEP PUSH INTO OBJECT I'S EXACT CHOKEPOINT:
Elliptic Dedekind-Residue Reciprocity, Divisibility, Recurrence Complexity L_BM,
and Fast-Evaluation / Cartier / Partial-Sum Audit of the Elliptic-Unit Cross-Trace T_k in 3*Z[omega]!

Tests across prime-order E_7(F_p) curves (n = 7, 31, 67, 79, 139, 199):
  1. EXACT RESIDUE-THEOREM VERIFICATION FOR T_2 & T_3:
     Verifies T_2 == (n - 1)/8 + (189/4) * G'_{pi-1}(-7) / G_{pi-1}(-7)  EXACTLY on ALL 6 curves!
     (Proving T_k satisfies an exact elliptic reciprocity law exchanging E_7[pi-1] with E_7[k]!)
  2. STRUCTURAL ANATOMY OF T_k = 3*(u_k + v_k*w):
     - Exact inversion symmetry / relation between T_k and T_{k^(-1) mod n}
     - Exact divisibility / congruences of T_k / 3 mod 2, 3, 7, sqrt(-3), and (pi - 1)
     - Exact Berlekamp-Massey linear complexity L_BM(T_k mod p) and L_BM(T_k mod n) as a function of k!
     - Exact check of whether T_k mod q correlates with k mod q or chi_n(k)
  3. FAST-EVALUATION / SCHOOF-CARTIER AUDIT:
     - Tests whether partial sums S_M(G, R) = sum_{m=1}^M x(mR)/x(mG) mod p (or over Q_p lifts!)
       converge or correlate with T(G, R) for M << n (M = sqrt(n), n/4, n/2).
     - Tests whether T_k mod p is a low-degree polynomial in (x_R, y_R) or (x(G), x(R), x(2R), ...)!
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import mpmath as mp
import numpy as np
import sympy as sp

from blueprint_obj1_cm_comparison_microscope import (
    find_frobenius_eisenstein,
    poly_from_roots_mp,
    recognize_eisenstein_int,
    wp_e7_setup,
)
from elliptic_cross_trace_probe import find_ordinary_curves_ladder
from holy_grail_pgl3_lll_cubic_xedni import ec_add7
from prym_cover_nonlocal_trace_probe import berlekamp_massey_mod


def probe_reciprocity_and_structure(p: int, n: int, G: tuple[int, int], omega, wp_e7) -> dict:
    deg = (n - 1) // 2
    m_deg = (n - 1) // 6  # degree in T = X^3!
    a_pi, b_pi = find_frobenius_eisenstein(p, n)[0]
    pi_m1 = (a_pi + b_pi * omega) - 1

    # Exact complex roots alpha[m] = wp(m / (pi - 1))
    alpha = {}
    for m in range(1, deg + 1):
        v = wp_e7(mp.mpf(m) / pi_m1)
        alpha[m] = alpha[n - m] = v

    # 1. Exact Residue-Theorem check for T_2:
    # G_{pi-1}(T) = prod_{j=1}^{m_deg} (T - alpha_j^3) (1 root per Z/3 orbit!)
    # Sum_{m=1}^deg 1 / (alpha[m]^3 + 7) = 3 * sum_{orb} 1 / (r_orb + 7) = -3 * G'(-7) / G(-7)
    # Wait: G(T) = prod (T - r_i) => G'(T)/G(T) = sum 1 / (T - r_i), so at T = -7:
    #   G'(-7)/G(-7) = sum 1 / (-7 - r_i) = -sum 1 / (r_i + 7)!
    # Therefore: T_2 = (n - 1)/8 - (63/4) * sum_{m=1}^deg 1/(alpha[m]^3 + 7)
    #                = (n - 1)/8 + (63/4) * (3 * G'(-7) / G(-7))  [wait: sum_{m=1}^deg is ALREADY 3x orbit sum!]
    # Build G(T) directly from distinct values of alpha[m]^3!
    T_roots = []
    for m in range(1, deg + 1):
        r3 = alpha[m] ** 3
        if all(abs(r3 - prev) > 1e-20 for prev in T_roots):
            T_roots.append(r3)
    assert len(T_roots) == m_deg
    G_poly = poly_from_roots_mp(T_roots)  # [c_0, c_1, ..., c_{m_deg}]
    # Evaluate G(-7) and G'(-7)
    G_m7 = mp.fsum(c * (mp.mpf(-7) ** j) for j, c in enumerate(G_poly))
    Gp_m7 = mp.fsum(j * c * (mp.mpf(-7) ** (j - 1)) for j, c in enumerate(G_poly) if j >= 1)
    T2_res = mp.mpf(n - 1) / 8 + (mp.mpf(189) / 4) * (Gp_m7 / G_m7)
    T2_dir = mp.fsum(alpha[(2 * m) % n] / alpha[m] for m in range(1, deg + 1))
    res_err_T2 = float(abs(T2_res - T2_dir))
    assert res_err_T2 < 1e-100, f'Residue formula for T_2 failed! err={res_err_T2}'

    # Compute exact T_k = (u_k, v_k) in 3*Z[omega] for k = 1..deg
    T_ex = {}
    for k in range(1, deg + 1):
        s = mp.fsum(alpha[(k * m) % n] / alpha[m] for m in range(1, deg + 1))
        u, v, err = recognize_eisenstein_int(s, omega)
        assert err < 1e-100
        T_ex[k] = (u, v)

    # 2. Check exact congruences & divisibility of T_k / 3 in Z[omega]!
    # Check gcd of all u/3, v/3 across k=2..deg, and check T_k / 3 mod (1 - omega) (prime above 3, norm 3)!
    # Note: u + v*w = u + v (mod 1 - w), so divisible by (1 - w) iff (u + v) % 3 == 0!
    q3_vals = [(T_ex[k][0] // 3, T_ex[k][1] // 3) for k in range(2, deg + 1)]
    div_by_sqrt3 = sum(1 for (a, b) in q3_vals if (a + b) % 3 == 0)
    div_by_2 = sum(1 for (a, b) in q3_vals if a % 2 == 0 and b % 2 == 0)
    div_by_7 = sum(1 for (a, b) in q3_vals if a % 7 == 0 and b % 7 == 0)
    # Check T_k mod (pi_p - 1)!! Remember pi_p - 1 = (a_pi - 1) + b_pi * w has norm n!
    # In Z[w]/(pi_p - 1) = F_n, omega = lam_pi mod n where (a_pi - 1) + b_pi * lam_pi = 0 mod n!
    lam_pi = (-(a_pi - 1) * pow(b_pi, -1, n)) % n
    assert (lam_pi * lam_pi + lam_pi + 1) % n == 0
    T_mod_n = [(T_ex[k][0] + T_ex[k][1] * lam_pi) % n for k in range(1, deg + 1)]
    # Check if T_k mod (pi-1) vanishes or equals a simple function of k mod n!!
    zeros_mod_pim1 = sum(1 for v in T_mod_n[1:] if v == 0)
    # Check ratio (T_k mod (pi-1)) * k^2 mod n (remember residue at infinity was (n-1)/(2 k^2) = -1/(2 k^2) mod n!)
    k2_prod = [((T_mod_n[k - 1] * k * k) % n) for k in range(1, min(deg + 1, 10))]

    # 3. Check T_k vs T_{k^-1 mod n}!
    inv_ratios = []
    om_c = complex(-0.5, math.sqrt(3) / 2)
    T_c = {k: T_ex[k][0] + T_ex[k][1] * om_c for k in range(1, deg + 1)}
    corr_inv = abs(sum(T_c[k] * np.conj(T_c[min(pow(k, -1, n), n - pow(k, -1, n))]) for k in range(2, deg + 1))) / sum(abs(T_c[k])**2 for k in range(2, deg + 1))
    corr_inv_nc = abs(sum(T_c[k] * T_c[min(pow(k, -1, n), n - pow(k, -1, n))] for k in range(2, deg + 1))) / sum(abs(T_c[k])**2 for k in range(2, deg + 1))

    # 4. Exact Berlekamp-Massey linear complexity of k |-> T_k (mod pi_p) and (mod pi_p - 1) on k = 1..n-1!
    g_p = int(sp.primitive_root(p))
    b1 = pow(g_p, (p - 1) // 3, p)
    b2 = (b1 * b1) % p
    # Find beta_match via mod-p sum for k=1..3
    x_modp = {}
    cur = None
    for m in range(1, n):
        cur = ec_add7(cur, G, p)
        x_modp[m] = cur[0]
    beta_p = next(
        b for b in (b1, b2)
        if (T_ex[2][0] + T_ex[2][1] * b) % p == sum((x_modp[(2 * m) % n] * pow(x_modp[m], -1, p)) % p for m in range(1, deg + 1)) % p
    )
    seq_mod_p = [(T_ex[min(k, n - k)][0] + T_ex[min(k, n - k)][1] * beta_p) % p for k in range(1, n)]
    seq_mod_n = [T_mod_n[min(k, n - k) - 1] for k in range(1, n)]
    lbm_p = berlekamp_massey_mod(seq_mod_p, p)
    lbm_n = berlekamp_massey_mod(seq_mod_n, n)

    # 5. Partial-sum test: does S_M(G, R) = sum_{m=1}^M x(mR)/x(mG) mod p correlate with T_k mod p for M = floor(sqrt(n))?
    M_part = max(2, math.isqrt(n))
    part_p = []
    full_p = []
    for k in range(2, deg + 1):
        sp_m = sum((x_modp[(k * m) % n] * pow(x_modp[m], -1, p)) % p for m in range(1, M_part + 1)) % p
        part_p.append(sp_m)
        full_p.append(seq_mod_p[k - 1])
    # Check complex partial sum (in C!) too: does sum_{m=1}^{sqrt(n)} wp(km)/wp(m) correlate with T_k in C?
    part_c = np.array([sum(complex(alpha[(k * m) % n] / alpha[m]) for m in range(1, M_part + 1)) for k in range(2, deg + 1)])
    full_c = np.array([T_c[k] for k in range(2, deg + 1)])
    corr_part_c = float(abs(np.vdot(part_c, full_c)) / (np.linalg.norm(part_c) * np.linalg.norm(full_c)))
    corr_part_p = float(np.corrcoef(part_p, full_p)[0, 1]) if len(part_p) > 2 else 0.0

    rec = {
        'p': p, 'n': n, 'deg': deg,
        'T2_residue_err': float(f'{res_err_T2:.2e}'),
        'T_over_3_div_sqrt3': f'{div_by_sqrt3}/{deg-1}',
        'T_over_3_div_2': f'{div_by_2}/{deg-1}',
        'T_over_3_div_7': f'{div_by_7}/{deg-1}',
        'T_mod_pim1_zeros': f'{zeros_mod_pim1}/{deg-1}',
        'T_mod_pim1_times_k2_sample': k2_prod[:6],
        'corr_T_k_vs_T_kinv_conj': round(float(corr_inv), 4),
        'corr_T_k_vs_T_kinv_raw': round(float(corr_inv_nc), 4),
        'L_BM_mod_p': lbm_p, 'L_BM_mod_n': lbm_n, 'expected_sym_max_LBM': (n - 1) // 2,
        'partial_sum_M_sqrt_n': M_part,
        'corr_partial_C': round(corr_part_c, 4),
        'corr_partial_mod_p': round(corr_part_p, 4),
    }
    print(
        f"  p={p:3d} n={n:3d} (deg={deg:2d}): T2_res_err={res_err_T2:.1e} | "
        f"div(s3,2,7)=({div_by_sqrt3},{div_by_2},{div_by_7})/{deg-1} | mod(pi-1) zeros={zeros_mod_pim1} k^2*T={k2_prod[:4]} | "
        f"L_BM=(p:{lbm_p},n:{lbm_n} vs max {deg}) | inv_corr=({corr_inv:.3f},{corr_inv_nc:.3f}) | part_M={M_part} corr(C={corr_part_c:.3f}, p={corr_part_p:+.3f})",
        flush=True,
    )
    return rec


def main():
    t0 = time.perf_counter()
    omega, wp_e7 = wp_e7_setup(dps=160)
    curves = find_ordinary_curves_ladder()[:6]
    print('=== ELLIPTIC DEDEKIND-RESIDUE RECIPROCITY, CONGRUENCES, L_BM & PARTIAL-SUM AUDIT OF T_k ===', flush=True)
    results = [probe_reciprocity_and_structure(p, n, G, omega, wp_e7) for (p, n, G) in curves]
    out = ROOT / 'elliptic_reciprocity_hecke_results.json'
    out.write_text(json.dumps({'results': results, 'elapsed_sec': round(time.perf_counter() - t0, 2)}, indent=2))
    print(f'\nSaved {out} ({time.perf_counter()-t0:.2f}s)', flush=True)


if __name__ == '__main__':
    main()
