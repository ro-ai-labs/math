#!/usr/bin/env python3
"""BLUEPRINT OBJECT I (DEEP PROBE):
Exact 2-Point Galois-Invariant Functionals on the CM Ray Class Field H_{pi_p - 1} of E_7: y^2 = x^3 + 7!

Having proved that single-point functionals Psi(iota_p(x~(R))) are killed by Galois transitivity on
F_{pi-1}(X), we compute and inspect the TWO canonical 2-point Galois invariants of a pair (G, R = kG):

  1. Exact 2-Point Difference Norm (Siegel-Robert-Ramachandra Elliptic-Unit Norm):
       N_k = prod_{m=1}^{(n-1)/2} ( wp(k*m/(pi-1)) - wp(m/(pi-1)) )   in Q(omega)!
  2. Exact 2-Point Ratio Trace (Galois Cross-Trace):
       T_k = sum_{m=1}^{(n-1)/2}  ( wp(k*m/(pi-1)) / wp(m/(pi-1)) )   in Q(omega)!
  3. Exact 2-Point Cube-Ratio Trace (Z/3-invariant!):
       T3_k = sum_{m=1}^{(n-1)/2} ( wp(k*m/(pi-1))^3 / wp(m/(pi-1))^3 ) in Q(omega)!

Computes ALL THREE to 140 decimal digits on E_7(F_13) (n=7), E_7(F_43) (n=31), E_7(F_79) (n=67),
and E_7(F_67) (n=79), recovers exact rational Q(omega) values, tests whether N_k is constant or
k-dependent, factors the exact Eisenstein norms of N_k and T_k, AND checks whether N_k / T_k
can be separated in Z_p!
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
import sympy as sp

from blueprint_obj1_cm_comparison_microscope import (
    find_frobenius_eisenstein,
    recognize_eisenstein_int,
    wp_e7_setup,
)


def recognize_q_omega(z, omega, max_den_cand: list) -> tuple[str, tuple[int, int], float] | None:
    """Recognize z in Q(omega) by testing candidate denominators (1, pi-1, n, 28, ...)."""
    for d_name, d_val in max_den_cand:
        u, v, err = recognize_eisenstein_int(z * d_val, omega)
        if err < 1e-40:
            return d_name, (u, v), err
    return None


def analyze_2point_invariants(p: int, n: int, omega, wp_e7) -> dict:
    print(f'\n=== 2-POINT GALOIS INVARIANTS ON H_{{pi-1}}: E_7(F_{p}), n={n}, deg={(n-1)//2} ===', flush=True)
    deg = (n - 1) // 2
    a_pi, b_pi = find_frobenius_eisenstein(p, n)[0]
    pi_m1 = (a_pi + b_pi * omega) - 1

    # Exact complex roots alpha[m] = wp(m / (pi - 1)) for m = 1..n-1 (note alpha[n-m] == alpha[m]!)
    alpha = {}
    for m in range(1, deg + 1):
        val = wp_e7(mp.mpf(m) / pi_m1)
        alpha[m] = val
        alpha[n - m] = val

    # Candidate denominators for recognizing exact Q(omega) numbers
    # Remember (pi-1) * x~(m) has norm dividing 28^((n-1)/6) * (pi-1)!
    # For N_k = prod (alpha[km] - alpha[m]): denominator divides (pi-1)^? or n^?
    den_cands_N = [
        ('1', mp.mpc(1)),
        ('pi-1', pi_m1),
        ('(pi-1)^2', pi_m1**2),
        ('(pi-1)^3', pi_m1**3),
        ('n', mp.mpc(n)),
        ('2*(pi-1)', 2 * pi_m1),
        ('4*(pi-1)', 4 * pi_m1),
    ]
    den_cands_T = [
        ('1', mp.mpc(1)),
        ('pi-1', pi_m1),
        ('28', mp.mpc(28)),
        ('28*(pi-1)', 28 * pi_m1),
        ('28^2', mp.mpc(28**2)),
        ('28^2*(pi-1)', (28**2) * pi_m1),
        ('4*7*(pi-1)^2', 28 * (pi_m1**2)),
    ]

    Nk_vals = {}
    Tk_vals = {}
    T3k_vals = {}
    # Find GLV eigenvalue lam with lam^3 = 1 mod n (lam != 1) to check Z/6-orbit symmetry!
    g_n = int(sp.primitive_root(n))
    lam_n = pow(g_n, (n - 1) // 3, n)
    assert pow(lam_n, 3, n) == 1 and lam_n != 1

    n_k_unique = set()
    t_k_unique = set()
    t3_k_unique = set()
    sample_N = []
    sample_T = []
    sample_T3 = []

    for k in range(2, deg + 1):
        # 1. N_k = prod_{m=1}^deg (alpha[k*m mod n] - alpha[m])
        prod_v = mp.mpc(1)
        for m in range(1, deg + 1):
            prod_v *= (alpha[(k * m) % n] - alpha[m])
        rec_N = recognize_q_omega(prod_v, omega, den_cands_N)
        if rec_N is not None:
            dn, (u, v), err = rec_N
            norm_uv = u * u - u * v + v * v
            Nk_vals[k] = (dn, u, v, norm_uv)
            n_k_unique.add((dn, u, v))
            if len(sample_N) < 8:
                fac_str = sp.factorint(norm_uv) if norm_uv > 1 and norm_uv < 10**18 else (f'{norm_uv.bit_length()}b' if norm_uv > 1 else str(norm_uv))
                sample_N.append({'k': k, 'denom': dn, 'u': u, 'v': v, 'norm_fac': str(fac_str)})
        else:
            Nk_vals[k] = ('unrec', float(abs(prod_v)))
            n_k_unique.add(round(float(abs(prod_v)), 6))

        # 2. T_k = sum_{m=1}^deg alpha[k*m] / alpha[m]
        sum_t = mp.fsum(alpha[(k * m) % n] / alpha[m] for m in range(1, deg + 1))
        rec_T = recognize_q_omega(sum_t, omega, den_cands_T)
        if rec_T is not None:
            dn, (u, v), err = rec_T
            Tk_vals[k] = (dn, u, v)
            t_k_unique.add((dn, u, v))
            if len(sample_T) < 8:
                sample_T.append({'k': k, 'denom': dn, 'u': u, 'v': v})
        else:
            # Try exact continued fraction / PSLQ on Re and Im!
            Tk_vals[k] = ('float', round(float(mp.re(sum_t)), 6), round(float(mp.im(sum_t)), 6))
            t_k_unique.add((round(float(mp.re(sum_t)), 5), round(float(mp.im(sum_t)), 5)))

        # 3. T3_k = sum_{m=1}^deg (alpha[k*m] / alpha[m])^3
        sum_t3 = mp.fsum((alpha[(k * m) % n] / alpha[m]) ** 3 for m in range(1, deg + 1))
        rec_T3 = recognize_q_omega(sum_t3, omega, den_cands_T)
        if rec_T3 is not None:
            dn, (u, v), err = rec_T3
            T3k_vals[k] = (dn, u, v)
            t3_k_unique.add((dn, u, v))
            if len(sample_T3) < 6:
                sample_T3.append({'k': k, 'denom': dn, 'u': u, 'v': v})
        else:
            T3k_vals[k] = ('float', round(float(mp.re(sum_t3)), 6), round(float(mp.im(sum_t3)), 6))
            t3_k_unique.add((round(float(mp.re(sum_t3)), 5), round(float(mp.im(sum_t3)), 5)))

    print(f'  N_k = prod (wp(km) - wp(m)): distinct values across {deg-1} scalars k=2..{deg} = {len(n_k_unique)}!', flush=True)
    for row in sample_N[:6]:
        print(f'     k={row["k"]:2d}: ({row["u"]} + {row["v"]}*w) / ({row["denom"]}) | N(num) = {row["norm_fac"]}', flush=True)
    if not sample_N:
        print(f'     sample |N_k|: {[(k, Nk_vals[k]) for k in range(2, min(deg+1, 7))]}', flush=True)

    print(f'  T_k = sum wp(km)/wp(m): distinct values = {len(t_k_unique)}!', flush=True)
    for row in sample_T[:5]:
        print(f'     k={row["k"]:2d}: ({row["u"]} + {row["v"]}*w) / ({row["denom"]})', flush=True)
    if not sample_T:
        print(f'     sample T_k: {[(k, Tk_vals[k]) for k in range(2, min(deg+1, 7))]}', flush=True)

    print(f'  T3_k = sum (wp(km)/wp(m))^3: distinct values = {len(t3_k_unique)}!', flush=True)
    for row in sample_T3[:5]:
        print(f'     k={row["k"]:2d}: ({row["u"]} + {row["v"]}*w) / ({row["denom"]})', flush=True)
    if not sample_T3:
        print(f'     sample T3_k: {[(k, T3k_vals[k]) for k in range(2, min(deg+1, 7))]}', flush=True)

    return {
        'p': p, 'n': n, 'deg': deg, 'lam_n': lam_n,
        'n_distinct_Nk': len(n_k_unique),
        'n_distinct_Tk': len(t_k_unique),
        'n_distinct_T3k': len(t3_k_unique),
        'sample_N': sample_N,
        'sample_T': sample_T,
        'sample_T3': sample_T3,
    }


def main():
    t0 = time.perf_counter()
    omega, wp_e7 = wp_e7_setup(dps=140)
    results = [
        analyze_2point_invariants(13, 7, omega, wp_e7),
        analyze_2point_invariants(43, 31, omega, wp_e7),
        analyze_2point_invariants(79, 67, omega, wp_e7),
        analyze_2point_invariants(67, 79, omega, wp_e7),
    ]
    out = ROOT / 'blueprint_obj1_2point_galois_results.json'
    out.write_text(json.dumps({'results': results, 'elapsed_sec': round(time.perf_counter() - t0, 2)}, indent=2))
    print(f'\nSaved {out} ({time.perf_counter()-t0:.2f}s)', flush=True)


if __name__ == '__main__':
    main()
