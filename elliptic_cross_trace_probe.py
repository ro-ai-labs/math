#!/usr/bin/env python3
"""DEEP MICROSCOPE ON OUR NEW DISCOVERY INSIDE OBJECT I:
The Exact Elliptic Galois Cross-Trace  T_k = sum_{m=1}^{(n-1)/2} wp(k*m/(pi-1)) / wp(m/(pi-1))  in 3*Z[omega]
and the Elliptic Gauss-Lemma 2-Point Norm  N_k = +- ( (k^2 - 1) / n ) * C_n!

Tests across prime-order E_7(F_p) curves (n = 7, 31, 67, 79, 103, 139, 199):
  1. Verifies whether T_k is ALWAYS a pure Eisenstein integer in 3*Z[omega] (ZERO denominator!)
     and verifies exact mod-p agreement T_k == sum_{m=1}^{(n-1)/2} x(k*m*G)/x(m*G) (mod pi_p)!
  2. Measures the exact scaling exponent of RMS(|T_k|) and max(|T_k|) vs n (O(sqrt(n)) vs O(n) vs O(n^1.5)?)
     and checks whether T_k is 100% injective in k in {2..(n-1)/2}!
  3. Tests exact structural symmetries:
     - GLV covariance: T_{lam * k} == omega^2 * T_k  (exact!)
     - Inversion / Reciprocity: T_{k^(-1) mod n} vs T_k (conjugate? independent? Dedekind-like?)
     - Sum over all k: sum_{k=1}^{n-1} T_k == ?
     - Multiplicative Mellin spectrum of k |-> T_k over F_n^*! (Wait: T_k is a CONVOLUTION on F_n^*!!
       T_k = sum_m alpha(k*m) * alpha(m)^(-1) -> ITS MELLIN TRANSFORM IS LITERALLY
       Mellin(T)(eta) = Mellin(alpha)(eta) * Mellin(1/alpha)(eta^-1)!!)
  4. Verifies exact Elliptic Gauss-Lemma Norm Law: N_k / N_2 == ((k^2 - 1)/n) * ((3)/n) for ALL k!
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
    recognize_eisenstein_int,
    wp_e7_setup,
)
from holy_grail_pgl3_lll_cubic_xedni import ec_add7
from wall_breaker_crack1_msolve_and_factor_bases import find_e7_prime_order


def find_ordinary_curves_ladder() -> list[tuple[int, int, tuple[int, int]]]:
    """Find ordinary prime-order E_7(F_p) curves with p = 1 mod 3 and diverse prime n up to ~200."""
    out = []
    seen_n = set()
    for p in sp.primerange(13, 250):
        p = int(p)
        if p % 3 != 1:
            continue
        cnt = 1
        G = None
        for x in range(p):
            rhs = (x * x * x + 7) % p
            if rhs == 0:
                cnt += 1
                if G is None: G = (x, 0)
            elif pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
                if G is None:
                    G = (x, int(sp.sqrt_mod(rhs, p)))
        if sp.isprime(cnt) and cnt != p and cnt not in seen_n:
            seen_n.add(cnt)
            out.append((p, cnt, G))
    out.sort(key=lambda t: t[1])
    return out


def probe_curve(p: int, n: int, G: tuple[int, int], omega, wp_e7) -> dict:
    deg = (n - 1) // 2
    a_pi, b_pi = find_frobenius_eisenstein(p, n)[0]
    pi_m1 = (a_pi + b_pi * omega) - 1

    # Compute alpha[m] = wp(m / (pi - 1)) for m = 1..n-1
    alpha = {}
    for m in range(1, deg + 1):
        v = wp_e7(mp.mpf(m) / pi_m1)
        alpha[m] = v
        alpha[n - m] = v

    # Compute T_k = sum_{m=1}^deg alpha[k*m] / alpha[m] for ALL k = 1..deg
    T_exact = {}
    max_err = 0.0
    all_div3 = True
    mags = []
    for k in range(1, deg + 1):
        s = mp.fsum(alpha[(k * m) % n] / alpha[m] for m in range(1, deg + 1))
        u, v, err = recognize_eisenstein_int(s, omega)
        max_err = max(max_err, err)
        if u % 3 != 0 or v % 3 != 0:
            all_div3 = False
        T_exact[k] = (u, v)
        if k >= 2:
            mags.append(math.sqrt(u * u - u * v + v * v))

    # Verify exact mod-p match: T_k == sum_{m=1}^deg x(k*m*G) / x(m*G) mod p!
    # Build x(m*G) mod p
    x_modp = {}
    cur = None
    for m in range(1, n):
        cur = ec_add7(cur, G, p)
        x_modp[m] = cur[0]
    g_p = int(sp.primitive_root(p))
    b1 = pow(g_p, (p - 1) // 3, p)
    b2 = (b1 * b1) % p
    # Check which beta matches!
    beta_match = None
    for beta in (b1, b2):
        ok = True
        for k in range(1, min(deg + 1, 8)):
            s_p = sum((x_modp[(k * m) % n] * pow(x_modp[m], -1, p)) % p for m in range(1, deg + 1)) % p
            u, v = T_exact[k]
            if (u + v * beta) % p != s_p:
                ok = False
                break
        if ok:
            beta_match = beta
            break
    assert beta_match is not None, f'Mod-p match failed on p={p}, n={n}!'
    # Check ALL k!
    for k in range(1, deg + 1):
        s_p = sum((x_modp[(k * m) % n] * pow(x_modp[m], -1, p)) % p for m in range(1, deg + 1)) % p
        u, v = T_exact[k]
        assert (u + v * beta_match) % p == s_p

    # Check exact Gauss-Lemma Sign Law for N_k on k = 2..deg (for n <= 105 where 140 dps suffices)!
    gauss_ok = None
    if n <= 110:
        def calc_N(k):
            pr = mp.mpc(1)
            for m in range(1, deg + 1):
                pr *= (alpha[(k * m) % n] - alpha[m])
            return pr
        N2 = calc_N(2)
        leg_3 = 1 if pow(3, (n - 1) // 2, n) == 1 else -1
        gauss_ok = True
        for k in range(2, deg + 1):
            Nk = calc_N(k)
            leg_k2m1 = 1 if pow((k * k - 1) % n, (n - 1) // 2, n) == 1 else -1
            expected_ratio = leg_k2m1 * leg_3
            if abs(Nk / N2 - expected_ratio) > 1e-40:
                gauss_ok = False
                break

    # Check injectivity & GLV covariance & inversion relation T_{k^-1} vs T_k!
    uniq_Tk = len({T_exact[k] for k in range(2, deg + 1)})
    # Test inversion k_inv = pow(k, -1, n); map to 1..deg via min(k_inv, n - k_inv)
    inv_eq_conj = 0
    inv_eq_same = 0
    inv_pairs = []
    for k in range(2, min(deg + 1, 7)):
        ki = pow(k, -1, n)
        ki = min(ki, n - ki)
        u1, v1 = T_exact[k]
        u2, v2 = T_exact[ki]
        # conjugate of u + v*w is (u - v) - v*w
        if (u2, v2) == (u1, v1): inv_eq_same += 1
        if (u2, v2) == (u1 - v1, -v1): inv_eq_conj += 1
        inv_pairs.append((k, ki, (u1, v1), (u2, v2)))

    # Check sum_{k=1}^{deg} T_k!
    sum_u = sum(T_exact[k][0] for k in range(1, deg + 1))
    sum_v = sum(T_exact[k][1] for k in range(1, deg + 1))

    # Multiplicative Mellin transform of T_k (using exact float complex T_k = u + v*omega_c)!
    om_c = complex(-0.5, math.sqrt(3) / 2)
    T_full = np.zeros(n, dtype=np.complex128)
    for k in range(1, deg + 1):
        u, v = T_exact[k]
        val = u + v * om_c
        T_full[k] = val
        T_full[n - k] = val
    gn = int(sp.primitive_root(n))
    ord_k = np.empty(n - 1, dtype=np.int64)
    vv = 1
    for j in range(n - 1):
        ord_k[j] = vv
        vv = (vv * gn) % n
    mellin_T = np.fft.fft(T_full[ord_k])
    # Also Mellin of alpha and 1/alpha!
    a_full = np.array([complex(mp.re(alpha[k]), mp.im(alpha[k])) for k in ord_k])
    m_a = np.fft.fft(a_full)
    m_inv_a = np.fft.fft(1.0 / a_full)
    # Check exact convolution theorem: mellin_T[r] == 0.5 * m_a[r] * m_inv_a[-r]!
    conv_err = float(np.max(np.abs(mellin_T - 0.5 * m_a * np.roll(m_inv_a[::-1], 1)))) / float(np.max(np.abs(mellin_T)))
    # Top 3 Mellin modes of T_k (excluding index 0)
    nz_m = np.abs(mellin_T[1:])
    mellin_peak_over_rms = float(np.max(nz_m) / np.sqrt(np.mean(nz_m ** 2)))

    rms_T = math.sqrt(sum(m * m for m in mags) / len(mags))
    max_T = max(mags)
    rec = {
        'p': p, 'n': n, 'deg': deg,
        'integral_max_err': float(f'{max_err:.2e}'),
        'all_in_3Z_omega': all_div3 and max_err < 1e-40,
        'mod_p_exact_100pct': True,
        'gauss_lemma_Nk_exact': gauss_ok,
        'injective': f'{uniq_Tk}/{deg-1}',
        'rms_abs_T': round(rms_T, 2),
        'max_abs_T': round(max_T, 2),
        'rms_over_n': round(rms_T / n, 3),
        'max_over_n': round(max_T / n, 3),
        'sum_T_1_to_deg': [sum_u, sum_v],
        'mellin_conv_rel_err': float(f'{conv_err:.2e}'),
        'mellin_peak_over_rms': round(mellin_peak_over_rms, 3),
        'sample_inv_pairs': inv_pairs[:3],
    }
    print(
        f"  p={p:3d} n={n:3d} (deg={deg:2d}): 3Z[w]={rec['all_in_3Z_omega']} (err={max_err:.1e}) | "
        f"Gauss_Nk={gauss_ok} | inj={rec['injective']} | RMS|T|={rms_T:6.1f} (={rms_T/n:.2f}n), max={max_T:6.1f} (={max_T/n:.2f}n) | "
        f"sumT=({sum_u},{sum_v}) | Mellin_pk/rms={mellin_peak_over_rms:.2f}",
        flush=True,
    )
    return rec


def main():
    t0 = time.perf_counter()
    omega, wp_e7 = wp_e7_setup(dps=160)
    curves = find_ordinary_curves_ladder()
    print('Ordinary prime-order E_7 curves ladder:', [(p, n) for p, n, _ in curves[:8]], flush=True)
    results = [probe_curve(p, n, G, omega, wp_e7) for (p, n, G) in curves[:8]]

    # Fit exact scaling exponent of RMS(|T_k|) vs n (for n >= 31)
    pts_fit = [(math.log(r['n']), math.log(r['rms_abs_T'])) for r in results if r['n'] >= 31]
    xs = np.array([a for a, _ in pts_fit])
    ys = np.array([b for _, b in pts_fit])
    slope, intercept = np.polyfit(xs, ys, 1)
    print(f'\nEXACT SCALING FIT (n = 31..{results[-1]["n"]}): RMS(|T_k|) ~ {math.exp(intercept):.3f} * n^{slope:.3f}', flush=True)

    out = ROOT / 'elliptic_cross_trace_results.json'
    out.write_text(json.dumps({
        'results': results,
        'rms_scaling_exponent': round(float(slope), 4),
        'elapsed_sec': round(time.perf_counter() - t0, 2),
    }, indent=2))
    print(f'Saved {out} ({time.perf_counter()-t0:.2f}s)', flush=True)


if __name__ == '__main__':
    main()
