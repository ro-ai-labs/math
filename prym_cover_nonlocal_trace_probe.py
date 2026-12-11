#!/usr/bin/env python3
"""Alpoge-Inspired Brand-New Non-Local Arithmetic Object on E_7(F_p):
The Prym-Curve Frobenius Trace k |-> t(A_{G, kG}) = -sum_{P in E_7(F_p)} chi_p(l_{G, kG}(P))
and the Cubic Kummer-Cover Prym Trace T_3(G, kG) = sum_{P in E_7(F_p)} chi_{p,3}(l_{G, kG}(P)).

Motivation:
  Every prior probe evaluated a LOCAL function of (x_R, y_R). Here we construct a GLOBAL,
  NON-LOCAL automorphic/Prym invariant of the branched cover C_{G, R}: w^2 = l_{G, R}(x, y) -> E_7
  (and the cubic cover w^3 = l_{G, R}(x, y) exploiting secp256k1's p = 1 mod 3!), where l_{G, R}
  is the exact chord through G and R = kG (divisor G + R + (-(G+R)) - 3O).
  On 256-bit secp256k1, the Prym elliptic curve A_{G, R} = Prym(C_{G,R}/E_7) is explicit and its
  Frobenius trace t(A_{G, R}) is computable in polynomial time via Schoof-Elkies-Atkin!

Tests on prime-order secp256k1-class curves (p = 43, 67, 211, 823, 2143):
  1. Exact Sato-Tate distribution & exact additive DFT spectrum in k (moments M2, M4, M6, max^2/n)
     of t(A_{G, kG}) and Re/Im(T_3(G, kG))!
  2. Exact correlation with k/n, MSB(k), LSB(k), k mod 3, and Legendre symbol chi_n(k)!
  3. Exact Berlekamp-Massey linear complexity L_BM(t(A_{G, kG}) mod p) and mod n (checking for
     any hidden low-order recurrence in the Prym trace sequence!).
  4. Exact verification of the symmetry t(A_{G, kG}) == t(A_{G, (-1-k)G}) and check for ANY
     unexpected collisions or algebraic structure in t(A_{G, kG})!
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import numpy as np
import sympy as sp

from holy_grail_pgl3_lll_cubic_xedni import ec_add7
from wall_breaker_crack1_msolve_and_factor_bases import find_e7_prime_order


def berlekamp_massey_mod(seq: list[int], mod: int) -> int:
    """Exact Berlekamp-Massey linear complexity over prime field F_mod."""
    C = [1]
    B = [1]
    L, m, b = 0, 1, 1
    for n_i, s_n in enumerate(seq):
        d = s_n % mod
        for i in range(1, L + 1):
            d = (d + C[i] * seq[n_i - i]) % mod
        if d == 0:
            m += 1
        else:
            T = list(C)
            coef = (d * pow(b, -1, mod)) % mod
            if len(C) < len(B) + m:
                C.extend([0] * (len(B) + m - len(C)))
            for i in range(len(B)):
                C[i + m] = (C[i + m] - coef * B[i]) % mod
            if 2 * L <= n_i:
                L = n_i + 1 - L
                B = T
                b = d
                m = 1
            else:
                m += 1
    return L


def analyze_prym_traces(p_start: int) -> dict:
    p, n, G = find_e7_prime_order(p_start)
    # Build full group k -> (x(kG), y(kG)) for k = 1..n-1
    xs = np.empty(n, dtype=np.int64)
    ys = np.empty(n, dtype=np.int64)
    xs[0] = ys[0] = 0
    cur = None
    for k in range(1, n):
        cur = ec_add7(cur, G, p)
        xs[k], ys[k] = cur[0], cur[1]

    # Precompute quadratic character chi_p and cubic character chi_{p,3} (cube root of unity omega_C)
    g = int(sp.primitive_root(p))
    chi2 = np.zeros(p, dtype=np.int64)
    chi3_idx = np.full(p, -1, dtype=np.int64)  # 0, 1, 2 for nonzero residues
    v = 1
    for j in range(p - 1):
        chi2[v] = 1 if (j % 2 == 0) else -1
        chi3_idx[v] = j % 3
        v = (v * g) % p
    w3 = np.array([1.0 + 0j, np.exp(2j * np.pi / 3), np.exp(4j * np.pi / 3)])

    # All affine points P in E_7(F_p)
    Px = xs[1:]
    Py = ys[1:]
    xG, yG = int(xs[1]), int(ys[1])
    dx_P = (Px - xG) % p
    dy_P = (Py - yG) % p

    # Compute exact Prym Frobenius trace t2[k] = -sum_P chi_p(l_{G, kG}(P)) and cubic trace t3[k]
    # Note: for k = 1 (R = G), tangent line has slope 3*xG^2 / (2*yG) mod p!
    # For k = n-1 (R = -G), vertical line x - xG!
    # For k = 2..n-2: chord l_{G, R}(x, y) = (y - yG) - lam*(x - xG) where lam = (yR - yG)/(xR - xG) mod p.
    # Normalize leading coeff to make l_{G, R} canonical (Wait: scaling l by a non-square flips the sign
    # of chi_p(l)! Using monic-in-y form (y - yG) - lam*(x - xG) fixes the canonical normalization at O:
    # near O, y ~ u^{-3}, so y - lam*x has leading term +1 * u^{-3} -> canonical quadratic twist!)
    t2 = np.zeros(n, dtype=np.int64)
    t3 = np.zeros(n, dtype=np.complex128)
    for k in range(1, n):
        if k == 1:
            lam = (3 * xG * xG * pow(2 * yG, -1, p)) % p
            vals = (dy_P - lam * dx_P) % p
        elif k == n - 1:
            # Vertical line x - xG (note: monic in x, 2 zeros at G, -G; keep separate)
            vals = dx_P
        else:
            xR, yR = int(xs[k]), int(ys[k])
            lam = ((yR - yG) * pow((xR - xG) % p, -1, p)) % p
            vals = (dy_P - lam * dx_P) % p
        t2[k] = -int(np.sum(chi2[vals]))
        # Cubic sum over nonzero vals
        nz = vals[vals != 0]
        t3[k] = np.sum(w3[chi3_idx[nz]])

    # Verify exact chord symmetry t2[k] == t2[(-1 - k) mod n] for k = 2..n-2!
    sym_ok = all(t2[k] == t2[(n - 1 - k) % n] for k in range(2, n - 1) if (n - 1 - k) % n not in (0, 1, n - 1))
    assert sym_ok, 'Chord symmetry failed!'

    # Check Sato-Tate normalized moments of u_k = t2[k] / (2*sqrt(p)) on k = 2..n-2:
    # Exact Sato-Tate moments of u in [-1, 1]: E[u^2] = 1/4 = 0.25, E[u^4] = 1/8 = 0.125, E[u^6] = 5/64 = 0.078125!
    u = t2[2 : n - 1].astype(np.float64) / (2.0 * math.sqrt(p))
    st_m2 = float(np.mean(u ** 2))
    st_m4 = float(np.mean(u ** 4))
    st_m6 = float(np.mean(u ** 6))
    st_max = float(np.max(np.abs(u)))

    # Complete additive DFT of t2[k] (k = 0..n-1, setting t2[0]=0) in k!
    # Normalize by variance so mean(|F|^2) = 1 (note symmetry k <-> -1-k makes F real up to linear phase -> Real Gaussian if chaotic, or SU(2) if algebraic!)
    seq_f = t2.astype(np.float64)
    seq_f = seq_f - np.mean(seq_f)
    F2 = np.fft.fft(seq_f)
    P2 = np.abs(F2[1:]) ** 2
    P2_norm = P2 / np.mean(P2)
    dft_m2 = float(np.mean(P2_norm))
    dft_m4 = float(np.mean(P2_norm ** 2))
    dft_m6 = float(np.mean(P2_norm ** 3))
    dft_max = float(np.max(P2_norm))

    # Same for cubic Prym trace Re(t3[k])!
    seq3 = np.real(t3) - np.mean(np.real(t3))
    F3 = np.fft.fft(seq3)
    P3 = np.abs(F3[1:]) ** 2
    P3_norm = P3 / np.mean(P3)
    dft3_m4 = float(np.mean(P3_norm ** 2))
    dft3_m6 = float(np.mean(P3_norm ** 3))
    dft3_max = float(np.max(P3_norm))

    # Correlations with scalar features of k (on k = 2..n-2):
    ks = np.arange(2, n - 1, dtype=np.float64)
    vals2 = t2[2 : n - 1].astype(np.float64)
    v2_c = vals2 - np.mean(vals2)
    v2_sd = np.std(vals2)

    def corr_z(feat):
        fc = feat - np.mean(feat)
        r = float(np.dot(v2_c, fc) / (len(fc) * v2_sd * np.std(fc)))
        return round(r * math.sqrt(len(fc)), 3)

    # Note symmetry t2[k] == t2[n-1-k] means ANY odd function around (n-1)/2 has exact 0 corr; check both!
    msb = (ks >= n / 2).astype(np.float64)
    lsb = (ks.astype(np.int64) % 2).astype(np.float64)
    mod3 = (ks.astype(np.int64) % 3 == 0).astype(np.float64)
    # Legendre symbol chi_n(k)
    chi_n = np.array([1.0 if pow(int(k), (n - 1) // 2, n) == 1 else -1.0 for k in ks])
    # Center distance |k - n/2| (EVEN under k <-> n-1-k!)
    dist_mid = np.abs(ks - (n - 1) / 2.0)

    # Berlekamp-Massey linear complexity of t2[1..n-1] mod p (and mod n) on small/medium primes!
    lbm_p = berlekamp_massey_mod([int(x) % p for x in t2[1:]], p) if n <= 1000 else None
    lbm_n = berlekamp_massey_mod([int(x) % n for x in t2[1:]], n) if n <= 1000 else None

    rec = {
        'p': p, 'n': n, 'sym_verified': sym_ok,
        'sato_tate': {'M2': round(st_m2, 4), 'M4': round(st_m4, 4), 'M6': round(st_m6, 4), 'max_u': round(st_max, 4)},
        'dft_t2': {'M2': round(dft_m2, 3), 'M4': round(dft_m4, 3), 'M6': round(dft_m6, 3), 'max_norm': round(dft_max, 2)},
        'dft_Re_t3': {'M4': round(dft3_m4, 3), 'M6': round(dft3_m6, 3), 'max_norm': round(dft3_max, 2)},
        'corr_z': {
            'dist_mid': corr_z(dist_mid), 'msb': corr_z(msb),
            'lsb': corr_z(lsb), 'k_mod3': corr_z(mod3), 'chi_n': corr_z(chi_n),
        },
        'L_BM_mod_p': lbm_p, 'L_BM_mod_n': lbm_n,
    }
    print(
        f"  p={p:4d} (n={n:4d}): ST(M2,M4,max)=({st_m2:.3f},{st_m4:.3f},{st_max:.3f}) [th .25,.125,1] | "
        f"DFT_t2(M4,M6,max)=({dft_m4:.2f},{dft_m6:.2f},{dft_max:.2f}) [RG=3,15 | CG=2,6] | "
        f"DFT_t3(M4,max)=({dft3_m4:.2f},{dft3_max:.2f}) | z(mid,lsb,mod3,chi_n)=({rec['corr_z']['dist_mid']:+.2f},{rec['corr_z']['lsb']:+.2f},{rec['corr_z']['k_mod3']:+.2f},{rec['corr_z']['chi_n']:+.2f}) | "
        f"L_BM=(p:{lbm_p}, n:{lbm_n})",
        flush=True,
    )
    return rec


def main():
    t0 = time.perf_counter()
    print('=== BRAND-NEW NON-LOCAL PRYM-CURVE FROBENIUS TRACE t(A_{G, kG}) & CUBIC COVER T_3(G, kG) ===', flush=True)
    results = [analyze_prym_traces(st) for st in (40, 65, 200, 820, 2140)]
    out = ROOT / 'prym_cover_nonlocal_trace_results.json'
    out.write_text(json.dumps({'results': results, 'elapsed_sec': round(time.perf_counter() - t0, 2)}, indent=2))
    print(f'\nSaved {out} ({time.perf_counter()-t0:.2f}s)', flush=True)


if __name__ == '__main__':
    main()
