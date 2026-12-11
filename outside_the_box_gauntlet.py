#!/usr/bin/env python3
"""Outside-the-Box ECDLP Gauntlet: testing 6 unconventional cross-domain hypotheses
on synthetic secp256k1-like prime-field curves (y^2 = x^3 + 7, p = 7 mod 12, prime n).

Experiments:
  1. Coppersmith-Semaev S3 LLL Attack: bivariate LLL small-root recovery of (x1, x2) < p^alpha
     for P1 + P2 = R via S3(e1, e2, xR) = 0 mod p using FLINT fmpz_mat.lll + resultant factoring.
  2. Quantum-Analog Spectral Tomography: complete group-wide DFT / cross-torus exponential sums
     of x(kG), y(kG), LSB(x), and Legendre(x) over Z/nZ vs random permutations.
  3. Differentiable Trig-Torus Energy Landscape: FDC and Simulated Annealing (binary, Gray-code,
     pow2-jump) minimizing sin^2(pi*(x(kG) - xR)/p) vs equal-budget uniform random search.
  4. Canonical Deuring p-Adic Lift E(Z/p^2Z)[n]: projecting points to the unique n-torsion lift
     on CM curve y^2 = x^3 + 7 mod p^2, testing p-adic digit (x1, y1) invariance vs Smart (n = p).
  5. Exact Odd-Symmetry dlog Polynomial B_p(x) and B_n(x): verifying A(x) = n/2 constant identity
     and measuring exact degree / sparsity of k(x, y) - n/2 = y * B(x) mod p and mod n.
  6. Global CM Eisenstein Split & MOV Embedding Degree Audit across 7b..56b secp256k1-like primes.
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

from toy_ecdlp_benchmark import CountingCurve, get_curve_suite, verify_curve_certificate
from shtuka_lift_and_feature_probe import find_anomalous_curve, smart_anomalous_projective


def build_gauntlet_curves() -> list[dict]:
    base = {c['name']: c for c in get_curve_suite()}
    extra = [
        {'name': 'b40_p1099511622367_secp', 'bits': 40, 'p': 1099511622367, 'a': 0, 'b': 7, 'n': 1099513423039, 'G': (1, 999228730009)},
        {'name': 'b48_p281474976707983_secp', 'bits': 48, 'p': 281474976707983, 'a': 0, 'b': 7, 'n': 281474961723409, 'G': (1, 33586863315917)},
        {'name': 'b56_p72057594037924723_secp', 'bits': 56, 'p': 72057594037924723, 'a': 0, 'b': 7, 'n': 72057594517283707, 'G': (2, 26841704678930554)},
    ]
    for s in extra:
        verify_curve_certificate(s)
    names = [
        'b6_p43_b7', 'b7_p67_secp', 'b10_p823_secp', 'b14_p8467_secp',
        'b17_p131371_secp', 'b20_p1046047_secp', 'b24_p9438571_secp', 'b30_p1073741503_secp',
    ]
    return [base[nm] for nm in names] + extra


CURVES = build_gauntlet_curves()


# ---------------------------------------------------------------------------
# Exp 1: Coppersmith-Semaev S3 LLL Small-Root Recovery
# ---------------------------------------------------------------------------
def run_exp1_coppersmith_s3() -> dict:
    print('\n=== EXP 1: COPPERSMITH-SEMAEV S3(e1, e2, xR) LLL ATTACK ===', flush=True)
    e1_sym, e2_sym = sp.symbols('e1 e2')

    def pmul(A, B_):
        C = {}
        for (a1, a2), va in A.items():
            for (b1, b2), vb in B_.items():
                k = (a1 + b1, a2 + b2)
                C[k] = C.get(k, 0) + va * vb
        return {u: v for u, v in C.items() if v}

    results = []
    for p, label in [(1073741503, '30b'), (1099511622367, '40b')]:
        alphas = [0.10, 0.12, 0.14, 0.15, 0.16, 0.18]
        for alpha in alphas:
            B = max(8, int(p ** alpha))
            rng = random.Random(1000 + int(alpha * 1000) + (p & 0xFFFF))
            # Pick two valid x-coordinates < B whose sum P1 + P2 gives x3
            while True:
                x1_true = rng.randrange(1, B)
                x2_true = rng.randrange(1, B)
                if x1_true == x2_true:
                    continue
                if pow((x1_true ** 3 + 7) % p, (p - 1) // 2, p) == 1 and pow((x2_true ** 3 + 7) % p, (p - 1) // 2, p) == 1:
                    break
            y1 = pow((x1_true ** 3 + 7) % p, (p + 1) // 4, p)
            y2 = pow((x2_true ** 3 + 7) % p, (p + 1) // 4, p)
            lam = ((y2 - y1) * pow((x2_true - x1_true) % p, -1, p)) % p
            x3 = (lam * lam - x1_true - x2_true) % p
            e1_true = x1_true + x2_true
            e2_true = x1_true * x2_true

            invx3sq = pow((x3 * x3) % p, -1, p)
            # S3 monic in e1^2:
            f_poly = {
                (2, 0): 1,
                (0, 2): invx3sq,
                (1, 1): (-2 * x3 * invx3sq) % p,
                (0, 1): (-4) % p,
                (1, 0): (-28 * invx3sq) % p,
                (0, 0): (-28 * x3 * invx3sq) % p,
            }
            m, tau = 4, 4
            mons = sorted([(i, j) for i in range(2 * m + tau + 1) for j in range(2 * m + tau + 1) if i + j <= 2 * m + tau])
            mon_idx = {u: idx for idx, u in enumerate(mons)}
            fps = [{(0, 0): 1}]
            for k in range(1, m + 1):
                fps.append(pmul(fps[-1], f_poly))
            E1, E2 = 2 * B, B * B
            rows = []
            for (i, j) in mons:
                k = min(m, i // 2)
                i0, j0 = i - 2 * k, j
                pk = p ** (m - k)
                row = [0] * len(mons)
                for (fa, fb), fv in fps[k].items():
                    row[mon_idx[(fa + i0, fb + j0)]] = fv * pk * (E1 ** (fa + i0)) * (E2 ** (fb + j0))
                rows.append(row)

            t0 = time.perf_counter()
            L = flint.fmpz_mat(rows).lll()
            dt_lll = time.perf_counter() - t0

            dim = len(mons)
            bound = (p ** m) / math.sqrt(dim)
            norms_rel = [math.sqrt(sum(int(L[r, c]) ** 2 for c in range(dim))) / (p ** m) for r in range(4)]

            # Check how many of top-4 LLL vectors hold identically over Z at true (e1, e2)
            # and try end-to-end bivariate resultant + FLINT integer root recovery (no peeking at e1_true!)
            exprs = []
            z_hits = 0
            for r in range(4):
                terms = []
                val_true = 0
                for c, (a1, a2) in enumerate(mons):
                    coef = int(L[r, c]) // ((E1 ** a1) * (E2 ** a2))
                    if coef != 0:
                        terms.append((a1, a2, coef))
                        val_true += coef * (e1_true ** a1) * (e2_true ** a2)
                if val_true == 0:
                    z_hits += 1
                exprs.append(sum(coef * (e1_sym ** a1) * (e2_sym ** a2) for a1, a2, coef in terms))

            recovered_pair = None
            indep_ok = False
            dt_res = 0.0
            if norms_rel[0] < 1.0 and norms_rel[1] < 1.0:
                t1 = time.perf_counter()
                g = sp.Poly(sp.gcd(exprs[0], exprs[1]), e1_sym, e2_sym)
                if g.total_degree() == 0:
                    indep_ok = True
                    res_e1 = sp.Poly(sp.resultant(exprs[0], exprs[1], e2_sym), e1_sym)
                    # Factor integer polynomial in FLINT for speed
                    coeffs_asc = [int(c) for c in res_e1.all_coeffs()[::-1]]
                    fl_p = flint.fmpz_poly(coeffs_asc)
                    facs = fl_p.factor()[1]
                    cand_e1s = []
                    for fac, _ in facs:
                        if fac.degree() == 1:
                            c0, c1 = int(fac[0]), int(fac[1])
                            if c0 % c1 == 0:
                                val = -c0 // c1
                                if 0 < val < 2 * B:
                                    cand_e1s.append(val)
                    h0_poly = sp.Poly(exprs[0], e2_sym)
                    for ce1 in cand_e1s:
                        sub_p = sp.Poly(exprs[0].subs(e1_sym, ce1), e2_sym)
                        cs = [int(c) for c in sub_p.all_coeffs()[::-1]]
                        for f2, _ in flint.fmpz_poly(cs).factor()[1]:
                            if f2.degree() == 1:
                                d0, d1 = int(f2[0]), int(f2[1])
                                if d0 % d1 == 0:
                                    ce2 = -d0 // d1
                                    disc = ce1 * ce1 - 4 * ce2
                                    if disc >= 0:
                                        rt = math.isqrt(disc)
                                        if rt * rt == disc and (ce1 - rt) % 2 == 0:
                                            rx1 = (ce1 - rt) // 2
                                            rx2 = (ce1 + rt) // 2
                                            if rx1 < B and rx2 < B:
                                                recovered_pair = sorted([rx1, rx2])
                dt_res = time.perf_counter() - t1

            exact_match = (recovered_pair == sorted([x1_true, x2_true]))
            # Break-even analysis: hit prob per try ~ (B/2)^2 / (2p) = p^(2*alpha - 1)/8 => needs alpha > 0.25 to beat Rho p^0.5
            row_out = {
                'bits': label, 'p': p, 'alpha': alpha, 'B': B,
                'norm0_over_pm': round(norms_rel[0], 5),
                'norm1_over_pm': round(norms_rel[1], 5),
                'z_zero_hits_top4': z_hits,
                'algebraic_indep': indep_ok,
                'blind_recovered_match': exact_match,
                'expected_trials_log_p': round(max(0.0, 1.0 - 2.0 * alpha), 4),
                'lll_s': round(dt_lll, 4),
                'res_s': round(dt_res, 4),
            }
            print(
                f"  {label} a={alpha:.2f} B={B:4d} | n0/p^m={norms_rel[0]:6.3f} n1/p^m={norms_rel[1]:6.3f} "
                f"| Z_hits={z_hits}/4 indep={str(indep_ok):5s} match={str(exact_match):5s} | trials~p^{max(0,1-2*alpha):.2f} ({dt_lll:.2f}s+{dt_res:.2f}s)",
                flush=True,
            )
            results.append(row_out)

    return {
        'threshold_theory_alpha_max': 1.0 / 6.0,
        'threshold_required_to_beat_rho': 0.25,
        'rows': results,
    }


# ---------------------------------------------------------------------------
# Exp 2: Quantum-Analog Exact Discrete Fourier & Cross-Torus Spectrum
# ---------------------------------------------------------------------------
def run_exp2_spectral_tomography() -> dict:
    print('\n=== EXP 2: QUANTUM-ANALOG EXACT DFT & WEIL-DELIGNE SPECTRUM ===', flush=True)
    out = []
    for spec in [CURVES[2], CURVES[3], CURVES[4]]:  # 10b (n=829), 14b (n=8563), 17b (n=131893)
        p, n, G = spec['p'], spec['n'], spec['G']
        c = CountingCurve(p, 0, 7)
        xs = np.zeros(n, dtype=np.float64)
        ys = np.zeros(n, dtype=np.float64)
        lsbs = np.zeros(n, dtype=np.float64)
        quads = np.zeros(n, dtype=np.float64)
        quads_p1 = np.zeros(n, dtype=np.float64)
        cur = None
        for k in range(1, n):
            cur = c.add(cur, G)
            xs[k] = cur[0] / p - 0.5
            ys[k] = cur[1] / p - 0.5
            lsbs[k] = float(cur[0] & 1) - 0.5
            quads[k] = 1.0 if pow(cur[0], (p - 1) // 2, p) == 1 else -1.0
            quads_p1[k] = 1.0 if pow((cur[0] + 1) % p, (p - 1) // 2, p) == 1 else -1.0

        rng_np = np.random.default_rng(42)
        rand_perm = xs.copy()
        rng_np.shuffle(rand_perm[1:])

        # Even + GLV-3 invariant random +-1 control
        lam = pow(2, (n - 1) // 3, n)
        g_base = 2
        while lam == 1:
            g_base += 1
            lam = pow(g_base, (n - 1) // 3, n)
        glv6_ctrl = np.zeros(n, dtype=np.float64)
        seen = set()
        for k in range(1, n):
            if k in seen:
                continue
            orb = {k, (-k) % n, (lam * k) % n, (-lam * k) % n, (lam * lam * k) % n, (-lam * lam * k) % n}
            seen |= orb
            val = 1.0 if rng_np.random() < 0.5 else -1.0
            for idx in orb:
                glv6_ctrl[idx] = val

        signals = {
            'x_norm': xs,
            'y_norm': ys,
            'lsb_x': lsbs,
            'legendre_x': quads,
            'legendre_x+1': quads_p1,
            'glv6_random_ctrl': glv6_ctrl,
            'random_shuffle_ctrl': rand_perm,
        }
        sig_rows = {}
        expected_rayleigh_peak = math.log(max(2, n // 2)) + 0.5772
        for sname, arr in signals.items():
            centered = arr - np.mean(arr)
            var = float(np.mean(centered ** 2))
            fft_vals = np.fft.rfft(centered)[1:]
            spec_p = np.abs(fft_vals) ** 2
            norm_power = spec_p / (n * var)
            peak = float(np.max(norm_power))
            raw_peak_over_p = float(np.max(np.abs(np.fft.rfft(arr)[1:]) ** 2) / p)
            flatness = float(np.exp(np.mean(np.log(np.maximum(norm_power, 1e-18)))) / np.mean(norm_power))
            top_idx = int(np.argmax(norm_power)) + 1
            sig_rows[sname] = {
                'peak_over_n_var': round(peak, 4),
                'raw_max_sq_over_p': round(raw_peak_over_p, 4),
                'expected_iid_peak': round(expected_rayleigh_peak, 4),
                'wiener_spectral_flatness': round(flatness, 4),
                'top_freq_bin': top_idx,
            }
            print(
                f"  {spec['name']:18s} {sname:20s} | peak={peak:6.3f} (max|F|^2/p={raw_peak_over_p:6.3f}) "
                f"| flat={flatness:.4f}",
                flush=True,
            )

        # 2D Kloosterman / cross-torus coherence max |1/n sum_k exp(2pi i (a*k/n - b*x_k/p))|
        ks_idx = np.arange(1, n, dtype=np.float64)
        xk_vals = (xs[1:] + 0.5) * p
        max_2d = 0.0
        for a in range(1, 25):
            e_a = np.exp(2j * math.pi * (a * ks_idx / n))
            for b in range(1, 25):
                val = abs(np.mean(e_a * np.exp(-2j * math.pi * (b * xk_vals / p))))
                if val > max_2d:
                    max_2d = float(val)
        rand_xk = (rand_perm[1:] + 0.5) * p
        max_2d_rand = 0.0
        for a in range(1, 25):
            e_a = np.exp(2j * math.pi * (a * ks_idx / n))
            for b in range(1, 25):
                val = abs(np.mean(e_a * np.exp(-2j * math.pi * (b * rand_xk / p))))
                if val > max_2d_rand:
                    max_2d_rand = float(val)
        expected_1_sqrt_n = 1.0 / math.sqrt(n)
        print(
            f"  {spec['name']:18s} 2D_cross_torus(24x24): curve={max_2d:.4f} vs rand={max_2d_rand:.4f} (1/sqrt(n)={expected_1_sqrt_n:.4f})",
            flush=True,
        )
        out.append({
            'curve': spec['name'], 'p': p, 'n': n,
            'signals': sig_rows,
            'max_2d_torus_curve': round(max_2d, 5),
            'max_2d_torus_random': round(max_2d_rand, 5),
            'sqrt_inv_n': round(expected_1_sqrt_n, 5),
        })
    return {'curves': out}


# ---------------------------------------------------------------------------
# Exp 3: Differentiable Trig-Torus Landscape & Simulated Annealing
# ---------------------------------------------------------------------------
def run_exp3_trig_torus_annealing() -> dict:
    print('\n=== EXP 3: TRIG-TORUS SMOOTH LANDSCAPE & SIMULATED ANNEALING ===', flush=True)
    out = []
    for spec, budget, n_trials in [(CURVES[2], 120, 20), (CURVES[3], 400, 15)]:
        p, n, G = spec['p'], spec['n'], spec['G']
        c = CountingCurve(p, 0, 7)
        nb = n.bit_length()
        # Precompute curve lookup for fast evaluation in FDC and SA
        pt_x = [0] * n
        cur = None
        for k in range(1, n):
            cur = c.add(cur, G)
            pt_x[k] = cur[0]

        def energy(k: int, xR: int) -> float:
            if k == 0:
                return 1.0
            dx = pt_x[k] - xR
            s = math.sin(math.pi * dx / p)
            return s * s

        rng = random.Random(3000 + nb)
        # Measure FDC across 1500 samples for 10 targets
        corrs_mod, corrs_bin, corrs_gray = [], [], []
        for _ in range(10):
            sk = rng.randrange(1, n)
            xR = pt_x[sk]
            sk_g = sk ^ (sk >> 1)
            es, d_mod, d_bin, d_gray = [], [], [], []
            for _s in range(300):
                k = rng.randrange(1, n)
                es.append(energy(k, xR))
                dm = min((k - sk) % n, (sk - k) % n)
                d_mod.append(dm)
                d_bin.append((k ^ sk).bit_count())
                d_gray.append(((k ^ (k >> 1)) ^ sk_g).bit_count())
            corrs_mod.append(float(np.corrcoef(es, d_mod)[0, 1]))
            corrs_bin.append(float(np.corrcoef(es, d_bin)[0, 1]))
            corrs_gray.append(float(np.corrcoef(es, d_gray)[0, 1]))

        # Compare Random Search vs SA-bin, SA-gray, SA-pow2 at equal evaluation budget
        methods = ['random_search', 'sa_1bit', 'sa_gray', 'sa_pow2']
        solved = {m: 0 for m in methods}
        for t in range(n_trials):
            sk = rng.randrange(1, n)
            xR = pt_x[sk]
            R_pt = c.mul(sk, G)

            # Random search
            for i in range(budget):
                kc = rng.randrange(1, n)
                if pt_x[kc] == xR and (kc == sk or n - kc == sk):
                    if c.mul(kc, G) == R_pt:
                        solved['random_search'] += 1
                        break

            # Simulated annealing helpers
            for m in ['sa_1bit', 'sa_gray', 'sa_pow2']:
                k_cur = rng.randrange(1, n)
                e_cur = energy(k_cur, xR)
                found = False
                for step in range(budget):
                    if e_cur < 1e-12 and (c.mul(k_cur, G) == R_pt):
                        found = True
                        break
                    if m == 'sa_1bit':
                        cand = k_cur ^ (1 << rng.randrange(nb))
                        if cand == 0 or cand >= n:
                            cand = (cand % (n - 1)) + 1
                    elif m == 'sa_gray':
                        g_cur = k_cur ^ (k_cur >> 1)
                        g_new = g_cur ^ (1 << rng.randrange(nb))
                        # gray to binary
                        cand = g_new
                        mask = cand >> 1
                        while mask:
                            cand ^= mask
                            mask >>= 1
                        if cand == 0 or cand >= n:
                            cand = (cand % (n - 1)) + 1
                    else:
                        delta = (1 << rng.randrange(nb))
                        cand = (k_cur + (delta if rng.random() < 0.5 else -delta)) % n
                        if cand == 0:
                            cand = 1
                    e_new = energy(cand, xR)
                    if e_new < 1e-12 and c.mul(cand, G) == R_pt:
                        found = True
                        break
                    temp = 0.25 * ((0.005 / 0.25) ** (step / max(1, budget - 1)))
                    if e_new < e_cur or rng.random() < math.exp(-(e_new - e_cur) / temp):
                        k_cur, e_cur = cand, e_new
                if found:
                    solved[m] += 1

        row = {
            'curve': spec['name'], 'bits': nb, 'n': n, 'eval_budget': budget, 'trials': n_trials,
            'fdc_modular_dist': round(float(np.mean(corrs_mod)), 4),
            'fdc_binary_hamming': round(float(np.mean(corrs_bin)), 4),
            'fdc_gray_hamming': round(float(np.mean(corrs_gray)), 4),
            'solved_equal_budget': solved,
        }
        print(
            f"  {spec['name']:18s} budget={budget:3d}/{n} | FDC(mod={row['fdc_modular_dist']:+.4f}, bin={row['fdc_binary_hamming']:+.4f}, gray={row['fdc_gray_hamming']:+.4f}) "
            f"| solved={solved}/{n_trials}",
            flush=True,
        )
        out.append(row)
    return {'curves': out}


# ---------------------------------------------------------------------------
# Exp 4: Canonical Deuring p-Adic n-Torsion Lift E(Z/p^2Z)[n] vs Smart (n = p)
# ---------------------------------------------------------------------------
def j_dbl_mod(P, a, mod):
    X1, Y1, Z1 = P
    if Z1 % mod == 0 or Y1 % mod == 0:
        return (0, 1, 0)
    YY = (Y1 * Y1) % mod
    S = (4 * X1 * YY) % mod
    ZZ = (Z1 * Z1) % mod
    M = (3 * X1 * X1 + a * ZZ * ZZ) % mod
    X3 = (M * M - 2 * S) % mod
    Y3 = (M * (S - X3) - 8 * YY * YY) % mod
    Z3 = (2 * Y1 * Z1) % mod
    return (X3, Y3, Z3)


def j_add_mod(P, Q, a, mod):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 % mod == 0:
        return Q
    if Z2 % mod == 0:
        return P
    Z1Z1 = (Z1 * Z1) % mod
    Z2Z2 = (Z2 * Z2) % mod
    U1 = (X1 * Z2Z2) % mod
    U2 = (X2 * Z1Z1) % mod
    S1 = (Y1 * Z2 * Z2Z2) % mod
    S2 = (Y2 * Z1 * Z1Z1) % mod
    H = (U2 - U1) % mod
    rr = (S2 - S1) % mod
    if H == 0:
        if rr == 0:
            return j_dbl_mod(P, a, mod)
        return (0, 1, 0)
    HH = (H * H) % mod
    HHH = (H * HH) % mod
    V = (U1 * HH) % mod
    X3 = (rr * rr - HHH - 2 * V) % mod
    Y3 = (rr * (V - X3) - S1 * HHH) % mod
    Z3 = (H * Z1 * Z2) % mod
    return (X3, Y3, Z3)


def j_mul_mod(k, P, a, mod):
    res = (0, 1, 0)
    cur = P
    while k > 0:
        if k & 1:
            res = j_add_mod(res, cur, a, mod)
        k >>= 1
        if k > 0:
            cur = j_dbl_mod(cur, a, mod)
    return res


def j_to_aff_mod(P, mod):
    X, Y, Z = P
    assert math.gcd(Z, mod) == 1
    invZ = pow(Z, -1, mod)
    invZ2 = (invZ * invZ) % mod
    invZ3 = (invZ2 * invZ) % mod
    return ((X * invZ2) % mod, (Y * invZ3) % mod)


def hensel_lift_mod_p2(P, p, b):
    x0, y0 = P
    rem = (y0 * y0 - x0 * x0 * x0 - b) % (p * p)
    t = ((-rem // p) * pow((2 * y0) % p, -1, p)) % p
    y_hat = (y0 + t * p) % (p * p)
    assert (y_hat * y_hat - x0 ** 3 - b) % (p * p) == 0
    return (x0, y_hat)


def run_exp4_canonical_padic_lift() -> dict:
    print('\n=== EXP 4: CANONICAL DEURING p-ADIC LIFT E(Z/p^2Z)[n] vs SMART (n = p) ===', flush=True)
    # Part A: Anomalous control (p = n, found directly)
    p_anom, a_anom, b_anom, G_anom = find_anomalous_curve()
    c_anom = CountingCurve(p_anom, a_anom, b_anom)
    anom_ok = 0
    rng = random.Random(404)
    for _ in range(10):
        sk = rng.randrange(1, p_anom)
        R = c_anom.mul(sk, G_anom)
        rec = smart_anomalous_projective(p_anom, a_anom, b_anom, G_anom, R)
        if rec == sk:
            anom_ok += 1
    print(f"  Anomalous control (p=n={p_anom}, E: y^2=x^3+{a_anom}x+{b_anom}): Smart formal-log recovery = {anom_ok}/10", flush=True)

    # Part B: Canonical Deuring n-torsion lift on ordinary CM secp256k1-like curve (n != p)
    lift_rows = []
    for spec in [CURVES[1], CURVES[2]]:  # p=67 (n=79), p=823 (n=829)
        p, n, G = spec['p'], spec['n'], spec['G']
        p2 = p * p
        inv_p_n = pow(p, -1, n)
        G_hat1 = hensel_lift_mod_p2(G, p, 7)
        x_alt = (G[0] + 5 * p) % p2
        rem_alt = (G[1] ** 2 - x_alt ** 3 - 7) % p2
        t_alt = ((-rem_alt // p) * pow((2 * G[1]) % p, -1, p)) % p
        G_hat2 = (x_alt, (G[1] + t_alt * p) % p2)

        G_c1_j = j_mul_mod(inv_p_n, j_mul_mod(p, (G_hat1[0], G_hat1[1], 1), 0, p2), 0, p2)
        G_c2_j = j_mul_mod(inv_p_n, j_mul_mod(p, (G_hat2[0], G_hat2[1], 1), 0, p2), 0, p2)
        G_canon1 = j_to_aff_mod(G_c1_j, p2)
        G_canon2 = j_to_aff_mod(G_c2_j, p2)
        assert G_canon1 == G_canon2
        nG_canon = j_mul_mod(n, (G_canon1[0], G_canon1[1], 1), 0, p2)
        assert nG_canon[2] % p2 == 0  # EXACT n-torsion in E(Z/p^2Z)[n]!

        # Verify naive n * G_hat lands in E_1(Z/p^2Z) depending arbitrarily on initial lift!
        nG_h1 = j_mul_mod(n, (G_hat1[0], G_hat1[1], 1), 0, p2)
        nG_h2 = j_mul_mod(n, (G_hat2[0], G_hat2[1], 1), 0, p2)
        assert nG_h1[2] % p == 0 and nG_h2[2] % p == 0
        k1 = ((-(nG_h1[0] * nG_h1[2]) * pow(nG_h1[1], -1, p2)) % p2) // p
        k2 = ((-(nG_h2[0] * nG_h2[2]) * pow(nG_h2[1], -1, p2)) % p2) // p

        ks = np.arange(1, n, dtype=np.float64)
        x1s = np.zeros(n - 1, dtype=np.float64)
        y1s = np.zeros(n - 1, dtype=np.float64)
        cur_j = (0, 1, 0)
        G_c_j = (G_canon1[0], G_canon1[1], 1)
        for k in range(1, n):
            cur_j = j_add_mod(cur_j, G_c_j, 0, p2)
            ax, ay = j_to_aff_mod(cur_j, p2)
            x1s[k - 1] = ((ax - (ax % p)) // p) / p
            y1s[k - 1] = ((ay - (ay % p)) // p) / p

        corr_x1 = float(np.corrcoef(ks, x1s)[0, 1])
        corr_y1 = float(np.corrcoef(ks, y1s)[0, 1])
        print(
            f"  Ordinary {spec['name']:15s}: canonical_lift_unique=True, n*G_canon=O mod p^2, "
            f"corr(k, x1_padic)={corr_x1:+.4f}, corr(k, y1_padic)={corr_y1:+.4f}, arbitrary_kernel=({k1} vs {k2})",
            flush=True,
        )
        lift_rows.append({
            'curve': spec['name'], 'p': p, 'n': n,
            'canonical_lift_unique': True,
            'exact_n_torsion_mod_p2': True,
            'corr_k_x1_padic': round(corr_x1, 5),
            'corr_k_y1_padic': round(corr_y1, 5),
            'arbitrary_lift_kernel_values': [int(k1), int(k2)],
        })
    return {'anomalous_smart_recovery': f'{anom_ok}/10', 'ordinary_cm_curves': lift_rows}


# ---------------------------------------------------------------------------
# Exp 5: Exact Odd-Symmetry dlog Polynomial B_p(x) and B_n(x)
# ---------------------------------------------------------------------------
def interpolate_newton_mod(xs: list[int], ys: list[int], mod: int) -> list[int]:
    """Exact O(M^2) Newton divided differences + Horner conversion mod prime."""
    M = len(xs)
    dd = list(ys)
    for j in range(1, M):
        for i in range(M - 1, j - 1, -1):
            num = (dd[i] - dd[i - 1]) % mod
            den = (xs[i] - xs[i - j]) % mod
            dd[i] = (num * pow(den, -1, mod)) % mod
    # Expand Newton basis to power basis
    poly = [dd[M - 1]]
    for i in range(M - 2, -1, -1):
        # poly = poly * (x - xs[i]) + dd[i]
        new_p = [0] * (len(poly) + 1)
        xi = xs[i]
        for idx, c in enumerate(poly):
            new_p[idx + 1] = (new_p[idx + 1] + c) % mod
            new_p[idx] = (new_p[idx] - c * xi) % mod
        new_p[0] = (new_p[0] + dd[i]) % mod
        poly = new_p
    return poly


def eval_poly_mod(poly: list[int], x: int, mod: int) -> int:
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % mod
    return acc


def run_exp5_exact_dlog_poly() -> dict:
    print('\n=== EXP 5: EXACT ODD-SYMMETRY dlog POLYNOMIAL B_p(x) & B_n(x) ===', flush=True)
    rows = []
    for spec in [CURVES[0], CURVES[1], CURVES[2]]:  # p=43, 67, 823
        p, n, G = spec['p'], spec['n'], spec['G']
        c = CountingCurve(p, 0, 7)
        pt_by_k = [None] * n
        cur = None
        for k in range(1, n):
            cur = c.add(cur, G)
            pt_by_k[k] = cur
        # Group into x-pairs: {(x, y) -> k} with x < p and exact symmetry k(x, y) + k(x, -y) == n
        by_x = {}
        for k in range(1, n):
            x, y = pt_by_k[k]
            if x not in by_x:
                by_x[x] = (y, k)
            else:
                y0, k0 = by_x[x]
                assert k + k0 == n

        xs_pair = sorted(by_x.keys())
        M = len(xs_pair)
        assert M == (n - 1) // 2

        for mod_label, mod in [('mod_p', p), ('mod_n', n)]:
            # Odd-part targets: (k - n/2) / y mod mod (note x in F_p -> also check collisions mod n!)
            if mod == p:
                xs_u = xs_pair
                inv2 = pow(2, -1, mod)
                half_n = (n * inv2) % mod
                bs = [((by_x[x][1] - half_n) * pow(by_x[x][0], -1, mod)) % mod for x in xs_u]
                b_poly = interpolate_newton_mod(xs_u, bs, mod)
                # Verify exact reproduction on ALL n-1 points (x, +/-y)!
                for k in range(1, n):
                    x, y = pt_by_k[k]
                    pred = (half_n + y * eval_poly_mod(b_poly, x, mod)) % mod
                    assert pred == k % mod
                max_possible = M - 1
            else:
                # Over F_n, notice xs_pair has elements 0..p-1 which might wrap mod n when p > n!
                # Check uniqueness of x mod n:
                seen = set()
                xs_unique = []
                for x in xs_pair:
                    xm = x % mod
                    if xm not in seen:
                        seen.add(xm)
                        xs_unique.append(x)
                xs_u = xs_unique
                # Wait: over F_n, k(x,y) + k(x,-y) = n == 0 mod n !! So A_n(x) is IDENTICALLY 0 !!
                bs = [(by_x[x][1] * pow(by_x[x][0] % mod if by_x[x][0] % mod != 0 else 1, -1, mod)) % mod for x in xs_u if by_x[x][0] % mod != 0]
                xs_u = [x % mod for x in xs_u if by_x[x][0] % mod != 0]
                b_poly = interpolate_newton_mod(xs_u, bs, mod)
                max_possible = len(xs_u) - 1

            deg = len(b_poly) - 1
            while deg > 0 and b_poly[deg] == 0:
                deg -= 1
            nnz = sum(1 for c_v in b_poly[:deg + 1] if c_v != 0)
            row = {
                'curve': spec['name'], 'p': p, 'n': n, 'ring': mod_label,
                'num_pairs': M, 'poly_degree': deg, 'max_deg_bound': max_possible,
                'nonzero_terms': nnz, 'density': round(nnz / (deg + 1), 4),
            }
            print(
                f"  {spec['name']:15s} ({mod_label}) | A(x)=const={(0 if mod==n else 'n/2')} "
                f"| deg(B)={deg}/{max_possible} nnz={nnz}/{deg+1} ({100.0*nnz/(deg+1):.1f}% dense)",
                flush=True,
            )
            rows.append(row)
    return {'interpolations': rows}


# ---------------------------------------------------------------------------
# Exp 6: CM Eisenstein Split pi_p & MOV/Frey-Ruck Embedding Degree Audit
# ---------------------------------------------------------------------------
def eisenstein_split(p: int) -> tuple[int, int]:
    """Find (a, b) with p = a^2 - a*b + b^2 via Cornacchia-like reduction for Z[zeta_3]."""
    assert p % 3 == 1
    # r^2 = -3 mod p
    r = pow(-3 % p, (p + 1) // 4, p) if p % 4 == 3 else None
    if (r * r + 3) % p != 0:
        # fallback Tonelli / search for -3
        g = 2
        while pow(-3 % p, (p - 1) // 2, p) != 1:
            g += 1
        r = sp.sqrt_mod(-3, p)
    if r % 2 == 0:
        r = p - r
    # Cornacchia on u^2 + 3*v^2 = 4*p
    r0, r1 = 2 * p, r
    lim = math.isqrt(4 * p)
    while r1 > lim:
        r0, r1 = r1, r0 % r1
    rem = 4 * p - r1 * r1
    assert rem % 3 == 0
    v2 = rem // 3
    v = math.isqrt(v2)
    assert v * v == v2
    # (u + v sqrt(-3))/2 = a + b * ((1 + sqrt(-3))/2) => a = (u - v)/2, b = v
    u = r1
    a = (u - v) // 2
    b = v
    assert a * a - a * b + b * b == p or a * a + a * b + b * b == p
    return (u, v)


def mult_order(base: int, mod: int) -> int:
    phi = mod - 1
    facs = sp.factorint(phi)
    ord_v = phi
    for q in facs:
        while ord_v % q == 0 and pow(base, ord_v // q, mod) == 1:
            ord_v //= q
    return ord_v


def run_exp6_cm_fingerprint() -> dict:
    print('\n=== EXP 6: GLOBAL CM EISENSTEIN SPLIT & MOV EMBEDDING DEGREE AUDIT ===', flush=True)
    rows = []
    for spec in CURVES:
        p, n = spec['p'], spec['n']
        t = p + 1 - n
        n_tw = 2 * (p + 1) - n
        u, v = eisenstein_split(p)
        emb_deg = mult_order(p % n, n)
        fac_nm1 = max(sp.factorint(n - 1).keys())
        fac_tw = max(sp.factorint(n_tw).keys())
        ratio = emb_deg / (n - 1)
        row = {
            'curve': spec['name'], 'bits': spec['bits'], 'p': p, 'n': n,
            'frobenius_trace_t': t,
            'cm_4p_eq_u2_plus_3v2': [u, v],
            'embedding_degree_ord_n_p': emb_deg,
            'emb_over_n_minus_1': round(ratio, 4),
            'largest_prime_factor_n_minus_1': int(fac_nm1),
            'largest_prime_factor_twist': int(fac_tw),
        }
        print(
            f"  {spec['name']:26s} | 4p={u}^2+3*{v}^2 | t={t:+10d} | ord_n(p)/(n-1)={ratio:6.4f} | max_pf(tw)={fac_tw}",
            flush=True,
        )
        rows.append(row)
    return {'curves': rows}


def main():
    for spec in CURVES:
        verify_curve_certificate(spec)
    print(f'Verified {len(CURVES)} curve certificates.', flush=True)

    summary = {
        'exp1_coppersmith_s3_lll': run_exp1_coppersmith_s3(),
        'exp2_quantum_analog_dft_spectrum': run_exp2_spectral_tomography(),
        'exp3_trig_torus_annealing': run_exp3_trig_torus_annealing(),
        'exp4_canonical_padic_lift': run_exp4_canonical_padic_lift(),
        'exp5_exact_dlog_poly': run_exp5_exact_dlog_poly(),
        'exp6_cm_fingerprint_audit': run_exp6_cm_fingerprint(),
    }

    out_path = ROOT / 'outside_the_box_gauntlet_results.json'
    out_path.write_text(json.dumps(summary, indent=2))
    print(f'\nSaved to {out_path}', flush=True)


if __name__ == '__main__':
    main()
