#!/usr/bin/env python3
"""Novel Cross-Domain Probes #1, #2, #3 (Uncharted Angles Outside Closures A-E).

Probe 1: Sextic-Twist j=0 Mordell-Xedni & Inverse Mordell Catalog Coverage
  - Exploits j=0 sextic twists: 1/6 of all Mordell curves E_B: Y^2 = X^3 + B are F_p-isomorphic
    to secp256k1 (E_7) via (X, Y) -> (u^-2 X, u^-3 Y) where u^6 == B/7 (mod p).
  - (1A) Inverse Mordell Catalog: enumerates all small-height Mordell curves |B| <= B_max
    compatible with E_7(F_p), finds their exact integer points (X, Y), pushes them into E_7(F_p),
    and checks coverage & whether multi-point rank-1 Mordell curves ever collide with target R.
  - (1B) Direct j=0 Mordell-Xedni: searches for exact a=0 lifts Y1^2 - X1^3 == Y2^2 - X2^3 (= B)
    reducing to (P1, P2) on E_7(F_p) (discriminant |Delta| = 432 B^2 vs p^6 in general Xedni!)
    and tests exact Q-dependence m1*P1~ + m2*P2~ = O!

Probe 2: Odd-Character Weil-Deligne Spectrum & Iterated Halving-Orbit Parity/MSB Oracle
  - Proves algebraically that EVERY function of x(R) alone has ZERO correlation with k mod 2 (LSB)
    and 1[k < n/2] (MSB) because n is odd and (n-k)G = (x, -y) flips both while fixing x.
  - (2A) Measures exact complete-group DFT of the ODD Legendre character chi_p(y(kG)) and
    sign(y(kG)) = 1[y < p/2] - 1[y > p/2] across 10b -> 14b -> 17b (first test of odd-y Lang sheaf!).
  - (2B) Tests exact correlation / mutual information of chi_p(y(R)), y(R) < p/2, iterated halving
    sign-walk {chi_p(y(2^-j R))}_{j=0..7}, and the degree-3 halving-residual cubic C_R(x)
    discriminant/coefficients against BOTH k mod 2 (LSB) and k < n/2 (MSB)!

Probe 3: Somos-4 / Elliptic Divisibility Sequence (EDS) Berlekamp-Massey & Hankel Rank Audit
  - Computes exact EDS psi_j(G) mod p (governed by the integrable Somos-4 cluster recurrence
    psi_{j+2} psi_{j-2} = alpha psi_{j+1} psi_{j-1} + beta psi_j^2), the x(jG) sequence, and
    the cross-sum x(jG) + x((k+j)G) across 6b, 7b, 10b curves.
  - Runs exact Berlekamp-Massey over F_p to measure exact linear complexity L_BM and checks whether
    Hirota bilinear integrability causes ANY sub-maximal linear complexity collapse!
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import numpy as np
import sympy as sp

from toy_ecdlp_benchmark import get_curve_suite
from bridge2_xedni_rank_suppression import (
    detect_small_dependence,
    ec_disc_int,
    gw_add_mod,
    gw_mul_mod,
)


def ec_add7(P, Q, p: int):
    return gw_add_mod(P, Q, 0, 0, 0, 0, p)


def ec_mul7(P, k: int, p: int):
    return gw_mul_mod(P, k, 0, 0, 0, 0, p)


# ---------------------------------------------------------------------------
# Probe 1: Sextic-Twist j=0 Mordell-Xedni & Inverse Mordell Catalog
# ---------------------------------------------------------------------------
def run_probe1_mordell_sextic_xedni() -> dict:
    print('\n=== NOVEL PROBE 1: SEXTIC-TWIST j=0 MORDELL-XEDNI & INVERSE CATALOG ===', flush=True)
    # Part 1A: Inverse Mordell Catalog coverage on p = 67 (n=79), p = 211 (n=199), p = 823 (n=829), p = 8467 (n=8429)
    suite = {c['name']: c for c in get_curve_suite()}
    G211 = next((x, pow((x ** 3 + 7) % 211, (211 + 1) // 4, 211)) for x in range(1, 211) if pow((x ** 3 + 7) % 211, 105, 211) == 1)
    test_curves = [
        suite['b7_p67_secp'],
        {'name': 'b8_p211_secp', 'p': 211, 'n': 199, 'G': G211},
        suite['b10_p823_secp'],
        suite['b14_p8467_secp'],
    ]
    assert ec_mul7(G211, 199, 211) is None

    # Precompute small integer points on ALL Mordell curves Y^2 = X^3 + B for |B| <= 2000, |X| <= 200
    B_MAX = 2000
    mordell_pts: dict[int, list[tuple[int, int]]] = {}
    for X in range(-200, 201):
        X3 = X * X * X
        # Find Y >= 0 with |Y^2 - X^3| <= B_MAX
        lo = max(0, X3 - B_MAX)
        hi = X3 + B_MAX
        if hi < 0:
            continue
        y_lo = math.isqrt(lo)
        if y_lo * y_lo < lo:
            y_lo += 1
        y_hi = math.isqrt(hi)
        for Y in range(y_lo, y_hi + 1):
            B = Y * Y - X3
            if B != 0 and -B_MAX <= B <= B_MAX:
                mordell_pts.setdefault(B, []).append((X, Y))

    n_curves_with_2plus = sum(1 for pts in mordell_pts.values() if len(pts) >= 2)
    print(
        f'  Catalog |B| <= {B_MAX}, |X| <= 200: {len(mordell_pts)} Mordell curves with >=1 int pt, '
        f'{n_curves_with_2plus} with >=2 distinct-x int pts.',
        flush=True,
    )

    catalog_results = []
    for cv in test_curves:
        p, n, G = cv['p'], cv['n'], cv['G']
        # Sextic twist condition: (B / 7)^((p-1)//6) == 1 mod p
        inv7 = pow(7, -1, p)
        exp6 = (p - 1) // 6
        # Precompute 6th root lookup for small p via primitive root
        g_prim = sp.ntheory.residue_ntheory.primitive_root(p)
        # Build discrete log mod 6 -> no, for exact 6th root mod p: use Tonelli/nthroot_mod!
        compatible_B = 0
        pushed_x_set = set()
        total_pushed = 0
        # Also count how many curves with >=2 int points actually have a linear dependence in Q!
        dep_curves_found = 0
        for B, pts in mordell_pts.items():
            Bm = B % p
            if Bm == 0:
                continue
            ratio = (Bm * inv7) % p
            if pow(ratio, exp6, p) != 1:
                continue
            compatible_B += 1
            # Compute one 6th root u of ratio mod p
            roots = sp.ntheory.residue_ntheory.nthroot_mod(ratio, 6, p, all_roots=False)
            if roots is None:
                continue
            u = int(roots)
            inv_u2 = pow((u * u) % p, -1, p)
            inv_u3 = pow((u * u * u) % p, -1, p)
            for X, Y in pts:
                xp = (X * inv_u2) % p
                yp = (Y * inv_u3) % p
                assert (yp * yp - xp ** 3 - 7) % p == 0
                pushed_x_set.add(xp)
                total_pushed += 1
            # Check if first 2 distinct points on E_B are dependent in Q (tiny |B| -> instant!)
            if len(pts) >= 2 and p == 67:
                if detect_small_dependence(pts[0], pts[1], (0, 0, 0, 0, B), max_m=6) is not None:
                    dep_curves_found += 1
        frac_x_covered = len(pushed_x_set) / ((n - 1) / 2)
        row = {
            'p': p, 'n': n, 'compatible_B_count': compatible_B,
            'total_int_pts_pushed': total_pushed,
            'distinct_x_covered': len(pushed_x_set),
            'total_curve_x': (n - 1) // 2,
            'coverage_fraction': round(frac_x_covered, 4),
        }
        if p == 67:
            row['compatible_curves_with_dep_pair'] = dep_curves_found
        catalog_results.append(row)
        print(
            f'  p={p:4d} (n={n:4d}): {compatible_B:4d} compatible E_B (|B|<=2000) pushed {total_pushed:5d} pts -> '
            f'{len(pushed_x_set):4d}/{(n-1)//2} distinct x ({100*frac_x_covered:.1f}% coverage)',
            flush=True,
        )

    # Part 1B: Direct Sextic-Twist j=0 Mordell-Xedni!
    # For a single curve E_B: Y^2 = X^3 + B to lift TWO points P1, P2 in E_7(F_p) with common twist u:
    #   X1 = u^2 x1 mod p, Y1 = u^3 y1 mod p; X2 = u^2 x2 mod p, Y2 = u^3 y2 mod p
    #   MUST satisfy Y1^2 - X1^3 == Y2^2 - X2^3 over Z (same B!).
    # How often does centered lifting (X_i, Y_i in (-p/2, p/2)) hit B1 == B2, and when it does,
    # what is its rank-dependence probability P_dep?
    # Note: B1 - B2 is ALWAYS a multiple of p of size ~p^3, so P(B1 == B2) ~ p^-2!
    # Let's measure BOTH:
    #   (i) Exact frequency of B1 == B2 collisions over all u in F_p^* for random pairs (P1, P2)
    #       on p = 43, 67, 127, 211 (measuring P(B1 == B2) scaling!), AND
    #   (ii) Whenever B1 == B2 (genuine a=0 Mordell-Xedni lift with |Delta| = 432 B^2!),
    #        test exact Q-dependence m1*P1~ + m2*P2~ = O!
    mordell_xedni = []
    for p, n in [(43, 31), (67, 79), (127, 127), (211, 199)]:
        pts = []
        for x in range(p):
            rhs = (x ** 3 + 7) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p)
                pts.extend([(x, y), (x, p - y)])
        rng = random.Random(3000 + p)
        n_pairs = 400 if p <= 127 else 250
        total_u_trials = 0
        b_matches = 0
        dep_hits = 0
        matched_logB = []
        # Note: u and -u give (X, Y) vs (X, -Y) -> same B; u and omega*u give same? No, omega^2 changes X!
        # Test u in 1..(p-1)//2 (up to sign)
        for _ in range(n_pairs):
            P1 = pts[rng.randrange(len(pts))]
            P2 = pts[rng.randrange(len(pts))]
            if P1[0] == P2[0]:
                continue
            x1, y1 = P1
            x2, y2 = P2
            for u in range(1, (p + 1) // 2):
                total_u_trials += 1
                u2 = (u * u) % p
                u3 = (u2 * u) % p
                X1 = (u2 * x1) % p
                if X1 > p // 2: X1 -= p
                Y1 = (u3 * y1) % p
                if Y1 > p // 2: Y1 -= p
                X2 = (u2 * x2) % p
                if X2 > p // 2: X2 -= p
                Y2 = (u3 * y2) % p
                if Y2 > p // 2: Y2 -= p
                B1 = Y1 * Y1 - X1 * X1 * X1
                B2 = Y2 * Y2 - X2 * X2 * X2
                if B1 == B2 and B1 != 0:
                    b_matches += 1
                    matched_logB.append(math.log2(abs(B1)))
                    if detect_small_dependence((X1, Y1), (X2, Y2), (0, 0, 0, 0, B1), max_m=10) is not None:
                        dep_hits += 1
        p_match = b_matches / total_u_trials
        row = {
            'p': p, 'n': n, 'total_u_trials': total_u_trials,
            'exact_B_matches': b_matches, 'P_B_match': round(p_match, 7),
            'P_B_match_times_p2': round(p_match * p * p, 2),
            'dep_hits_given_B_match': dep_hits,
            'P_dep_given_B_match': round(dep_hits / b_matches, 4) if b_matches else None,
            'P_dep_overall': round(dep_hits / total_u_trials, 8),
            'mean_log2_abs_B': round(sum(matched_logB) / len(matched_logB), 2) if matched_logB else None,
        }
        mordell_xedni.append(row)
        print(
            f'  j=0 Mordell-Xedni p={p:3d}: B1==B2 hits={b_matches:4d}/{total_u_trials} '
            f'(P={p_match:.6f}, P*p^2={p_match*p*p:.2f}) | dep|match={dep_hits}/{b_matches} '
            f'(P_overall={dep_hits/total_u_trials:.7f})',
            flush=True,
        )
    return {'inverse_catalog': catalog_results, 'direct_j0_mordell_xedni': mordell_xedni}


# ---------------------------------------------------------------------------
# Probe 2: Odd-Character Weil-Deligne Spectrum & Iterated Halving-Orbit Oracle
# ---------------------------------------------------------------------------
def run_probe2_odd_y_and_halving_oracle() -> dict:
    print('\n=== NOVEL PROBE 2: ODD-y WEIL-DELIGNE SPECTRUM & HALVING-ORBIT PARITY/MSB ORACLE ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [suite['b10_p823_secp'], suite['b14_p8467_secp'], suite['b17_p131371_secp']]

    spectral_results = []
    oracle_results = []

    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        # Generate full group trajectory k = 0..n-1
        xs = np.zeros(n, dtype=np.int64)
        ys = np.zeros(n, dtype=np.int64)
        cur = None
        for k in range(1, n):
            cur = ec_add7(cur, G, p)
            xs[k] = cur[0]
            ys[k] = cur[1]

        # 2A: Exact complete-group DFT of ODD signals on Z/nZ:
        #   - chi_y(k)  = (y(kG) / p) in {-1, +1}  [EXACT ODD character since p == 3 mod 4 -> (-1/p) = -1!]
        #   - sgn_y(k)  = +1 if y(kG) < p/2 else -1 [EXACT ODD archimedean sign!]
        #   - ctrl_odd  = random odd GLV-3 invariant +-1 signal (matched symmetry control!)
        chi_y = np.zeros(n, dtype=np.float64)
        sgn_y = np.zeros(n, dtype=np.float64)
        exp_qr = (p - 1) // 2
        for k in range(1, n):
            yv = int(ys[k])
            chi_y[k] = 1.0 if pow(yv, exp_qr, p) == 1 else -1.0
            sgn_y[k] = 1.0 if yv < p // 2 else -1.0

        # Verify exact oddness: chi_y[n-k] == -chi_y[k] and sgn_y[n-k] == -sgn_y[k]!
        assert np.all(chi_y[1:] == -chi_y[:0:-1])
        assert np.all(sgn_y[1:] == -sgn_y[:0:-1])

        # Matched random odd + GLV-3 invariant control:
        # Note: GLV beta*x keeps y UNCHANGED! So chi_y and sgn_y are BOTH odd AND GLV-3 invariant!
        # Find GLV eigenvalue lam with lam^2 + lam + 1 == 0 mod n
        lam = int(sp.ntheory.residue_ntheory.sqrt_mod(-3, n))
        lam = ((lam - 1) * pow(2, -1, n)) % n
        assert (lam * lam + lam + 1) % n == 0

        rng = random.Random(4040 + p)
        ctrl_odd_glv = np.zeros(n, dtype=np.float64)
        visited = np.zeros(n, dtype=bool)
        for k in range(1, n):
            if visited[k]:
                continue
            val = 1.0 if rng.randrange(2) else -1.0
            for mult in (1, lam, (lam * lam) % n):
                kp = (k * mult) % n
                km = (n - kp) % n
                ctrl_odd_glv[kp] = val
                ctrl_odd_glv[km] = -val
                visited[kp] = True
                visited[km] = True

        def dft_stats(sig: np.ndarray) -> dict:
            F = np.fft.rfft(sig)
            pwr = (np.abs(F[1:]) ** 2) / p  # exclude DC (which is 0 for odd signals)
            return {
                'max_pwr_over_p': round(float(np.max(pwr)), 4),
                'mean_pwr_over_p': round(float(np.mean(pwr)), 4),
                'p99_pwr_over_p': round(float(np.percentile(pwr, 99)), 4),
            }

        st_chi_y = dft_stats(chi_y)
        st_sgn_y = dft_stats(sgn_y)
        st_ctrl = dft_stats(ctrl_odd_glv)
        spectral_results.append({
            'bits': p.bit_length(), 'p': p, 'n': n,
            'chi_y_odd': st_chi_y, 'sgn_y_odd': st_sgn_y, 'random_odd_glv3_ctrl': st_ctrl,
        })
        print(
            f"  {p.bit_length():2d}b (p={p:6d}): max|DFT|^2/p | chi_p(y)={st_chi_y['max_pwr_over_p']:6.3f} | "
            f"sgn(y)={st_sgn_y['max_pwr_over_p']:6.3f} | rand_odd_glv3={st_ctrl['max_pwr_over_p']:6.3f}",
            flush=True,
        )

        # 2B: Exact Parity (k mod 2) & Half-Range (k < n/2) Oracle Audit!
        # Targets (both +-1, exact ODD functions of k since n is odd!):
        ks = np.arange(1, n)
        lsb_k = np.where((ks & 1) == 0, 1.0, -1.0)       # +1 if k even, -1 if k odd
        msb_k = np.where(ks < (n / 2.0), 1.0, -1.0)      # +1 if k < n/2, -1 if k > n/2
        # Verify BOTH lsb_k and msb_k are odd under k -> n - k:
        assert np.all(lsb_k == -lsb_k[::-1]) and np.all(msb_k == -msb_k[::-1])

        # Verify theorem: ANY function of x alone (e.g. chi_p(x), x < p/2, x mod 2) has EXACT 0.0000 corr!
        x_even_feat = np.where(xs[1:] < p // 2, 1.0, -1.0)
        corr_x_lsb = float(np.mean(x_even_feat * lsb_k))
        corr_x_msb = float(np.mean(x_even_feat * msb_k))
        assert abs(corr_x_lsb) < 1e-12 and abs(corr_x_msb) < 1e-12

        # Now test ODD features of y(R) AND iterated halving walk {chi_p(y(2^-j R))}:
        inv2 = (n + 1) // 2
        # Compute halving map index: h(k) = (k * inv2) % n
        # Notice: if k is even, h(k) = k/2 < n/2; if k is odd, h(k) = (k + n)/2 > n/2!
        # So halving maps LSB(k) <-> MSB(k/2)!!
        # Test features:
        #  f0: chi_p(y(R))
        #  f1: sgn(y(R)) = 1[y < p/2] - 1[y > p/2]
        #  f2: y(R) mod 2 (odd since p is odd: (p - y) mod 2 = 1 - (y mod 2)!)
        #  f3: chi_p(y(R/2))
        #  f4: halving-walk sum_{j=0..7} chi_p(y(2^-j R)) / sqrt(8)
        #  f5: halving-cubic C_R(x) discriminant Legendre symbol (check if even or odd -> wait, C_R depends ONLY on x_R -> EVEN!)
        y_lsb = np.where((ys[1:] & 1) == 0, 1.0, -1.0)
        h_idx = (ks * inv2) % n
        chi_y_half = chi_y[h_idx]
        walk_sum = np.zeros(n - 1, dtype=np.float64)
        cur_idx = ks.copy()
        for _ in range(8):
            walk_sum += chi_y[cur_idx]
            cur_idx = (cur_idx * inv2) % n
        walk_sum /= math.sqrt(8.0)

        feats = {
            'x_lt_p2_even_theorem_check': x_even_feat,
            'chi_p_y': chi_y[1:],
            'sgn_y_lt_p2': sgn_y[1:],
            'y_mod_2': y_lsb,
            'chi_p_y_of_R_half': chi_y_half,
            'halving8_chi_y_walk': walk_sum,
        }
        se = 1.0 / math.sqrt(n - 1)
        f_stats = {}
        for fn, fv in feats.items():
            c_lsb = float(np.mean(fv * lsb_k))
            c_msb = float(np.mean(fv * msb_k))
            f_stats[fn] = {
                'corr_LSB': round(c_lsb, 5), 'z_LSB': round(c_lsb / se, 2),
                'corr_MSB': round(c_msb, 5), 'z_MSB': round(c_msb / se, 2),
            }
        oracle_results.append({'bits': p.bit_length(), 'p': p, 'n': n, 'null_se': round(se, 5), 'features': f_stats})
        print(
            f"  Oracle {p.bit_length():2d}b (1/sqrt(n)={se:.4f}): "
            f"chi(y) LSB z={f_stats['chi_p_y']['z_LSB']:+.2f} MSB z={f_stats['chi_p_y']['z_MSB']:+.2f} | "
            f"sgn(y) LSB z={f_stats['sgn_y_lt_p2']['z_LSB']:+.2f} MSB z={f_stats['sgn_y_lt_p2']['z_MSB']:+.2f} | "
            f"half8 LSB z={f_stats['halving8_chi_y_walk']['z_LSB']:+.2f} MSB z={f_stats['halving8_chi_y_walk']['z_MSB']:+.2f}",
            flush=True,
        )

    return {
        'odd_x_zero_correlation_theorem': (
            'Because n = #E(F_p) is odd, the negation map k -> n - k flips BOTH parity (k mod 2) '
            'and half-range (1[k < n/2]) while leaving x(kG) invariant. Hence EVERY function of x(R) alone '
            '(including halving-cubic C_R(x) invariants) has identically zero correlation with both LSB(k) and MSB(k).'
        ),
        'odd_y_spectral_tomography': spectral_results,
        'parity_msb_oracle_audit': oracle_results,
    }


# ---------------------------------------------------------------------------
# Probe 3: Somos-4 / EDS Berlekamp-Massey Linear Complexity Audit over F_p
# ---------------------------------------------------------------------------
def berlekamp_massey_fp(seq: list[int], p: int) -> int:
    """Exact Berlekamp-Massey linear complexity over F_p."""
    C = [1]
    B = [1]
    L = 0
    m = 1
    b = 1
    for N, sN in enumerate(seq):
        d = sN
        for i in range(1, L + 1):
            d = (d + C[i] * seq[N - i]) % p
        if d == 0:
            m += 1
        else:
            T = C[:]
            coef = (d * pow(b, -1, p)) % p
            if len(C) < len(B) + m:
                C.extend([0] * (len(B) + m - len(C)))
            for i, bi in enumerate(B):
                C[i + m] = (C[i + m] - coef * bi) % p
            if 2 * L <= N:
                L = N + 1 - L
                B = T
                b = d
                m = 1
            else:
                m += 1
    return L


def compute_eds_sequence_mod_p(G: tuple[int, int], p: int, length: int) -> list[int]:
    """Compute exact Elliptic Divisibility Sequence psi_j(G) mod p for y^2 = x^3 + 7 (a=0, b=7)
    using the exact Somos-4 recurrence:
      psi_0 = 0, psi_1 = 1, psi_2 = 2*y, psi_3 = 3*x^4 + 12*b*x = 3*x*(x^3 + 28),
      psi_4 = 4*y*(x^6 + 20*b*x^3 - 8*b^2) = 4*y*(x^6 + 140*x^3 - 392)
    and for j >= 5: psi_j = (psi_{j-1} * psi_{j-3} * psi_2^2? No, standard Somos-4:
      psi_{m+2}*psi_{m-2} = psi_2^2 * psi_{m+1}*psi_{m-1} - psi_3 * psi_1 * psi_m^2 ?
      Wait: exact elliptic Somos-4 identity (Ward 1948, with psi_1 = 1):
        psi_{m+2}*psi_{m-2} = (psi_2^2)*psi_{m+1}*psi_{m-1} - (psi_3*psi_1)*psi_m^2 ?
      Check at m=3: psi_5 * psi_1 = psi_2^2 * psi_4 * psi_2 - psi_3 * psi_3^2? NO!
      Check Ward's exact identity: psi_{m+n}*psi_{m-n} = psi_{m+1}*psi_{m-1}*psi_n^2 - psi_{n+1}*psi_{n-1}*psi_m^2!
      Plug n = 2 (with psi_1 = 1):
        psi_{m+2}*psi_{m-2} = (psi_2^2)*psi_{m+1}*psi_{m-1} - (psi_3)*psi_m^2  (EXACT!)
      Wait: verify at m=3 (gives psi_5): psi_5*1 = psi_2^2 * psi_4 * psi_2 - psi_3^3 = psi_4*psi_2^3 - psi_3^3 (EXACT!).
      Verify on E: y^2 = x^3 + 7 that x(jG) = x - (psi_{j-1}*psi_{j+1}) / psi_j^2!
    """
    x, y = G
    b = 7
    psi = [0] * (length + 1)
    psi[0] = 0
    psi[1] = 1
    psi[2] = (2 * y) % p
    psi[3] = (3 * pow(x, 4, p) + 12 * b * x) % p
    psi[4] = (4 * y * (pow(x, 6, p) + 20 * b * pow(x, 3, p) - 8 * b * b)) % p
    c_alpha = (psi[2] * psi[2]) % p
    c_beta = (-psi[3]) % p
    for j in range(5, length + 1):
        # m = j - 2: psi_j * psi_{j-4} = c_alpha * psi_{j-1} * psi_{j-3} + c_beta * psi_{j-2}^2
        denom = psi[j - 4]
        if denom == 0:
            # Handle zero divisor via Ward's n=3 identity:
            # psi_j * psi_{j-6} = psi_3^2 * psi_{j-2} * psi_{j-4} - psi_4 * psi_2 * psi_{j-3}^2?
            # Careful: for n=3, m=j-3: psi_{m+3}*psi_{m-3} = psi_{m+1}*psi_{m-1}*psi_3^2 - psi_4*psi_2*psi_m^2
            denom3 = psi[j - 6]
            num3 = (psi[j - 2] * psi[j - 4] * psi[3] * psi[3] - psi[4] * psi[2] * psi[j - 3] * psi[j - 3]) % p
            psi[j] = (num3 * pow(denom3, -1, p)) % p
        else:
            num = (c_alpha * psi[j - 1] * psi[j - 3] + c_beta * psi[j - 2] * psi[j - 2]) % p
            psi[j] = (num * pow(denom, -1, p)) % p
    # Verify exact Ward x-coordinate identity for j = 2..min(10, length-1):
    P = ec_add7(G, G, p)
    for j in range(2, min(10, length)):
        if P is not None and psi[j] != 0:
            xj_eds = (x - psi[j - 1] * psi[j + 1] * pow((psi[j] * psi[j]) % p, -1, p)) % p
            assert xj_eds == P[0], f'EDS mismatch at j={j}: {xj_eds} != {P[0]}'
        P = ec_add7(P, G, p)
    return psi[1:]


def run_probe3_somos4_berlekamp_massey() -> dict:
    print('\n=== NOVEL PROBE 3: SOMOS-4 EDS BERLEKAMP-MASSEY LINEAR COMPLEXITY AUDIT ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [suite['b6_p43_b7'], suite['b7_p67_secp'], suite['b10_p823_secp']]
    results = []
    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        # Use sequence length L = min(2*n, 600) (for p=43, 67 we test FULL 2*n period; for p=823 we test 600 terms!)
        seq_len = min(2 * n, 600)
        eds = compute_eds_sequence_mod_p(G, p, seq_len)
        # Also compute x(jG) sequence (set 0 at O), and cross-sum x(jG) + x((k+j)G) for secret k
        rng = random.Random(5050 + p)
        k_sec = rng.randrange(5, n - 5)
        xs = []
        P = None
        for j in range(1, seq_len + 1):
            P = ec_add7(P, G, p)
            xs.append(0 if P is None else P[0])
        R = ec_mul7(G, k_sec, p)
        x_shift = []
        Q = R
        for j in range(1, seq_len + 1):
            Q = ec_add7(Q, G, p)
            x_shift.append(0 if Q is None else Q[0])
        cross_sum = [(xs[i] + x_shift[i]) % p for i in range(seq_len)]
        rand_ctrl = [rng.randrange(p) for _ in range(seq_len)]

        # Also test periodic random sequence of exact period n (for fair comparison when seq_len == 2*n!)
        rand_per_n = [rng.randrange(p) for _ in range(n)]
        rand_per_seq = [rand_per_n[i % n] for i in range(seq_len)]

        l_eds = berlekamp_massey_fp(eds, p)
        l_x = berlekamp_massey_fp(xs, p)
        l_cross = berlekamp_massey_fp(cross_sum, p)
        l_rand = berlekamp_massey_fp(rand_ctrl, p)
        l_rand_per = berlekamp_massey_fp(rand_per_seq, p)

        # Check EDS exact quasi-period: psi_{n} == 0 mod p, and psi_{n+j} = c^j * psi_j (or similar)!
        psi_at_n = eds[n - 1] if len(eds) >= n else None
        row = {
            'p': p, 'n': n, 'seq_len': seq_len,
            'L_BM_somos4_eds': l_eds, 'L_BM_x_coord': l_x,
            'L_BM_cross_sum': l_cross, 'L_BM_random_iid': l_rand,
            'L_BM_random_period_n': l_rand_per,
            'psi_n_mod_p': psi_at_n,
            'ratio_eds_over_half_len': round(l_eds / (seq_len / 2.0), 4),
            'ratio_x_over_n': round(l_x / n, 4),
        }
        results.append(row)
        print(
            f'  p={p:3d} (n={n:3d}, len={seq_len:3d}): L_BM(Somos-4 EDS)={l_eds:3d} | '
            f'L_BM(x(jG))={l_x:3d} | L_BM(cross)={l_cross:3d} | '
            f'L_BM(rand_per_n)={l_rand_per:3d} | L_BM(rand_iid)={l_rand:3d} | psi_n={psi_at_n}',
            flush=True,
        )
    return {'results': results}


def main():
    t0 = time.perf_counter()
    res = {
        'probe1_mordell_sextic_xedni': run_probe1_mordell_sextic_xedni(),
        'probe2_odd_y_halving_oracle': run_probe2_odd_y_and_halving_oracle(),
        'probe3_somos4_berlekamp_massey': run_probe3_somos4_berlekamp_massey(),
    }
    res['elapsed_sec'] = round(time.perf_counter() - t0, 3)
    out = ROOT / 'novel_probes_1_2_3_results.json'
    out.write_text(json.dumps(res, indent=2))
    print(f'\nSaved {out} in {res["elapsed_sec"]:.2f}s', flush=True)


if __name__ == '__main__':
    main()
