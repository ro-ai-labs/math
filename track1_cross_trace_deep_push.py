#!/usr/bin/env python3
"""TRACK 1 DEEP PUSH ON THE p-ADIC ELLIPTIC-UNIT CROSS-TRACE THEOREM:
  1. EXP 1A — THE y-COORDINATE CROSS-TRACE T_y(G, R) = sum_{m=1}^{(n-1)/2} y~(mR) / y~(mG):
     Tests whether:
       (i)   T_y(G, R) in 3 * Z[omega] (ZERO denominator, exact global elliptic-unit trace!),
       (ii)  T_y(G, R) == -1 / (2 * k^3) (mod pi_p - 1) FOR EVERY k = 1..n-1,
       (iii) T_x(G, R) / T_y(G, R) == k (mod pi_p - 1) — SIGN-FREE EXACT LINEAR RECOVERY OF k
             (NO square root, NO +- ambiguity!), certified 100% blind in pure Z/p^4 Z!
  2. EXP 1B — POLE-CANCELED PURE-INTEGER CROSS-TRACES:
     Tests T_canc(G, R) = (T_x(G, R) - 4*T_x(G, 2*R)) / (pi_p - 1) in 3*Z[omega] (canceling the
     leading 1/z^2 pole identically!) AND T_canc3 = (T_x(R) - 9*T_x(3R)) / (pi_p - 1) AND
     second-order pole cancellation! Measures exact archimedean height scaling vs n (does canceling
     the pole drop |T| from O(n) down to O(sqrt(n)), so mod p^1 suffices?!), AND checks its exact
     congruence mod (pi_p - 1) (does it give k^4 mod n?!).
  3. EXP 1C — NON-CM CONTRAST (NIST-CLASS y^2 = x^3 + x + 1) & B x B BSGS-GRID RANK AUDIT:
     (i)  Proves empirically that on a non-CM curve (j != 0, 1728, h(Z[pi_p]) > 1), the naive lift
          mod p^3 FAILS to produce a small global integer T(G, R) — confirming our theorem is a
          genuinely special CM (h = 1) property of secp256k1's j = 0!
     (ii) Computes exact F_p-rank of the B x B grid matrix M_trace[a, b] = x(aR + bBR) / x(aG + bBG)
          (B = floor(sqrt((n-1)/2))) on 10b & 14b curves to test for low-rank sub-O(n) summation.
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import flint
import mpmath as mp
import numpy as np
import sympy as sp

from blueprint_obj1_cm_comparison_microscope import (
    canonical_padic_deuring_lift,
    complete_add_mod_M,
    find_frobenius_eisenstein,
    recognize_eisenstein_int,
)
from elliptic_cross_trace_probe import find_ordinary_curves_ladder
from elliptic_unit_trace_blind_recovery import (
    hensel_lift_omega,
    recover_eisenstein_from_mod_pi3,
)
from holy_grail_pgl3_lll_cubic_xedni import ec_add7
from wall_breaker_crack1_msolve_and_factor_bases import find_e7_prime_order


def wp_and_wpp_e7_setup(dps: int = 160):
    """High-precision setup returning BOTH x = wp_{E_7}(u) AND y = (1/2)*wp'_{E_7}(u) on y^2 = x^3 + 7!"""
    mp.mp.dps = dps
    omega = mp.mpc(-mp.mpf(1) / 2, mp.sqrt(3) / 2)
    q = mp.exp(1j * mp.pi * omega)
    t2 = mp.jtheta(2, 0, q)
    t3 = mp.jtheta(3, 0, q)
    t4 = mp.jtheta(4, 0, q)
    pi2 = mp.pi ** 2
    e1 = (pi2 / 3) * (t3**4 + t4**4)
    e2 = (pi2 / 3) * (t2**4 - t4**4)
    e3 = -(pi2 / 3) * (t2**4 + t3**4)
    g3 = 4 * e1 * e2 * e3
    c_scale = (g3 / mp.mpf(-28)) ** (mp.mpf(1) / 6)
    c_inv2 = c_scale ** (-2)
    c_inv3 = c_scale ** (-3)
    # Note: wp'(u; 1, tau) = -2 * pi^3 * (t2*t3*t4)^2 * (th2(pi*u)*th3(pi*u)*th4(pi*u)) / th1(pi*u)^3
    # Verify exact sign and normalization via numerical derivative & y^2 == x^3 + 7!
    th1p0 = mp.jtheta(1, 0, q, 1)  # = t2 * t3 * t4

    def xy_e7(u):
        pu = mp.pi * u
        s1 = mp.jtheta(1, pu, q)
        s4 = mp.jtheta(4, pu, q)
        s1p = mp.jtheta(1, pu, q, 1)
        s4p = mp.jtheta(4, pu, q, 1)
        ratio = s4 / s1
        wp_std = e3 + (mp.pi * t2 * t3 * ratio) ** 2
        # Exact derivative d/du of wp_std(u):
        wpp_std = 2 * ((mp.pi * t2 * t3) ** 2) * ratio * mp.pi * (s4p * s1 - s4 * s1p) / (s1 * s1)
        x = c_inv2 * wp_std
        y = mp.mpf('0.5') * c_inv3 * wpp_std
        return x, y

    # Certify exact identity y^2 == x^3 + 7 AND oddness y(-u) == -y(u) AND wp'(u) ~ -2/z^3!
    xt, yt = xy_e7(mp.mpf('0.17') + mp.mpf('0.09') * omega)
    assert abs(yt**2 - (xt**3 + 7)) < mp.mpf('1e-130'), f'y^2 != x^3 + 7: {abs(yt**2 - (xt**3 + 7))}'
    xt2, yt2 = xy_e7(-(mp.mpf('0.17') + mp.mpf('0.09') * omega))
    assert abs(xt - xt2) < mp.mpf('1e-130') and abs(yt + yt2) < mp.mpf('1e-130')
    return omega, xy_e7


# ---------------------------------------------------------------------------
# EXP 1A & 1B: Exact Complex & Pure p-adic Audit of T_y, Sign-Free T_x/T_y == k, & Pole-Canceled T_canc!
# ---------------------------------------------------------------------------
def run_exp1a_1b() -> list[dict]:
    print('=== EXP 1A & 1B: T_y (SIGN-FREE LINEAR k = T_x/T_y!) & POLE-CANCELED CROSS-TRACES ===', flush=True)
    omega, xy_e7 = wp_and_wpp_e7_setup(dps=160)
    curves = find_ordinary_curves_ladder()[:6]
    out = []

    for p, n, G in curves:
        deg = (n - 1) // 2
        a_pi, b_pi = find_frobenius_eisenstein(p, n)[0]
        pi_m1 = (a_pi + b_pi * omega) - 1
        lam_pi = (-(a_pi - 1) * pow(b_pi, -1, n)) % n

        # Complex coordinates (x[m], y[m]) for m = 1..n-1 (preserving exact odd sign y[n-m] = -y[m]!)
        cx, cy = {}, {}
        for m in range(1, deg + 1):
            xv, yv = xy_e7(mp.mpf(m) / pi_m1)
            cx[m] = cx[n - m] = xv
            cy[m] = yv
            cy[n - m] = -yv

        # 1. Compute T_x[k] and T_y[k] for ALL k = 1..n-1 (NOT just 1..deg, to test FULL SIGN RECOVERY k vs n-k!)
        Tx_ex, Ty_ex = {}, {}
        ty_err_max = 0.0
        ty_all_3Zw = True
        ty_cong_ok = 0
        sign_free_ok = 0
        ty_mags = []

        for k in range(1, n):
            sx = mp.fsum(cx[(k * m) % n] / cx[m] for m in range(1, deg + 1))
            sy = mp.fsum(cy[(k * m) % n] / cy[m] for m in range(1, deg + 1))
            ux, vx, errx = recognize_eisenstein_int(sx, omega)
            uy, vy, erry = recognize_eisenstein_int(sy, omega)
            assert errx < 1e-100
            ty_err_max = max(ty_err_max, erry)
            if erry >= 1e-100 or uy % 3 != 0 or vy % 3 != 0:
                ty_all_3Zw = False
            Tx_ex[k] = (ux, vx)
            Ty_ex[k] = (uy, vy)
            if k not in (1, n - 1):
                ty_mags.append(math.sqrt(uy * uy - uy * vy + vy * vy))
            # Check T_y(k) == -1 / (2 * k^3) mod (pi_p - 1)!
            tx_n = (ux + vx * lam_pi) % n
            ty_n = (uy + vy * lam_pi) % n
            if (2 * pow(k, 3, n) * ty_n + 1) % n == 0:
                ty_cong_ok += 1
            # Check SIGN-FREE EXACT RATIO: T_x / T_y == k mod n (distinguishing k from n - k!!)!
            if ty_n != 0 and (tx_n * pow(ty_n, -1, n)) % n == k:
                sign_free_ok += 1

        # 2. Check Pole-Canceled Cross-Traces:
        #    T_canc2(k) = (T_x(k) - 4 * T_x(2k)) / (pi_p - 1)   (cancels leading 1/z^2 pole!)
        #    T_canc2_norm = |T_canc2(k)| -> DOES IT DROP FROM O(n) TO O(sqrt(n))?!
        #    Also check T_canc2 mod (pi_p - 1): does it depend on k^4 mod n?!
        #    AND check 2nd-order pole cancel: T_x(k) - 4*T_x(2k) has leading term -63 k^4 z^4 ->
        #    what about T_y(k) - 8*T_y(2k) (cancels 1/z^3 pole of y!!)?
        canc2_int_ok = True
        canc2_mags = []
        canc2_mod_n = []
        canc2_err_max = 0.0
        for k in range(1, deg + 1):
            ux1, vx1 = Tx_ex[k]
            ux2, vx2 = Tx_ex[(2 * k) % n]
            diff_val = (ux1 - 4 * ux2) + (vx1 - 4 * vx2) * omega
            q_val = diff_val / pi_m1
            uq, vq, errq = recognize_eisenstein_int(q_val, omega)
            canc2_err_max = max(canc2_err_max, errq)
            if errq >= 1e-100:
                canc2_int_ok = False
            if k >= 2:
                canc2_mags.append(math.sqrt(uq * uq - uq * vq + vq * vq))
                canc2_mod_n.append((uq + vq * lam_pi) % n)

        # Check whether canc2_mod_n == c * k^4 mod n or c / k^4 mod n or random!
        c_k4_const = len({(canc2_mod_n[i] * pow(i + 2, 4, n)) % n for i in range(len(canc2_mod_n))})
        c_k_inv4 = len({(canc2_mod_n[i] * pow(pow(i + 2, 4, n), -1, n)) % n for i in range(len(canc2_mod_n))})

        # 3. LIVE PURE p-ADIC SIGN-FREE BLIND KEY RECOVERY mod p^4 (testing ALL n-1 keys k = 1..n-1, NO +- ambiguity!)
        prec = 4
        M4 = p ** prec
        G_xc, G_yc = canonical_padic_deuring_lift(G[0], G[1], p, n, prec=prec)
        G_proj = (G_xc, G_yc, 1)
        lx, ly = {}, {}
        cur = (0, 1, 0)
        for m in range(1, n):
            cur = complete_add_mod_M(cur, G_proj, M4)
            invZ = pow(cur[2], -1, M4)
            lx[m] = (cur[0] * invZ) % M4
            ly[m] = (cur[1] * invZ) % M4

        # Calibrate (om_p, lam_pi) using public k = 2 check on T_x and T_y!
        g_p = int(sp.primitive_root(p))
        b1_0 = pow(g_p, (p - 1) // 3, p)
        om_cands = [hensel_lift_omega(b1_0, p, prec), hensel_lift_omega((b1_0 * b1_0) % p, p, prec)]
        sols_pi = find_frobenius_eisenstein(p, n)
        s2x = sum((lx[(2 * m) % n] * pow(lx[m], -1, M4)) % M4 for m in range(1, deg + 1)) % M4
        s2y = sum((ly[(2 * m) % n] * pow(ly[m], -1, M4)) % M4 for m in range(1, deg + 1)) % M4
        cal = None
        for om_p in om_cands:
            u2x, v2x = recover_eisenstein_from_mod_pi3(s2x, om_p, p, prec=prec)
            u2y, v2y = recover_eisenstein_from_mod_pi3(s2y, om_p, p, prec=prec)
            if u2x % 3 != 0 or u2y % 3 != 0:
                continue
            for (ap, bp) in sols_pi:
                lp = (-(ap - 1) * pow(bp, -1, n)) % n
                t2x_n = (u2x + v2x * lp) % n
                t2y_n = (u2y + v2y * lp) % n
                if t2y_n != 0 and (t2x_n * pow(t2y_n, -1, n)) % n == 2 and (2 * 4 * t2x_n + 1) % n == 0:
                    cal = (om_p, lp)
                    break
            if cal: break
        assert cal is not None, f'Calibration failed on p={p}, n={n}!'
        om_p4, lp4 = cal

        # Test sign-free blind recovery on 20 random keys (including BOTH k < n/2 and k > n/2!)
        rng = random.Random(700 + n) if 'random' in globals() else __import__('random').Random(700 + n)
        test_ks = list(range(1, n)) if n <= 40 else rng.sample(range(1, n), 24)
        blind_exact_signfree = 0
        for ks in test_ks:
            sx4 = sum((lx[(ks * m) % n] * pow(lx[m], -1, M4)) % M4 for m in range(1, deg + 1)) % M4
            sy4 = sum((ly[(ks * m) % n] * pow(ly[m], -1, M4)) % M4 for m in range(1, deg + 1)) % M4
            ux, vx = recover_eisenstein_from_mod_pi3(sx4, om_p4, p, prec=prec)
            uy, vy = recover_eisenstein_from_mod_pi3(sy4, om_p4, p, prec=prec)
            tx_n = (ux + vx * lp4) % n
            ty_n = (uy + vy * lp4) % n
            k_rec = (tx_n * pow(ty_n, -1, n)) % n
            if k_rec == ks:
                blind_exact_signfree += 1

        rms_ty = math.sqrt(sum(v * v for v in ty_mags) / len(ty_mags))
        max_ty = max(ty_mags)
        rms_c2 = math.sqrt(sum(v * v for v in canc2_mags) / len(canc2_mags))
        max_c2 = max(canc2_mags)

        row = {
            'p': p, 'n': n,
            'Ty_in_3Zw': ty_all_3Zw, 'Ty_err': float(f'{ty_err_max:.2e}'),
            'Ty_cong_exact': f'{ty_cong_ok}/{n-1}',
            'sign_free_Tx_over_Ty_eq_k': f'{sign_free_ok}/{n-1}',
            'blind_p4_signfree': f'{blind_exact_signfree}/{len(test_ks)}',
            'rms_Ty': round(rms_ty, 1), 'rms_Ty_over_n15': round(rms_ty / (n ** 1.5), 3),
            'max_Ty_over_p2': round(max_ty / (p ** 2), 4),
            'Tcanc2_exact_in_Z_w': canc2_int_ok,
            'rms_Tcanc2': round(rms_c2, 2), 'rms_Tcanc2_over_sqrt_n': round(rms_c2 / math.sqrt(n), 3),
            'max_Tcanc2_over_sqrt_p': round(max_c2 / math.sqrt(p), 3),
            'Tcanc2_mod_pim1_distinct_k4': c_k4_const, 'distinct_inv_k4': c_k_inv4,
        }
        out.append(row)
        print(
            f"  p={p:3d} n={n:3d}: Ty in 3Z[w]={ty_all_3Zw} | Ty=-1/2k^3:{ty_cong_ok}/{n-1} | Tx/Ty==k:{sign_free_ok}/{n-1} | "
            f"BLIND p^4={blind_exact_signfree}/{len(test_ks)} | RMS|Ty|={rms_ty:7.1f} (={rms_ty/n**1.5:.2f}n^1.5) | "
            f"Tcanc2 in Z[w]={canc2_int_ok} RMS={rms_c2:5.1f} (={rms_c2/math.sqrt(n):.2f}*sqrt(n)!! max/sqrt(p)={max_c2/math.sqrt(p):.2f}) [k4_uniq={c_k4_const}]",
            flush=True,
        )

    # Fit exact scaling exponents for RMS|T_y| and RMS|T_canc2| vs n (n >= 31)!
    pts_y = [(math.log(r['n']), math.log(r['rms_Ty'])) for r in out if r['n'] >= 31]
    pts_c = [(math.log(r['n']), math.log(r['rms_Tcanc2'])) for r in out if r['n'] >= 31]
    sl_y, _ = np.polyfit([a for a, _ in pts_y], [b for _, b in pts_y], 1)
    sl_c, _ = np.polyfit([a for a, _ in pts_c], [b for _, b in pts_c], 1)
    print(f'  EXACT SCALING (n=31..199): RMS|T_y| ~ n^{sl_y:.3f} | RMS|T_canc2| ~ n^{sl_c:.3f} !!', flush=True)
    return out


# ---------------------------------------------------------------------------
# EXP 1C: Non-CM Contrast (y^2 = x^3 + x + 1) & B x B BSGS-Grid Matrix Rank Audit
# ---------------------------------------------------------------------------
def exp1c_non_cm_and_grid_rank() -> dict:
    print('\n=== EXP 1C: NON-CM CURVE CONTRAST & B x B BSGS-GRID RANK AUDIT OF M_trace[a, b] ===', flush=True)

    # 1. Non-CM curve E_nc: y^2 = x^3 + x + 1 over F_43 (check order & naive p^3 lift!)
    # Find small prime p ~ 40..70 where E_nc: y^2 = x^3 + x + 1 has prime order n != p and j != 0, 1728!
    from bridge2_xedni_rank_suppression import gw_add_mod, gw_mul_mod
    found_nc = None
    for p in sp.primerange(37, 150):
        p = int(p)
        if pow(3, (p - 1) // 2, p) != p - 1:
            continue  # ensure x = 0 is NOT on y^2 = x^3 + x + 3!
        cnt = 1
        G = None
        for x in range(p):
            rhs = (x**3 + x + 3) % p
            if rhs == 0: cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
                if G is None: G = (x, int(sp.sqrt_mod(rhs, p)))
        if sp.isprime(cnt) and cnt != p:
            t = p + 1 - cnt
            D = t * t - 4 * p
            found_nc = (p, cnt, G, D)
            break
    p_nc, n_nc, G_nc, D_nc = found_nc
    # Naive Hensel lift to E_nc(Z/p^3 Z)[n] (NOT the canonical Deuring lift because h(D_nc) > 1 or j_canon != j(E_nc)!)
    M3 = p_nc ** 3
    x0, y0 = G_nc
    y = y0
    cm = p_nc
    while cm < M3:
        nm = min(M3, cm * cm)
        fv = (y * y - (pow(x0, 3, nm) + x0 + 3)) % nm
        y = (y - fv * pow((2 * y) % nm, -1, nm)) % nm
        cm = nm
    # Multiply by p^2 then (p^2)^-1 mod n on y^2 = x^3 + x + 1 mod p^3 using complete projective RCB Algorithm 1 (a=1, b=1)!
    def rcb_add_general(P, Q, a_c: int, b_c: int, M: int):
        X1, Y1, Z1 = P
        X2, Y2, Z2 = Q
        b3 = (3 * b_c) % M
        t0 = (X1 * X2) % M; t1 = (Y1 * Y2) % M; t2 = (Z1 * Z2) % M
        t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % M
        t4 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % M
        t5 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % M
        Y3 = (a_c * t5 + b3 * t2) % M
        X3 = (t1 - Y3) % M
        Y3 = (t1 + Y3) % M
        Z3 = (t1 * Y3) % M
        # Use exact Algorithm 1 from Renes-Costello-Batina (2015) for short Weierstrass y^2 = x^3 + a*x + b:
        t0 = (X1 * X2) % M; t1 = (Y1 * Y2) % M; t2 = (Z1 * Z2) % M
        t3 = (X1 + Y1) % M; t4 = (X2 + Y2) % M; t3 = (t3 * t4) % M
        t4 = (t0 + t1) % M; t3 = (t3 - t4) % M
        t4 = (X1 + Z1) % M; t5 = (X2 + Z2) % M; t4 = (t4 * t5) % M
        t5 = (t0 + t2) % M; t4 = (t4 - t5) % M
        t5 = (Y1 + Z1) % M; X3 = (Y2 + Z2) % M; t5 = (t5 * X3) % M
        X3 = (t1 + t2) % M; t5 = (t5 - X3) % M
        Z3 = (a_c * t4) % M; X3 = (b3 * t2) % M; Z3 = (X3 + Z3) % M
        X3 = (t1 - Z3) % M; Z3 = (t1 + Z3) % M; Y3 = (X3 * Z3) % M
        t1 = (t0 + t0) % M; t1 = (t1 + t0) % M
        t2 = (a_c * t2) % M; t4 = (b3 * t4) % M
        t1 = (t1 + t2) % M; t2 = (t0 - t2) % M; t2 = (a_c * t2) % M
        t4 = (t4 + t2) % M; t0 = (t1 * t4) % M; Y3 = (Y3 + t0) % M
        t0 = (t5 * t4) % M; X3 = (t3 * X3) % M; X3 = (X3 - t0) % M
        t0 = (t3 * t1) % M; Z3 = (t5 * Z3) % M; Z3 = (Z3 + t0) % M
        return (X3, Y3, Z3)

    def mul_a1_mod(k, P, M):
        R, Q = (0, 1, 0), P
        while k > 0:
            if k & 1: R = rcb_add_general(R, Q, 1, 3, M)
            Q = rcb_add_general(Q, Q, 1, 3, M); k >>= 1
        return R

    P_pk = mul_a1_mod(p_nc * p_nc, (x0, y, 1), M3)
    G_lift = mul_a1_mod(pow(p_nc * p_nc, -1, n_nc), P_pk, M3)
    assert mul_a1_mod(n_nc, G_lift, M3)[2] % M3 == 0
    # Compute naive cross-trace T_2 = sum x~(2mG)/x~(mG) mod p^3 and check shortest integer lift in Z[pi_p]!
    lx_nc = {}
    cur = (0, 1, 0)
    for m in range(1, n_nc):
        cur = rcb_add_general(cur, G_lift, 1, 3, M3)
        lx_nc[m] = (cur[0] * pow(cur[2], -1, M3)) % M3
    deg_nc = (n_nc - 1) // 2
    s2_nc = sum((lx_nc[(2 * m) % n_nc] * pow(lx_nc[m], -1, M3)) % M3 for m in range(1, deg_nc + 1)) % M3
    # Find shortest (u, v) with u + v*pi_nc == s2_nc mod p^3 (where pi_nc^2 - t*pi_nc + p == 0 mod p^3!)
    # Solve pi^2 - t*pi + p == 0 mod p^3 (the unique root with pi == t mod p!)
    t_nc = p_nc + 1 - n_nc
    pi_r = t_nc % p_nc
    cm = p_nc
    while cm < M3:
        nm = min(M3, cm * cm)
        fv = (pi_r * pi_r - t_nc * pi_r + p_nc) % nm
        pi_r = (pi_r - fv * pow((2 * pi_r - t_nc) % nm, -1, nm)) % nm
        cm = nm
    assert (pi_r * pi_r - t_nc * pi_r + p_nc) % M3 == 0
    # 2D LLL for u + v*pi_r == s2_nc mod p^3!
    # Check minimal norm |u + v*pi_nc| vs Voronoi radius p^1.5!
    # Simple Kannan / LLL in Z^2: basis (M3, 0), (-pi_r % M3, 1) weighted by (1, sqrt(p))
    sp_int = round(math.sqrt(p_nc) * 100)
    B_nc = flint.fmpz_mat([[M3 * 100, 0], [((-pi_r) % M3) * 100, sp_int]]).lll()
    b1v = int(B_nc[0, 1]) // sp_int; b1u = int(B_nc[0, 0]) // 100
    b2v = int(B_nc[1, 1]) // sp_int; b2u = int(B_nc[1, 0]) // 100
    det = b1u * b2v - b1v * b2u
    c1 = round(s2_nc * b2v / det); c2 = round(-s2_nc * b1v / det)
    best_nc = min(
        ((s2_nc - (c1 + d1) * b1u - (c2 + d2) * b2u, -(c1 + d1) * b1v - (c2 + d2) * b2v)
         for d1 in (-1, 0, 1) for d2 in (-1, 0, 1)),
        key=lambda uv: uv[0]**2 + t_nc * uv[0] * uv[1] + p_nc * uv[1]**2,
    )
    nrm_nc = math.sqrt(best_nc[0]**2 + t_nc * best_nc[0] * best_nc[1] + p_nc * best_nc[1]**2)
    # Check if u + v == -1/8 mod n_nc (since pi == 1 mod (pi - 1)!)
    nc_matches_k2 = ((2 * 4 * (best_nc[0] + best_nc[1]) + 1) % n_nc == 0)
    print(
        f"  Non-CM control E: y^2=x^3+x+3 (p={p_nc}, n={n_nc}, disc={D_nc}): naive p^3 lift shortest |u+v*pi|={nrm_nc:.1f} "
        f"(={nrm_nc / (p_nc**1.5):.3f}*p^1.5, generic Voronoi!) | k=2 cong match = {nc_matches_k2} (EXPECTED False!)",
        flush=True,
    )

    # 2. B x B BSGS-Grid Matrix Rank Audit on E_7(F_823) (10b, B=20) and E_7(F_8467) (14b, B=65)!
    grid_res = []
    for st in (820, 8460):
        p, n, G = find_e7_prime_order(st)
        deg = (n - 1) // 2
        B = math.isqrt(deg)
        x_m = {}
        cur = None
        for m in range(1, n):
            cur = ec_add7(cur, G, p)
            x_m[m] = cur[0]
        k_sec = (n // 3) + 7
        # Build B x B matrix M_trace[a, b] = x((a + b*B + 1)*R) / x((a + b*B + 1)*G) mod p!
        M_mat = [[0] * B for _ in range(B)]
        N_num = [[0] * B for _ in range(B)]
        for a in range(B):
            for b in range(B):
                m = a + b * B + 1
                xr = x_m[(k_sec * m) % n]
                xg = x_m[m]
                M_mat[a][b] = (xr * pow(xg, -1, p)) % p
                N_num[a][b] = xr
        rk_ratio = int(flint.nmod_mat(M_mat, p).rank())
        rk_num = int(flint.nmod_mat(N_num, p).rank())
        grid_res.append({'p': p, 'n': n, 'B': B, 'rk_M_trace_Fp': f'{rk_ratio}/{B}', 'rk_x_num_Fp': f'{rk_num}/{B}'})
        print(f"  BSGS-Grid B={B} (p={p}, n={n}): rk_Fp(x(mR)/x(mG)) = {rk_ratio}/{B} | rk_Fp(x(mR)) = {rk_num}/{B}", flush=True)

    return {
        'non_cm_control': {
            'p': p_nc, 'n': n_nc, 'disc': D_nc,
            'shortest_norm_over_p15': round(nrm_nc / (p_nc ** 1.5), 4),
            'k2_congruence_matches': nc_matches_k2,
        },
        'bsgs_grid_ranks': grid_res,
    }


def main():
    t0 = time.perf_counter()
    r1ab = run_exp1a_1b()
    r1c = exp1c_non_cm_and_grid_rank()
    out = ROOT / 'track1_cross_trace_deep_push_results.json'
    out.write_text(json.dumps({
        'exp1a_1b_Ty_and_Tcanc': r1ab,
        'exp1c_non_cm_and_grid': r1c,
        'elapsed_sec': round(time.perf_counter() - t0, 2),
    }, indent=2))
    print(f'\nSaved {out} ({time.perf_counter()-t0:.2f}s)', flush=True)


if __name__ == '__main__':
    main()
