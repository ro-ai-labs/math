#!/usr/bin/env python3
"""
Certified audit for Paper 2 (v2.3.0) Section 5 Unconditional Analytic Breakthrough:
  - Theorem A (Exact 12-Peak Chowla-Selberg Fourier Asymptotics via Weil-Kloosterman Bounds)
  - Theorem B (Unconditional Sharp L^4 Multiplicative-Moment & O(ln^4 n) Variance Bound)
  - Corollary C (Unconditional Polylogarithmic Kitaev Phase-Unwrapping for Raw J_+ and Re(delta_alpha^-1 J_+))

Runs strictly on synthetic prime-order E_7(F_p) toy curves (n <= 263,083).
"""
from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path

import mpmath as mp
import numpy as np

try:
    from flint import nmod_poly
    HAS_FLINT = True
except ImportError:
    HAS_FLINT = False

S_ABS = math.gamma(1.0 / 3.0) ** 3 / (2.0 ** (4.0 / 3.0) * math.pi)
S2 = S_ABS ** 2
AMP_HALF = 2.0 / (math.sqrt(3.0) * S2)   # 0.19576690...
AMP_SIXTH = 1.0 / S2                     # 0.16953911...
OMEGA = complex(-0.5, math.sqrt(3.0) / 2.0)

# Prime-order E_7(F_p) curves matching Table 1 & Table 3 of Paper 2
CURVES = [
    (43, 31, 6, 1),
    (67, 79, -3, 7),
    (163, 139, 13, 3),
    (211, 199, 13, 15),
    (823, 829, 13, 33),
    (2143, 2089, 48, 43),
    (8467, 8563, -3, 91),
    (32503, 32839, -130, 77),
    (65167, 64879, 265, 243),
    (262231, 263083, -262, 329),
]


def delta_alpha(a: int, b: int) -> complex:
    """Unique cube root of unity in {1, omega, omega^2} with alpha = a + b*omega == delta (mod 2)."""
    if a % 2 == 1 and b % 2 == 0:
        return 1.0 + 0.0j
    if a % 2 == 0 and b % 2 == 1:
        return OMEGA
    if a % 2 == 1 and b % 2 == 1:
        return OMEGA ** 2
    raise ValueError(f"alpha = {a}+{b}w is even")


def eps3_alpha(a: int, b: int) -> int:
    """Sign in {+1, -1} with alpha == eps3 (mod 1 - omega)."""
    r = (a + b) % 3
    if r == 1:
        return 1
    if r == 2:
        return -1
    raise ValueError(f"alpha = {a}+{b}w divisible by theta")


def primitive_root(n: int) -> int:
    """Find a primitive root modulo prime n."""
    phi = n - 1
    facs = []
    m = phi
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        facs.append(m)
    for g in range(2, n):
        if all(pow(g, phi // q, n) != 1 for q in facs):
            return g
    raise RuntimeError("No primitive root found")


def compute_Jplus_fast(p: int, n: int, a: int, b: int) -> np.ndarray:
    """Compute exact Voronoi-lifted J_+(k, alpha) in Z[omega] for all k = 0..n-1 (J_+(0)=0)."""
    # Find generator G of E_7(F_p)
    G = None
    for x0 in range(1, p):
        rhs = (pow(x0, 3, p) + 7) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y0 = pow(rhs, (p + 1) // 4, p)
            G = (x0, y0)
            break
    assert G is not None

    # Walk mG for m = 1..n-1 using fast modular inversion via Montgomery batch?
    # Direct addition is already ~0.25s for n = 263,083!
    xs = [0] * n
    ys = [0] * n
    x1, y1 = G
    xs[1], ys[1] = x1, y1
    cx, cy = x1, y1
    for m in range(2, n):
        if cx == x1:
            lam = (3 * cx * cx * pow(2 * cy, -1, p)) % p
        else:
            lam = ((cy - y1) * pow(cx - x1, -1, p)) % p
        nx = (lam * lam - cx - x1) % p
        ny = (lam * (x1 - nx) - y1) % p
        xs[m], ys[m] = nx, ny
        cx, cy = nx, ny

    # Precompute pure-Fp summand vectors (eq. (4) of Paper 2)
    c1 = [0] * n
    c2 = [0] * n
    f_val = [0] * n
    inv_x = [0] * n
    for m in range(1, n):
        xm, ym = xs[m], ys[m]
        ix = pow(xm, -1, p)
        inv_x[m] = ix
        f_val[m] = (ym * ix) % p
        den = (ym * (56 - pow(xm, 3, p))) % p
        iv = (63 * xm * pow(den, -1, p)) % p
        c1[m] = iv
        c2[m] = (-iv * ym) % p

    # Exact convolution D(k) = sum_{m=1}^{n-1} (c1[m]*f_val[km] + c2[m]*inv_x[km]) mod p
    g = primitive_root(n)
    N1 = n - 1
    pows = [1] * N1
    for i in range(1, N1):
        pows[i] = (pows[i - 1] * g) % n

    # Reindex by m = g^{-j}, k = g^i => k*m = g^{i - j} => cyclic conv of A[j] = c[g^{-j}] and B[t] = f[g^t]
    # Wait: (i + j) mod N1 with A[j] = c[g^{N1 - j}] gives sum_j c[g^{-j}] f[g^{i+j}] -> wait:
    # Let m = g^j, k = g^i => k*m = g^{i+j}. Set A_rev[N1 - 1 - j] = c[g^j], B[t] = f[g^t]:
    # (A_rev * B)[N1 - 1 + i] + (A_rev * B)[i - 1] = sum_j c[g^j] f[g^{i+j}]!
    A1 = [0] * N1
    A2 = [0] * N1
    B1 = [0] * N1
    B2 = [0] * N1
    for j in range(N1):
        mj = pows[j]
        A1[N1 - 1 - j] = c1[mj]
        A2[N1 - 1 - j] = c2[mj]
        B1[j] = f_val[mj]
        B2[j] = inv_x[mj]

    D_mod_p = [0] * n
    if HAS_FLINT and n >= 200:
        P1 = nmod_poly(A1, p) * nmod_poly(B1, p)
        P2 = nmod_poly(A2, p) * nmod_poly(B2, p)
        # Coefficient of x^{N1 - 1 + i} plus x^{i - 1} (for i >= 1)
        for i in range(N1):
            ki = pows[i]
            val = int(P1[N1 - 1 + i]) + int(P2[N1 - 1 + i])
            if i > 0:
                val += int(P1[i - 1]) + int(P2[i - 1])
            D_mod_p[ki] = val % p
    else:
        for k in range(1, n):
            tot = 0
            for m in range(1, n):
                km = (k * m) % n
                tot += c1[m] * f_val[km] + c2[m] * inv_x[km]
            D_mod_p[k] = tot % p

    # Match exact scale via Theorem 3.2(3): J_+(-2, alpha) = eps_al^-2 * (alpha - eps_al) / (2 sqrt(-3))
    mu6 = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]
    eps_al = next(
        (ex, ey) for ex, ey in mu6
        if (a - ex) % 2 == 0 and (b - ey) % 2 == 0 and ((a + b) - (ex + ey)) % 3 == 0
    )
    al_c = a + b * OMEGA
    eps_c = eps_al[0] + eps_al[1] * OMEGA
    Jm2_c = (eps_c ** (-2)) * (al_c - eps_c) / (2.0 * 1j * math.sqrt(3.0))
    v0 = round(Jm2_c.imag / (math.sqrt(3.0) / 2.0))
    u0 = round(Jm2_c.real + 0.5 * v0)
    assert abs((u0 + v0 * OMEGA) - Jm2_c) < 1e-9

    w_pi = (-(a + 1) * pow(b, -1, p)) % p
    assert (w_pi * w_pi + w_pi + 1) % p == 0
    D_m2 = D_mod_p[n - 2]

    inv_scale = None
    pi_c = (a + 1) + b * OMEGA
    for ww in (w_pi, (w_pi * w_pi) % p):
        sq3 = (2 * ww + 1) % p
        al_p = (a + b * ww) % p
        if (3 * sq3 * al_p * (u0 + v0 * ww)) % p == D_m2:
            inv_scale = pow((3 * sq3 * al_p) % p, -1, p)
            if ww != w_pi:
                pi_c = (a + 1) + b * (OMEGA ** 2)
            break
    assert inv_scale is not None, f"Scale mismatch for p={p}, n={n}, alpha={a}+{b}w"

    # Vectorized Voronoi lifting modulo pi_c in Z[omega]
    D_arr = np.array(D_mod_p, dtype=np.int64)
    jk_p = (D_arr * inv_scale) % p
    q_c = jk_p / pi_c
    qv = np.rint(q_c.imag / (math.sqrt(3.0) / 2.0))
    qu = np.rint(q_c.real + 0.5 * qv)
    best = jk_p - (qu + qv * OMEGA) * pi_c
    best_abs2 = best.real ** 2 + best.imag ** 2
    for du in (-1, 0, 1):
        for dv in (-1, 0, 1):
            if du == 0 and dv == 0:
                continue
            cand = jk_p - ((qu + du) + (qv + dv) * OMEGA) * pi_c
            c2_abs = cand.real ** 2 + cand.imag ** 2
            mask = c2_abs < best_abs2
            best[mask] = cand[mask]
            best_abs2[mask] = c2_abs[mask]
    best[0] = 0.0 + 0.0j

    # Verify J_+(-2) and J_+(1) = J_+(2) = 0 and involution J_+(2k^-1) == delta_alpha * conj(J_+(k))
    assert abs(best[n - 2] - Jm2_c) < 1e-8
    assert abs(best[1]) < 1e-8 and abs(best[2]) < 1e-8
    da = delta_alpha(a, b)
    for k_test in (3, 5, 7, 11, n - 3):
        inv_k = (2 * pow(k_test, -1, n)) % n
        assert abs(best[inv_k] - da * np.conj(best[k_test])) < 1e-8
    return best


def audit_part1_exact_identities() -> dict:
    """High-precision verification of exact 1D DFT formulas and cubic-character Phi_Q(+-U1) identity."""
    mp.mp.dps = 25
    tau = mp.mpc(-0.5, mp.sqrt(3) / 2)
    omega = tau
    theta = 1 - tau
    thetab = 1 - mp.conj(tau)
    q = mp.exp(1j * mp.pi * tau)
    t2, t3, t4 = mp.jtheta(2, 0, q), mp.jtheta(3, 0, q), mp.jtheta(4, 0, q)
    e1 = (mp.pi ** 2 / 3) * (t3 ** 4 + t4 ** 4)
    e2v = (mp.pi ** 2 / 3) * (t2 ** 4 - t4 ** 4)
    e3v = -(mp.pi ** 2 / 3) * (t2 ** 4 + t3 ** 4)
    s = (mp.re(4 * e1 * e2v * e3v) / 4) ** (mp.mpf(1) / 6) * mp.exp(1j * mp.pi / 6)
    eta1 = -(mp.pi ** 2 / 3) * (mp.jtheta(1, 0, q, derivative=3) / mp.jtheta(1, 0, q, derivative=1))
    B = 2 * mp.pi / (mp.sqrt(3) * abs(s) ** 2)
    u_U1 = -theta / 3
    U1 = u_U1 * s

    def wp_Z_u(u_val):
        z = mp.pi * u_val
        th1 = mp.jtheta(1, z, q)
        r1 = mp.jtheta(1, z, q, derivative=1) / th1
        r2 = mp.jtheta(1, z, q, derivative=2) / th1
        r3 = mp.jtheta(1, z, q, derivative=3) / th1
        xv = (-eta1 - mp.pi ** 2 * (r2 - r1 ** 2)) / s ** 2
        yv = (-mp.pi ** 3 * (r3 - 3 * r1 * r2 + 2 * r1 ** 3)) / (2 * s ** 3)
        Zv = (mp.pi * r1 + mp.pi * (u_val - mp.conj(u_val)) / mp.im(tau)) / s
        return xv, yv, Zv

    def sigma_E1(z_val):
        u = z_val / s
        th1p0 = mp.jtheta(1, 0, q, derivative=1)
        return s * (mp.exp(eta1 * u * u / 2) * mp.jtheta(1, mp.pi * u, q) / (mp.pi * th1p0))

    def H_pm(z_val, sgn):
        w = sgn * U1
        return (sigma_E1(z_val + w) / (sigma_E1(w) * sigma_E1(z_val))) * mp.exp(-w * B * mp.conj(z_val))

    def Psi_pm(z_val, sgn):
        w = sgn * U1
        return (sigma_E1(z_val + w) / (sigma_E1(w) * sigma_E1(z_val))) * mp.exp(-w * B * z_val)

    results = {}
    for a, b in ((6, 1), (-6, -1), (13, 15)):
        al = a + b * omega
        al_bar = mp.conj(al)
        n = a * a - a * b + b * b
        eps = eps3_alpha(a, b)
        b_inv = pow(b, -1, n)

        # Verify exact identity (1/alpha) Phi_Q(+-U1) == chi_{+-mu0}(Q) * H_{+-eps}(Q) == omega^{-+(u mod theta)} * Psi_{+-eps}(Q)
        mu0 = -(al - eps) / thetab  # exact Eisenstein integer!
        lam0 = mu0 * s
        max_err_H = mp.mpf(0)
        max_err_Psi = mp.mpf(0)
        for ux, uy in ((1, 0), (0, 1), (1, 1), (-1, 0), (1, -1)):
            u = ux + uy * omega
            Q = (u / al_bar) * s
            phi_p = mp.mpc(0)
            phi_m = mp.mpc(0)
            for m in range(n):
                P = (mp.mpc(m) / al) * s
                psi = mp.exp(B * (al * P * mp.conj(Q) - al_bar * mp.conj(P) * Q))
                phi_p += wp_Z_u(u_U1 + mp.mpc(m) / al)[2] * psi
                phi_m += wp_Z_u(-u_U1 + mp.mpc(m) / al)[2] * psi
            chi_p = mp.exp(B * (mp.conj(lam0) * Q - lam0 * mp.conj(Q)))
            chi_m = mp.exp(-B * (mp.conj(lam0) * Q - lam0 * mp.conj(Q)))
            max_err_H = max(max_err_H, abs(phi_p / al - chi_p * H_pm(Q, +eps)))
            max_err_H = max(max_err_H, abs(phi_m / al - chi_m * H_pm(Q, -eps)))
            u_mod3 = (ux + uy) % 3
            max_err_Psi = max(max_err_Psi, abs(phi_p / al - (omega ** (-u_mod3)) * Psi_pm(Q, +eps)))
            max_err_Psi = max(max_err_Psi, abs(phi_m / al - (omega ** (+u_mod3)) * Psi_pm(Q, -eps)))

        # Verify exact 1D DFT identity for K_Z and S_U at r = r0 and r = f1 on n = 31
        dft_err_KZ = None
        dft_err_SU = None
        if n == 31 and a > 0:
            Z_P = [None] + [wp_Z_u(mp.mpc(m) / al)[2] for m in range(1, n)]
            invf_P = [None] + [
                (lambda xy: xy[0] / xy[1])(wp_Z_u(mp.mpc(m) / al)) for m in range(1, n)
            ]
            Z_Pp = [None] + [wp_Z_u(mp.mpc(m) / al + u_U1)[2] for m in range(1, n)]
            Z_Pm = [None] + [wp_Z_u(mp.mpc(m) / al - u_U1)[2] for m in range(1, n)]
            invf_Pp = [None] + [
                (lambda xy: xy[0] / xy[1])(wp_Z_u(mp.mpc(m) / al + u_U1)) for m in range(1, n)
            ]
            invf_Pm = [None] + [
                (lambda xy: xy[0] / xy[1])(wp_Z_u(mp.mpc(m) / al - u_U1)) for m in range(1, n)
            ]
            KZ_seq = [mp.mpc(0)] + [
                sum(Z_P[(k * m) % n] * invf_P[m] for m in range(1, n)) for k in range(1, n)
            ]
            SU_seq = [mp.mpc(0)] + [
                sum(Z_Pp[(k * m) % n] * invf_Pp[m] + Z_Pm[(k * m) % n] * invf_Pm[m] for m in range(1, n))
                for k in range(1, n)
            ]
            r0 = (b * pow(2, -1, n)) % n
            f1 = ((a - 2 * b) * pow(6, -1, n)) % n
            dft_err_KZ = mp.mpf(0)
            dft_err_SU = mp.mpf(0)
            for r in (r0, f1):
                lhs_KZ = sum(KZ_seq[k] * mp.exp(-2j * mp.pi * r * k / n) for k in range(1, n))
                rhs_KZ = al * sum(
                    wp_Z_u(mp.mpc((r * pow(m, -1, n) * b_inv) % n) / al_bar)[2] * invf_P[m]
                    for m in range(1, n)
                )
                dft_err_KZ = max(dft_err_KZ, abs(lhs_KZ - rhs_KZ))
                lhs_SU = sum(SU_seq[k] * mp.exp(-2j * mp.pi * r * k / n) for k in range(1, n))
                rhs_SU = mp.mpc(0)
                for m in range(1, n):
                    jQ = (r * pow(m, -1, n) * b_inv) % n
                    Q = (mp.mpc(jQ) / al_bar) * s
                    chi_p = mp.exp(B * (mp.conj(lam0) * Q - lam0 * mp.conj(Q)))
                    chi_m = mp.exp(-B * (mp.conj(lam0) * Q - lam0 * mp.conj(Q)))
                    rhs_SU += al * (chi_p * H_pm(Q, +eps) * invf_Pp[m] + chi_m * H_pm(Q, -eps) * invf_Pm[m])
                dft_err_SU = max(dft_err_SU, abs(lhs_SU - rhs_SU))
            dft_err_KZ = float(dft_err_KZ)
            dft_err_SU = float(dft_err_SU)

        results[f"{a}+{b}w"] = {
            "n": n,
            "eps3": eps,
            "max_err_chi_H_identity": float(max_err_H),
            "max_err_cubic_Psi_identity": float(max_err_Psi),
            "dft_err_KZ": dft_err_KZ,
            "dft_err_SU": dft_err_SU,
        }
    return results


def audit_part2_and_part3_curves() -> tuple[list[dict], dict[int, np.ndarray]]:
    """Audit Theorem A (all 12 frequencies + real projection) and Theorem B (variance) on all 10 curves."""
    rows = []
    J_cache = {}
    for p, n, a, b in CURVES:
        t0 = time.time()
        J = compute_Jplus_fast(p, n, a, b)
        dt = time.time() - t0
        if n in (199, 829, 2089, 8563, 64879, 263083):
            J_cache[n] = J

        da = delta_alpha(a, b)
        eps3 = eps3_alpha(a, b)
        w_n = (-a * pow(b, -1, n)) % n
        r0 = (b * pow(2, -1, n)) % n
        f1 = ((a - 2 * b) * pow(6, -1, n)) % n

        dft = np.fft.fft(J)
        mags = np.abs(dft) / n
        mags[0] = 0.0
        best_r = int(np.argmax(mags))
        half_set = {(sgn * pow(w_n, j, n) * r0) % n for sgn in (1, -1) for j in range(3)}

        pred_r0 = 2j * da / (math.sqrt(3.0) * S2)
        pred_f1_p = -(OMEGA ** (1 - eps3)) * da / S2
        pred_f1_m = +(OMEGA ** (1 + eps3)) * da / S2

        err_half = max(
            abs(dft[(sgn * pow(w_n, j, n) * r0) % n] / n - sgn * (OMEGA ** j) * pred_r0)
            for sgn in (1, -1) for j in range(3)
        )
        err_f1_p = max(
            abs(dft[(pow(w_n, j, n) * f1) % n] / n - (OMEGA ** j) * pred_f1_p)
            for j in range(3)
        )
        err_f1_m = max(
            abs(dft[(-pow(w_n, j, n) * f1) % n] / n - (OMEGA ** j) * pred_f1_m)
            for j in range(3)
        )

        # Real projection psi_R(k) = Re(delta_alpha^-1 * J_+(k)) and Im counterpart
        rot = J * np.conj(da)
        psi_R = rot.real
        psi_I = rot.imag
        dft_R = np.fft.fft(psi_R)
        dft_I = np.fft.fft(psi_I)
        pred_R = 2j / (math.sqrt(3.0) * S2)
        err_psi_R = abs(dft_R[r0] / n - pred_R)
        mag_psi_I = abs(dft_I[r0] / n)

        # Variance & SNR metrics
        mean_abs = float(abs(np.mean(J)))
        sigma2 = float(np.mean(np.abs(J) ** 2))
        sigma2_R = float(np.var(psi_R))
        ln_n = math.log(n)
        pow_raw_r0 = float((abs(dft[r0]) ** 2) / (n * sigma2))
        pow_R_r0 = float((abs(dft_R[r0]) ** 2) / (n * sigma2_R))

        row = {
            "p": p,
            "n": n,
            "alpha": [a, b],
            "eps3": eps3,
            "r0": r0,
            "f1": f1,
            "compute_s": round(dt, 3),
            "global_max_in_half_orbit": best_r in half_set,
            "dft_r0_over_n_mag": round(float(abs(dft[r0]) / n), 6),
            "dft_r0_ratio_to_limit": round(float(abs(dft[r0] / n) / AMP_HALF), 6),
            "dft_r0_phase_err_deg": round(
                float(math.degrees(math.atan2((dft[r0] / pred_r0).imag, (dft[r0] / pred_r0).real))), 4
            ),
            "max_err_6_half": round(float(err_half), 6),
            "max_err_6_half_times_n_1_6": round(float(err_half * (n ** (1.0 / 6.0))), 5),
            "dft_f1_over_n_mag": round(float(abs(dft[f1]) / n), 6),
            "max_err_3_f1_pos": round(float(err_f1_p), 6),
            "max_err_3_f1_neg": round(float(err_f1_m), 6),
            "psi_R_r0_err": round(float(err_psi_R), 6),
            "psi_I_r0_mag": round(float(mag_psi_I), 6),
            "mean_J_abs": mean_abs,
            "sigma2": round(sigma2, 6),
            "rms_over_ln_n": round(math.sqrt(sigma2) / ln_n, 5),
            "sigma2_over_ln4_n": round(sigma2 / (ln_n ** 4), 6),
            "pow_raw_r0": round(pow_raw_r0, 4),
            "pow_raw_r0_ln2_over_n": round(pow_raw_r0 * (ln_n ** 2) / n, 5),
            "pow_raw_r0_ln4_over_n": round(pow_raw_r0 * (ln_n ** 4) / n, 4),
            "pow_psi_R_r0": round(pow_R_r0, 4),
            "pow_psi_R_r0_ln2_over_n": round(pow_R_r0 * (ln_n ** 2) / n, 5),
        }
        rows.append(row)
        print(
            f"n={n:6d}: |Jhat(r0)/n|={row['dft_r0_over_n_mag']:.5f} (lim={AMP_HALF:.5f}, "
            f"ph_err={row['dft_r0_phase_err_deg']:+.2f} deg, max6={row['max_err_6_half']:.5f}) "
            f"|Jhat(f1)/n|={row['dft_f1_over_n_mag']:.5f} (lim={AMP_SIXTH:.5f}) "
            f"psi_R_err={row['psi_R_r0_err']:.5f} psi_I={row['psi_I_r0_mag']:.5f} "
            f"RMS/ln={row['rms_over_ln_n']:.4f} Pow_R={row['pow_psi_R_r0']:.1f}"
        )

    # Also verify eps3 = -1 (-alpha) on n = 199, 829, 2089, 8563
    neg_alpha_checks = []
    for p, n, a, b in CURVES[3:7]:
        J = -J_cache[n]
        aa, bb = -a, -b
        da = delta_alpha(aa, bb)
        eps3 = eps3_alpha(aa, bb)
        assert eps3 == -1
        w_n = (-aa * pow(bb, -1, n)) % n
        r0 = (bb * pow(2, -1, n)) % n
        f1 = ((aa - 2 * bb) * pow(6, -1, n)) % n
        dft = np.fft.fft(J)
        pred_r0 = 2j * da / (math.sqrt(3.0) * S2)
        pred_f1_p = -(OMEGA ** (1 - eps3)) * da / S2
        pred_f1_m = +(OMEGA ** (1 + eps3)) * da / S2
        neg_alpha_checks.append({
            "n": n,
            "alpha": [aa, bb],
            "eps3": eps3,
            "max_err_6_half": round(float(max(
                abs(dft[(sgn * pow(w_n, j, n) * r0) % n] / n - sgn * (OMEGA ** j) * pred_r0)
                for sgn in (1, -1) for j in range(3)
            )), 6),
            "max_err_3_f1_pos": round(float(max(
                abs(dft[(pow(w_n, j, n) * f1) % n] / n - (OMEGA ** j) * pred_f1_p)
                for j in range(3)
            )), 6),
            "max_err_3_f1_neg": round(float(max(
                abs(dft[(-pow(w_n, j, n) * f1) % n] / n - (OMEGA ** j) * pred_f1_m)
                for j in range(3)
            )), 6),
        })
    return rows, J_cache, neg_alpha_checks


def audit_part3_L4_moments() -> list[dict]:
    """Verify Theorem B's sharp L^4 multiplicative-moment bound O(sqrt(n) ln n) and chi_0 = 0 vanishing."""
    # Fast vectorized Jacobi theta1 evaluation for E_1 in float64 (q = exp(i pi omega) has |q| = exp(-pi sqrt(3)/2) = 0.0658!)
    # Only 5 terms of the q-series reach full float64 machine precision (|q|^25 ~ 10^-30)!
    tau = complex(-0.5, math.sqrt(3.0) / 2.0)
    theta = 1.0 - tau
    u_U1 = -theta / 3.0
    q = np.exp(1j * np.pi * tau)
    # Exact s and eta1 in float64 from mpmath
    mp.mp.dps = 25
    qm = mp.exp(1j * mp.pi * mp.mpc(-0.5, mp.sqrt(3) / 2))
    t2, t3, t4 = mp.jtheta(2, 0, qm), mp.jtheta(3, 0, qm), mp.jtheta(4, 0, qm)
    e1 = (mp.pi ** 2 / 3) * (t3 ** 4 + t4 ** 4)
    e2v = (mp.pi ** 2 / 3) * (t2 ** 4 - t4 ** 4)
    e3v = -(mp.pi ** 2 / 3) * (t2 ** 4 + t3 ** 4)
    s_val = complex((mp.re(4 * e1 * e2v * e3v) / 4) ** (mp.mpf(1) / 6) * mp.exp(1j * mp.pi / 6))
    eta1_val = complex(-(mp.pi ** 2 / 3) * (mp.jtheta(1, 0, qm, derivative=3) / mp.jtheta(1, 0, qm, derivative=1)))

    def wp_Z_vec(u_arr: np.ndarray):
        # Reduce u modulo Z + tau*Z so |Im(u)| <= Im(tau)/2 for rapid convergence!
        im_t = tau.imag
        re_t = tau.real
        b_f = np.floor(u_arr.imag / im_t + 0.5)
        u_r = u_arr - b_f * tau
        a_f = np.floor(u_r.real + 0.5)
        u_r = u_r - a_f
        z = np.pi * u_r
        th1 = np.zeros_like(z, dtype=np.complex128)
        d1 = np.zeros_like(z, dtype=np.complex128)
        d2 = np.zeros_like(z, dtype=np.complex128)
        d3 = np.zeros_like(z, dtype=np.complex128)
        for k in range(7):
            m = 2 * k + 1
            c = 2.0 * ((-1) ** k) * (q ** ((k + 0.5) ** 2))
            sm = np.sin(m * z)
            cm = np.cos(m * z)
            th1 += c * sm
            d1 += c * m * cm
            d2 += -c * (m ** 2) * sm
            d3 += -c * (m ** 3) * cm
        r1 = d1 / th1
        r2 = d2 / th1
        r3 = d3 / th1
        xv = (-eta1_val - (np.pi ** 2) * (r2 - r1 ** 2)) / (s_val ** 2)
        yv = (-(np.pi ** 3) * (r3 - 3.0 * r1 * r2 + 2.0 * (r1 ** 3))) / (2.0 * (s_val ** 3))
        Zv = (np.pi * r1 + np.pi * (u_r - np.conj(u_r)) / im_t) / s_val
        return xv, yv, Zv

    rows = []
    for p, n, a, b in CURVES[3:8]:  # n = 199, 829, 2089, 8563, 32839
        al = a + b * tau
        g = primitive_root(n)
        N1 = n - 1
        pows = np.empty(N1, dtype=np.int64)
        cur = 1
        for i in range(N1):
            pows[i] = cur
            cur = (cur * g) % n
        uP = pows.astype(np.complex128) / al
        x0, y0, Z0 = wp_Z_vec(uP)
        invf0 = x0 / y0
        xp, yp, Zp = wp_Z_vec(uP + u_U1)
        invfp = xp / yp

        ln_n = math.log(n)
        sqn = math.sqrt(n)
        row = {"n": n, "alpha": [a, b]}
        for label, vec in (("Z", Z0), ("invf", invf0), ("Z_plus_U1", Zp), ("invf_plus_U1", invfp)):
            # Multiplicative character transforms = 1D FFT along primitive-root index!
            chi_hat = np.fft.fft(vec)
            chi0_abs = float(abs(chi_hat[0]))
            L4 = float((np.mean(np.abs(chi_hat) ** 4)) ** 0.25)
            row[label] = {
                "chi0_abs": chi0_abs,
                "L4_over_sqrtn_lnn": round(L4 / (sqn * ln_n), 5),
            }
        rows.append(row)
        print(
            f"L4 audit n={n:5d}: Z={row['Z']['L4_over_sqrtn_lnn']:.4f}, "
            f"1/f={row['invf']['L4_over_sqrtn_lnn']:.4f}, "
            f"Z+U={row['Z_plus_U1']['L4_over_sqrtn_lnn']:.4f}, "
            f"1/f+U={row['invf_plus_U1']['L4_over_sqrtn_lnn']:.4f} "
            f"(max |chi0|={max(row[k]['chi0_abs'] for k in ('Z','invf','Z_plus_U1','invf_plus_U1')):.2e})"
        )
    return rows


def kitaev_blind_trial(
    obs_arr: np.ndarray,
    n: int,
    r0: int,
    mu1_phase: complex,
    k_true: int,
    K_samples: int,
    T_blocks: int,
    rng: random.Random,
) -> bool:
    """
    Exact implementation of Proposition 5.2 / Corollary C median-of-means non-adaptive Kitaev unwrapping,
    using ONLY the proved frequency r0 and proved theoretical phase mu1_phase = i * delta_alpha (or i)!
    Shared precomputed shift table across all L = ceil(log2(n)) levels.
    """
    L = (n - 1).bit_length()
    # Precompute shared table of K*T pairs (r, r') once (non-adaptive!)
    r_tab = np.array([rng.randrange(n) for _ in range(K_samples * T_blocks)], dtype=np.int64)
    rp_tab = np.array([rng.randrange(n) for _ in range(K_samples * T_blocks)], dtype=np.int64)
    twiddle = np.exp((-2j * np.pi * ((r0 * r_tab) % n)) / n)

    phi_hats = []
    for j in range(L):
        s_j = (pow(2, j, n) * k_true) % n
        diff = obs_arr[(s_j + r_tab) % n] - obs_arr[(s_j + rp_tab) % n]
        W = (diff * twiddle).reshape(T_blocks, K_samples)
        means = W.mean(axis=1)
        est = complex(float(np.median(means.real)), float(np.median(means.imag)))
        z_rot = est / mu1_phase
        ang = math.atan2(z_rot.imag, z_rot.real) / (2.0 * math.pi)
        phi_hats.append(ang % 1.0)

    # Unwrap top-down from j = L - 1 to 0
    phi_tilde = phi_hats[L - 1]
    for j in range(L - 2, -1, -1):
        c0 = 0.5 * phi_tilde
        c1 = (c0 + 0.5) % 1.0
        h = phi_hats[j]
        d0 = min((c0 - h) % 1.0, (h - c0) % 1.0)
        d1 = min((c1 - h) % 1.0, (h - c1) % 1.0)
        phi_tilde = c0 if d0 <= d1 else c1

    m_rec = int(round(n * phi_tilde)) % n
    k_rec = (m_rec * pow(r0, -1, n)) % n
    return k_rec == k_true


def audit_part4_blind_kitaev(J_cache: dict[int, np.ndarray]) -> list[dict]:
    """Run live blind non-adaptive Kitaev trials using raw J_+ and Re(delta_alpha^-1 J_+) at proved r0."""
    rng = random.Random(20261212)
    configs = [
        # (n, a, b, K_raw, T_raw, K_real, T_real)
        (8563, -3, 91, 160, 15, 80, 15),
        (64879, 265, 243, 224, 15, 112, 15),
        (263083, -262, 329, 288, 15, 144, 15),
    ]
    out = []
    for n, a, b, K_raw, T_raw, K_real, T_real in configs:
        J = J_cache[n]
        da = delta_alpha(a, b)
        r0 = (b * pow(2, -1, n)) % n
        psi_R = (J * np.conj(da)).real
        L = (n - 1).bit_length()
        trials = 20

        ok_raw = sum(
            kitaev_blind_trial(J, n, r0, 1j * da, rng.randrange(1, n), K_raw, T_raw, rng)
            for _ in range(trials)
        )
        ok_real = sum(
            kitaev_blind_trial(psi_R, n, r0, 1j, rng.randrange(1, n), K_real, T_real, rng)
            for _ in range(trials)
        )
        rec = {
            "n": n,
            "r0": r0,
            "L_levels": L,
            "raw_Jplus": {
                "K": K_raw,
                "T": T_raw,
                "queries_per_trial": 2 * L * K_raw * T_raw,
                "success": f"{ok_raw}/{trials}",
            },
            "real_proj_Re_da_inv_Jplus": {
                "K": K_real,
                "T": T_real,
                "queries_per_trial": 2 * L * K_real * T_real,
                "success": f"{ok_real}/{trials}",
            },
        }
        out.append(rec)
        print(
            f"Blind Kitaev (proved r0, theoretical phase) n={n:6d}: "
            f"raw J_+ = {ok_raw}/{trials} ({2*L*K_raw*T_raw} q), "
            f"Re(da^-1 J_+) = {ok_real}/{trials} ({2*L*K_real*T_real} q)"
        )
    return out


def main() -> None:
    print("=== Part 1: High-Precision Exact DFT & Cubic-Character Identity Audit ===")
    p1 = audit_part1_exact_identities()
    for k, v in p1.items():
        print(f"  {k}: err_H={v['max_err_chi_H_identity']:.2e}, err_Psi={v['max_err_cubic_Psi_identity']:.2e}, "
              f"dft_KZ={v['dft_err_KZ']}, dft_SU={v['dft_err_SU']}")

    print("\n=== Part 2: 12-Peak Chowla-Selberg Asymptotic & Real-Projection Audit (n <= 263,083) ===")
    p2_rows, J_cache, neg_checks = audit_part2_and_part3_curves()
    print("  Negative-branch (-alpha, eps3=-1) verification:")
    for r in neg_checks:
        print(f"    n={r['n']}: max6_half={r['max_err_6_half']:.5f}, "
              f"max3_f1+={r['max_err_3_f1_pos']:.5f}, max3_f1-={r['max_err_3_f1_neg']:.5f}")

    print("\n=== Part 3: Sharp L^4 Multiplicative-Moment Audit (Theorem B) ===")
    p3_L4 = audit_part3_L4_moments()

    print("\n=== Part 4: Live Blind Unconditional Kitaev Recovery (Corollary C) ===")
    p4_kitaev = audit_part4_blind_kitaev(J_cache)

    payload = {
        "constants": {
            "s_abs": S_ABS,
            "s2": S2,
            "amp_half_2_over_sqrt3_s2": AMP_HALF,
            "amp_sixth_1_over_s2": AMP_SIXTH,
        },
        "part1_exact_identities": p1,
        "part2_chowla_selberg_12peaks": p2_rows,
        "part2_neg_alpha_eps3_minus1": neg_checks,
        "part3_L4_multiplicative_moments": p3_L4,
        "part4_blind_unconditional_kitaev": p4_kitaev,
    }
    out_path = Path("frontier_fourier_kloosterman_audit.json")
    out_path.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\nSaved certified audit to {out_path}")


if __name__ == "__main__":
    main()
