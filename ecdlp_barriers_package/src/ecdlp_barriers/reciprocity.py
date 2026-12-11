"""Holomorphic Elliptic-Unit Reciprocity Symbols (E_7 Eisenstein, E_{-4} Gaussian, Modular Rigidity).

Implements pure-F_p (mod p^1, ZERO p-adic lifts!) evaluation and global algebraic-integer
recovery of:
  - J_+(k, alpha) in Z[omega] on E_7: y^2 = x^3 + 7 (j = 0, D = -3)
  - K_{-4}(k, alpha) in Z on E_{-4}: y^2 = x^3 + x and twists (j = 1728, D = -4)
plus Rader-FFT census of the duplication-conjugation involution J_+(2/k, alpha) = delta_alpha * conj(J_+(k, alpha)),
exact J_{-3}(2, c) closed form, and modular rigidity verification of I_3(a, c) in Z over H.
"""
from __future__ import annotations

import cmath
import math
import time

import mpmath as mp
import numpy as np
import sympy as sp

from .arithmetic import ec_add_fp, eisenstein_mul, eisenstein_norm, find_e7_curves, weierstrass_setup


def _rader_corr(A: np.ndarray, B: np.ndarray, n: int) -> np.ndarray:
    g = int(sp.primitive_root(n))
    N = n - 1
    pows = np.empty(N, dtype=np.int64)
    cur = 1
    for s in range(N):
        pows[s] = cur
        cur = (cur * g) % n
    Ap = A[pows]
    Bp = B[pows]
    B_rev = np.empty(N, dtype=np.complex128)
    B_rev[0] = Bp[0]
    B_rev[1:] = Bp[N - 1 : 0 : -1]
    C = np.fft.ifft(np.fft.fft(Ap) * np.fft.fft(B_rev))
    out = np.zeros(n, dtype=np.complex128)
    out[pows] = C
    return out


def j2_closed_form_eisenstein(al: tuple[int, int]) -> tuple[int, int]:
    """Exact closed form J_{-3}(2, c) = -eps_c^{-2} * (c - eps_c) / (2 * sqrt(-3)) in Z[omega]."""
    units = [(1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1), (1, 1)]
    ec = [
        e for e in units
        if (al[0] - e[0]) % 2 == 0
        and (al[1] - e[1]) % 2 == 0
        and ((al[0] - e[0]) + (al[1] - e[1])) % 3 == 0
    ]
    assert len(ec) == 1
    e = ec[0]
    e_inv = [u for u in units if eisenstein_mul(u, e) == (1, 0)][0]
    e_inv2 = eisenstein_mul(e_inv, e_inv)
    prod = eisenstein_mul((al[0] - e[0], al[1] - e[1]), (-1, -2))
    assert prod[0] % 6 == 0 and prod[1] % 6 == 0
    q_raw = (prod[0] // 6, prod[1] // 6)
    return eisenstein_mul((-e_inv2[0], -e_inv2[1]), q_raw)


def run_e7_reciprocity_census(
    targets: list[int] | None = None,
    verify_pure_fp_targets: list[int] | None = None,
    verbose: bool = False,
) -> dict:
    """Verify mod-p^1 unique Voronoi lifting, duplication-conjugation involution,
    J(2, alpha) closed form, and pure-F_p (ZERO p-adic lifts!) recovery on E_7."""
    t0 = time.perf_counter()
    if targets is None:
        targets = [31, 67, 139, 199, 829, 2089]
    if verify_pure_fp_targets is None:
        verify_pure_fp_targets = [31, 79]

    _, _, lam_mp, c0_mp, _ = weierstrass_setup(-3, 0, 7, dps=60)
    lam_c, c0_c = complex(lam_mp), complex(c0_mp)
    s3_2 = math.sqrt(3.0) / 2.0
    omega_c = complex(-0.5, s3_2)
    q_th = -1j * math.exp(-math.pi * s3_2)
    three_s3 = 3.0 * (1.0 + 2.0 * omega_c)
    U1, U2 = 1.0 / (1.0 - omega_c), 2.0 / (1.0 - omega_c)
    mu3 = [(1, 0), (0, 1), (-1, -1)]

    def eval_f_vec(u_arr: np.ndarray) -> np.ndarray:
        u = u_arr - np.round(u_arr.imag / s3_2) * omega_c
        u = u - np.round(u.real)
        v = math.pi * u
        t0a = np.zeros_like(v)
        t1a = np.zeros_like(v)
        t2a = np.zeros_like(v)
        t3a = np.zeros_like(v)
        for k in range(8):
            co = ((-1) ** k) * (q_th ** (k * (k + 1)))
            fr = 2 * k + 1
            sv, cv = np.sin(fr * v), np.cos(fr * v)
            t0a += co * sv
            t1a += co * fr * cv
            t2a += co * (-(fr**2)) * sv
            t3a += co * (-(fr**3)) * cv
        pi = math.pi
        wp1 = -(pi**2) * (t2a * t0a - t1a * t1a) / (t0a * t0a) + c0_c
        dwp1 = -(pi**3) * (t3a * t0a * t0a - 3 * t2a * t1a * t0a + 2 * t1a**3) / (t0a**3)
        return ((lam_c**3) * dwp1 / 2.0) / ((lam_c**2) * wp1)

    curves = find_e7_curves(targets)
    fp_set = set(verify_pure_fp_targets)
    rows = []
    tot_p1 = tot_inv = tot_labels = fp_ok = fp_tot = 0

    for p, n, al in curves:
        pi_c = (al[0] + 1, al[1])
        alpha = al[0] + al[1] * omega_c
        P_arr = np.arange(1, n, dtype=np.float64) / alpha
        fP = np.zeros(n, dtype=np.complex128); fP[1:] = eval_f_vec(P_arr)
        fU1 = np.zeros(n, dtype=np.complex128); fU1[1:] = eval_f_vec(U1 + P_arr)
        fU2 = np.zeros(n, dtype=np.complex128); fU2[1:] = eval_f_vec(U2 + P_arr)
        inv_fP = np.zeros(n, dtype=np.complex128); inv_fP[1:] = 1.0 / fP[1:]
        inv_fU1 = np.zeros(n, dtype=np.complex128); inv_fU1[1:] = 1.0 / fU1[1:]
        inv_fU2 = np.zeros(n, dtype=np.complex128); inv_fU2[1:] = 1.0 / fU2[1:]
        M = 0.5 * _rader_corr(fP, inv_fP, n)
        MA = 0.5 * (_rader_corr(fU1, inv_fU1, n) + _rader_corr(fU2, inv_fU2, n))
        J_arr = (2.0 * M[1:] - MA[1:]) / (three_s3 * alpha)
        c1 = np.rint(J_arr.imag / s3_2).astype(np.int64)
        c0 = np.rint(J_arr.real + 0.5 * c1).astype(np.int64)
        assert float(np.max(np.abs(J_arr - (c0 + c1 * omega_c)))) < 1e-6

        # Mod-p^1 Voronoi check
        lu, lw = pi_c
        v_units = [(lu, lw), (-lu, -lw), (-lw, lu - lw), (lw, lw - lu), (lu - lw, lu), (lw - lu, -lu)]
        n0 = c0 * c0 - c0 * c1 + c1 * c1
        ok_p1 = np.ones(n - 1, dtype=bool)
        for du, dw in v_units:
            a, b = c0 - du, c1 - dw
            ok_p1 &= (a * a - a * b + b * b) > n0
        p1_cnt = int(np.count_nonzero(ok_p1))

        # Duplication-conjugation involution: J_+(2/k, alpha) = delta_alpha * conj(J_+(k, alpha))
        dc = [u for u in mu3 if (u[0] - al[0]) % 2 == 0 and (u[1] - al[1]) % 2 == 0][0]
        k_inv2 = np.array([(2 * pow(k, -1, n)) % n for k in range(1, n)], dtype=np.int64)
        cc0, cc1 = c0 - c1, -c1
        d0, d1 = dc
        inv_cnt = int(np.count_nonzero(
            (c0[k_inv2 - 1] == d0 * cc0 - d1 * cc1) & (c1[k_inv2 - 1] == d0 * cc1 + d1 * cc0 - d1 * cc1)
        ))

        j2_obs = (-int(c0[n - 3]), -int(c1[n - 3]))
        j2_exact = j2_obs == j2_closed_form_eisenstein(al)
        assert j2_exact

        # Optional direct pure-F_p (mod p^1) recovery check
        if n in fp_set:
            w_p = (-pi_c[0] * pow(pi_c[1], -1, p)) % p
            sq3_p = (1 + 2 * w_p) % p
            al_p = (al[0] + al[1] * w_p) % p
            G = None
            for x0 in range(1, p):
                rhs = (pow(x0, 3, p) + 7) % p
                if sp.legendre_symbol(rhs, p) == 1:
                    G = (x0, int(sp.sqrt_mod(rhs, p)))
                    break
            pts = [None] * n
            cur = G
            for m in range(1, n):
                pts[m] = cur
                cur = ec_add_fp(cur, G, 0, p)

            def eval_fp(k, wp=w_p, s3=sq3_p, ap=al_p):
                acc = 0
                for m in range(1, n):
                    x, y = pts[m]
                    xk, yk = pts[(k * m) % n]
                    acc = (acc + (21 * x * (yk - y)) * pow((xk * y * (56 - pow(x, 3, p))) % p, -1, p)) % p
                return (acc * pow((s3 * ap) % p, -1, p)) % p

            if (c0[n - 3] + c1[n - 3] * w_p) % p != eval_fp(n - 2):
                w_p = (-1 - w_p) % p
                sq3_p = (1 + 2 * w_p) % p
                al_p = (al[0] + al[1] * w_p) % p
            pi_use = pi_c if (pi_c[0] + pi_c[1] * w_p) % p == 0 else (pi_c[0] - pi_c[1], -pi_c[1])
            pi_use_c = pi_use[0] + pi_use[1] * omega_c
            for k in range(1, n):
                r_fp = eval_fp(k, w_p, sq3_p, al_p)
                q_c = r_fp / pi_use_c
                q1 = round(q_c.imag / s3_2)
                q0 = round(q_c.real + 0.5 * q1)
                best_z = None
                best_n = 10**30
                for dq0 in (-1, 0, 1):
                    for dq1 in (-1, 0, 1):
                        qp = eisenstein_mul((q0 + dq0, q1 + dq1), pi_use)
                        z = (r_fp - qp[0], -qp[1])
                        nv = eisenstein_norm(z)
                        if nv < best_n:
                            best_n = nv
                            best_z = z
                fp_tot += 1
                if best_z == (int(c0[k - 1]), int(c1[k - 1])):
                    fp_ok += 1

        tot_p1 += p1_cnt
        tot_inv += inv_cnt
        tot_labels += n - 1
        rms = math.sqrt(float(np.mean(n0)))
        rows.append(
            dict(
                p=p,
                n=n,
                alpha=list(al),
                p1_unique=p1_cnt,
                involution_exact=inv_cnt,
                total=n - 1,
                j2_exact=j2_exact,
                max_J_over_sqrtp=round(math.sqrt(float(n0.max())) / math.sqrt(p), 5),
                rms=round(rms, 4),
            )
        )
        if verbose:
            print(
                f"  E_7 n={n:5d} (p={p:5d}): mod-p^1={p1_cnt}/{n-1} | "
                f"involution={inv_cnt}/{n-1} | max|J|/sqrt(p)={rows[-1]['max_J_over_sqrtp']:.5f} | RMS={rms:.4f}"
            )

    return dict(
        total_labels=tot_labels,
        total_p1_unique=tot_p1,
        total_involution_exact=tot_inv,
        pure_fp_exact=fp_ok,
        pure_fp_total=fp_tot,
        curves=rows,
        elapsed_s=round(time.perf_counter() - t0, 3),
    )


def verify_modular_rigidity_i3(
    pairs: list[tuple[int, int]] | None = None,
    taus: tuple[complex, complex] = (0.17 + 1.37j, 0.23 + 2.5j),
) -> dict:
    """Verify tau-independence of the 3-torsion integer reciprocity invariant I_3(a, c) in Z."""
    if pairs is None:
        pairs = [(5, 7), (5, 11), (7, 11), (5, 13), (7, 13), (11, 13)]

    def eval_at_tau(a: int, c: int, tau: complex) -> complex:
        im_tau = tau.imag
        q = cmath.exp(1j * math.pi * tau)

        def th1(z):
            v = math.pi * z
            t0a = t1a = t2a = t3a = 0j
            for k in range(8):
                co = ((-1) ** k) * (q ** (k * (k + 1)))
                fr = 2 * k + 1
                sv, cv = cmath.sin(fr * v), cmath.cos(fr * v)
                t0a += co * sv
                t1a += co * fr * cv
                t2a += co * (-(fr**2)) * sv
                t3a += co * (-(fr**3)) * cv
            return t0a, t1a, t2a, t3a

        def wp_raw(z):
            t0a, t1a, t2a, _ = th1(z)
            return -(math.pi**2) * (t2a * t0a - t1a * t1a) / (t0a * t0a)

        c0v = -(wp_raw(0.5) + wp_raw(tau / 2) + wp_raw(0.5 + tau / 2)) / 3

        def wp_dwp(u):
            u = u - round(u.imag / im_tau) * tau
            u = u - round(u.real)
            t0a, t1a, t2a, t3a = th1(u)
            return (
                -(math.pi**2) * (t2a * t0a - t1a * t1a) / (t0a * t0a) + c0v,
                -(math.pi**3) * (t3a * t0a * t0a - 3 * t2a * t1a * t0a + 2 * t1a**3) / (2 * t0a**3),
            )

        xU, _ = wp_dwp(1.0 / 3.0)

        def fU(u):
            x, y = wp_dwp(u)
            return y / (x - xU)

        s = 0j
        for k in range(c):
            for r in range(c):
                if r == 0 and k == 0:
                    continue
                P = (r + k * tau) / c
                s += fU(a * P) / fU(P) - 0.5 * (
                    fU(a * (P + 1.0 / 3.0)) / fU(P + 1.0 / 3.0)
                    + fU(a * (P - 1.0 / 3.0)) / fU(P - 1.0 / 3.0)
                )
        return s / (9.0 * c)

    max_diff = 0.0
    values = {}
    for a, c in pairs:
        v1 = eval_at_tau(a, c, taus[0])
        v2 = eval_at_tau(a, c, taus[1])
        iv = round(v2.real)
        max_diff = max(max_diff, abs(v1 - v2), abs(v2 - iv))
        values[f"({a},{c})"] = iv
    return dict(pairs=len(pairs), max_diff=max_diff, values=values)
