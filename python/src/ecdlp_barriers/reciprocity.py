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


_THETA = (1, -1)
_OMEGA = (0, 1)
_OMEGA2 = (-1, -1)
_TWO_THETA = (2, -2)
_EISENSTEIN_UNITS = ((1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1))


def _ez_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def _ez_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[0], x[1] - y[1])


def _ez_conj(x: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - x[1], -x[1])


def _ez_is_even(x: tuple[int, int]) -> bool:
    return (x[0] & 1) == 0 and (x[1] & 1) == 0


def eisenstein_divmod_nearest(x: tuple[int, int], d: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    """Exact arbitrary-precision nearest Eisenstein quotient and remainder x = q * d + r."""
    nd = eisenstein_norm(d)
    if nd == 0:
        raise ZeroDivisionError("division by zero in Z[omega]")
    num = eisenstein_mul(x, _ez_conj(d))
    u = (2 * num[0] + nd) // (2 * nd)
    v = (2 * num[1] + nd) // (2 * nd)
    best_nr: int | None = None
    best_q = (u, v)
    best_r = x
    for du in (-1, 0, 1):
        for dv in (-1, 0, 1):
            q = (u + du, v + dv)
            r = _ez_sub(x, eisenstein_mul(q, d))
            nr = eisenstein_norm(r)
            if best_nr is None or nr < best_nr:
                best_nr = nr
                best_q = q
                best_r = r
    return best_q, best_r


def eisenstein_gcd_with_divisions(x: tuple[int, int], y: tuple[int, int]) -> tuple[tuple[int, int], int]:
    """Exact Eisenstein Euclidean gcd in Z[omega], returning (gcd, nearest_quotient_divisions)."""
    divs = 0
    while y != (0, 0):
        _, r = eisenstein_divmod_nearest(x, y)
        divs += 1
        x, y = y, r
    return x, divs


def eisenstein_gcd(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    """Exact Eisenstein Euclidean gcd in Z[omega]."""
    g, _ = eisenstein_gcd_with_divisions(x, y)
    return g


def _eps_mod_2theta(c: tuple[int, int]) -> tuple[int, int]:
    for u in _EISENSTEIN_UNITS:
        d0, d1 = c[0] - u[0], c[1] - u[1]
        if (d0 & 1) == 0 and (d1 & 1) == 0 and (d0 + d1) % 3 == 0:
            return u
    raise ValueError(f"modulus c={c} is not coprime to 6 in Z[omega]")


def _chi2_lift(r: tuple[int, int]) -> tuple[int, int]:
    """Unique lift chi_2(r) in {0, 1, omega, omega^2} of r mod 2."""
    r0, r1 = r[0] & 1, r[1] & 1
    if r0 == 0 and r1 == 0:
        return (0, 0)
    if r0 == 1 and r1 == 0:
        return (1, 0)
    if r0 == 0 and r1 == 1:
        return (0, 1)
    return (-1, -1)


def eval_j_neg3_euclidean_with_divisions(
    a: tuple[int, int],
    c: tuple[int, int],
    *,
    verify_shrinkage: bool = False,
) -> tuple[tuple[int, int], int, int, int, int]:
    """Provably O(log N(c)) worst-case exact evaluation of J_{-3}(a, c) in Z[omega]
    with full nearest-quotient division accounting.

    Returns (J, iterations, diag_steps, core_divisions, gcd_divisions), where:
      - iterations counts while-loop iterations (<= 2.53 log2 N(c) + 1),
      - core_divisions counts eisenstein_divmod_nearest calls inside the descent loop
        (<= 5.06 log2 N(c) + 1),
      - gcd_divisions counts eisenstein_divmod_nearest calls in the upfront coprimality check.
    """
    if _ez_is_even(c) or (c[0] + c[1]) % 3 == 0:
        raise ValueError(f"modulus c={c} must satisfy gcd(c, 6) = 1")
    if (a[0] + a[1]) % 3 == 0:
        raise ValueError(f"argument a={a} must satisfy theta nmid a")
    g_ac, gcd_divs = eisenstein_gcd_with_divisions(a, c)
    if eisenstein_norm(g_ac) != 1:
        raise ValueError(f"arguments a={a}, c={c} must be coprime in Z[omega]")

    J = (0, 0)
    sign = 1
    steps = 0
    diag_steps = 0
    core_divs = 0
    while True:
        steps += 1
        _, a = eisenstein_divmod_nearest(a, eisenstein_mul(_THETA, c))
        core_divs += 1
        na = eisenstein_norm(a)
        if na == 1:
            return J, steps, diag_steps, core_divs, gcd_divs
        nc = eisenstein_norm(c)
        if 25 * na > 19 * nc:
            best_nr = nc
            best_eta = _EISENSTEIN_UNITS[0]
            best_r = a
            for eta in _EISENSTEIN_UNITS:
                r = _ez_sub(a, eisenstein_mul(eta, c))
                nr = eisenstein_norm(r)
                if nr < best_nr:
                    best_nr = nr
                    best_eta = eta
                    best_r = r
            if verify_shrinkage and not (25 * best_nr < 4 * nc):
                raise AssertionError(f"Voronoi corner inequality violated: na={na}, nc={nc}, nr={best_nr}")
            delta = eisenstein_mul(_TWO_THETA, best_r)
            q, c_new = eisenstein_divmod_nearest(c, delta)
            core_divs += 1
            if verify_shrinkage and not (25 * eisenstein_norm(c_new) <= 16 * nc):
                raise AssertionError(f"Diagonal shrinkage violated: nc_new={eisenstein_norm(c_new)}, nc={nc}")
            u_r = _chi2_lift(best_r)
            if u_r != (0, 0):
                term = eisenstein_mul(eisenstein_mul(_OMEGA, u_r), _ez_conj(q))
                J = _ez_sub(J, term) if sign == 1 else _ez_add(J, term)
            c = c_new
            a = _ez_add(eisenstein_mul(best_eta, c), best_r)
            diag_steps += 1
            continue
        if not _ez_is_even(a):
            sign = -sign
            a, c = c, a
        else:
            q, c_new = eisenstein_divmod_nearest(c, eisenstein_mul(a, _THETA))
            core_divs += 1
            if verify_shrinkage and not (25 * eisenstein_norm(c_new) <= 19 * nc):
                raise AssertionError(f"Even shrinkage violated: nc_new={eisenstein_norm(c_new)}, nc={nc}")
            ec = _eps_mod_2theta(c)
            ec2_inv = _ez_conj(eisenstein_mul(ec, ec))
            term = eisenstein_mul(eisenstein_mul(ec2_inv, _OMEGA2), q)
            J = _ez_sub(J, term) if sign == 1 else _ez_add(J, term)
            c = c_new


def eval_j_neg3_euclidean(
    a: tuple[int, int],
    c: tuple[int, int],
    *,
    verify_shrinkage: bool = False,
) -> tuple[tuple[int, int], int, int]:
    """Provably O(log N(c)) worst-case exact evaluation of J_{-3}(a, c) in Z[omega].

    Combines periodicity mod theta*c, odd zero-constant reciprocity, Even Quasi-Periodicity
    (Theorem 3.7(1)), and Diagonal Quasi-Periodicity (Theorem 3.7(2)) with the exact
    hexagonal Voronoi corner threshold 19/25. Every non-terminating iteration shrinks N(c)
    by at most 19/25, guaranteeing termination in <= floor(log_{25/19} N(c)) + 1 <= 2.53 log2 N(c) + 1
    recursive iterations (at most 5.06 log2 N(c) + 1 nearest-quotient divisions in Z[omega]).

    Returns (J, steps, diag_steps).
    """
    J, steps, diag_steps, _, _ = eval_j_neg3_euclidean_with_divisions(
        a, c, verify_shrinkage=verify_shrinkage
    )
    return J, steps, diag_steps


def eval_j_plus_euclidean(
    k: int | tuple[int, int],
    c: tuple[int, int],
    *,
    verify_shrinkage: bool = False,
) -> tuple[tuple[int, int], int, int]:
    """Evaluate the positive-branch symbol J_+(k, c) in O(log N(c)) Eisenstein divisions."""
    a = (int(k), 0) if isinstance(k, int) else (int(k[0]), int(k[1]))
    cm3 = (c[0] + c[1]) % 3
    if cm3 == 0:
        raise ValueError(f"modulus c={c} divisible by theta")
    am3 = (a[0] + a[1]) % 3
    if am3 == 0:
        a = _ez_add(a, c if cm3 == 1 else (-c[0], -c[1]))
    elif am3 == 2:
        a = _ez_add(a, (-c[0], -c[1]) if cm3 == 1 else c)
    return eval_j_neg3_euclidean(a, c, verify_shrinkage=verify_shrinkage)


def solve_eisenstein_rational_ratio_2d(
    R: tuple[int, int],
    G: tuple[int, int],
    p: int,
    n: int,
    beta: int,
    lam: int,
    B: int,
) -> tuple[int | None, int, int]:
    """mu_6-invariant x(P)^3 meet-in-the-middle solver for 2D Eisenstein rational-ratio keys
    k == u / v (mod alpha) with 1 <= N(u), N(v) <= B on E_7(F_p): y^2 = x^3 + 7.

    Covers |K_B| ~ 1.706 B^2 full-entropy-looking keys in ~0.605 B precompute + ~0.302 B
    expected lookup group operations (breaking O(sqrt(n)) whenever B << sqrt(n)).
    Returns (k_found_or_None, build_ops, lookup_ops).
    """
    psiG = ((beta * G[0]) % p, G[1])
    psiR = ((beta * R[0]) % p, R[1])
    max_a = math.isqrt(B)

    def _walk_sector(P: tuple[int, int], psiP: tuple[int, int]):
        P_dir1 = P
        P_dir2 = ec_add_fp(P, psiP, 0, p)
        ops = 1
        row_start = None
        for b in range(0, max_a + 1):
            if b == 0:
                row_start = P_dir1
            else:
                row_start = ec_add_fp(row_start, P_dir2, 0, p)
                ops += 1
            cur = row_start
            a_i = 1
            while a_i * a_i + a_i * b + b * b <= B:
                if a_i > 1:
                    cur = ec_add_fp(cur, P_dir1, 0, p)
                    ops += 1
                yield pow(cur[0], 3, p), (a_i + b, b), cur, ops
                a_i += 1

    table: dict[int, tuple[tuple[int, int], tuple[int, int]]] = {}
    build_ops = 0
    for x3, u, pt, ops in _walk_sector(G, psiG):
        table[x3] = (u, pt)
        build_ops = ops

    beta2 = (beta * beta) % p
    # Exact mu_6 action on affine point (x, y) -> (beta^j * x, +-y) matching UNITS:
    # (1,0)->(x,y), (0,1)->(beta*x,y), (-1,-1)->(beta^2*x,y), (-1,0)->(x,-y), (0,-1)->(beta*x,-y), (1,1)->(beta^2*x,-y)
    mu6_actions = (
        ((1, 0), 1, 1),
        ((0, 1), beta, 1),
        ((-1, -1), beta2, 1),
        ((-1, 0), 1, -1),
        ((0, -1), beta, -1),
        ((1, 1), beta2, -1),
    )

    lookup_ops = 0
    for x3, v, pt_v, ops in _walk_sector(R, psiR):
        lookup_ops = ops
        if x3 in table:
            u, pt_u = table[x3]
            ux, uy = pt_u
            for eta, bx, sy in mu6_actions:
                cand_pt = ((bx * ux) % p, (uy if sy == 1 else (p - uy) % p))
                if cand_pt == pt_v:
                    u_full = eisenstein_mul(eta, u)
                    u_int = (u_full[0] + u_full[1] * lam) % n
                    v_int = (v[0] + v[1] * lam) % n
                    k_cand = (u_int * pow(v_int, -1, n)) % n
                    return k_cand, build_ops, lookup_ops
    return None, build_ops, lookup_ops
