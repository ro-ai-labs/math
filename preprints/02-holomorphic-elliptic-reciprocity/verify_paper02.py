#!/usr/bin/env python3
"""Standalone zero-dependency verification suite for:
  "Holomorphic Elliptic-Unit Reciprocity Symbols, Global Extremality,
   and Modular Rigidity"
  (Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3, 2026).

Requires ONLY the Python 3.10+ standard library (zero third-party packages and
zero imports from any other manuscript or package in the repository).

Verifies all computational claims of the main manuscript (Sections 3-5):
  1. Direct complex-analytic Jacobi-theta cross-check on 23 sample pairs
     (prime, composite, and rational moduli) against exact O(log N(c))
     Eisenstein Euclidean descent (Theorems 3.2-3.9).
  2. Exhaustive base-case certification for Theorem 3.10 (Global Extremality
     and Strict Uniqueness): all 752 primary moduli c = 1 (mod 2*theta) with
     1 < N(c) <= 2,500 (875,772 coprime positive-branch classes), verifying
     strict 19/25 Voronoi contraction at every step and identifying N(c) = 19
     (c = 3 - 2*omega and c = 5 + 2*omega) as the unique exceptional norm.
  3. Table 1 census across all 9 prime-order curves (109,638 classes through
     n = 64,879): exact mod-p Voronoi lifting, duplication-conjugation
     involution, closed form at a = 2, extremality ratio, RMS, zero counts,
     plus direct pure-F_p elliptic-curve verification at n = 31 and n = 79.
  4. Table 2 census across all 9 composite/rational Eisenstein moduli
     (2,172 classes): exact integrality, involution, and extremality ratio.
  5. Theorem 4.3 (X_1(N) modular rigidity classification & N >= 7 residue
     jumps): exact N = 3 division-polynomial sharpness D(11, 5) = 45, exact
     integer formal-series division in Z[X]/(X^c - 1) for N = 5 (both
     generators), N = 6, and all 7 <= N <= 24 (including N = 7, 8 resonances),
     and direct F_379 verification of the N = 5 two-generator obstruction.

Usage:
  python3 verify_paper02.py           # full certification (~10-20s)
  python3 verify_paper02.py --quick   # fast smoke check (N(c) <= 300, first 6 Table 1 rows)
"""
from __future__ import annotations

import argparse
import cmath
from collections import defaultdict
from fractions import Fraction
import math
import time
from typing import Any


# =============================================================================
# 1. Exact Eisenstein Ring Z[omega] Arithmetic (omega^2 + omega + 1 = 0)
# =============================================================================

EZ = tuple[int, int]  # (a, b) represents a + b * omega

_THETA: EZ = (1, -1)       # 1 - omega (norm 3)
_OMEGA: EZ = (0, 1)
_OMEGA2: EZ = (-1, -1)
_TWO_THETA: EZ = (2, -2)   # 2(1 - omega) (norm 12)
_UNITS: tuple[EZ, ...] = ((1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1))
_MU3: tuple[EZ, ...] = ((1, 0), (0, 1), (-1, -1))


def ez_add(x: EZ, y: EZ) -> EZ:
    return (x[0] + y[0], x[1] + y[1])


def ez_sub(x: EZ, y: EZ) -> EZ:
    return (x[0] - y[0], x[1] - y[1])


def ez_mul(x: EZ, y: EZ) -> EZ:
    # (a + b*w)(c + d*w) = (ac - bd) + (ad + bc - bd)*w
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def ez_conj(x: EZ) -> EZ:
    return (x[0] - x[1], -x[1])


def ez_norm(x: EZ) -> int:
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def ez_is_even(x: EZ) -> bool:
    return (x[0] & 1) == 0 and (x[1] & 1) == 0


def _egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return a, 1, 0
    g, x1, y1 = _egcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def ez_divmod_nearest(x: EZ, d: EZ) -> tuple[EZ, EZ]:
    """Exact nearest Eisenstein quotient and remainder x = q * d + r."""
    d0, d1 = d
    nd = d0 * d0 - d0 * d1 + d1 * d1
    if nd == 0:
        raise ZeroDivisionError("division by zero in Z[omega]")
    x0, x1 = x
    # x * conj(d) where conj(d) = (d0 - d1, -d1)
    cd0, cd1 = d0 - d1, -d1
    n0 = x0 * cd0 - x1 * cd1
    n1 = x0 * cd1 + x1 * cd0 - x1 * cd1
    u = (2 * n0 + nd) // (2 * nd)
    v = (2 * n1 + nd) // (2 * nd)
    r0 = x0 - (u * d0 - v * d1)
    r1 = x1 - (u * d1 + v * d0 - v * d1)
    best_nr = r0 * r0 - r0 * r1 + r1 * r1
    # Inscribed circle of the Eisenstein Voronoi hexagon has radius sqrt(nd)/2:
    # if 4 * best_nr < nd, (u, v) is uniquely nearest by triangle inequality.
    if 4 * best_nr < nd:
        return (u, v), (r0, r1)
    best_q = (u, v)
    best_r = (r0, r1)
    for du in (-1, 0, 1):
        for dv in (-1, 0, 1):
            if du == 0 and dv == 0:
                continue
            qu = u + du
            qv = v + dv
            rr0 = x0 - (qu * d0 - qv * d1)
            rr1 = x1 - (qu * d1 + qv * d0 - qv * d1)
            nr = rr0 * rr0 - rr0 * rr1 + rr1 * rr1
            if nr < best_nr:
                best_nr = nr
                best_q = (qu, qv)
                best_r = (rr0, rr1)
    return best_q, best_r


def ez_gcd(x: EZ, y: EZ) -> EZ:
    while y != (0, 0):
        _, r = ez_divmod_nearest(x, y)
        x, y = y, r
    return x


def eps_mod_2theta(c: EZ) -> EZ:
    """Unique unit eps_c in mu_6 such that c = eps_c (mod 2*theta)."""
    for u in _UNITS:
        d0, d1 = c[0] - u[0], c[1] - u[1]
        if (d0 & 1) == 0 and (d1 & 1) == 0 and (d0 + d1) % 3 == 0:
            return u
    raise ValueError(f"modulus c={c} is not coprime to 6 in Z[omega]")


def chi2_lift(r: EZ) -> EZ:
    """Unique lift chi_2(r) in {0, 1, omega, omega^2} of r mod 2."""
    r0, r1 = r[0] & 1, r[1] & 1
    if r0 == 0 and r1 == 0:
        return (0, 0)
    if r0 == 1 and r1 == 0:
        return (1, 0)
    if r0 == 0 and r1 == 1:
        return (0, 1)
    return (-1, -1)


def j2_closed_form(c: EZ) -> EZ:
    """Theorem 3.2(3): J_{-3}(2, c) = -eps_c^{-2} * (c - eps_c) / (2 * sqrt(-3)) in Z[omega]."""
    e = eps_mod_2theta(c)
    e_inv = next(u for u in _UNITS if ez_mul(u, e) == (1, 0))
    e_inv2 = ez_mul(e_inv, e_inv)
    # 1 / (2 * sqrt(-3)) = (-1 - 2*omega) / 6 since sqrt(-3) = 1 + 2*omega
    prod = ez_mul(ez_sub(c, e), (-1, -2))
    assert prod[0] % 6 == 0 and prod[1] % 6 == 0
    q_raw = (prod[0] // 6, prod[1] // 6)
    return ez_mul((-e_inv2[0], -e_inv2[1]), q_raw)


def eval_j_neg3_euclidean(
    a: EZ,
    c: EZ,
    *,
    verify_shrinkage: bool = True,
) -> tuple[EZ, int, int]:
    """Theorem 3.9: Exact O(log N(c)) Eisenstein Euclidean evaluation of J_{-3}(a, c) in Z[omega].
    Returns (J, iterations, diagonal_steps)."""
    if ez_is_even(c) or (c[0] + c[1]) % 3 == 0:
        raise ValueError(f"modulus c={c} must satisfy gcd(c, 6) = 1")
    if (a[0] + a[1]) % 3 == 0:
        raise ValueError(f"argument a={a} must satisfy theta nmid a")
    if ez_norm(ez_gcd(a, c)) != 1:
        raise ValueError(f"arguments a={a}, c={c} must be coprime in Z[omega]")

    J: EZ = (0, 0)
    sign = 1
    steps = 0
    diag_steps = 0
    while True:
        steps += 1
        _, a = ez_divmod_nearest(a, ez_mul(_THETA, c))
        na = ez_norm(a)
        if na == 1:
            return J, steps, diag_steps
        nc = ez_norm(c)
        if 25 * na > 19 * nc:
            best_nr = nc
            best_eta = _UNITS[0]
            best_r = a
            for eta in _UNITS:
                r = ez_sub(a, ez_mul(eta, c))
                nr = ez_norm(r)
                if nr < best_nr:
                    best_nr = nr
                    best_eta = eta
                    best_r = r
            if verify_shrinkage and not (25 * best_nr < 4 * nc):
                raise AssertionError(f"Voronoi corner lemma violated: na={na}, nc={nc}, nr={best_nr}")
            delta = ez_mul(_TWO_THETA, best_r)
            q, c_new = ez_divmod_nearest(c, delta)
            if verify_shrinkage and not (25 * ez_norm(c_new) <= 16 * nc):
                raise AssertionError(f"Diagonal contraction violated: nc_new={ez_norm(c_new)}, nc={nc}")
            u_r = chi2_lift(best_r)
            if u_r != (0, 0):
                term = ez_mul(ez_mul(_OMEGA, u_r), ez_conj(q))
                J = ez_sub(J, term) if sign == 1 else ez_add(J, term)
            c = c_new
            a = ez_add(ez_mul(best_eta, c), best_r)
            diag_steps += 1
            continue
        if not ez_is_even(a):
            sign = -sign
            a, c = c, a
        else:
            q, c_new = ez_divmod_nearest(c, ez_mul(a, _THETA))
            if verify_shrinkage and not (25 * ez_norm(c_new) <= 19 * nc):
                raise AssertionError(f"Even contraction violated: nc_new={ez_norm(c_new)}, nc={nc}")
            ec = eps_mod_2theta(c)
            ec2_inv = ez_conj(ez_mul(ec, ec))
            term = ez_mul(ez_mul(ec2_inv, _OMEGA2), q)
            J = ez_sub(J, term) if sign == 1 else ez_add(J, term)
            c = c_new


def positive_branch_lift(r: EZ, c: EZ) -> EZ:
    """Lift r coprime to c to an admissible positive-branch representative a = r (mod c), a = 1 (mod theta)."""
    # Map (x + y*w) mod theta = (x + y) mod 3; c = 1 or 2 (mod theta)
    cm3 = (c[0] + c[1]) % 3
    rm3 = (r[0] + r[1]) % 3
    if rm3 == 1:
        return r
    if (rm3 + cm3) % 3 == 1:
        return ez_add(r, c)
    return ez_sub(r, c)


def canonical_residues(c: EZ) -> list[EZ]:
    """Enumerate a complete set of coprime residues of Z[omega]/(c) via HNF."""
    nc = ez_norm(c)
    c0, c1 = c
    g2, u2, v2 = _egcd(c1, c0 - c1)
    if g2 < 0:
        g2, u2, v2 = -g2, -u2, -v2
    d = nc // g2
    out: list[EZ] = []
    for rx in range(d):
        for ry in range(g2):
            r = (rx, ry)
            if ez_norm(ez_gcd(r, c)) == 1:
                out.append(r)
    return out


# =============================================================================
# 2. Check 1: Direct Complex-Analytic Jacobi-Theta Cross-Check (23 Sample Pairs)
# =============================================================================

def verify_analytic_crosscheck() -> dict[str, Any]:
    """Compare exact Euclidean descent directly against complex-analytic Weierstrass/theta
    evaluation of D_{E_1, U_1}(a, c) / (3*sqrt(-3)*c) across 23 sample pairs."""
    tau = complex(0.5, math.sqrt(3.0) / 2.0)
    q_nom = cmath.exp(1j * math.pi * tau)
    w_c = tau - 1.0  # omega = e^{2*pi*i/3}
    U1 = (1.0 + tau) / 3.0

    def red(z: complex) -> complex:
        y = z.imag / tau.imag
        x = z.real - y * tau.real
        x -= math.floor(x + 1e-11)
        y -= math.floor(y + 1e-11)
        return x + y * tau

    def fU(z: complex) -> complex:
        z = red(z)

        def L(t: complex) -> complex:
            s = 0j
            ds = 0j
            for n in range(10):
                cc = ((-1) ** n) * (q_nom ** (n * (n + 1)))
                k = (2 * n + 1) * math.pi
                s += cc * cmath.sin(k * t)
                ds += cc * k * cmath.cos(k * t)
            return ds / s

        return 0.5 * (L(z + U1) + L(z - U1)) - L(z)

    def to_c(x: EZ) -> complex:
        return x[0] + x[1] * w_c

    def ker_points(c: EZ) -> list[complex]:
        nc = ez_norm(c)
        cc = to_c(c)
        pts: set[tuple[int, int]] = set()
        res: list[complex] = []
        bound = math.isqrt(nc) + 4
        for m in range(-bound, bound + 1):
            for n_i in range(-bound, bound + 1):
                z = red((m + n_i * tau) / cc)
                key = (round(z.real * 1e7), round(z.imag * 1e7))
                if key not in pts:
                    pts.add(key)
                    res.append(z)
        assert len(res) == nc
        return res

    def J_analytic(a: EZ, c: EZ) -> complex:
        ac, cc = to_c(a), to_c(c)
        aU = ac * U1
        s = 0j
        for P in ker_points(c):
            if abs(P) < 1e-9:
                continue
            s += (
                fU(ac * P) / fU(P)
                - 0.5 * fU(ac * P + aU) / fU(P + U1)
                - 0.5 * fU(ac * P - aU) / fU(P - U1)
            )
        return s / (3.0 * 1j * math.sqrt(3.0) * cc)

    sample_tests = [
        ((5, 0), [(2, 0), (4, 0), (2, 3), (1, 3), (3, 1), (-1, 0), (-2, 0)]),
        ((7, 0), [(2, 0), (4, 0), (3, 1), (5, 2), (1, 3)]),
        (ez_mul((2, 3), (2, 3)), [(2, 0), (4, 0), (5, 2), (1, 3), (3, 1)]),
        ((5, 2), [(2, 0), (4, 0), (3, 1), (2, 3)]),
        ((11, 0), [(2, 0), (4, 0), (5, 2), (3, 1), (7, 3)]),
    ]
    checked = 0
    max_err = 0.0
    for c, a_list in sample_tests:
        for a in a_list:
            if (a[0] + a[1]) % 3 == 0 or ez_norm(ez_gcd(a, c)) != 1:
                continue
            je, _, _ = eval_j_neg3_euclidean(a, c, verify_shrinkage=True)
            ja = J_analytic(a, c)
            err = abs(to_c(je) - ja)
            if err > max_err:
                max_err = err
            assert err < 1e-13, f"Analytic mismatch at a={a}, c={c}: {je} vs {ja}"
            checked += 1
    assert checked == 23
    return {"sample_pairs_checked": checked, "max_abs_error": max_err}


# =============================================================================
# 3. Check 2: Exhaustive Base-Case Certification for Theorem 3.10 (N(c) <= 2500)
# =============================================================================

def verify_extremality_base_case(max_norm: int = 2500) -> dict[str, Any]:
    """Exhaustively certify Theorem 3.10 for all primary moduli c = 1 (mod 2*theta)
    with 1 < N(c) <= max_norm (752 moduli, 875,772 coprime pairs at max_norm = 2500)."""
    t0 = time.perf_counter()
    moduli: list[tuple[int, EZ]] = []
    B = int(math.sqrt(4.0 * max_norm / 3.0)) + 2
    for x in range(-B, B + 1):
        for y in range(-B, B + 1):
            c = (x, y)
            nc = ez_norm(c)
            if 1 < nc <= max_norm and not ez_is_even(c) and (x + y) % 3 != 0:
                if eps_mod_2theta(c) == (1, 0):
                    moduli.append((nc, c))
    moduli.sort()

    viol_exact = 0
    tie_moduli: set[EZ] = set()
    tie_count = 0
    total_pairs = 0
    max_steps = 0

    for nc, c in moduli:
        exact_max_norm = ez_norm(ez_sub(c, (1, 0))) // 12
        assert exact_max_norm == ez_norm(j2_closed_form(c))
        c0, c1 = c
        g2, u2, v2 = _egcd(c1, c0 - c1)
        if g2 < 0:
            g2, u2, v2 = -g2, -u2, -v2
        d = nc // g2
        s_x = u2 * c0 - v2 * c1
        ext_set: set[EZ] = set()
        for u in _MU3:
            for mult in ((-1, 0), (-2, 0)):
                val = ez_mul(mult, u)
                q_y, ry = divmod(val[1], g2)
                rx = (val[0] - q_y * s_x) % d
                ext_set.add((rx, ry))
        for rx in range(d):
            for ry in range(g2):
                r = (rx, ry)
                if ez_norm(ez_gcd(r, c)) != 1:
                    continue
                total_pairs += 1
                a = positive_branch_lift(r, c)
                J, steps, _ = eval_j_neg3_euclidean(a, c, verify_shrinkage=True)
                if steps > max_steps:
                    max_steps = steps
                nj = ez_norm(J)
                if nj > exact_max_norm:
                    viol_exact += 1
                elif nj == exact_max_norm and r not in ext_set:
                    tie_count += 1
                    tie_moduli.add(c)

    assert viol_exact == 0
    expected_ties = {(3, -2), (5, 2)} if max_norm >= 19 else set()
    assert tie_moduli == expected_ties, f"Unexpected tie moduli: {tie_moduli}"
    if max_norm == 2500:
        assert len(moduli) == 752
        assert total_pairs == 875772
        assert tie_count == 12
    return {
        "max_norm": max_norm,
        "primary_moduli": len(moduli),
        "coprime_pairs": total_pairs,
        "violations": viol_exact,
        "exceptional_tie_moduli": sorted(tie_moduli),
        "extra_ties": tie_count,
        "max_descent_steps": max_steps,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


# =============================================================================
# 4. Check 3 & 4: Tables 1 & 2 (Prime-Order Twists + Composite Moduli + Pure-F_p)
# =============================================================================

TABLE1_CURVES: list[tuple[int, int, EZ, int]] = [
    # (p, n, alpha, expected_zeros)
    (43, 31, (6, 1), 12),
    (67, 79, (-3, 7), 27),
    (163, 139, (13, 3), 36),
    (211, 199, (13, 15), 45),
    (823, 829, (13, 33), 150),
    (2143, 2089, (48, 43), 336),
    (8467, 8563, (-3, 91), 1044),
    (32503, 32839, (-130, 77), 3186),
    (65167, 64879, (265, 243), 6075),
]

TABLE2_MODULI: list[tuple[EZ, int]] = [
    ((5, 0), 24),
    ((7, 0), 36),
    ((-5, 3), 42),
    ((5, 11), 72),
    ((11, 3), 96),
    ((10, 15), 144),
    ((19, 1), 294),
    ((25, 0), 600),
    ((35, 0), 864),
]


def _sqrt_mod_p_3mod4(a: int, p: int) -> int | None:
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    return pow(a, (p + 1) // 4, p)


def _verify_pure_fp_e7(p: int, n: int, alpha: EZ, J_by_k: dict[int, EZ]) -> int:
    """Directly evaluate J_+(k, alpha) mod p from the F_p-rational formula on E_7: y^2 = x^3 + 7
    (Theorem 3.2(2) / Corollary 3.11) and verify unique Voronoi lifting reproduces every exact J."""
    assert p % 4 == 3 and p % 3 == 1
    pi_c = (alpha[0] + 1, alpha[1])
    assert ez_norm(pi_c) == p and ez_norm(alpha) == n
    w_p = (-pi_c[0] * pow(pi_c[1], -1, p)) % p
    assert (w_p * w_p + w_p + 1) % p == 0
    sq3_p = (1 + 2 * w_p) % p
    al_p = (alpha[0] + alpha[1] * w_p) % p

    def ec_add(P: tuple[int, int] | None, Q: tuple[int, int] | None) -> tuple[int, int] | None:
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)

    # Find generator of E_7(F_p)
    G = None
    for x0 in range(1, p):
        y0 = _sqrt_mod_p_3mod4(x0**3 + 7, p)
        if y0 is not None and y0 != 0:
            G = (x0, y0)
            break
    assert G is not None
    pts: list[tuple[int, int] | None] = [None] * n
    cur = G
    for m in range(1, n):
        pts[m] = cur
        cur = ec_add(cur, G)
    assert cur is None

    # Direct pure-F_p summand W_+(P) = 63 * x * (y_k - y) / (x_k * y * (56 - x^3))
    inv_denom = pow(3 * sq3_p * al_p, -1, p)
    checked = 0
    for k in range(1, n):
        s_fp = 0
        for m in range(1, n):
            P = pts[m]
            kP = pts[(k * m) % n]
            assert P is not None and kP is not None
            x, y = P
            xk, yk = kP
            num = (63 * x * (yk - y)) % p
            den = (xk * y * (56 - pow(x, 3, p))) % p
            s_fp = (s_fp + num * pow(den, -1, p)) % p
        j_fp = (s_fp * inv_denom) % p
        # Compare against exact J_+(k, alpha) reduced modulo pi_c!
        je = J_by_k[k]
        je_fp = (je[0] + je[1] * w_p) % p
        assert j_fp == je_fp, f"Pure-F_p mismatch at p={p}, n={n}, k={k}: {j_fp} != {je_fp}"
        checked += 1
    return checked


def verify_tables_1_and_2(quick: bool = False) -> dict[str, Any]:
    """Reproduce Tables 1 and 2 in exact Eisenstein arithmetic."""
    rows_t1 = TABLE1_CURVES[:6] if quick else TABLE1_CURVES
    tot_t1_classes = 0
    pure_fp_verified = 0
    for p, n, al, exp_zeros in rows_t1:
        pi_c = (al[0] + 1, al[1])
        assert ez_norm(al) == n and ez_norm(pi_c) == p
        j2_norm = ez_norm(j2_closed_form(al))
        dc = next(u for u in _MU3 if (u[0] - al[0]) % 2 == 0 and (u[1] - al[1]) % 2 == 0)
        # Voronoi neighbors of 0 in the ideal (pi_c)
        lu, lw = pi_c
        v_units = [(lu, lw), (-lu, -lw), (-lw, lu - lw), (lw, lw - lu), (lu - lw, lu), (lw - lu, -lu)]

        J_by_k: dict[int, EZ] = {}
        max_nj = 0
        sum_nj = 0
        zeros = 0
        for k in range(1, n):
            a = positive_branch_lift((k, 0), al)
            J, _, _ = eval_j_neg3_euclidean(a, al, verify_shrinkage=True)
            J_by_k[k] = J
            nj = ez_norm(J)
            if nj > max_nj:
                max_nj = nj
            sum_nj += nj
            if nj == 0:
                zeros += 1
            # Unique mod-p Voronoi cell membership: strictly closer to 0 than all 6 pi_c-translates
            for du, dw in v_units:
                assert ez_norm((J[0] - du, J[1] - dw)) > nj
        # Duplication-conjugation involution across all n - 1 classes
        for k in range(1, n):
            k2 = (2 * pow(k, -1, n)) % n
            assert J_by_k[k2] == ez_mul(dc, ez_conj(J_by_k[k]))
        assert max_nj == j2_norm
        assert zeros == exp_zeros
        if n in (31, 79):
            pure_fp_verified += _verify_pure_fp_e7(p, n, al, J_by_k)
        tot_t1_classes += n - 1

    if not quick:
        assert tot_t1_classes == 109638

    tot_t2_classes = 0
    for c, exp_phi in TABLE2_MODULI:
        res = canonical_residues(c)
        assert len(res) == exp_phi
        j2_norm = ez_norm(j2_closed_form(c))
        max_nj = 0
        for r in res:
            a = positive_branch_lift(r, c)
            J, _, _ = eval_j_neg3_euclidean(a, c, verify_shrinkage=True)
            nj = ez_norm(J)
            if nj > max_nj:
                max_nj = nj
        assert max_nj == j2_norm
        tot_t2_classes += len(res)
    assert tot_t2_classes == 2172

    return {
        "table1_curves_checked": len(rows_t1),
        "table1_classes_checked": tot_t1_classes,
        "pure_fp_evaluations_checked": pure_fp_verified,
        "table2_moduli_checked": len(TABLE2_MODULI),
        "table2_classes_checked": tot_t2_classes,
    }


# =============================================================================
# 5. Check 5: Theorem 4.3 (N = 3 Sharpness, Exact Cusp Series N = 5..24, F_379)
# =============================================================================

def _add_term(poly: dict[tuple[int, int], int], exp_t: int, exp_x: int, coeff: int, c: int) -> None:
    key = (exp_t, exp_x % c)
    new_val = poly[key] + coeff
    if new_val:
        poly[key] = new_val
    else:
        poly.pop(key, None)


def exact_cusp_series(N: int, k: int = 1) -> dict[int, int]:
    """Exact integer formal-series division in Z[X]/(X^c - 1) directly from the defining
    torsion sum for D_{E_tau, k*tau/N}(2c+1, c), c = lcm(N, 2) - 1."""
    c = math.lcm(N, 2) - 1
    R = N * c
    w = k * c
    trace: dict[int, int] = defaultdict(int, {0: c * c})

    def eval_F(e: int) -> dict[tuple[int, int], int]:
        poly: dict[tuple[int, int], int] = defaultdict(int)
        for h, mult in ((e + w, 1), (e - w, 1), (e, -2)):
            m, r = divmod(h, R)
            assert r != 0
            _add_term(poly, 0, 0, -mult * m, c)
            for j in range(1, (R - 1) // r + 1):
                _add_term(poly, r * j, j, -mult, c)
            for j in range(1, (R - 1) // (R - r) + 1):
                _add_term(poly, (R - r) * j, -j, mult, c)
        return poly

    for y in range(1, c):
        num = eval_F(N * y - w)
        den = eval_F(N * y + w)
        lead_i, lead_j = min(den)
        sign = den[(lead_i, lead_j)]
        assert abs(sign) == 1 and sum(1 for (r, _s) in den if r == lead_i) == 1
        start = min(num)[0] - lead_i
        assert lead_i + max(0, -start) < R
        den_trunc = [(r, s, val) for (r, s), val in den.items() if r + start <= lead_i]
        while num:
            m, h = min(num)
            if m > lead_i:
                break
            coeff = sign * num[(m, h)]
            if (h - lead_j) % c == 0:
                trace[m - lead_i] -= c * coeff
            for r, s, val in den_trunc:
                if r + m - lead_i <= lead_i:
                    _add_term(num, r + m - lead_i, s + h - lead_j, -val * coeff, c)

    assert all(exp % c == 0 or val == 0 for exp, val in trace.items())
    return {exp // c: val for exp, val in sorted(trace.items()) if val != 0}


def verify_modular_rigidity_theorem43() -> dict[str, Any]:
    """Verify N = 3 division-polynomial sharpness, exact cusp series N = 5..24, and F_379."""
    # 1. N = 3 sharpness at (a, c) = (11, 5)
    f8 = 32 * 9**2 * (64 + 160 - 8) - 27 * 8 * 12**3
    fp8 = 64 * 9 * (64 + 160 - 8) + 32 * 9**2 * 36 - 27 * 12**3 - 81 * 8 * 12**2
    assert f8 == 186624 and fp8 == 77760 and Fraction(108 * fp8, f8) == 45

    # 2. N = 5 two-generator contrast & N = 6 double-pole expansion
    assert exact_cusp_series(5, 1) == {-1: 9, 0: 108}
    assert exact_cusp_series(5, 2) == {0: 63}
    assert exact_cusp_series(6, 1) == {-1: 10, 0: 55}

    # 3. All 18 levels 7 <= N <= 24 against Eq. (eq:three-term-jumps)
    for N in range(7, 25):
        c = math.lcm(N, 2) - 1
        A_N = Fraction(1, 2) - Fraction(3, N)
        d7 = 1 if N == 7 else 0
        d8 = 1 if N == 8 else 0
        pred = {
            -2: int(c * (c + 1) * (-A_N)),
            -1: int(c * (c + 1) * (Fraction(2, N) - A_N * d7)),
            0: int(c * (c + 1) * (1 + Fraction(2, N) - A_N * (3 * d7 + d8))),
        }
        assert exact_cusp_series(N, 1) == pred, f"Mismatch at N={N}"

    # 4. Direct F_379 check of N = 5 obstruction on y^2 = x^3 + x + 219
    p, A, B = 379, 1, 219
    ys: dict[int, list[int]] = {}
    for y in range(p):
        ys.setdefault((y * y) % p, []).append(y)
    pts = [(x, y) for x in range(p) for y in ys.get((x**3 + A * x + B) % p, ())]

    def ec_add(P: tuple[int, int] | None, Q: tuple[int, int] | None) -> tuple[int, int] | None:
        if P is None:
            return Q
        if Q is None:
            return P
        u, v = P
        x, y = Q
        if u == x:
            if (v + y) % p == 0:
                return None
            lam = ((3 * u * u + A) * pow(2 * v, -1, p)) % p
        else:
            lam = ((y - v) * pow(x - u, -1, p)) % p
        rx = (lam * lam - u - x) % p
        return rx, (lam * (u - rx) - v) % p

    def ec_mul(n: int, P: tuple[int, int] | None) -> tuple[int, int] | None:
        acc, cur = None, P
        while n > 0:
            if n & 1:
                acc = ec_add(cur, acc)
            n >>= 1
            cur = ec_add(cur, cur)
        return acc

    U = (228, 58)
    nine_tors = [P for P in pts if ec_mul(9, P) is None]
    assert U in pts and ec_mul(5, U) is None and len(nine_tors) == 80

    def eval_sym(pt_u: tuple[int, int]) -> int:
        def f_u(P: tuple[int, int]) -> int:
            return (P[1] * pow(P[0] - pt_u[0], -1, p)) % p

        def ratio(P: tuple[int, int]) -> int:
            return (f_u(ec_mul(19, P)) * pow(f_u(P), -1, p)) % p  # type: ignore[arg-type]

        neg_u = ec_mul(4, pt_u)
        tot = sum(
            2 * ratio(P) - ratio(ec_add(P, pt_u)) - ratio(ec_add(P, neg_u))  # type: ignore[arg-type]
            for P in nine_tors
        )
        return (tot * pow(2, -1, p)) % p

    vals = [eval_sym(ec_mul(j, U)) for j in (1, 2, 3, 4)]  # type: ignore[arg-type]
    assert vals == [173, 300, 300, 173]
    return {
        "N3_D_11_5": 45,
        "N5_k1": {-1: 9, 0: 108},
        "N5_k2": {0: 63},
        "N6": {-1: 10, 0: 55},
        "N7_to_24_verified": 18,
        "F379_D_19_9_mod_379": vals,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone pure-stdlib verifier for Paper 02.")
    parser.add_argument("--quick", action="store_true", help="Run fast smoke check (N(c) <= 300, first 6 Table 1 rows).")
    args = parser.parse_args()

    t0 = time.perf_counter()
    r1 = verify_analytic_crosscheck()
    print(f"[1/4] Complex-analytic Jacobi-theta cross-check: {r1['sample_pairs_checked']}/23 exact (max err = {r1['max_abs_error']:.2e})")

    max_norm = 300 if args.quick else 2500
    r2 = verify_extremality_base_case(max_norm=max_norm)
    print(
        f"[2/4] Theorem 3.10 extremality base case (N(c) <= {r2['max_norm']}): "
        f"{r2['primary_moduli']} primary moduli, {r2['coprime_pairs']:,} coprime pairs, "
        f"0 violations, unique tie moduli={r2['exceptional_tie_moduli']} ({r2['extra_ties']} extra ties), "
        f"max steps={r2['max_descent_steps']} ({r2['elapsed_s']}s)"
    )

    r3 = verify_tables_1_and_2(quick=args.quick)
    print(
        f"[3/4] Tables 1 & 2 censuses: Table 1 ({r3['table1_curves_checked']} curves, "
        f"{r3['table1_classes_checked']:,} classes, {r3['pure_fp_evaluations_checked']} pure-F_p checks) "
        f"+ Table 2 ({r3['table2_moduli_checked']} moduli, {r3['table2_classes_checked']:,} classes) ALL PASSED"
    )

    r4 = verify_modular_rigidity_theorem43()
    print(
        f"[4/4] Theorem 4.3 modular rigidity: N=3 D(11,5)={r4['N3_D_11_5']}, "
        f"N=5 k=1/2 contrast OK, N=6 OK, N=7..24 ({r4['N7_to_24_verified']}/18 levels) OK, "
        f"F_379={r4['F379_D_19_9_mod_379']}"
    )
    print(f"ALL PAPER 02 STANDALONE CHECKS PASSED in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
