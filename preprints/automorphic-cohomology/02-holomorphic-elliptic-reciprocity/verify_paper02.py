#!/usr/bin/env python3
"""Standalone zero-dependency verification suite for:
  "Elliptic Reciprocity Symbols, Modular Curve Generators and Eisenstein Extremality"
  (Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3, 2026).

Requires ONLY the Python 3.10+ standard library (zero third-party packages and
zero imports from any other manuscript or package in the repository).

Verifies the core computational claims of the main manuscript (Sections 1-5) across 7 stages:
  1. Direct complex-analytic Jacobi-theta cross-check on 23 sample pairs
     (prime, composite, and rational moduli) against exact O(log N(c))
     Eisenstein Euclidean descent (Theorems 3.2-3.9).
  2. Exhaustive base-case certification for Theorems 3.10 and 3.12 (Global
     Extremality, Shell-2/3 closed forms, non-Shell-1 spectral gap, and strict
     Shell-2 dominance): all 752 primary moduli c = 1 (mod 2*theta) with
     1 < N(c) <= 2,500 (875,772 coprime positive-branch classes) using exact
     integer arithmetic (no floating-point radical tolerances), plus exact
     {mu_3, k -> 2*k^{-1}}-orbit reduction on 2,500 < N(c) <= 4,489 (608
     primary moduli, 1,981,116 coprime classes, 328,658 orbits outside
     S_1 U S_2).
  3. Table 1 census across all 9 prime-order curves (109,638 classes through
     n = 64,879: zeros, RMS, max/sqrt(p), involution, extremality, and Voronoi
     cell inclusion) + Table 2 exact Eisenstein census across 9 composite/rational
     moduli (2,172 classes) + direct pure-F_p elliptic-curve evaluations on the
     first two Table 1 curves (n = 31, 79) and 6 pairwise non-isomorphic twists
     E_b : y^2 = x^3 + b (b in {2, 3, 5, 7, 13, 17}, including anomalous curves
     n = p = 19, 37; 240 positive-branch pure-F_p evaluations plus the separate
     Remark 3.1 negative-branch check D(125, alpha) == 34 (mod 43) on E_7/F_43).
  4. Classical Dedekind-sum identity (Theorem 4.5): I_3(a, c) = F_3(a, c) across
     all 792 coprime odd pairs (5 <= c < 50, gcd(c, 6) = 1, 0 < a < 6c, gcd(a, 6c) = 1),
     the shifted identity I_3(a, c) = F_3(a + 3c, c) across all 396 admissible
     even-a pairs (5 <= c < 50, gcd(c, 6) = 1, 0 < a < 3c, gcd(a, 3c) = 1, 2 | a),
     and Case-4 half-slope invariance I_3(a + 9r, c + 6r) = I_3(a, c) (r = 3c - 2a).
  5. Theorems 1.1 and 4.4 (generation over C(j) and modular rigidity):
     N = 3 sharpness D(11, 5) = 45, N = 5 & N = 6 cusp series, all 18 levels
     7 <= N <= 24 three-term residue jumps, leading exponents and coefficients
     of all 136 diamond conjugates at levels 5 <= N <= 30 (46 regular, 90 polar),
     pairwise distinction and trivial diamond stabilizer at each level, uniqueness
     of the k = 1 leading term up to phase and its nonzero Q^(-1) coefficient,
     and the direct F_379 N = 5 check.
  6. Extended CM exploration (Theorem 4.2, Remark 4.3, Table 3):
     - Split-3 norm-Euclidean symbols on D = -8 (Z[sqrt(-2)], pi_3 = 1+sqrt(-2):
       17 moduli up to +/-1, 390 classes for 1 < N(c) <= 50, 0 integrality failures,
       0 violations against k = -1; plus exact negative-identity closed-form
       numerical cross-check across all 41 odd moduli up to +/-1 with 1 < N(c) <= 120)
       and D = -11 (O_{-11}, tau_11 = (1+sqrt(-11))/2: 23 moduli up to +/-1, 500
       classes for 1 < N(c) <= 50, 0 integrality failures, isolating the 2 small
       moduli c = -2 + tau_11 and c = -2 + 3*tau_11 where k = -1 is not extremal;
       plus exact negative-identity closed-form numerical cross-check across all
       56 odd moduli up to +/-1 with 1 < N(c) <= 120);
     - Ramified sqrt(D)-torsion Galois-trace symbols J_D^{ram}(a, c) in O_D with
       zero-constant reciprocity across ALL 7 odd class-number-1 Heegner fields
       D in {-3, -7, -11, -19, -43, -67, -163}.
  7. Unified (a, b)-quasi-periodicity & general Eisenstein inverse theorem
     (Theorems 3.14-3.15):
     - Exact shift formulas and uniform remainder bounds across all 6 unit classes
       eps_c in mu_6, all parities, all P^1(F_3) active/inactive classes, the
       F_4 odd-(b, d_1) witness (c=-5, A=7, b=theta, d=1, a=12-7w), and
       non-coprime composite-modulus triples g = gcd(a, b, c) > 1;
     - Determinant-telescoping convergent bounds |e_j*c_j - b_j*D_j| = |c_0|,
       |b_j| <= (2/(1-s))*|c_0|/|c_j|, |e_j| <= ((1+s)/(1-s))*|c_0|/|c_j| across
       prime and composite moduli;
     - Hyperbolic quadratic-form lower-bound shear recurrence through n = 60
       (Q(x_n, y_n) = 6 - 4*w, J_+ = -n*w^2, 6 < C_{n+1}/C_n < 9, proving
       B_all(delta) >= log_9^2(1/delta)/(8100*delta^2));
     - Exact sharpness family c_t = 1 - 12*m*t across all Eisenstein norms m <= 100
       (N(J_+(a/b, c_t)) = N(J_+(b/(a/2), c_t)) = 12*m*t^2 identically, plus
       exact m=3, t=1, c=-35 uniqueness check confirming 6 unit multiples of (2, theta));
     - Exhaustive large-value discrete shell locking at delta = 1/10 on
       N(c) = 14,503 (all 48 classes with |J_+|/|c| >= 1/10 locked strictly onto
       active minimal pairs with N*(a, b) in {1, 3, 4, 7}, plus all 72 classes
       at delta = 1/12 classified inside N* <= 13) and composite non-coprime
       shell check at g = 2 - omega (N*(a, b) = 49).

Note: Supplementary empirical companion items (the archived 21,912-label Gaussian
E_{-4} summary, Figure 2(a) untranslated cross-trace benchmark curve, and archived
Table 2 complex-analytic floating-point distance column) reside in python/results/
and python/scripts/generate_paper2_figures.py rather than this standalone script.

Usage:
  python3 -I verify_paper02.py           # full certification (~130-150s, machine-dependent)
  python3 -I verify_paper02.py --quick   # fast smoke check (~3s)
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("verify_paper02.py requires Python assertions enabled (do not run with -O).")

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
    cd0, cd1 = d0 - d1, -d1
    n0 = x0 * cd0 - x1 * cd1
    n1 = x0 * cd1 + x1 * cd0 - x1 * cd1
    u = (2 * n0 + nd) // (2 * nd)
    v = (2 * n1 + nd) // (2 * nd)
    r0 = x0 - (u * d0 - v * d1)
    r1 = x1 - (u * d1 + v * d0 - v * d1)
    best_nr = r0 * r0 - r0 * r1 + r1 * r1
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
    g2, _, _ = _egcd(c1, c0 - c1)
    if g2 < 0:
        g2 = -g2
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

def _ez_inv_mod(x: EZ, c: EZ) -> EZ:
    """Multiplicative inverse of x modulo c in Z[omega] (for gcd(x, c) = 1)."""
    old_r, cur_r = x, c
    old_s, cur_s = (1, 0), (0, 0)
    while cur_r != (0, 0):
        q, rem = ez_divmod_nearest(old_r, cur_r)
        old_r, cur_r = cur_r, rem
        old_s, cur_s = cur_s, ez_sub(old_s, ez_mul(q, cur_s))
    assert ez_norm(old_r) == 1
    return ez_mul(old_s, ez_conj(old_r))


def _shell2_beta(c: EZ) -> tuple[EZ, EZ]:
    """Exact Shell-2 centers (beta_+, beta_-) for primary c = 1 (mod 2*theta) from c mod 6."""
    for c0, pair in (
        ((1, 0), ((1, 0), (1, 0))),
        ((-1, 2), ((-3, -2), (3, 4))),
        ((3, -2), ((-1, -4), (-1, 2))),
    ):
        if (c[0] - c0[0]) % 6 == 0 and (c[1] - c0[1]) % 6 == 0:
            return pair
    raise AssertionError(f"Non-primary modulus mod 6: {c}")


def _shell3_gamma(c: EZ) -> EZ:
    """Exact Shell-3 center gamma_c for primary c = 1 (mod 2*theta) from c mod 4*theta."""
    for c0, gam in (
        ((1, 0), (1, 0)),
        ((-1, 2), (-1, 2)),
        ((-3, -2), (-3, -2)),
        ((7, 0), (7, 0)),
    ):
        diff = ez_sub(c, c0)
        # 4*theta = 4*(1 - omega) divides diff iff 4 | diff and theta | (diff / 4)
        if diff[0] % 4 == 0 and diff[1] % 4 == 0 and ((diff[0] // 4) + (diff[1] // 4)) % 3 == 0:
            return gam
    raise AssertionError(f"Non-primary modulus mod 4*theta: {c}")


def _gap_holds(m: int, n: int, d: int) -> bool:
    """Exact integer equivalence for sqrt(m) <= (sqrt(n) + sqrt(d)) / 6."""
    x = 36 * m - n - d
    return x <= 0 or x * x <= 4 * n * d


def verify_extremality_base_case(max_norm: int = 2500) -> dict[str, Any]:
    """Exhaustively certify Theorem 3.10 AND the Shell-2/Shell-3 closed forms & non-Shell-1
    spectral gap for all primary moduli c = 1 (mod 2*theta) with 1 < N(c) <= max_norm
    (752 moduli, 875,772 coprime pairs at max_norm = 2500) using exact integer arithmetic."""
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
    ext_miss = 0
    extra_ties_per_mod: dict[EZ, int] = defaultdict(int)
    tie_count = 0
    total_pairs = 0
    max_steps = 0

    gap13_exc: dict[EZ, int] = defaultdict(int)
    gap19_viol = 0
    sh2_beats: list[tuple[int, EZ]] = []
    sh2_ties: list[tuple[int, EZ]] = []
    sh2_any_ties: list[tuple[int, EZ]] = []
    sh2_cf_ok = 0
    sh3_cf_ok = 0

    for nc, c in moduli:
        exact_max_norm = ez_norm(ez_sub(c, (1, 0))) // 12
        assert exact_max_norm == ez_norm(j2_closed_form(c))
        c0, c1 = c
        g2, u2, v2 = _egcd(c1, c0 - c1)
        if g2 < 0:
            g2, u2, v2 = -g2, -u2, -v2
        d = nc // g2
        s_x = u2 * c0 - v2 * c1

        def canon(val: EZ) -> EZ:
            q_y, ry = divmod(val[1], g2)
            rx = (val[0] - q_y * s_x) % d
            return (rx, ry)

        ext_set: set[EZ] = {canon(ez_mul(mult, u)) for u in _MU3 for mult in ((-1, 0), (-2, 0))}
        expected_ext_size = 6 if nc > 7 else 3
        assert len(ext_set) == expected_ext_size, f"Unexpected ext_set size at c={c}: {len(ext_set)}"

        # Shell 2 exact closed form & canonical set
        bp, bm = _shell2_beta(c)
        jthp, _, _ = eval_j_neg3_euclidean(positive_branch_lift(_THETA, c), c)
        jthm, _, _ = eval_j_neg3_euclidean(positive_branch_lift((-1, 1), c), c)
        assert ez_mul((-6, -6), jthp) == ez_sub(ez_conj(c), bp), f"Shell 2 (+) mismatch at {c}"
        assert ez_mul((6, 6), jthm) == ez_sub(ez_conj(c), bm), f"Shell 2 (-) mismatch at {c}"
        sh2_cf_ok += 2
        sh2_max_norm = max(ez_norm(jthp), ez_norm(jthm))

        th_inv = _ez_inv_mod(_THETA, c)
        sh2_set: set[EZ] = set()
        for u in _MU3:
            for sgn in ((1, 0), (-1, 0)):
                sh2_set.add(canon(ez_mul(sgn, ez_mul(u, _THETA))))
                sh2_set.add(canon(ez_mul(sgn, ez_mul((2, 0), ez_mul(u, th_inv)))))

        # Shell 3 exact closed form (+4), canonical set S_3(c), and exact mod-4*theta formula for (-4)
        gam = _shell3_gamma(c)
        j4p, _, _ = eval_j_neg3_euclidean(positive_branch_lift((4, 0), c), c)
        assert ez_add(c, ez_mul((4, 8), j4p)) == gam, f"Shell 3 (+4) mismatch at {c}"
        j4m, _, _ = eval_j_neg3_euclidean(positive_branch_lift((-4, 0), c), c)
        expected_j4m = (0, 0) if c1 % 4 == 0 else ((1, 0) if ((c0 - 1) // 2) % 2 == 0 else (-1, 0))
        assert j4m == expected_j4m, f"Unexpected J_+(-4, {c}) = {j4m} != {expected_j4m}"
        sh3_cf_ok += 2

        two_inv = _ez_inv_mod((2, 0), c)
        sh3_set: set[EZ] = set()
        for u in _MU3:
            sh3_set.add(canon(ez_mul((4, 0), u)))
            sh3_set.add(canon(ez_mul(u, two_inv)))

        # Certify exact sharpness witnesses for Theorem 3.12(3)-(4)
        if c in {(-13, -4), (-9, 4)}:
            assert nc == 133 and sh2_max_norm == 4 and ez_norm(j4p) == 7
        elif c == (-17, 0):
            assert nc == 289 and sh2_max_norm == 9 and ez_norm(j4p) == 12
        elif c in {(-33, 4), (-37, -4)}:
            assert nc == 1237 and sh2_max_norm == 36 and ez_norm(j4p) == 37
        elif c in {(-33, 16), (-49, -16)}:
            assert nc == 1873 and sh2_max_norm == 52 and ez_norm(j4p) == 52

        ext_hit: set[EZ] = set()
        mod_sh2_beat = False
        mod_sh2_tie = False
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
                elif r in ext_set:
                    if nj == exact_max_norm:
                        ext_hit.add(r)
                    else:
                        ext_miss += 1
                else:
                    if nj == exact_max_norm:
                        tie_count += 1
                        extra_ties_per_mod[c] += 1
                    if not _gap_holds(nj, nc, 19):
                        gap19_viol += 1
                    if not _gap_holds(nj, nc, 13):
                        assert r in sh3_set, f"Non-Shell-3 ordinary-gap violation at c={c}, r={r}"
                        assert nc in (133, 289), f"Unexpected ordinary-gap violation norm {nc} at c={c}"
                        assert nj == (7 if nc == 133 else 12), f"Unexpected exception norm {nj} at c={c}"
                        gap13_exc[c] += 1
                    if r not in sh2_set:
                        if nj > sh2_max_norm:
                            mod_sh2_beat = True
                        elif nj == sh2_max_norm:
                            mod_sh2_tie = True
        assert ext_hit == ext_set, f"Missing predicted extremizers at c={c}"
        if mod_sh2_tie:
            sh2_any_ties.append((nc, c))
        if mod_sh2_beat:
            sh2_beats.append((nc, c))
        elif mod_sh2_tie:
            sh2_ties.append((nc, c))

    assert viol_exact == 0 and ext_miss == 0 and gap19_viol == 0
    expected_ties = {(3, -2): 6, (5, 2): 6} if max_norm >= 19 else {}
    assert dict(extra_ties_per_mod) == expected_ties, f"Unexpected tie counts: {dict(extra_ties_per_mod)}"
    if max_norm == 2500:
        assert len(moduli) == 752
        assert total_pairs == 875772
        assert tie_count == 12
        assert dict(gap13_exc) == {(-13, -4): 6, (-9, 4): 6, (-17, 0): 6}
        assert len(sh2_beats) == 22 and sh2_beats[-1][0] == 1237
        assert {c for n, c in sh2_beats if n == 1237} == {(-33, 4), (-37, -4)}
        assert len(sh2_ties) == 47 and sh2_ties[-1][0] == 1873
        assert len(sh2_any_ties) == 53 and sh2_any_ties[-1][0] == 1873
        assert {c for n, c in sh2_ties if n == 1873} == {(-33, 16), (-49, -16)}
    return {
        "max_norm": max_norm,
        "primary_moduli": len(moduli),
        "coprime_pairs": total_pairs,
        "violations": viol_exact,
        "exceptional_tie_moduli": sorted(extra_ties_per_mod),
        "extra_ties": tie_count,
        "max_descent_steps": max_steps,
        "shell2_cf_checks": sh2_cf_ok,
        "shell3_cf_checks": sh3_cf_ok,
        "gap13_exc_moduli": sorted(gap13_exc),
        "gap19_violations": gap19_viol,
        "sh2_beat_count": len(sh2_beats),
        "sh2_max_beat_norm": sh2_beats[-1][0] if sh2_beats else 0,
        "sh2_tie_count": len(sh2_ties),
        "sh2_max_tie_norm": sh2_ties[-1][0] if sh2_ties else 0,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def verify_shell2_strict_dominance_extension(min_norm: int = 2500, max_norm: int = 4489) -> dict[str, Any]:
    """Certify strict Shell-2 dominance for all primary moduli min_norm < N(c) <= max_norm
    using exact {mu_3, k -> 2*k^{-1}}-orbit reduction (justified by Theorems 3.2(1) and 3.6).
    At (2500, 4489), covers all 608 primary moduli (1,981,116 coprime classes) needed to close
    the |c| >= 67 induction cutoff unconditionally."""
    t0 = time.perf_counter()
    moduli: list[tuple[int, EZ]] = []
    B = int(math.sqrt(4.0 * max_norm / 3.0)) + 2
    for x in range(-B, B + 1):
        for y in range(-B, B + 1):
            c = (x, y)
            nc = ez_norm(c)
            if min_norm < nc <= max_norm and not ez_is_even(c) and (x + y) % 3 != 0:
                if eps_mod_2theta(c) == (1, 0):
                    moduli.append((nc, c))
    moduli.sort()

    total_classes = 0
    orbits_eval = 0
    beats = 0
    ties = 0
    for nc, c in moduli:
        c0, c1 = c
        g2, u2, v2 = _egcd(c1, c0 - c1)
        if g2 < 0:
            g2, u2, v2 = -g2, -u2, -v2
        d = nc // g2
        s_x = u2 * c0 - v2 * c1

        def canon(val: EZ) -> EZ:
            q_y, ry = divmod(val[1], g2)
            rx = (val[0] - q_y * s_x) % d
            return (rx, ry)

        bp, bm = _shell2_beta(c)
        jthp, _, _ = eval_j_neg3_euclidean(positive_branch_lift(_THETA, c), c)
        jthm, _, _ = eval_j_neg3_euclidean(positive_branch_lift((-1, 1), c), c)
        assert ez_mul((-6, -6), jthp) == ez_sub(ez_conj(c), bp)
        assert ez_mul((6, 6), jthm) == ez_sub(ez_conj(c), bm)
        sh2_max_norm = max(ez_norm(jthp), ez_norm(jthm))

        th_inv = _ez_inv_mod(_THETA, c)
        visited: set[EZ] = set()
        for u in _MU3:
            for mult in ((-1, 0), (-2, 0)):
                visited.add(canon(ez_mul(mult, u)))
            for sgn in ((1, 0), (-1, 0)):
                visited.add(canon(ez_mul(sgn, ez_mul(u, _THETA))))
                visited.add(canon(ez_mul(sgn, ez_mul((2, 0), ez_mul(u, th_inv)))))

        for rx in range(d):
            for ry in range(g2):
                r = (rx, ry)
                if ez_norm(ez_gcd(r, c)) != 1:
                    continue
                total_classes += 1
                if r in visited:
                    continue
                dual = canon(ez_mul((2, 0), _ez_inv_mod(r, c)))
                for u in _MU3:
                    visited.add(canon(ez_mul(u, r)))
                    visited.add(canon(ez_mul(u, dual)))
                orbits_eval += 1
                J, _, _ = eval_j_neg3_euclidean(positive_branch_lift(r, c), c)
                nj = ez_norm(J)
                if nj > sh2_max_norm:
                    beats += 1
                elif nj == sh2_max_norm:
                    ties += 1

    assert beats == 0 and ties == 0, f"Unexpected Shell-2 extension beat/tie: {beats}/{ties}"
    if min_norm == 2500 and max_norm == 4489:
        assert len(moduli) == 608 and total_classes == 1981116 and orbits_eval == 328658
    return {
        "min_norm": min_norm,
        "max_norm": max_norm,
        "primary_moduli": len(moduli),
        "coprime_classes": total_classes,
        "orbits_evaluated": orbits_eval,
        "beats": beats,
        "ties": ties,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


# =============================================================================
# 4. Check 3: Tables 1 & 2 + Parametric Pure-F_p E_b Twists (b != 7 included!)
# =============================================================================

TABLE1_CURVES: list[tuple[int, int, EZ, int, str, str]] = [
    # (p, n, alpha, expected_zeros, expected_max_over_sqrt_p, expected_rms) for E_7: y^2 = x^3 + 7
    (43, 31, (6, 1), 12, "0.26414", "1.0000"),
    (67, 79, (-3, 7), 27, "0.32323", "1.1266"),
    (163, 139, (13, 3), 36, "0.28241", "1.3022"),
    (211, 199, (13, 15), 45, "0.30008", "1.4302"),
    (823, 829, (13, 33), 150, "0.29783", "1.8198"),
    (2143, 2089, (48, 43), 336, "0.28248", "1.9780"),
    (8467, 8563, (-3, 91), 1044, "0.29181", "2.3335"),
    (32503, 32839, (-130, 77), 3186, "0.28891", "2.6487"),
    (65167, 64879, (265, 243), 6075, "0.28916", "2.8210"),
]

TABLE2_MODULI: list[tuple[EZ, int, str, int, int]] = [
    # (c, expected_phi, expected_|J_{-3}(2,c)|, expected_sum_nj, expected_zeros)
    ((5, 0), 24, "1.73205", 24, 12),
    ((7, 0), 36, "1.73205", 30, 18),
    ((-5, 3), 42, "2.00000", 57, 15),
    ((5, 11), 72, "3.00000", 126, 18),
    ((11, 3), 96, "2.64575", 150, 33),
    ((10, 15), 144, "3.60555", 297, 36),
    ((19, 1), 294, "5.19615", 720, 54),
    ((25, 0), 600, "6.92820", 1608, 120),
    ((35, 0), 864, "10.39230", 3372, 144),
]

# Six pairwise non-isomorphic non-square twists E_b(F_p): y^2 = x^3 + b (b in {2, 3, 5, 7, 13, 17}),
# with pairwise distinct (p, n), including two anomalous prime-order curves n = p = 19 (b = 13)
# and n = p = 37 (b = 5)!
PARAMETRIC_EB_TWISTS: list[tuple[int, int, int, EZ]] = [
    # (b, p, n, alpha)
    (2, 13, 19, (-5, -3)),
    (3, 19, 13, (1, -3)),
    (5, 37, 37, (-4, -7)),    # anomalous: n = p = 37
    (7, 13, 7, (2, -1)),
    (13, 19, 19, (-3, -5)),   # anomalous: n = p = 19
    (17, 31, 43, (-6, 1)),
]


def _verify_pure_fp_eb(p: int, b: int, n: int, alpha: EZ, J_by_k: dict[int, EZ]) -> int:
    """Directly evaluate J_+(k, alpha) mod p on ANY twist E_b : y^2 = x^3 + b over F_p
    using the parametric formula W_+(P) = 9*b*x*(y_k - y) / (x_k*y*(8*b - x^3))
    (Theorem 3.2(2) / Corollary 3.13) and verify exact match modulo pi_p."""
    assert p % 3 == 1 and pow(b, (p - 1) // 2, p) == p - 1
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

    # Enumerate affine points of E_b(F_p) directly (works for ALL p == 1 mod 3, any p mod 4)
    ys: dict[int, list[int]] = {}
    for y0 in range(p):
        ys.setdefault((y0 * y0) % p, []).append(y0)
    affine: list[tuple[int, int]] = []
    for x0 in range(p):
        for y0 in ys.get((pow(x0, 3, p) + b) % p, ()):
            affine.append((x0, y0))
    assert len(affine) + 1 == n

    G = affine[0]
    pts: list[tuple[int, int] | None] = [None] * n
    cur: tuple[int, int] | None = G
    for m in range(1, n):
        pts[m] = cur
        cur = ec_add(cur, G)
    assert cur is None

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
            num = (9 * b * x * (yk - y)) % p
            den = (xk * y * (8 * b - pow(x, 3, p))) % p
            assert den != 0, f"Pole at b={b}, p={p}, x={x}"
            s_fp = (s_fp + num * pow(den, -1, p)) % p
        j_fp = (s_fp * inv_denom) % p
        je = J_by_k[k]
        je_fp = (je[0] + je[1] * w_p) % p
        assert j_fp == je_fp, f"Pure-F_p mismatch at b={b}, p={p}, n={n}, k={k}: {j_fp} != {je_fp}"
        checked += 1
    return checked


def verify_tables_1_and_2(quick: bool = False) -> dict[str, Any]:
    """Reproduce Tables 1 and 2 + parametric E_b twists in exact Eisenstein arithmetic."""
    rows_t1 = TABLE1_CURVES[:6] if quick else TABLE1_CURVES
    tot_t1_classes = 0
    pure_fp_verified = 0
    for p, n, al, exp_zeros, exp_ratio, exp_rms in rows_t1:
        pi_c = (al[0] + 1, al[1])
        assert ez_norm(al) == n and ez_norm(pi_c) == p
        j2_norm = ez_norm(j2_closed_form(al))
        dc = next(u for u in _MU3 if (u[0] - al[0]) % 2 == 0 and (u[1] - al[1]) % 2 == 0)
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
            sum_nj += nj
            if nj > max_nj:
                max_nj = nj
            if nj == 0:
                zeros += 1
            for du, dw in v_units:
                assert ez_norm((J[0] - du, J[1] - dw)) > nj
        for k in range(1, n):
            k2 = (2 * pow(k, -1, n)) % n
            assert J_by_k[k2] == ez_mul(dc, ez_conj(J_by_k[k]))
        assert max_nj == j2_norm
        assert zeros == exp_zeros
        assert f"{math.sqrt(max_nj / p):.5f}" == exp_ratio
        assert f"{math.sqrt(sum_nj / (n - 1)):.4f}" == exp_rms
        if n in (31, 79):
            pure_fp_verified += _verify_pure_fp_eb(p, 7, n, al, J_by_k)
        tot_t1_classes += n - 1

    # Directly verify Remark 3.1 branch dependence on E_7 / F_43 (n = 31, alpha = 6 + omega):
    # a = 1 (eps = +1) gives D(1, alpha) == 0 (mod 43); a = 125 = 1 + 4*31 (eps = -1) gives 34 (mod 43).
    p43, b7 = 43, 7
    ys43: dict[int, list[int]] = {}
    for y0 in range(p43):
        ys43.setdefault((y0 * y0) % p43, []).append(y0)
    pts43 = [(x0, y0) for x0 in range(p43) for y0 in ys43.get((pow(x0, 3, p43) + b7) % p43, ())]
    assert len(pts43) == 30
    d125_mod43 = sum((18 * b7 * pow((8 * b7 - pow(x0, 3, p43)) % p43, -1, p43)) % p43 for x0, _ in pts43) % p43
    assert d125_mod43 == 34, f"Remark 3.1 E_7/F_43 branch check failed: {d125_mod43} != 34"

    if not quick:
        assert tot_t1_classes == 109638

    # Verify all 6 pairwise non-isomorphic parametric twists E_b (incl. anomalous n=p!)
    twist_checks = 0
    for b, p, n, al in PARAMETRIC_EB_TWISTS:
        J_by_k = {
            k: eval_j_neg3_euclidean(positive_branch_lift((k, 0), al), al, verify_shrinkage=True)[0]
            for k in range(1, n)
        }
        twist_checks += _verify_pure_fp_eb(p, b, n, al, J_by_k)
    assert twist_checks == 132
    pure_fp_verified += twist_checks

    tot_t2_classes = 0
    for c, exp_phi, exp_j2, exp_sum_nj, exp_zeros in TABLE2_MODULI:
        res = canonical_residues(c)
        assert len(res) == exp_phi
        j2_norm = ez_norm(j2_closed_form(c))
        dc = next(u for u in _MU3 if (u[0] - c[0]) % 2 == 0 and (u[1] - c[1]) % 2 == 0)
        nc = ez_norm(c)
        c0, c1 = c
        g2, u2, v2 = _egcd(c1, c0 - c1)
        if g2 < 0:
            g2, u2, v2 = -g2, -u2, -v2
        d_c = nc // g2
        s_x = u2 * c0 - v2 * c1

        def canon_mod_c(val: EZ) -> EZ:
            qy, ry = divmod(val[1], g2)
            rx = (val[0] - qy * s_x) % d_c
            return (rx, ry)

        ext_set = {canon_mod_c(ez_mul(mult, u)) for u in _MU3 for mult in ((-1, 0), (-2, 0))}
        assert len(ext_set) == 6
        J_by_r: dict[EZ, EZ] = {}
        max_nj = 0
        sum_nj = 0
        zeros = 0
        ext_hits: set[EZ] = set()
        for r in res:
            a = positive_branch_lift(r, c)
            J, _, _ = eval_j_neg3_euclidean(a, c, verify_shrinkage=True)
            J_by_r[r] = J
            nj = ez_norm(J)
            sum_nj += nj
            if nj == 0:
                zeros += 1
            if nj > max_nj:
                max_nj = nj
            if r in ext_set:
                assert nj == j2_norm
                ext_hits.add(r)
            else:
                assert nj < j2_norm
        assert ext_hits == ext_set
        assert J_by_r[canon_mod_c((1, 0))] == (0, 0)
        assert max_nj == j2_norm and sum_nj == exp_sum_nj and zeros == exp_zeros
        assert f"{math.sqrt(max_nj):.5f}" == exp_j2
        # Verify per-class duplication-conjugation involution J_+(2 r^{-1}, c) = delta_c * conj(J_+(r, c))
        def ez_inv_mod_c(r_el: EZ) -> EZ:
            old_r, cur_r = r_el, c
            old_s, cur_s = (1, 0), (0, 0)
            while cur_r != (0, 0):
                q, rem = ez_divmod_nearest(old_r, cur_r)
                old_r, cur_r = cur_r, rem
                old_s, cur_s = cur_s, ez_sub(old_s, ez_mul(q, cur_s))
            return canon_mod_c(ez_mul(old_s, ez_conj(old_r)))

        for r in res:
            r2 = canon_mod_c(ez_mul((2, 0), ez_inv_mod_c(r)))
            assert J_by_r[r2] == ez_mul(dc, ez_conj(J_by_r[r]))
        tot_t2_classes += len(res)
    assert tot_t2_classes == 2172

    return {
        "table1_curves_checked": len(rows_t1),
        "table1_classes_checked": tot_t1_classes,
        "pure_fp_evaluations_checked": pure_fp_verified,
        "parametric_eb_twists": len(PARAMETRIC_EB_TWISTS),
        "table2_moduli_checked": len(TABLE2_MODULI),
        "table2_classes_checked": tot_t2_classes,
    }


# =============================================================================
# 5. Check 4: Classical Dedekind-Sum Identity for Rigid N = 3 Symbol I_3(a, c)
# =============================================================================

def _dedekind_s(a: int, c: int) -> Fraction:
    """Signed classical Dedekind sum s(a, c) = sgn(c) * sum_{r=1}^{|c|-1} ((r/|c|)) ((ar/|c|))."""
    if c == 0:
        raise ValueError("Dedekind denominator must be nonzero")
    if c < 0:
        return -_dedekind_s(a, -c)
    g = math.gcd(abs(a), c)
    a //= g
    c //= g
    tot = Fraction(0)
    for r in range(1, c):
        ar = (a * r) % c
        tot += (Fraction(r, c) - Fraction(1, 2)) * (Fraction(ar, c) - Fraction(1, 2))
    return tot


def _F3_dedekind(a: int, c: int) -> Fraction:
    """Level-6 zero-constant Dedekind-sum combination matching I_3(a, c) = D(a, c)/(9c)."""
    return (
        -2 * _dedekind_s(3 * a, c)
        - 2 * _dedekind_s(a, 3 * c)
        + _dedekind_s(2 * a, c)
        + _dedekind_s(a, 2 * c)
        + Fraction(1, 2) * (
            _dedekind_s(6 * a, c)
            + _dedekind_s(a, 6 * c)
            + _dedekind_s(2 * a, 3 * c)
            + _dedekind_s(3 * a, 2 * c)
        )
    )


def _F3_tilde(a: int, c: int) -> Fraction:
    """Parity-adjusted Dedekind combination F~_3(a, c) from Theorem 4.5."""
    return _F3_dedekind(a + 3 * c, c) if a % 2 == 0 else _F3_dedekind(a, c)


def verify_classical_dedekind_i3(c_limit: int = 50) -> dict[str, Any]:
    """Verify Theorem 4.5: I_3(a, c) = -J[0] matches F_3(a, c) on odd pairs (0 < a < 6c,
    gcd(a, 6c) = 1) and F_3(a + 3c, c) on even pairs (0 < a < 3c, gcd(a, 3c) = 1, 2 | a),
    plus Case-4 half-slope invariance I_3(a + 9r, c + 6r) = I_3(a, c) (r = 3c - 2a) and
    signed negative-denominator / zero-crossing half-slope regression checks."""
    # Direct signed-denominator unit regressions:
    assert _dedekind_s(1, -3) == Fraction(-1, 18)
    assert _F3_dedekind(11, -5) == Fraction(-1)
    assert _F3_tilde(-11, -5) == Fraction(1)
    assert _F3_tilde(2, -5) == -_F3_tilde(2, 5)
    odd_ok = 0
    even_ok = 0
    half_slope_ok = 0
    zero_cross_ok = 0
    for c in range(5, c_limit):
        if math.gcd(c, 6) != 1:
            continue
        bound = (c + 1) // 6
        for a in range(1, 6 * c, 2):
            if math.gcd(a, c) != 1 or a % 3 == 0:
                continue
            J, _, _ = eval_j_neg3_euclidean((a, 0), (c, 0))
            assert J[1] == 2 * J[0]
            I3 = -J[0]  # D/(9c) = (3*sqrt(-3)*J)/9 = (sqrt(-3)/3)*(J[0]*sqrt(-3)) = -J[0]
            assert _F3_dedekind(a, c) == I3, f"Dedekind mismatch at ({a}, {c})"
            assert abs(I3) <= bound
            odd_ok += 1
        for a in range(2, 3 * c, 2):
            if math.gcd(a, c) != 1 or a % 3 == 0:
                continue
            J, _, _ = eval_j_neg3_euclidean((a, 0), (c, 0))
            assert J[1] == 2 * J[0]
            I3 = -J[0]
            assert _F3_dedekind(a + 3 * c, c) == I3, f"Even-shift Dedekind mismatch at ({a}, {c})"
            assert abs(I3) <= bound
            even_ok += 1
        for a in range(1, (3 * c) // 2 + 1):
            if 4 * c < 3 * a and 2 * a < 3 * c and math.gcd(a, c) == 1 and a % 3 != 0:
                r = 3 * c - 2 * a
                assert r > 0 and r % 2 == 1 and r % 3 != 0 and math.gcd(r, c) == 1
                J0, _, _ = eval_j_neg3_euclidean((a, 0), (c, 0))
                J1, _, _ = eval_j_neg3_euclidean((a + 9 * r, 0), (c + 6 * r, 0))
                assert J0[1] == 2 * J0[0] and J1[1] == 2 * J1[0]
                assert -J0[0] == -J1[0], f"Half-slope invariance mismatch at ({a}, {c}, r={r})"
                # Also verify a zero-crossing half-slope shift (c_neg < 0 -> c_pos > 0) and signed F~_3:
                q_red = (c + 3 * r) // (6 * r)
                c_mid, a_mid = c - 6 * r * q_red, a - 9 * r * q_red
                c_neg, a_neg = (c_mid, a_mid) if c_mid < 0 else (c_mid - 6 * r, a_mid - 9 * r)
                c_pos, a_pos = c_neg + 6 * r, a_neg + 9 * r
                assert c_neg < 0 < c_pos and 2 * a_neg == 3 * c_neg - r
                J_neg, _, _ = eval_j_neg3_euclidean((a_neg, 0), (c_neg, 0))
                J_pos, _, _ = eval_j_neg3_euclidean((a_pos, 0), (c_pos, 0))
                assert J_neg[1] == 2 * J_neg[0] and J_pos[1] == 2 * J_pos[0]
                assert -J_neg[0] == -J_pos[0] == -J0[0]
                assert _F3_tilde(a_neg, c_neg) == -J_neg[0] == _F3_tilde(a_pos, c_pos)
                half_slope_ok += 1
                zero_cross_ok += 1
    if c_limit == 50:
        assert odd_ok == 792 and even_ok == 396 and half_slope_ok == 44 and zero_cross_ok == 44
    return {
        "c_limit": c_limit,
        "odd_pairs_matched": odd_ok,
        "even_pairs_matched": even_ok,
        "half_slope_pairs_matched": half_slope_ok,
        "zero_crossing_checks": zero_cross_ok,
    }


# =============================================================================
# 6. Check 5: Theorems 1.1 and 4.4 (X_1(N) generation, jumps, N = 3 sharpness, F_379)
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


def _predicted_cusp_leading_term(N: int, k: int) -> tuple[int, Fraction]:
    """Return (exponent of Q, coefficient) for D/[c(c+1)], Q = q^(1/N)."""
    assert N >= 5 and 0 < 2 * k < N and math.gcd(k, N) == 1
    u = Fraction(k, N)
    half = Fraction(1, 2)
    if 6 * k < N:
        return -2 * k, 3 * u - half
    if 6 * k == N:  # N = 6, where G has a double pole
        return -1, Fraction(1, 3)
    if 5 * k < N:
        return 4 * k - N, half - 3 * u
    if 5 * k == N:  # N = 5, where both jumps contribute
        return -1, Fraction(1, 10)
    if 4 * k < N:
        return -k, 1 - 4 * u
    if 3 * k < N:
        return 3 * k - N, 4 * u - 1
    return 0, 7 * (half - u)


def verify_modular_rigidity_theorem44(n_max_diamond: int = 30) -> dict[str, Any]:
    """Check cusp expansions and the diamond action using the defining torsion sum."""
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
            -2: c * (c + 1) * (-A_N),
            -1: c * (c + 1) * (Fraction(2, N) - A_N * d7),
            0: c * (c + 1) * (1 + Fraction(2, N) - A_N * (3 * d7 + d8)),
        }
        assert all(v.denominator == 1 for v in pred.values())
        ser = exact_cusp_series(N, 1)
        assert {e: Fraction(v) for e, v in ser.items()} == pred, f"Mismatch at N={N}"

    # 4. Compare the predicted leading term with one computed from the torsion sum.
    holo_count = 0
    polar_count = 0
    levels_checked = 0
    for N in range(5, n_max_diamond + 1):
        c = math.lcm(N, 2) - 1
        terms: dict[int, tuple[int, int]] = {}
        for k in range(1, (N + 1) // 2):
            if math.gcd(k, N) != 1:
                continue
            ser = exact_cusp_series(N, k)
            exp = min(ser)
            terms[k] = (exp, ser[exp])
            exponent, coefficient = _predicted_cusp_leading_term(N, k)
            expected = (exponent, c * (c + 1) * coefficient)
            assert terms[k] == expected, f"N={N}, k={k}: got {terms[k]}, expected {expected}"
            if k == 1:
                assert ser.get(-1, 0) != 0, f"Missing Q^(-1) coefficient at N={N}"
            if 3 * k > N:
                assert set(ser) == {0}, f"Expected regular value at N={N}, k={k}: {ser}"
                holo_count += 1
            else:
                assert exp < 0, f"Expected pole at N={N}, k={k}: {ser}"
                polar_count += 1

        # Use the measured terms, with k representing the class {k, -k}.
        assert len(set(terms.values())) == len(terms), f"Cusp collision at N={N}: {terms}"
        stabilizer = [
            d for d in terms
            if all(terms[min(d * k % N, -d * k % N)] == terms[k] for k in terms)
        ]
        assert stabilizer == [1], f"N={N}: diamond stabilizer {stabilizer}"

        # A translation can change a leading coefficient by a root of unity.
        e1, b1 = terms[1]
        assert all(
            (e, abs(b)) != (e1, abs(b1)) for k, (e, b) in terms.items() if k != 1
        ), f"Leading term agrees up to phase with k=1 at N={N}: {terms}"
        levels_checked += 1
    assert exact_cusp_series(10, 1) == {-2: -18, -1: 18, 0: 108}
    assert exact_cusp_series(10, 3) == {-1: 18, 0: 108}
    if n_max_diamond == 30:
        assert holo_count == 46 and polar_count == 90

    # 5. Direct F_379 check of N = 5 obstruction on y^2 = x^3 + x + 219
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

    def ec_mul(n_mul: int, P: tuple[int, int] | None) -> tuple[int, int] | None:
        acc, cur = None, P
        while n_mul > 0:
            if n_mul & 1:
                acc = ec_add(cur, acc)
            n_mul >>= 1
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
        "N7_to_24_verified": 18,
        "diamond_n_max": n_max_diamond,
        "diamond_holo_checked": holo_count,
        "diamond_polar_checked": polar_count,
        "diamond_levels_checked": levels_checked,
        "F379_D_19_9_mod_379": vals,
    }


# =============================================================================
# 7. Check 6: Extended CM Rings — D = -8, -11 Split-3 & All 7 Odd Heegner Fields
# =============================================================================

def _make_fU_multiplicative(tau: complex, U: complex):
    """Overflow-free multiplicative theta logarithmic derivative for any Im(tau) >= 0.8."""
    q = cmath.exp(2j * math.pi * tau)
    m_max = max(5, int(math.ceil(-42.0 / math.log(abs(q)))) + 2)

    def L_exact(z: complex) -> complex:
        ky = math.floor(z.imag / tau.imag + 0.5)
        zr = z - ky * tau
        V = cmath.exp(2j * math.pi * zr)
        invV = 1.0 / V
        acc = -0.5 * (1.0 + V) / (1.0 - V)
        qm = q
        for _ in range(m_max):
            a_t = qm * V
            b_t = qm * invV
            acc += b_t / (1.0 - b_t) - a_t / (1.0 - a_t)
            qm *= q
            if abs(qm) < 1e-22:
                break
        return acc - ky

    return lambda z: 0.5 * (L_exact(z + U) + L_exact(z - U)) - L_exact(z)


def _eval_D_lattice(
    tau: complex,
    fU,
    U: complex,
    a_c: complex,
    c0: int,
    c1: int,
    nc: int,
    mat_fn,
) -> complex:
    _, m10, _, m11 = mat_fn(c0, c1)
    g = math.gcd(abs(m10), abs(m11))
    d = nc // g
    cc = c0 + c1 * tau
    aU = a_c * U
    s = 0j
    for rx in range(d):
        for ry in range(g):
            if rx == 0 and ry == 0:
                continue
            P = (rx + ry * tau) / cc
            s += (
                fU(a_c * P) / fU(P)
                - 0.5 * fU(a_c * P + aU) / fU(P + U)
                - 0.5 * fU(a_c * P - aU) / fU(P - U)
            )
    return s


def verify_extended_cm_rings(quick: bool = False) -> dict[str, Any]:
    """Verify:
    1. Split-3 norm-Euclidean symbols on D = -8 (Z[sqrt(-2)]) and D = -11 (O_{-11});
    2. Ramified sqrt(D)-torsion Galois-trace symbols across all 7 odd Heegner fields
       D in {-3, -7, -11, -19, -43, -67, -163} (first 5 in --quick mode)."""
    max_n = 25 if quick else 50

    # --- 1a. D = -8: Z[sqrt(-2)], pi_3 = 1 + sqrt(-2) ---
    tau8 = 1j * math.sqrt(2.0)
    pi3_8 = 1.0 + tau8
    U8 = 1.0 / pi3_8
    fU8 = _make_fU_multiplicative(tau8, U8)
    mat8 = lambda c0, c1: (c0, c1, -2 * c1, c0)

    def z8_norm(x: EZ) -> int:
        return x[0] * x[0] + 2 * x[1] * x[1]

    def z8_gcd(x: EZ, y: EZ) -> EZ:
        while y != (0, 0):
            ny = z8_norm(y)
            q0 = round((x[0] * y[0] + 2 * x[1] * y[1]) / ny)
            q1 = round((x[1] * y[0] - x[0] * y[1]) / ny)
            x, y = y, (x[0] - (q0 * y[0] - 2 * q1 * y[1]), x[1] - (q0 * y[1] + q1 * y[0]))
        return x

    d8_moduli = sorted(
        (z8_norm((c0, c1)), c0, c1)
        for c0 in range(1, 8, 2)
        for c1 in range(-5, 6)
        if 1 < z8_norm((c0, c1)) <= max_n and (c0 - c1) % 3 != 0
    )
    d8_classes = 0
    d8_ext_violations = 0
    for nc, c0, c1 in d8_moduli:
        cc = c0 + c1 * tau8
        _, m10, _, m11 = mat8(c0, c1)
        g = math.gcd(abs(m10), abs(m11))
        d = nc // g
        a_m1 = (-1, 0)
        while (a_m1[0] - a_m1[1]) % 3 != 1:
            a_m1 = (a_m1[0] + c0, a_m1[1] + c1)
        v_m1 = _eval_D_lattice(tau8, fU8, U8, a_m1[0] + a_m1[1] * tau8, c0, c1, nc, mat8) / (pi3_8 * cc)
        n_m1 = round(v_m1.real) ** 2 + 2 * round(v_m1.imag / math.sqrt(2.0)) ** 2
        for rx in range(d):
            for ry in range(g):
                if z8_norm(z8_gcd((rx, ry), (c0, c1))) != 1:
                    continue
                d8_classes += 1
                a = (rx, ry)
                while (a[0] - a[1]) % 3 != 1:
                    a = (a[0] + c0, a[1] + c1)
                val = _eval_D_lattice(tau8, fU8, U8, a[0] + a[1] * tau8, c0, c1, nc, mat8) / (pi3_8 * cc)
                r0 = round(val.real)
                r1 = round(val.imag / math.sqrt(2.0))
                assert abs(val - (r0 + r1 * tau8)) < 1e-8
                if r0 * r0 + 2 * r1 * r1 > n_m1:
                    d8_ext_violations += 1
    assert d8_ext_violations == 0
    if not quick:
        assert len(d8_moduli) == 17 and d8_classes == 390

    # --- 1a-bis. Verify proved closed form for J_{-8,+}(-1, c) up to N(c) <= 120 ---
    cf_max_n = 50 if quick else 120
    d8_cf_moduli = sorted(
        (z8_norm((c0, c1)), c0, c1)
        for c0 in range(1, 13, 2)
        for c1 in range(-9, 10)
        if 1 < z8_norm((c0, c1)) <= cf_max_n and (c0 - c1) % 3 != 0
    )
    d8_cf_max_err = 0.0
    for nc, c0, c1 in d8_cf_moduli:
        cc = c0 + c1 * tau8
        eps = 1 if (c0 - c1) % 3 == 1 else -1
        a_m1 = (-1, 0)
        while (a_m1[0] - a_m1[1]) % 3 != 1:
            a_m1 = (a_m1[0] + c0, a_m1[1] + c1)
        v_m1 = _eval_D_lattice(tau8, fU8, U8, a_m1[0] + a_m1[1] * tau8, c0, c1, nc, mat8) / (pi3_8 * cc)
        if c1 % 2 == 0:
            num0, num1 = -(c0 - eps) + 2 * c1, c0 - eps + c1
        else:
            num0, num1 = -c0 + 2 * c1 - eps, c0 + c1
        assert num0 % 2 == 0 and num1 % 2 == 0, f"D=-8 parity error at {(c0, c1)}: {(num0, num1)}"
        p0, p1 = num0 // 2, num1 // 2
        err = abs(v_m1 - (p0 + p1 * tau8))
        assert err < 1e-10, f"D=-8 closed-form mismatch at {(c0, c1)}: {v_m1} vs {(p0, p1)}"
        d8_cf_max_err = max(d8_cf_max_err, err)
    if not quick:
        assert len(d8_cf_moduli) == 41

    # --- 1b. D = -11: O_{-11}, pi_3 = tau_11 = (1 + sqrt(-11))/2 ---
    tau11 = 0.5 + 0.5j * math.sqrt(11.0)
    U11 = 1.0 / tau11
    fU11 = _make_fU_multiplicative(tau11, U11)
    mat11 = lambda c0, c1: (c0, c1, -3 * c1, c0 + c1)

    def o11_norm(x: EZ) -> int:
        return x[0] * x[0] + x[0] * x[1] + 3 * x[1] * x[1]

    def o11_gcd(x: EZ, y: EZ) -> EZ:
        """Exact norm-decreasing Euclidean gcd in O_{-11} (searching surrounding lattice corners)."""
        while y != (0, 0):
            ny = o11_norm(y)
            cy0, cy1 = y[0] + y[1], -y[1]
            u0 = (x[0] * cy0 - 3 * x[1] * cy1) / ny
            u1 = (x[0] * cy1 + x[1] * cy0 + x[1] * cy1) / ny
            b0, b1 = math.floor(u0), math.floor(u1)
            best_r = x
            best_nr = ny
            for dq0 in (-1, 0, 1, 2):
                q0 = b0 + dq0
                for dq1 in (-1, 0, 1, 2):
                    q1 = b1 + dq1
                    cand = (
                        x[0] - (q0 * y[0] - 3 * q1 * y[1]),
                        x[1] - (q0 * y[1] + q1 * y[0] + q1 * y[1]),
                    )
                    ncand = o11_norm(cand)
                    if ncand < best_nr:
                        best_nr = ncand
                        best_r = cand
            assert best_nr < ny, f"Non-decreasing O_{{-11}} Euclidean step: {x}, {y}"
            x, y = y, best_r
        return x

    d11_moduli: list[tuple[int, int, int]] = []
    seen11: set[EZ] = set()
    for c0 in range(-8, 9):
        for c1 in range(0, 5):
            if c1 == 0 and c0 <= 0:
                continue
            nc = o11_norm((c0, c1))
            if 1 < nc <= max_n and nc % 2 == 1 and c0 % 3 != 0:
                if (c0, c1) not in seen11 and (-c0, -c1) not in seen11:
                    seen11.add((c0, c1))
                    d11_moduli.append((nc, c0, c1))
    d11_moduli.sort()
    d11_classes = 0
    d11_non_m1_ext: list[EZ] = []
    for nc, c0, c1 in d11_moduli:
        cc = c0 + c1 * tau11
        _, m10, _, m11 = mat11(c0, c1)
        g = math.gcd(abs(m10), abs(m11))
        d = nc // g
        a_m1 = (-1, 0)
        while a_m1[0] % 3 != 1:
            a_m1 = (a_m1[0] + c0, a_m1[1] + c1)
        v_m1 = _eval_D_lattice(tau11, fU11, U11, a_m1[0] + a_m1[1] * tau11, c0, c1, nc, mat11) / (tau11 * cc)
        im1 = v_m1.imag / tau11.imag
        re1 = v_m1.real - im1 * tau11.real
        n_m1 = o11_norm((round(re1), round(im1)))
        beat = False
        for rx in range(d):
            for ry in range(g):
                if o11_norm(o11_gcd((rx, ry), (c0, c1))) != 1:
                    continue
                d11_classes += 1
                a = (rx, ry)
                while a[0] % 3 != 1:
                    a = (a[0] + c0, a[1] + c1)
                val = _eval_D_lattice(tau11, fU11, U11, a[0] + a[1] * tau11, c0, c1, nc, mat11) / (tau11 * cc)
                im_p = val.imag / tau11.imag
                re_p = val.real - im_p * tau11.real
                r0, r1 = round(re_p), round(im_p)
                assert abs(val - (r0 + r1 * tau11)) < 1e-8
                if o11_norm((r0, r1)) > n_m1:
                    beat = True
        if beat:
            d11_non_m1_ext.append((c0, c1))
    assert d11_non_m1_ext == [(-2, 1), (-2, 3)]
    # Directly verify the two competing classes recorded in Theorem 4.2(3) and Remark 4.3(1):
    # c = -2 + tau_11 (k = 2 -> -tau_11, norm 3 > 1, proved algebraically in Thm 4.2(3))
    # and c = -2 + 3*tau_11 (k = 22 -> 4 - 2*tau_11, norm 20 > 15, Remark 4.3(1)).
    for (c0, c1), k_comp, exp_val, exp_norm in (
        ((-2, 1), 2, (0, -1), 3),
        ((-2, 3), 22, (4, -2), 20),
    ):
        nc = o11_norm((c0, c1))
        cc = c0 + c1 * tau11
        a_comp = (k_comp, 0)
        while a_comp[0] % 3 != 1:
            a_comp = (a_comp[0] + c0, a_comp[1] + c1)
        v_comp = _eval_D_lattice(tau11, fU11, U11, a_comp[0] + a_comp[1] * tau11, c0, c1, nc, mat11) / (tau11 * cc)
        assert abs(v_comp - (exp_val[0] + exp_val[1] * tau11)) < 1e-10
        assert o11_norm(exp_val) == exp_norm
    # Also directly verify Remark 4.3(1)'s Gaussian example on E_{-4} (tau = i, Q_1 = (1+i)/4):
    # K_+(-1, 5) = 0 whereas K_+(+i, 5) = +1 and K_+(-i, 5) = -1.
    tau4 = 1j
    U4 = (1 + 1j) / 4
    fU4 = _make_fU_multiplicative(tau4, U4)
    mat4 = lambda c0, c1: (c0, -c1, c1, c0)
    for a_g, exp_k4 in ((9, 0), (-25 - 14j, 1), (-25 - 26j, -1)):
        k4_val = _eval_D_lattice(tau4, fU4, U4, a_g, 5, 0, 25, mat4) / (4j * 5)
        assert abs(k4_val - exp_k4) < 1e-10, f"Remark 4.3 E_-4 check failed at a={a_g}: {k4_val} != {exp_k4}"
    if not quick:
        assert len(d11_moduli) == 23 and d11_classes == 500

    # --- 1b-bis. Verify proved closed form for J_{-11,+}(-1, c) up to N(c) <= 120 ---
    d11_cf_moduli: list[tuple[int, int, int]] = []
    seen11_cf: set[EZ] = set()
    for c0 in range(-14, 15):
        for c1 in range(0, 8):
            if c1 == 0 and c0 <= 0:
                continue
            nc = o11_norm((c0, c1))
            if 1 < nc <= cf_max_n and nc % 2 == 1 and c0 % 3 != 0:
                if (c0, c1) not in seen11_cf and (-c0, -c1) not in seen11_cf:
                    seen11_cf.add((c0, c1))
                    d11_cf_moduli.append((nc, c0, c1))
    d11_cf_moduli.sort()
    d11_cf_max_err = 0.0
    for nc, c0, c1 in d11_cf_moduli:
        cc = c0 + c1 * tau11
        eps = 1 if c0 % 3 == 1 else -1
        a_m1 = (-1, 0)
        while a_m1[0] % 3 != 1:
            a_m1 = (a_m1[0] + c0, a_m1[1] + c1)
        v_m1 = _eval_D_lattice(tau11, fU11, U11, a_m1[0] + a_m1[1] * tau11, c0, c1, nc, mat11) / (tau11 * cc)
        if c0 % 2 == 1 and c1 % 2 == 0:
            num0, num1 = -(c0 - eps) + 2 * c1, c0 - eps + c1
        elif c0 % 2 == 1 and c1 % 2 == 1:
            num0, num1 = -c0 + 2 * c1 + eps, c0 + c1
        else:
            num0, num1 = -c0 + 2 * c1 - 2 * eps, c0 + c1 + eps
        assert num0 % 2 == 0 and num1 % 2 == 0, f"D=-11 parity error at {(c0, c1)}: {(num0, num1)}"
        p0, p1 = num0 // 2, num1 // 2
        err = abs(v_m1 - (p0 + p1 * tau11))
        assert err < 1e-10, f"D=-11 closed-form mismatch at {(c0, c1)}: {v_m1} vs {(p0, p1)}"
        d11_cf_max_err = max(d11_cf_max_err, err)
    if not quick:
        assert len(d11_cf_moduli) == 56

    # --- 2. All 7 odd Heegner class-number-1 ramified Galois-trace symbols ---
    expected_heegner: dict[int, tuple[int, int, int, int, int]] = {
        -3: (7, 2, 1, 3, -3),
        -7: (29, -1, 4, -4, 5),
        -11: (23, -5, 1, 4, -15),
        -19: (77, -9, 1, 44, -162),
        -43: (173, -1, 4, 42, -22),
        -67: (269, -1, 4, 318, -118),
        -163: (653, -1, 4, 40314, -9646),
    }
    heegner_Ds = (-3, -7, -11, -19, -43) if quick else (-3, -7, -11, -19, -43, -67, -163)
    heegner_max_rel_err = 0.0
    heegner_rec_max_rel = 0.0
    for D in heegner_Ds:
        absD = -D
        K = (absD + 1) // 4
        tau = 0.5 + 0.5j * math.sqrt(absD)
        sqD = 1j * math.sqrt(absD)
        Us = [j / sqD for j in range(1, (absD + 1) // 2)]
        fUs = [_make_fU_multiplicative(tau, Uj) for Uj in Us]
        mat_fn = lambda c0, c1, K=K: (c0, c1, -K * c1, c0 + c1)
        best_c: tuple[int, int, int] | None = None
        for c1 in range(0, 12):
            for c0 in range(-absD, absD + 1):
                nc_t = c0 * c0 + c0 * c1 + K * c1 * c1
                if nc_t > 1 and nc_t % 2 == 1 and (2 * c0 + c1) % absD == 2:
                    if best_c is None or nc_t < best_c[0]:
                        best_c = (nc_t, c0, c1)
        assert best_c is not None
        nc_t, c0, c1 = best_c
        cc = c0 + c1 * tau
        # Check even a = 2*tau = 1 + sqrt(D)
        val_e = sum(
            _eval_D_lattice(tau, fUj, Uj, 2 * tau, c0, c1, nc_t, mat_fn)
            for Uj, fUj in zip(Us, fUs)
        ) / (sqD * cc)
        im_e = val_e.imag / tau.imag
        re_e = val_e.real - im_e * tau.real
        re_i, im_i = round(re_e), round(im_e)
        rel_e = abs(val_e - (re_i + im_i * tau)) / max(1.0, abs(val_e))
        assert rel_e < 1e-8
        assert (nc_t, c0, c1, re_i, im_i) == expected_heegner[D]
        heegner_max_rel_err = max(heegner_max_rel_err, rel_e)

        # Check odd coprime a == +/-1 (mod sqrt(D)) + zero-constant reciprocity!
        best_a: tuple[int, int, int] | None = None
        for a1 in range(0, 12):
            for a0 in range(-absD, absD + 1):
                na_t = a0 * a0 + a0 * a1 + K * a1 * a1
                if na_t > 1 and na_t % 2 == 1 and (2 * a0 + a1) % absD in (2, absD - 2):
                    if math.gcd(na_t, nc_t) == 1:
                        if best_a is None or na_t < best_a[0]:
                            best_a = (na_t, a0, a1)
        assert best_a is not None
        na_t, a0, a1 = best_a
        ac = a0 + a1 * tau
        t1 = sum(
            _eval_D_lattice(tau, fUj, Uj, ac, c0, c1, nc_t, mat_fn)
            for Uj, fUj in zip(Us, fUs)
        ) / (sqD * cc)
        t2 = sum(
            _eval_D_lattice(tau, fUj, Uj, cc, a0, a1, na_t, mat_fn)
            for Uj, fUj in zip(Us, fUs)
        ) / (sqD * ac)
        im1 = t1.imag / tau.imag
        re1 = t1.real - im1 * tau.real
        q0, q1 = round(re1), round(im1)
        rel_int = abs(t1 - (q0 + q1 * tau)) / max(1.0, abs(t1))
        rel_rec = abs(t1 + t2) / max(1.0, abs(t1))
        assert rel_int < 1e-8 and rel_rec < 1e-8
        heegner_max_rel_err = max(heegner_max_rel_err, rel_int)
        heegner_rec_max_rel = max(heegner_rec_max_rel, rel_rec)

    return {
        "d8_moduli": len(d8_moduli),
        "d8_classes": d8_classes,
        "d8_ext_violations": d8_ext_violations,
        "d8_cf_moduli": len(d8_cf_moduli),
        "d8_cf_max_err": d8_cf_max_err,
        "d11_moduli": len(d11_moduli),
        "d11_classes": d11_classes,
        "d11_non_m1_moduli": d11_non_m1_ext,
        "d11_cf_moduli": len(d11_cf_moduli),
        "d11_cf_max_err": d11_cf_max_err,
        "heegner_fields_checked": len(heegner_Ds),
        "heegner_max_rel_int_err": heegner_max_rel_err,
        "heegner_max_rel_rec_err": heegner_rec_max_rel,
    }


def _ez_mod_inv(a: EZ, c: EZ) -> EZ:
    """Multiplicative inverse of a modulo c in Z[omega] (for gcd(a, c) = 1)."""
    r0, r1 = c, a
    t0, t1 = (0, 0), (1, 0)
    while r1 != (0, 0):
        q, r2 = ez_divmod_nearest(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, ez_sub(t0, ez_mul(q, t1))
    assert ez_norm(r0) == 1
    return ez_mul(t0, ez_conj(r0))


def _is_active_ab(a: EZ, b: EZ) -> bool:
    """Theorem 3.14 P^1(F_3) active/inactive criterion on Z[omega]/(theta)."""
    at = (a[0] + a[1]) % 3
    bt = (b[0] + b[1]) % 3
    if ez_is_even(a):
        return (at != 0) and (bt == 0 or at == bt)
    return (bt != 0) and (at == 0 or (at + bt) % 3 == 0)


def verify_unified_qp_and_inverse_theorem(quick: bool = False) -> dict[str, Any]:
    """Stage 7: Certify Theorems 3.14 and 3.15 (unified (a,b)-quasi-periodicity,
    Euclidean matrix bounds, exact sharpness family c_t = 1 - 12*m*t, and
    discrete shell locking on prime & composite moduli)."""
    # --- 1. Unified (a, b)-quasi-periodicity across all parities, mu_6 units, P^1(F_3), & g > 1 ---
    small = [
        (x, y)
        for x in range(-4, 5)
        for y in range(-4, 5)
        if 1 <= ez_norm((x, y)) <= 16
    ]
    test_ab: list[tuple[EZ, EZ]] = []
    for a in small:
        na = ez_norm(a)
        for b in small:
            nb = ez_norm(b)
            if nb > 9 or na * nb > 49:
                continue
            g = ez_gcd(a, b)
            if ez_is_even(g):
                continue
            if na * nb <= 16 or ez_norm(g) >= 7:
                test_ab.append((a, b))

    limit_ab = 80 if quick else 250
    qp_pairs = 0
    qp_shifts = 0
    qp_noncoprime = 0
    qp_active_even = 0
    qp_active_odd = 0
    qp_inactive = 0

    for idx, (a, b) in enumerate(test_ab[:limit_ab]):
        target_eps = _UNITS[idx % 6]
        found: tuple[EZ, EZ, EZ] | None = None
        at = (a[0] + a[1]) % 3
        bt = (b[0] + b[1]) % 3
        et = (target_eps[0] + target_eps[1]) % 3
        for dx in range(-3, 4):
            for dy in range(-3, 4):
                d = (dx, dy)
                if ez_norm(ez_gcd(b, d)) != 1:
                    continue
                if (bt - ((dx + dy) % 3) * et - at) % 3 != 0:
                    continue
                for mx in range(-6, 7):
                    for my in range(-6, 7):
                        c0 = ez_add(target_eps, ez_mul(_TWO_THETA, (mx, my)))
                        if ez_norm(c0) <= 1 or ez_norm(ez_gcd(c0, (6, 0))) != 1:
                            continue
                        A0, rem = ez_divmod_nearest(ez_add(ez_mul(d, c0), a), b)
                        if rem != (0, 0):
                            continue
                        if (A0[0] + A0[1]) % 3 != 1:
                            continue
                        if ez_norm(ez_gcd(A0, c0)) != 1:
                            continue
                        found = (d, c0, A0)
                        break
                    if found is not None:
                        break
                if found is not None:
                    break
            if found is not None:
                break
        if found is None:
            continue

        d, c0, A0 = found
        ae = ez_is_even(a)
        act = _is_active_ab(a, b)
        eps_c = eps_mod_2theta(c0)
        assert eps_c == target_eps
        eps_c_inv2 = ez_mul(ez_conj(eps_c), ez_conj(eps_c))
        M_fac = _THETA if ae else _TWO_THETA
        M_c = ez_mul(ez_mul(M_fac, a), b)
        M_A = ez_mul(ez_mul(M_fac, a), d)
        base = eval_j_neg3_euclidean(A0, c0)[0]

        for q in ((1, 0), (0, 1), (1, -1), (-2, 1)):
            cq = ez_add(c0, ez_mul(M_c, q))
            Aq = ez_add(A0, ez_mul(M_A, q))
            val = eval_j_neg3_euclidean(Aq, cq)[0]
            diff = ez_sub(val, base)
            if not act:
                expected = (0, 0)
            elif ae:
                chib = chi2_lift(b)
                chib2 = ez_mul(chib, chib)
                expected = ez_sub((0, 0), ez_mul(ez_mul(ez_mul(eps_c_inv2, chib2), _OMEGA2), q))
            else:
                chia = chi2_lift(a)
                expected = ez_sub((0, 0), ez_mul(ez_mul(_OMEGA, chia), ez_conj(q)))
            assert diff == expected
            qp_shifts += 1

        # Verify explicit uniform remainder bound at q = (2, -1)
        q_chk = (2, -1)
        cq = ez_add(c0, ez_mul(M_c, q_chk))
        Aq = ez_add(A0, ez_mul(M_A, q_chk))
        val = eval_j_neg3_euclidean(Aq, cq)[0]
        nstar = (ez_norm(a) * ez_norm(b)) // (4 if ae else 1)
        lead = (math.sqrt(ez_norm(cq)) / (2.0 * math.sqrt(3.0 * nstar))) if act else 0.0
        err = abs(math.sqrt(ez_norm(val)) - lead)
        bound = (2.0 * math.sqrt(nstar) + (3.0 if act else 1.0)) / (2.0 * math.sqrt(3.0))
        assert err <= bound + 1e-12

        qp_pairs += 1
        if not act:
            qp_inactive += 1
        elif ae:
            qp_active_even += 1
        else:
            qp_active_odd += 1
        if ez_norm(ez_gcd(ez_gcd(a, b), c0)) > 1:
            qp_noncoprime += 1

    assert qp_noncoprime >= (10 if quick else 25)

    # Explicit F_4 odd-(b, d_1) inactive-odd regression witness: c=-5, A=7, b=theta, d=1, a=12-7*w
    f4_c, f4_A, f4_b, f4_d, f4_a = (-5, 0), (7, 0), _THETA, (1, 0), (12, -7)
    assert ez_sub(ez_mul(f4_b, f4_A), ez_mul(f4_d, f4_c)) == f4_a
    assert (not ez_is_even(f4_a)) and (not ez_is_even(f4_b)) and (not ez_is_even(f4_d))
    f4_Mc = ez_mul(ez_mul(_TWO_THETA, f4_a), f4_b)
    f4_MA = ez_mul(ez_mul(_TWO_THETA, f4_a), f4_d)
    assert eval_j_neg3_euclidean(f4_A, f4_c)[0] == eval_j_neg3_euclidean(
        ez_add(f4_A, f4_MA), ez_add(f4_c, f4_Mc)
    )[0]

    # --- 2. Stage-1 determinant-telescoping convergent bounds (Theorem 3.15(1)) ---
    s_con = math.sqrt(19.0) / 5.0
    b_bound_fac = 2.0 / (1.0 - s_con)
    e_bound_fac = (1.0 + s_con) / (1.0 - s_con)
    mat_moduli = ((13, 6), (25, 0), (35, 0)) if quick else ((13, 6), (25, 0), (35, 0), (37, 12), (49, 0), (55, 18))
    mat_pairs = 0
    max_b_ratio = 0.0
    max_e_ratio = 0.0
    for c_mod in mat_moduli:
        C0 = math.sqrt(ez_norm(c_mod))
        for k in canonical_residues(c_mod):
            if ez_norm(ez_gcd(k, c_mod)) != 1:
                continue
            alift = positive_branch_lift(k, c_mod)
            _, a_cur = ez_divmod_nearest(alift, ez_mul(_THETA, c_mod))
            c_cur = c_mod
            u11, u12, u21, u22 = (1, 0), (0, 0), (0, 0), (1, 0)
            while ez_norm(c_cur) > 1 and ez_norm(a_cur) > 1:
                na, nc = ez_norm(a_cur), ez_norm(c_cur)
                Cj = math.sqrt(nc)
                if 25 * na > 19 * nc:
                    best_eta = _UNITS[0]
                    best_r = ez_sub(a_cur, ez_mul(best_eta, c_cur))
                    best_nr = ez_norm(best_r)
                    for eta in _UNITS[1:]:
                        r_cand = ez_sub(a_cur, ez_mul(eta, c_cur))
                        nr_cand = ez_norm(r_cand)
                        if nr_cand < best_nr:
                            best_eta, best_r, best_nr = eta, r_cand, nr_cand
                    ej = ez_sub(u11, ez_mul(best_eta, u21))
                    bj = u21
                    Dj = best_r
                    q_st, c_next = ez_divmod_nearest(c_cur, ez_mul(_TWO_THETA, best_r))
                    a_raw = ez_add(ez_mul(best_eta, c_next), best_r)
                    m_st, a_next = ez_divmod_nearest(a_raw, ez_mul(_THETA, c_next))
                    mu_st = ez_sub(best_eta, ez_mul(_THETA, m_st))
                    t2q = ez_mul(_TWO_THETA, q_st)
                    e11 = ez_sub((1, 0), ez_mul(t2q, mu_st))
                    e12 = ez_sub(mu_st, ez_mul(best_eta, e11))
                    e21 = ez_sub((0, 0), t2q)
                    e22 = ez_add((1, 0), ez_mul(best_eta, t2q))
                elif not ez_is_even(a_cur):
                    ej, bj, Dj = u11, u21, a_cur
                    c_next = a_cur
                    m_st, a_next = ez_divmod_nearest(c_cur, ez_mul(_THETA, c_next))
                    e11 = ez_sub((0, 0), ez_mul(_THETA, m_st))
                    e12, e21, e22 = (1, 0), (1, 0), (0, 0)
                else:
                    ej, bj, Dj = u11, u21, a_cur
                    q_st, c_next = ez_divmod_nearest(c_cur, ez_mul(_THETA, a_cur))
                    m_st, a_next = ez_divmod_nearest(a_cur, ez_mul(_THETA, c_next))
                    th_q = ez_mul(_THETA, q_st)
                    th_m = ez_mul(_THETA, m_st)
                    e11 = ez_add((1, 0), ez_mul(th_m, th_q))
                    e12 = ez_sub((0, 0), th_m)
                    e21 = ez_sub((0, 0), th_q)
                    e22 = (1, 0)
                assert ez_add(ez_mul(e11, a_cur), ez_mul(e12, c_cur)) == a_next
                assert ez_add(ez_mul(e21, a_cur), ez_mul(e22, c_cur)) == c_next
                assert ez_norm(ez_sub(ez_mul(ej, c_cur), ez_mul(bj, Dj))) == ez_norm(c_mod)
                br = math.sqrt(ez_norm(bj)) / (C0 / Cj)
                er = math.sqrt(ez_norm(ej)) / (C0 / Cj)
                max_b_ratio = max(max_b_ratio, br)
                max_e_ratio = max(max_e_ratio, er)
                assert br <= b_bound_fac + 1e-12
                assert er <= e_bound_fac + 1e-12
                nu11 = ez_add(ez_mul(e11, u11), ez_mul(e12, u21))
                nu12 = ez_add(ez_mul(e11, u12), ez_mul(e12, u22))
                nu21 = ez_add(ez_mul(e21, u11), ez_mul(e22, u21))
                nu22 = ez_add(ez_mul(e21, u12), ez_mul(e22, u22))
                u11, u12, u21, u22 = nu11, nu12, nu21, nu22
                a_cur, c_cur = a_next, c_next
            mat_pairs += 1

    # --- 2b. Hyperbolic quadratic-form lower-bound shear recurrence (Theorem 3.15(2)) ---
    def _Q_form(u: EZ, v: EZ) -> EZ:
        return ez_sub(
            ez_sub(ez_mul(u, u), ez_mul(ez_mul(_TWO_THETA, u), v)),
            ez_mul((2, 0), ez_mul(v, v)),
        )

    hyp_steps = 25 if quick else 60
    hx, hy = (-2, 0), (1, 0)
    Q0 = _Q_form(hx, hy)
    assert Q0 == (6, -4) and ez_norm(Q0) == 76
    C_prev: float | None = None
    first_three_norms: list[int] = []
    for n_step in range(1, hyp_steps + 1):
        hy = ez_add(hy, ez_mul(_THETA, hx))
        hx = ez_add(hx, ez_mul(_TWO_THETA, hy))
        assert _Q_form(hx, hy) == Q0
        assert ez_is_even(hx) and (hx[0] + hx[1]) % 3 == 1
        assert eps_mod_2theta(hy) == (1, 0)
        assert ez_norm(ez_gcd(hx, hy)) == 1
        val_h = eval_j_neg3_euclidean(hx, hy)[0]
        assert val_h == (n_step, n_step)  # -n * omega^2 = (n, n)
        ny = ez_norm(hy)
        if n_step <= 3:
            first_three_norms.append(ny)
        Cn = math.sqrt(ny)
        if C_prev is not None:
            ratio_h = Cn / C_prev
            assert 6.0 < ratio_h < 9.0
        C_prev = Cn
    assert first_three_norms == [7, 367, 19081]

    # Small-modulus m=3, t=1, c=-35 contrast check (exact 6 unit multiples of (2, theta) with N(u)N(v)<=12)
    c35: EZ = (-35, 0)
    k35 = ez_mul((2, 0), _ez_mod_inv(_THETA, c35))
    v35 = eval_j_neg3_euclidean(positive_branch_lift(k35, c35), c35)[0]
    assert ez_norm(v35) == 36
    min_pairs_35 = []
    for u0 in range(-4, 5):
        for u1 in range(-4, 5):
            u_z = (u0, u1)
            nu_z = ez_norm(u_z)
            if nu_z == 0 or nu_z > 12:
                continue
            for v0 in range(-4, 5):
                for v1 in range(-4, 5):
                    v_z = (v0, v1)
                    nv_z = ez_norm(v_z)
                    if nv_z == 0 or nu_z * nv_z > 12:
                        continue
                    diff35 = ez_sub(ez_mul(v_z, k35), u_z)
                    if diff35[0] % 35 == 0 and diff35[1] % 35 == 0:
                        min_pairs_35.append((u_z, v_z))
    assert len(min_pairs_35) == 6
    assert set(min_pairs_35) == {(ez_mul(u, (2, 0)), ez_mul(u, _THETA)) for u in _UNITS}

    # --- 3. Exact sharpness family c_t = 1 - 12*m*t across all Eisenstein norms ---
    m_cap = 30 if quick else 100
    norm_rep: dict[int, EZ] = {}
    for x in range(-12, 13):
        for y in range(-12, 13):
            nm = ez_norm((x, y))
            if 1 <= nm <= m_cap and nm not in norm_rep:
                norm_rep[nm] = (x, y)
    sharp_norms = sorted(norm_rep.keys())
    sharp_checks = 0
    for m in sharp_norms:
        z = norm_rep[m]
        r_pow = 0
        while ez_is_even(z):
            z = (z[0] // 2, z[1] // 2)
            r_pow += 1
        s_pow = 0
        while (z[0] + z[1]) % 3 == 0:
            z, rem = ez_divmod_nearest(z, _THETA)
            assert rem == (0, 0)
            s_pow += 1
        a_sh = ez_mul((1 << (r_pow + 1), 0), z)
        b_sh: EZ = (1, 0)
        for _ in range(s_pow):
            b_sh = ez_mul(b_sh, _THETA)
        if s_pow == 0 and (a_sh[0] + a_sh[1]) % 3 == 2:
            a_sh = (-a_sh[0], -a_sh[1])
        assert ez_norm(ez_gcd(a_sh, b_sh)) == 1
        assert ez_norm(a_sh) * ez_norm(b_sh) == 4 * m
        a_half = (a_sh[0] // 2, a_sh[1] // 2)
        assert ez_norm(b_sh) * ez_norm(a_half) == m
        for t in (1, 2, 5):
            c_t = (1 - 12 * m * t, 0)
            k_even = ez_mul(a_sh, _ez_mod_inv(b_sh, c_t))
            k_odd = ez_mul(b_sh, _ez_mod_inv(a_half, c_t))
            v_even = eval_j_neg3_euclidean(positive_branch_lift(k_even, c_t), c_t)[0]
            v_odd = eval_j_neg3_euclidean(positive_branch_lift(k_odd, c_t), c_t)[0]
            assert ez_norm(v_even) == 12 * m * t * t
            assert ez_norm(v_odd) == 12 * m * t * t
            sharp_checks += 1

    # --- 4. Discrete shell locking on prime modulus N(c) = 14,503 (or 2,089 quick) + composite g = 2-w ---
    c_spec: EZ = (48, 43) if quick else (139, 66)  # N = 2,089 (quick) or 14,503 (full)
    Nc_spec = ez_norm(c_spec)
    w_mod = (-c_spec[0] * pow(c_spec[1], -1, Nc_spec)) % Nc_spec

    def _to_mod(z: EZ) -> int:
        return (z[0] + z[1] * w_mod) % Nc_spec

    active_shell_classes: dict[int, int] = {}
    cand_small = [(x, y) for x in range(-8, 9) for y in range(-8, 9) if 1 <= ez_norm((x, y)) <= 64]
    for a_s in cand_small:
        na_s = ez_norm(a_s)
        ae_s = ez_is_even(a_s)
        for b_s in cand_small:
            nb_s = ez_norm(b_s)
            nstar_s = (na_s * nb_s) // (4 if ae_s else 1)
            if nstar_s > 19:
                continue
            if ez_norm(ez_gcd(a_s, b_s)) != 1:
                continue
            if not _is_active_ab(a_s, b_s):
                continue
            bm = _to_mod(b_s)
            am = _to_mod(a_s)
            if bm == 0 or am == 0:
                continue
            km = (am * pow(bm, -1, Nc_spec)) % Nc_spec
            if km not in active_shell_classes or nstar_s < active_shell_classes[km]:
                active_shell_classes[km] = nstar_s

    spec_d10_counts: dict[int, int] = {}
    spec_d12_count = 0
    for k in canonical_residues(c_spec):
        if ez_norm(ez_gcd(k, c_spec)) != 1:
            continue
        v = eval_j_neg3_euclidean(positive_branch_lift(k, c_spec), c_spec)[0]
        nv = ez_norm(v)
        if nv * 100 >= Nc_spec:  # delta = 1/10 -> m_max(1/10) = 7
            km = _to_mod(k)
            assert km in active_shell_classes, f"Unclassified delta=1/10 class k={k} on c={c_spec}"
            ns = active_shell_classes[km]
            assert ns in (1, 3, 4, 7), f"Unexpected N*={ns} at delta=1/10 on c={c_spec}"
            spec_d10_counts[ns] = spec_d10_counts.get(ns, 0) + 1
        if (not quick) and nv * 144 >= Nc_spec:  # delta = 1/12 on N = 14,503
            km = _to_mod(k)
            assert km in active_shell_classes and active_shell_classes[km] <= 13
            spec_d12_count += 1
    assert spec_d10_counts == {1: 6, 3: 12, 4: 6, 7: 24}
    spec_large_count = sum(spec_d10_counts.values())
    if not quick:
        assert spec_d12_count == 72

    # Composite non-coprime check: g = 2 - omega (N(g) = 7), c = g * ct, k = -1 + t * ct => N*(a,b) = 49
    g_comp: EZ = (2, -1)
    ct_comp: EZ = (1 + 6 * 10000, 6 * 3713)
    if ez_norm(ez_gcd(g_comp, ct_comp)) != 1:
        ct_comp = (1 + 6 * 10001, 6 * 3713)
    c_comp = ez_mul(g_comp, ct_comp)
    Nc_comp = ez_norm(c_comp)
    comp_checked = 0
    for t_res in canonical_residues(g_comp):
        k_comp = ez_add((-1, 0), ez_mul(t_res, ct_comp))
        if ez_norm(ez_gcd(k_comp, c_comp)) != 1:
            continue
        v_comp = eval_j_neg3_euclidean(positive_branch_lift(k_comp, c_comp), c_comp)[0]
        err_comp = abs(math.sqrt(ez_norm(v_comp)) - math.sqrt(Nc_comp) / (2.0 * math.sqrt(3.0 * 49.0)))
        assert err_comp <= (2.0 * 7.0 + 3.0) / (2.0 * math.sqrt(3.0)) + 1e-12
        comp_checked += 1
    assert comp_checked == 5

    return {
        "qp_pairs": qp_pairs,
        "qp_shifts": qp_shifts,
        "qp_active_even": qp_active_even,
        "qp_active_odd": qp_active_odd,
        "qp_inactive": qp_inactive,
        "qp_noncoprime": qp_noncoprime,
        "mat_pairs": mat_pairs,
        "max_b_ratio": max_b_ratio,
        "max_e_ratio": max_e_ratio,
        "hyp_steps": hyp_steps,
        "sharp_norms": len(sharp_norms),
        "sharp_checks": sharp_checks,
        "spec_modulus_norm": Nc_spec,
        "spec_large_count": spec_large_count,
        "comp_noncoprime_classes": comp_checked,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone pure-stdlib verifier for Paper 02.")
    parser.add_argument("--quick", action="store_true", help="Run fast smoke check (~2s).")
    args = parser.parse_args()

    t0 = time.perf_counter()
    r1 = verify_analytic_crosscheck()
    print(f"[1/7] Complex-analytic Jacobi-theta cross-check: {r1['sample_pairs_checked']}/23 matched (max err = {r1['max_abs_error']:.2e})")

    max_norm = 300 if args.quick else 2500
    r2 = verify_extremality_base_case(max_norm=max_norm)
    print(
        f"[2/7] Theorem 3.10 + Shell-2/3 base case (N(c) <= {r2['max_norm']}): "
        f"{r2['primary_moduli']} primary moduli, {r2['coprime_pairs']:,} coprime pairs, "
        f"0 violations, unique tie moduli={r2['exceptional_tie_moduli']} ({r2['extra_ties']} extra ties), "
        f"Shell 2/3 closed forms={r2['shell2_cf_checks']}/{r2['shell3_cf_checks']} EXACT, "
        f"gap13 exc={len(r2['gap13_exc_moduli'])} (N in {{133,289}}), "
        f"max Sh2 beat/tie={r2['sh2_max_beat_norm']}/{r2['sh2_max_tie_norm']}, "
        f"max steps={r2['max_descent_steps']} ({r2['elapsed_s']}s)"
    )
    if not args.quick:
        r2_ext = verify_shell2_strict_dominance_extension(min_norm=2500, max_norm=4489)
        print(
            f"[2b/7] Shell-2 strict dominance extension (2500 < N(c) <= 4489): "
            f"{r2_ext['primary_moduli']} primary moduli, {r2_ext['coprime_classes']:,} coprime classes "
            f"({r2_ext['orbits_evaluated']:,} {{mu_3,inv}}-orbits outside S_1 U S_2), 0 beats, 0 ties ({r2_ext['elapsed_s']}s)"
        )

    r3 = verify_tables_1_and_2(quick=args.quick)
    print(
        f"[3/7] Tables 1 & 2 + parametric E_b twists: Table 1 ({r3['table1_curves_checked']} curves, "
        f"{r3['table1_classes_checked']:,} classes) + {r3['parametric_eb_twists']} twists E_b "
        f"({r3['pure_fp_evaluations_checked']} pure-F_p checks, incl. anomalous n=p) "
        f"+ Table 2 ({r3['table2_moduli_checked']} moduli, {r3['table2_classes_checked']:,} classes) ALL PASSED"
    )

    r4 = verify_classical_dedekind_i3(c_limit=25 if args.quick else 50)
    print(
        f"[4/7] Theorem 4.5 classical Dedekind-sum identity for I_3(a, c) (c < {r4['c_limit']}): "
        f"{r4['odd_pairs_matched']} odd + {r4['even_pairs_matched']} even pairs + "
        f"{r4['half_slope_pairs_matched']} Case-4 half-slope + "
        f"{r4['zero_crossing_checks']} signed zero-crossing checks EXACT"
    )

    r5 = verify_modular_rigidity_theorem44(n_max_diamond=16 if args.quick else 30)
    print(
        f"[5/7] Theorems 1.1 and 4.4 cusp checks: N=3 D(11,5)={r5['N3_D_11_5']}, "
        f"N=7..24 ({r5['N7_to_24_verified']}/18), exact diamond leading terms 5..{r5['diamond_n_max']} "
        f"({r5['diamond_holo_checked']} regular + {r5['diamond_polar_checked']} polar), "
        f"pairwise distinct with trivial stabilizer at {r5['diamond_levels_checked']} levels, "
        "k=1 unique up to phase with nonzero Q^(-1) term, "
        f"F_379={r5['F379_D_19_9_mod_379']}"
    )

    r6 = verify_extended_cm_rings(quick=args.quick)
    print(
        f"[6/7] Extended CM rings: D=-8 ({r6['d8_moduli']} moduli/{r6['d8_classes']} classes ext, "
        f"{r6['d8_cf_moduli']} moduli closed form max err={r6['d8_cf_max_err']:.2e}), "
        f"D=-11 ({r6['d11_moduli']} moduli/{r6['d11_classes']} classes, non-(-1)={r6['d11_non_m1_moduli']}, "
        f"{r6['d11_cf_moduli']} moduli closed form max err={r6['d11_cf_max_err']:.2e}), "
        f"Heegner ({r6['heegner_fields_checked']}/{'5' if args.quick else '7'} odd fields, "
        f"max rel err={r6['heegner_max_rel_int_err']:.2e}, rec={r6['heegner_max_rel_rec_err']:.2e})"
    )

    r7 = verify_unified_qp_and_inverse_theorem(quick=args.quick)
    print(
        f"[7/7] Theorems 3.14-3.15 unified (a,b)-QP & inverse theorem: "
        f"{r7['qp_pairs']} pairs ({r7['qp_shifts']} exact shifts, {r7['qp_noncoprime']} non-coprime g>1, F_4 witness), "
        f"det bounds |b|/{r7['max_b_ratio']:.3f} |e|/{r7['max_e_ratio']:.3f} ({r7['mat_pairs']:,} pairs), "
        f"hyp Q-form n=1..{r7['hyp_steps']}, "
        f"sharpness {r7['sharp_norms']} norms ({r7['sharp_checks']} checks + c=-35), "
        f"N={r7['spec_modulus_norm']:,} shells ({r7['spec_large_count']} classes), "
        f"composite g=2-w ({r7['comp_noncoprime_classes']}/5)"
    )
    print(f"ALL PAPER 02 STANDALONE CHECKS PASSED in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
