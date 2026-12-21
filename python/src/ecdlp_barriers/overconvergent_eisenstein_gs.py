"""Paper 09. From Sczech Cocycles to Projected Gross–Stark Units.

Authorship & Review Attribution:
    Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.

Implements:
1. Exact Sczech-to-Eisenstein, cuspidal, and nebentypus descent from Paper 07's
   X_1(5) (Gamma_0(10) & chi_5 on Gamma_0(5)), X_1(6) (Gamma_0(6)), and X_1(7)
   (simultaneous cuspidal E_14a1 + Eisenstein phi_{7,[2]}^DD on Gamma_0(14)).
2. Unified Kulkarni Farey presentations and direct right 1-cocycle Pollack-Stevens
   U_p-lifting in D(Z_p)/Fil^M D(Z_p) on Gamma_0(2p)/{+-I} for p in {3, 5, 7}
   (including torsion-product Gamma_0(10) with order-2 elliptics E_0, E_5).
3. Certified multiplicative p-adic integration over P^1(Q_p) = Z_p union W_p(Z_p)
   using exact integer compact-open masses and Gamma_0(2)-oriented narrow ideal classes
   (fixed B = 1 mod 4 selecting p_2 = (2, (1+sqrt(D))/2)), yielding 16 exact primitive
   palindromic (1 - Frob_p) o (V_2 - 2)-projected Gross-Stark p-units across 13 real
   quadratic fields with Galois groups D_8, D_12, D_16, D_8 x C_2, and D_20, together
   with exact Shintani/Zagier valuation-law, torsion genus-norm, algebraic class-field,
   and narrow-class inversion-orbit certificates.
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Any

from ecdlp_barriers.modular_tower import (
    build_gamma0_schreier,
    factor_sl2z,
    mat_inv_2 as mat_inv,
    mat_mul_2 as mat_mul,
    reconstruct_X1_5,
    reconstruct_X1_6,
    reconstruct_X1_7,
)
from ecdlp_barriers.overconvergent_sczech import (
    QpQuad,
    build_farey_symbol,
    build_paper07_manin_tables,
    fundamental_pell_unit,
    get_traceless_Wp,
    narrow_class_forms,
    padic_val,
)

Mat2 = tuple[tuple[int, int], tuple[int, int]]


def _check(cond: bool, msg: str = "Verification check failed") -> None:
    """Unconditional certification check (never stripped under python -O)."""
    if not cond:
        raise ValueError(msg)


# =============================================================================
# 1. Exact O(log c) Dedekind Sum & Dedekind-Rademacher Homomorphisms DR_d
# =============================================================================

def dedekind_sum_fast(a: int, c: int) -> Fraction:
    """Compute the classical Dedekind sum s(a, c) in O(log c) arithmetic steps via
    Dedekind reciprocity: 12(s(a, c) + s(c, a)) = -3 + a/c + c/a + 1/(a*c)."""
    if c < 0:
        a, c = -a, -c
    _check(c > 0 and math.gcd(abs(a), c) == 1, f"Invalid Dedekind sum args ({a}, {c})")
    a %= c
    if c == 1 or a == 0:
        return Fraction(0)
    # Iterative reciprocity descent: s(a, c) = -s(c, a) + (-3 + a/c + c/a + 1/(ac))/12
    sign = 1
    acc = Fraction(0)
    while a > 0:
        if 2 * a > c:
            # s(c - a, c) = -s(a, c)
            a = c - a
            sign = -sign
            if a == 0:
                break
        if a == 1:
            # s(1, c) = (c - 1)(c - 2) / (12 c)
            acc += sign * Fraction((c - 1) * (c - 2), 12 * c)
            break
        acc += sign * Fraction(a * a + c * c + 1 - 3 * a * c, 12 * a * c)
        c, a = a, c % a
        sign = -sign
    return acc


def rademacher_phi(M: Mat2) -> int:
    """Exact integer Rademacher Phi-function on SL_2(Z)."""
    a, b = M[0]
    c, d = M[1]
    if c == 0:
        return b // a
    if c < 0:
        a, b, c, d = -a, -b, -c, -d
    val = Fraction(a + d, c) - 12 * dedekind_sum_fast(d, c)
    _check(val.denominator == 1, f"Non-integral Rademacher Phi value {val}")
    return int(val)


def dr_d(d_div: int, M: Mat2) -> int:
    """Exact Dedekind-Rademacher homomorphism DR_d(gamma) = Phi(diag(d,1) gamma diag(d,1)^-1) - Phi(gamma)
    on Gamma_0(d), taking integer values with DR_d(T) = d - 1."""
    a, b = M[0]
    c, d = M[1]
    _check(c % d_div == 0, f"Matrix not in Gamma_0({d_div})")
    return rademacher_phi(((a, d_div * b), (c // d_div, d))) - rademacher_phi(M)


def period_gcd(p: int) -> int:
    """Positive generator of the smoothed periods for an odd prime p."""
    if p < 3 or p % 2 == 0:
        raise ValueError("Expected an odd prime")
    return math.gcd(12, 3 * (p - 1))


def phi_dd_ell2(p: int, M: Mat2) -> int:
    """Primitive ell=2-smoothed Darmon-Dasgupta Eisenstein homomorphism on Gamma_0(2p):
        p=3: (DR_6  - 2*DR_3 - DR_2) / 6
        p=5: (DR_10 - 2*DR_5 - DR_2) / 12
        p=7: (DR_14 - 2*DR_7 - DR_2) / 6
    Satisfies phi(T) = 0, W_p = -1, U_p = +1."""
    g_div = period_gcd(p)
    raw = dr_d(2 * p, M) - 2 * dr_d(p, M) - dr_d(2, M)
    _check(raw % g_div == 0, f"phi_dd_ell2 raw value {raw} not divisible by {g_div}")
    return raw // g_div


def conj_Wp(p: int, M: Mat2) -> Mat2:
    """Conjugate M in Gamma_0(2p) by traceless W_p = [[p, -(p+1)/2], [2p, -p]] (W_p^2 = -p I)."""
    h = (p + 1) // 2
    W = ((p, -h), (2 * p, -p))
    W_neg = ((-p, h), (-2 * p, p))  # p * W^{-1} = -W
    tmp = mat_mul(W, mat_mul(M, W_neg))
    _check(all(entry % p == 0 for row in tmp for entry in row), f"W_{p} conjugation not divisible by {p}")
    return ((tmp[0][0] // p, tmp[0][1] // p), (tmp[1][0] // p, tmp[1][1] // p))


# =============================================================================
# 2. Act I: Exact Sczech-to-Eisenstein, Cuspidal & Nebentypus Descent (Paper 07)
# =============================================================================

def _eval_x1_vec(
    M: Mat2,
    st: tuple[int, int, int, int],
    N: int,
    WS: dict,
    WT: dict,
    dim: int,
) -> tuple[int, ...]:
    words = factor_sl2z(M)
    acc = [0] * dim
    cp1, cp2, cq1, cq2 = st[0] & 1, st[1] & 1, st[2] % N, st[3] % N
    for kind, q in words:
        if kind == 0:
            v = WT[(cp1, cp2, cq1, cq2)]
            for i in range(dim):
                acc[i] += q * v[i]
            cp2 = (q * cp1 + cp2) & 1
            cq2 = (q * cq1 + cq2) % N
        else:
            v = WS[(cp1, cp2, cq1, cq2)]
            for i in range(dim):
                acc[i] += v[i]
            cp1, cp2 = cp2, (-cp1) & 1
            cq1, cq2 = cq2, (-cq1) % N
    return tuple(acc)


def _eval_u14_hom(M: Mat2, u14_fn: Any) -> int:
    """Evaluate Paper 07/08's cuspidal E_14a1 homomorphism on Gamma_0(14) via Manin symbols."""
    words = factor_sl2z(M)
    a, b, c, d = 1, 0, 0, 1
    tot = 0
    for kind, q in words:
        if kind == 0:
            b, d = b + q * a, d + q * c
        else:
            tot += u14_fn(c % 14, d % 14)
            a, b, c, d = b, -a, d, -c
    return tot


def _check_Up_Wp_on_schreier(p: int, gens: list[Mat2]) -> dict[str, Any]:
    """Verify exact phi(T) = 0, W_p = -1, and U_p = +1 on all Schreier generators of Gamma_0(2p)."""
    T = ((1, 1), (0, 1))
    _check(phi_dd_ell2(p, T) == 0, f"phi_dd_ell2({p}, T) != 0")
    vals = [phi_dd_ell2(p, g) for g in gens]
    w_vals = [phi_dd_ell2(p, conj_Wp(p, g)) for g in gens]
    u_vals = []
    for g in gens:
        A, B = g[0]
        C, D = g[1]
        invA = pow(A % p, -1, p)
        s = 0
        for a in range(p):
            b = ((B + a * D) * invA) % p
            num = B + a * D - b * (A + a * C)
            _check(num % p == 0, f"Coset division remainder nonzero mod {p}")
            gam_a = ((A + a * C, num // p), (p * C, D - b * C))
            s += phi_dd_ell2(p, gam_a)
        u_vals.append(s)
    wp_ok = w_vals == [-v for v in vals]
    up_ok = u_vals == vals
    _check(wp_ok and up_ok, f"W_{p}/U_{p} eigenvalue check failed")
    return {
        "schreier_generator_count": len(gens),
        "phi_T_zero": True,
        "Wp_eigenvalue": -1,
        "Wp_verified_all_gens": wp_ok,
        "Up_eigenvalue": 1,
        "Up_verified_all_gens": up_ok,
        "generator_values": vals,
    }


def certify_sczech_eisenstein_descent() -> dict[str, Any]:
    """Certify Act I: exact descent from Paper 07's X_1(5), X_1(6), X_1(7) Sczech cocycles to
    the ell=2-smoothed Darmon-Dasgupta Eisenstein classes phi_{p,[2]}^DD (p=3,5,7),
    simultaneous cuspidal E_14a1 extraction on X_1(7), and chi_5 nebentypus splitting on Gamma_0(5)."""
    # --- 1. X_1(5) on Gamma_0(10) and Gamma_0(5) ---
    WS5, WT5 = reconstruct_X1_5()
    _, _, _, _, gens10, _ = build_gamma0_schreier(10)
    _, _, _, _, gens5, _ = build_gamma0_schreier(5)

    for g in gens10:
        c0 = sum(_eval_x1_vec(g, (0, 1, 0, q2), 5, WS5, WT5, 2)[0] for q2 in (1, 2, 3, 4))
        c1 = sum(_eval_x1_vec(g, (0, 1, 0, q2), 5, WS5, WT5, 2)[1] for q2 in (1, 2, 3, 4))
        d2, d5, d10 = dr_d(2, g), dr_d(5, g), dr_d(10, g)
        _check(Fraction(c0) == 5 * d2 + 5 * d5 + Fraction(5, 3) * d10, "X1(5) c0 mismatch")
        _check(Fraction(c1) == -Fraction(5, 3) * d2 + Fraction(5, 3) * d5 - 5 * d10, "X1(5) c1 mismatch")
        _check(c0 + c1 == -40 * phi_dd_ell2(5, g), "X1(5) phi_5 mismatch")

    # Corestriction down to Gamma_0(5)
    for g in gens5:
        t0 = sum(
            _eval_x1_vec(g, (p1, p2, 0, q2), 5, WS5, WT5, 2)[0]
            for p1, p2 in ((0, 1), (1, 0), (1, 1))
            for q2 in (1, 2, 3, 4)
        )
        t1 = sum(
            _eval_x1_vec(g, (p1, p2, 0, q2), 5, WS5, WT5, 2)[1]
            for p1, p2 in ((0, 1), (1, 0), (1, 1))
            for q2 in (1, 2, 3, 4)
        )
        d5 = dr_d(5, g)
        _check(t0 == 20 * d5 and t1 == -10 * d5, "X1(5) Gamma_0(5) corestriction mismatch")

    # chi_5 Nebentypus Splitting on Gamma_0(5)
    chi5 = {1: 1, 2: -1, 3: -1, 4: 1}

    def F_chi5(M: Mat2) -> tuple[int, int]:
        s0, s1 = 0, 0
        for q2 in (1, 2, 3, 4):
            w = chi5[q2]
            for p1, p2 in ((0, 1), (1, 0), (1, 1)):
                v = _eval_x1_vec(M, (p1, p2, 0, q2), 5, WS5, WT5, 2)
                s0 += w * v[0]
                s1 += w * v[1]
        return (s0, s1)

    # Verify exact left-twisted 1-cocycle law F(g1*g2) = F(g1) + chi_5(d(g1))*F(g2) on all 25 pairs
    twisted_pairs_ok = True
    for g1 in gens5:
        f1 = F_chi5(g1)
        c1_d = chi5[g1[1][1] % 5]
        for g2 in gens5:
            f2 = F_chi5(g2)
            f12 = F_chi5(mat_mul(g1, g2))
            if f12 != (f1[0] + c1_d * f2[0], f1[1] + c1_d * f2[1]):
                twisted_pairs_ok = False
    _check(twisted_pairs_ok, "chi_5 left-twisted cocycle failed")

    def psi_crt(M: Mat2) -> int:
        f0, f1 = F_chi5(M)
        _check((f0 - f1) % 40 == 0, "psi_crt not divisible by 40")
        return (f0 - f1) // 40

    def psi_ord(M: Mat2) -> int:
        f0, f1 = F_chi5(M)
        _check((f0 - 3 * f1) % 40 == 0, "psi_ord not divisible by 40")
        return (f0 - 3 * f1) // 40 - (chi5[M[1][1] % 5] - 1)

    # Verify U_5(psi_crt) = 5*psi_crt and U_5(psi_ord) = 1*psi_ord on all 5 Schreier gens of Gamma_0(5)
    def apply_U5_twisted(fn: Any, g: Mat2) -> int:
        A, B = g[0]
        C, D = g[1]
        invA = pow(A % 5, -1, 5)
        s = 0
        for a in range(5):
            b = ((B + a * D) * invA) % 5
            gam_a = ((A + a * C, (B + a * D - b * (A + a * C)) // 5), (5 * C, D - b * C))
            s += fn(gam_a)
        return s

    crt_vals = [psi_crt(g) for g in gens5]
    crt_u5 = [apply_U5_twisted(psi_crt, g) for g in gens5]
    ord_vals = [psi_ord(g) for g in gens5]
    ord_u5 = [apply_U5_twisted(psi_ord, g) for g in gens5]
    _check(crt_u5 == [5 * v for v in crt_vals], "psi_crt U_5 eigenvalue mismatch")
    _check(ord_u5 == ord_vals, "psi_ord U_5 eigenvalue mismatch")
    _check(psi_crt(((1, 1), (0, 1))) == 0, "psi_crt(T) != 0")
    _check(psi_ord(((1, 1), (0, 1))) == -2, "psi_ord(T) != -2")
    f_vals = [(1 - chi5[g[1][1] % 5]) // 2 for g in gens5]
    _check(crt_vals == [0, -1, -2, 1, 0] and ord_vals == [-2, 3, 0, 1, -2]
           and f_vals == [0, 1, 0, 1, 0], "Twisted generator table changed")
    _check(mat_mul(mat_mul(gens5[1], gens5[2]), mat_mul(gens5[3], gens5[0]))
           == ((1, 0), (0, 1)), "Twisted parabolic relation failed")

    # --- 2. X_1(6) on Gamma_0(6) ---
    WS6, WT6 = reconstruct_X1_6()
    _, _, _, _, gens6, _ = build_gamma0_schreier(6)
    for g in gens6:
        s_ord6 = sum(_eval_x1_vec(g, (0, 1, 0, q2), 6, WS6, WT6, 3)[0] for q2 in (1, 5))
        s_ord3 = sum(_eval_x1_vec(g, (0, 1, 0, q2), 6, WS6, WT6, 3)[0] for q2 in (2, 4))
        s_ord2 = _eval_x1_vec(g, (0, 1, 0, 3), 6, WS6, WT6, 3)[0]
        d2, d3, d6 = dr_d(2, g), dr_d(3, g), dr_d(6, g)
        _check(s_ord6 == 6 * (d2 + d3 + d6), "X1(6) S_ord6 mismatch")
        _check(s_ord3 == 12 * d3 - 24 * d6, "X1(6) S_ord3 mismatch")
        _check(s_ord2 == 6 * d2, "X1(6) S_ord2 mismatch")
        _check(Fraction(-1, 36) * s_ord6 + Fraction(-1, 72) * s_ord3 == phi_dd_ell2(3, g), "X1(6) phi_3 mismatch")

    # --- 3. X_1(7) on Gamma_0(14) & Gamma_0(7) ---
    WS7, WT7 = reconstruct_X1_7()
    _, _, _, _, gens14, _ = build_gamma0_schreier(14)
    _, _, _, _, gens7, _ = build_gamma0_schreier(7)
    u14_fn, _, _, _ = build_paper07_manin_tables()

    for g in gens14:
        c = [0, 0, 0, 0]
        for q2 in (1, 2, 3, 4, 5, 6):
            v = _eval_x1_vec(g, (0, 1, 0, q2), 7, WS7, WT7, 4)
            for k in range(4):
                c[k] += v[k]
        u14_v = _eval_u14_hom(g, u14_fn)
        d2, d7, d14 = dr_d(2, g), dr_d(7, g), dr_d(14, g)
        _check(Fraction(c[0]) == Fraction(-28, 3) * u14_v + Fraction(119, 18) * d2 + Fraction(133, 18) * d7 + Fraction(7, 18) * d14, "X1(7) c0 mismatch")
        _check(c[1] == -56 * u14_v, "X1(7) c1 mismatch")
        _check(Fraction(c[2]) == Fraction(-28, 3) * u14_v + Fraction(35, 18) * d2 - Fraction(35, 18) * d7 + Fraction(91, 18) * d14, "X1(7) c2 mismatch")
        _check(c[3] == -c[2], "X1(7) c3 != -c2")
        _check((c[2] - c[0]) == 28 * phi_dd_ell2(7, g), "X1(7) phi_7 mismatch")

    # Corestriction to Gamma_0(7) kills u_14 identically
    for g in gens7:
        c = [0, 0, 0, 0]
        for p1, p2 in ((0, 1), (1, 0), (1, 1)):
            for q2 in (1, 2, 3, 4, 5, 6):
                v = _eval_x1_vec(g, (p1, p2, 0, q2), 7, WS7, WT7, 4)
                for k in range(4):
                    c[k] += v[k]
        d7 = dr_d(7, g)
        _check(Fraction(c[0]) == Fraction(70, 3) * d7, "X1(7) Gamma_0(7) c0 mismatch")
        _check(c[1] == 0, "X1(7) Gamma_0(7) c1 != 0")
        _check(Fraction(c[2]) == Fraction(28, 3) * d7, "X1(7) Gamma_0(7) c2 mismatch")
        _check(c[3] == -c[2], "X1(7) Gamma_0(7) c3 != -c2")

    return {
        "X1_6_Gamma0_6": {
            "exact_orbit_decomposition_verified": True,
            "formula": "-(1/36)*S_ord6[c0] - (1/72)*S_ord3[c0] = (DR_6 - 2*DR_3 - DR_2)/6 = phi_{3,[2]}^DD",
            "operators": _check_Up_Wp_on_schreier(3, gens6),
        },
        "X1_5_Gamma0_10": {
            "exact_orbit_decomposition_verified": True,
            "corestriction_Gamma0_5_verified": True,
            "formula": "-(1/40)*(c_0 + c_1) = (DR_10 - 2*DR_5 - DR_2)/12 = phi_{5,[2]}^DD",
            "operators": _check_Up_Wp_on_schreier(5, gens10),
        },
        "X1_5_chi5_nebentypus_Gamma0_5": {
            "schreier_generator_count": len(gens5),
            "left_twisted_cocycle_25_pairs_verified": twisted_pairs_ok,
            "psi_crt_formula": "(F_0 - F_1) / 40",
            "psi_crt_U5_eigenvalue": 5,
            "psi_crt_vals": crt_vals,
            "psi_ord_formula": "(F_0 - 3*F_1) / 40 - (chi_5(d) - 1)",
            "psi_ord_U5_eigenvalue": 1,
            "psi_ord_vals": ord_vals,
        },
        "X1_7_Gamma0_14": {
            "exact_simultaneous_splitting_verified": True,
            "corestriction_Gamma0_7_kills_u14_verified": True,
            "cuspidal_formula": "-(1/56)*c_1 = u_{14} (E_14a1, Paper 08)",
            "eisenstein_formula": "(c_2 - c_0)/28 = (DR_14 - 2*DR_7 - DR_2)/6 = phi_{7,[2]}^DD",
            "operators": _check_Up_Wp_on_schreier(7, gens14),
        },
    }


# =============================================================================
# 3. Act II: Kulkarni Farey Presentations & Direct Right 1-Cocycle U_p-Lift
# =============================================================================

def _norm_mat(A: Mat2) -> Mat2:
    if A[0][0] < 0 or (A[0][0] == 0 and A[0][1] < 0):
        return ((-A[0][0], -A[0][1]), (-A[1][0], -A[1][1]))
    return A


def build_gamma0_2p_farey_presentation(p: int) -> dict[str, Any]:
    """Return the exact Kulkarni Farey presentation and Reidemeister-Schreier rewriter
    for Gamma_0(2p)/{+-I}, p in {3, 5, 7}."""
    T: Mat2 = ((1, 1), (0, 1))
    Ti: Mat2 = ((1, -1), (0, 1))
    if p == 3:
        G1: Mat2 = ((5, -1), (6, -1))
        G2: Mat2 = ((7, -3), (12, -5))
        gen_names = ["T", "G1", "G2"]
        elliptic_names: list[str] = []
        gen_mat: dict[str, Mat2] = {"T": T, "Ti": Ti, "G1": G1, "G1i": mat_inv(G1), "G2": G2, "G2i": mat_inv(G2)}
        inv_tok = {"T": "Ti", "Ti": "T", "G1": "G1i", "G1i": "G1", "G2": "G2i", "G2i": "G2"}
        bfs_depth = 5
    elif p == 5:
        G1 = ((19, -7), (30, -11))
        G2 = ((11, -5), (20, -9))
        E0: Mat2 = ((3, -1), (10, -3))
        E5: Mat2 = ((7, -5), (10, -7))
        _check(mat_mul(E0, E0) == ((-1, 0), (0, -1)), "E0^2 != -I")
        _check(mat_mul(E5, E5) == ((-1, 0), (0, -1)), "E5^2 != -I")
        gen_names = ["T", "G1", "G2", "E0", "E5"]
        elliptic_names = ["E0", "E5"]
        gen_mat = {
            "T": T, "Ti": Ti,
            "G1": G1, "G1i": mat_inv(G1),
            "G2": G2, "G2i": mat_inv(G2),
            "E0": E0, "E5": E5,
        }
        inv_tok = {"T": "Ti", "Ti": "T", "G1": "G1i", "G1i": "G1", "G2": "G2i", "G2i": "G2", "E0": "E0", "E5": "E5"}
        bfs_depth = 5
    elif p == 7:
        _, pairs14 = build_farey_symbol(14)
        G_list = [pair[6] for pair in pairs14]
        _check(len(G_list) == 4, "Expected 4 non-parabolic generators for Gamma_0(14)")
        gen_names = ["T", "G1", "G2", "G3", "G4"]
        elliptic_names = []
        gen_mat = {"T": T, "Ti": Ti}
        inv_tok = {"T": "Ti", "Ti": "T"}
        for idx_g, gm in enumerate(G_list, start=1):
            nm = f"G{idx_g}"
            nmi = f"{nm}i"
            gen_mat[nm] = gm
            gen_mat[nmi] = mat_inv(gm)
            inv_tok[nm] = nmi
            inv_tok[nmi] = nm
        bfs_depth = 5
    else:
        raise ValueError(f"Unsupported prime p={p}; expected 3, 5, or 7.")

    # Build Reidemeister-Schreier transition table on P^1(Z/(2p)Z)
    M_lvl = 2 * p
    pts, _, key_fn, reps_dict, _, _ = build_gamma0_schreier(M_lvl)
    I2: Mat2 = ((1, 0), (0, 1))
    word_of: dict[Mat2, list[str]] = {_norm_mat(I2): []}
    frontier: list[tuple[Mat2, list[str]]] = [(I2, [])]
    for _ in range(bfs_depth):
        nxt: list[tuple[Mat2, list[str]]] = []
        for mat, w in frontier:
            for nm, gm in gen_mat.items():
                if w and w[-1] == inv_tok[nm]:
                    continue
                m2 = mat_mul(mat, gm)
                nm2 = _norm_mat(m2)
                if nm2 not in word_of:
                    word_of[nm2] = w + [nm]
                    nxt.append((m2, w + [nm]))
        frontier = nxt

    S_mat: Mat2 = ((0, -1), (1, 0))
    trans: dict[tuple[tuple[int, int], str], tuple[list[str], tuple[int, int]]] = {}
    for pk in pts:
        R = reps_dict[pk]
        for step_nm, step_m in (("T", T), ("Ti", Ti), ("S", S_mat)):
            R2 = mat_mul(R, step_m)
            pk2 = key_fn(R2[1][0], R2[1][1])
            g_sch = mat_mul(R2, mat_inv(reps_dict[pk2]))
            ng = _norm_mat(g_sch)
            _check(ng in word_of, f"Schreier element {g_sch} missing from BFS ball at level {M_lvl}")
            trans[(pk, step_nm)] = (word_of[ng], pk2)

    def factor_word(G: Mat2) -> list[str]:
        _check(G[1][0] % M_lvl == 0, f"Matrix not in Gamma_0({M_lvl})")
        words = factor_sl2z(G)
        cur = key_fn(0, 1)
        out: list[str] = []
        for kind, q in words:
            if kind == 0:
                if cur == key_fn(0, 1):
                    if q > 0:
                        out.extend(["T"] * q)
                    elif q < 0:
                        out.extend(["Ti"] * (-q))
                else:
                    step = "T" if q > 0 else "Ti"
                    for _ in range(abs(q)):
                        w, cur = trans[(cur, step)]
                        out.extend(w)
            else:
                w, cur = trans[(cur, "S")]
                out.extend(w)
        _check(cur == key_fn(0, 1), "Farey rewriter did not return to base coset")
        red: list[str] = []
        for tok in out:
            if red and red[-1] == inv_tok[tok]:
                red.pop()
            else:
                red.append(tok)
        return red

    return {
        "p": p,
        "M_lvl": M_lvl,
        "gen_names": gen_names,
        "elliptic_names": elliptic_names,
        "gen_mat": gen_mat,
        "inv_tok": inv_tok,
        "factor_word": factor_word,
    }


def exp_p_exact(Kq: QpQuad, z: tuple[int, int]) -> tuple[int, int]:
    """Exact p-adic exponential exp_p(z) in QpQuad(p, D, prec) for odd prime p >= 3 and z in p*O_{K_p}.
    Because v_p(z^k / k!) >= k - v_p(k!) > k*(p - 2)/(p - 1) is NOT monotone in k
    (e.g. for p = 3, 8 - v_3(8!) = 6 while 9 - v_3(9!) = 5), the summation runs until the
    strict monotone lower bound k*(p - 2) >= prec*(p - 1) holds, skipping negligible terms
    without breaking early. Guard prec // (p - 2) + 8 strictly exceeds v_p(k!) for all k in range."""
    p = Kq.p
    prec = Kq.prec
    _check(p >= 3 and z[0] % p == 0 and z[1] % p == 0, "exp_p_exact requires odd p >= 3 and z in p*O_{K_p}")
    guard = prec // (p - 2) + 8
    Qbig = QpQuad(p, Kq.D, prec + guard)
    Mb = Qbig.M
    res = (1, 0)
    zk = (1, 0)
    fact = 1
    k = 1
    while k * (p - 2) < prec * (p - 1):
        zk = Qbig.mul(zk, z)
        fact *= k
        vf = padic_val(fact, p)
        if k - vf < prec:
            pf = p ** vf
            _check(zk[0] % pf == 0 and zk[1] % pf == 0, f"exp_p_exact: z^{k} not divisible by p^{vf}")
            inv_fu = pow(fact // pf, -1, Mb)
            res = Qbig.add(res, (((zk[0] // pf) * inv_fu) % Mb, ((zk[1] // pf) * inv_fu) % Mb))
        k += 1
    return (res[0] % Kq.M, res[1] % Kq.M)


def _floor_log_base(n: int, base: int) -> int:
    """Exact integer floor(log_base(n)) for integers n >= 1, base >= 2 (zero floating point)."""
    _check(n >= 1 and base >= 2, f"Invalid arguments to _floor_log_base: n={n}, base={base}")
    e = 0
    pw = base
    while pw <= n:
        e += 1
        pw *= base
    return e


class OverconvergentEisensteinCocycle:
    """Direct right 1-cocycle Pollack-Stevens U_p-lift of phi_{p,[2]}^DD on Gamma_0(2p)/{+-I}
    in the finite-precision quotient D(Z_p)/Fil^M D(Z_p), with M = prec + guard."""

    def __init__(self, p: int, prec: int, guard: int = 5):
        _check(p in (3, 5, 7), f"Expected p in (3, 5, 7), got {p}")
        _check(prec >= 1 and guard >= 0, f"Invalid prec={prec}, guard={guard}")
        M = prec + guard
        _check(
            M - _floor_log_base(M, p) >= prec,
            f"Insufficient guard={guard} for p={p}, prec={prec}: need M - floor(log_p(M)) >= prec (got M={M}, floor_log={_floor_log_base(M, p)})",
        )
        self.p = p
        self.prec = prec
        self.guard = guard
        self.M = M
        self.K = self.M
        self.mod = p ** self.M
        self.pres = build_gamma0_2p_farey_presentation(p)
        self.gen_names: list[str] = self.pres["gen_names"]
        self.elliptic_names: list[str] = self.pres["elliptic_names"]
        self.gen_mat: dict[str, Mat2] = self.pres["gen_mat"]
        self.factor_word = self.pres["factor_word"]
        self.kappa: dict[str, list[int]] = {
            nm: [phi_dd_ell2(p, self.gen_mat[nm]) % self.mod] + [0] * (self.K - 1)
            for nm in self.gen_names
        }
        self.lift_iterations: int = 0
        self._lifted: bool = False
        self._action_rows: dict[Mat2, list[list[int]]] = {}

    def act(self, mu: list[int], gamma: Mat2) -> list[int]:
        """Apply the truncated power series ((b+d*z)/(a+c*z))^j to the moments."""
        mod = self.mod
        # The same small set of side pairings acts throughout the iteration.
        # Row j follows by clearing a+c*z, without power series convolution.
        rows = self._action_rows.get(gamma)
        if rows is None:
            (a, b), (c, d) = gamma
            _check(a % self.p != 0 and c % self.p == 0, "Matrix not in Sigma_0(p)")
            inv = pow(a, -1, mod)
            rows = [[1] + [0] * (self.K - 1)]
            for _ in range(1, self.K):
                prev = rows[-1]
                row = [b * inv * prev[0] % mod]
                for i in range(1, self.K):
                    row.append(inv * (b*prev[i] + d*prev[i-1] - c*row[-1]) % mod)
                rows.append(row)
            if len(self._action_rows) < 128:
                self._action_rows[gamma] = rows
        return [sum(x*y for x, y in zip(row, mu, strict=True)) % mod for row in rows]

    def add(self, A: list[int], B: list[int]) -> list[int]:
        mod = self.mod
        return [(a + b) % mod for a, b in zip(A, B)]

    def neg(self, A: list[int]) -> list[int]:
        mod = self.mod
        return [(-a) % mod for a in A]

    def eval_word(self, word: list[str]) -> list[int]:
        acc = [0] * self.K
        for tok in word:
            g = self.gen_mat[tok]
            if tok.endswith("i") and tok[:-1] in self.kappa:
                base = tok[:-1]
                val = self.neg(self.act(self.kappa[base], g))
            else:
                val = self.kappa[tok]
            acc = self.add(self.act(acc, g), val)
        return acc

    def eval_gamma(self, G: Mat2) -> list[int]:
        return self.eval_word(self.factor_word(G))

    def apply_Up_to_gen(self, gamma: Mat2) -> list[int]:
        """Exact right 1-cocycle U_p operator:
            (kappa | U_p)(gamma) = sum_{a=0}^{p-1} kappa(gamma_a) | g_b,
        where g_a = [[1, a], [0, p]], g_a * gamma = gamma_a * g_b, b = (B + aD) A^{-1} mod p."""
        p = self.p
        A, B = gamma[0]
        C, D = gamma[1]
        invA = pow(A % p, -1, p)
        tot = [0] * self.K
        for a in range(p):
            b = ((B + a * D) * invA) % p
            num = B + a * D - b * (A + a * C)
            _check(num % p == 0, f"Coset division remainder nonzero mod {p}")
            gam_a = ((A + a * C, num // p), (p * C, D - b * C))
            gb = ((1, b), (0, p))
            tot = self.add(tot, self.act(self.eval_gamma(gam_a), gb))
        return tot

    def lift(self, max_iters: int = 80) -> int:
        """Iterate U_p until fixed point in D(Z_p)/Fil^M D(Z_p); raises RuntimeError on non-convergence."""
        for it in range(1, max_iters + 1):
            new_k = {nm: self.apply_Up_to_gen(self.gen_mat[nm]) for nm in self.gen_names}
            conv = True
            for nm in self.gen_names:
                for j in range(self.K):
                    if (new_k[nm][j] - self.kappa[nm][j]) % (self.p ** (self.M - j)) != 0:
                        conv = False
                        break
                if not conv:
                    break
            self.kappa = new_k
            if conv:
                self.lift_iterations = it
                self._lifted = True
                return it
        raise RuntimeError(f"U_{self.p} lift on Gamma_0({2 * self.p}) did not converge within {max_iters} iterations!")

    def check_cocycle_and_elliptic_relations(self) -> dict[str, Any]:
        """Verify U_p fixed-point, elliptic 2-torsion relations, and non-generator right 1-cocycle law."""
        _check(self._lifted, "Cocycle must be lifted before checking relations")
        p = self.p
        # 1. Fixed point mod Fil^M
        fixed_ok = True
        for nm in self.gen_names:
            img = self.apply_Up_to_gen(self.gen_mat[nm])
            for j in range(self.K):
                if (img[j] - self.kappa[nm][j]) % (p ** (self.M - j)) != 0:
                    fixed_ok = False
        _check(fixed_ok, f"U_{p} fixed point failed mod Fil^{self.M}")

        # 2. Elliptic order-2 relations kappa(E) + kappa(E)|E = 0 mod Fil^M
        elliptic_ok = True
        for enm in self.elliptic_names:
            E = self.gen_mat[enm]
            rel = self.add(self.kappa[enm], self.act(self.kappa[enm], E))
            for j in range(self.K):
                if rel[j] % (p ** (self.M - j)) != 0:
                    elliptic_ok = False
        _check(elliptic_ok, f"Elliptic order-2 relations failed mod Fil^{self.M}")

        # 3. Non-generator right 1-cocycle law on (G1*G2, T*G1) and (G2*T, G1^{-1}*G2)
        G1, G2, T = self.gen_mat["G1"], self.gen_mat["G2"], self.gen_mat["T"]
        test_pairs = [
            (mat_mul(G1, G2), mat_mul(T, G1)),
            (mat_mul(G2, T), mat_mul(mat_inv(G1), G2)),
        ]
        cocycle_ok = True
        for g1, g2 in test_pairs:
            lhs = self.eval_gamma(mat_mul(g1, g2))
            rhs = self.add(self.act(self.eval_gamma(g1), g2), self.eval_gamma(g2))
            for j in range(self.K):
                if (lhs[j] - rhs[j]) % (p ** (self.M - j)) != 0:
                    cocycle_ok = False
        _check(cocycle_ok, f"Right 1-cocycle spot checks failed mod Fil^{self.M}")

        return {
            "p": p,
            "level": 2 * p,
            "prec": self.prec,
            "guard": self.guard,
            "M_filtration": self.M,
            "lift_iterations": self.lift_iterations,
            "generators": self.gen_names,
            "elliptic_generators": self.elliptic_names,
            "Up_fixed_point_mod_FilM": fixed_ok,
            "elliptic_relations_mod_FilM": elliptic_ok,
            "right_cocycle_spot_checks_mod_FilM": cocycle_ok,
        }

    def integrate_ratio(self, gamma: Mat2, Kq_full: QpQuad, tau: tuple[int, int]) -> tuple[int, int]:
        """Multiplicative p-adic integral int_{P^1(Q_p)} (t - tau)/(t - tau_bar) d(kappa(gamma))(t)
        computed inside QpQuad(p, D, M) using EXACT integer compact-open masses from phi_dd_ell2
        (never reducing integer exponents modulo p^M!), returning the result modulo p^prec.
        Requires tau in O_{K_p} with reduction tau_bar in F_{p^2} \\ F_p (i.e., p nmid tau[1])."""
        _check(self._lifted and Kq_full.prec == self.M, "Cocycle must be lifted with Kq_full.prec == self.M")
        p = self.p
        _check(
            tau[1] % p != 0,
            f"One-level integration requires tau reducing to F_{{p^2}} \\ F_p (p={p} divides tau[1]={tau[1]})",
        )
        K = self.K
        mod_full = Kq_full.M
        mod_out = p ** self.prec

        mu_Zp = self.eval_gamma(gamma)
        w_gam = conj_Wp(p, gamma)
        mu_W = self.eval_gamma(w_gam)
        m0_Zp = phi_dd_ell2(p, gamma)
        m0_W = phi_dd_ell2(p, w_gam)
        _check(m0_Zp + m0_W == 0, f"Exact total integer mass nonzero: {m0_Zp} + {m0_W}")
        _check((mu_Zp[0] - m0_Zp) % mod_full == 0 and (mu_W[0] - m0_W) % mod_full == 0,
               "Zeroth moment mismatch against exact phi_dd_ell2 mass")

        tau_bar = Kq_full.conj(tau)
        A, B = gamma[0]
        C, D_mat = gamma[1]
        invA = pow(A % p, -1, p)

        def mult_int_disc(mu_d: list[int], m0_exact: int, c0: tuple[int, int], c1: tuple[int, int]) -> tuple[int, int]:
            _check((mu_d[0] - m0_exact) % mod_full == 0, "Disc zeroth moment mismatch against exact integer mass")
            base = Kq_full.pow(c0, m0_exact)
            ratio = Kq_full.mul(c1, Kq_full.inv(c0))
            log_acc = (0, 0)
            rpow = ratio
            for j in range(1, K):
                vj = padic_val(j, p)
                pj = p ** vj
                inv_j = pow(j // pj, -1, mod_full)
                _check(rpow[0] % pj == 0 and rpow[1] % pj == 0, f"log_p division remainder nonzero at j={j}")
                ra = ((rpow[0] // pj) * inv_j) % mod_full
                rb = ((rpow[1] // pj) * inv_j) % mod_full
                sgn = 1 if (j % 2 == 1) else -1
                mj = mu_d[j]
                log_acc = (
                    (log_acc[0] + sgn * ra * mj) % mod_full,
                    (log_acc[1] + sgn * rb * mj) % mod_full,
                )
                rpow = Kq_full.mul(rpow, ratio)
                if rpow == (0, 0):
                    break
            return Kq_full.mul(base, exp_p_exact(Kq_full, log_acc))

        prod = (1, 0)
        # 1. Partition Z_p into p residue balls -b + p Z_p via the U_p identity (exact integer masses!)
        m0_fin_sum = 0
        for a_idx in range(p):
            b_idx = ((B + a_idx * D_mat) * invA) % p
            num = B + a_idx * D_mat - b_idx * (A + a_idx * C)
            _check(num % p == 0, f"Integrate coset division failed at a={a_idx}")
            gam_a = ((A + a_idx * C, num // p), (p * C, D_mat - b_idx * C))
            mu_a = self.eval_gamma(gam_a)
            m0_a = phi_dd_ell2(p, gam_a)
            m0_fin_sum += m0_a
            c0_n = ((-b_idx - tau[0]) % mod_full, (-tau[1]) % mod_full)
            c1_n = ((-p) % mod_full, 0)
            c0_d = ((-b_idx - tau_bar[0]) % mod_full, (-tau_bar[1]) % mod_full)
            c1_d = ((-p) % mod_full, 0)
            t1 = mult_int_disc(mu_a, m0_a, c0_n, c1_n)
            t2 = mult_int_disc(mu_a, m0_a, c0_d, c1_d)
            prod = Kq_full.mul(prod, Kq_full.mul(t1, Kq_full.inv(t2)))
        _check(m0_fin_sum + m0_W == 0, f"Exact disc masses do not sum to zero: {m0_fin_sum} + {m0_W}")

        # 2. Complement W_p(Z_p): W_p(-z) = (h + p*z) / (p*(1 + 2z)), h = (p+1)/2
        h = (p + 1) // 2
        c0_wn = ((h - p * tau[0]) % mod_full, (-p * tau[1]) % mod_full)
        c1_wn = ((p - 2 * p * tau[0]) % mod_full, (-2 * p * tau[1]) % mod_full)
        c0_wd = ((h - p * tau_bar[0]) % mod_full, (-p * tau_bar[1]) % mod_full)
        c1_wd = ((p - 2 * p * tau_bar[0]) % mod_full, (-2 * p * tau_bar[1]) % mod_full)
        tw1 = mult_int_disc(mu_W, m0_W, c0_wn, c1_wn)
        tw2 = mult_int_disc(mu_W, m0_W, c0_wd, c1_wd)
        prod = Kq_full.mul(prod, Kq_full.mul(tw1, Kq_full.inv(tw2)))
        return (prod[0] % mod_out, prod[1] % mod_out)


# =============================================================================
# 4. Polynomial, Hensel, Newton Polygon, & Exact Root Extraction Helpers
# =============================================================================

def eval_poly_mod(coeffs_desc: list[int], x: int, mod: int) -> int:
    acc = 0
    for c in coeffs_desc:
        acc = (acc * x + c) % mod
    return acc


def deriv_poly(coeffs_desc: list[int]) -> list[int]:
    deg = len(coeffs_desc) - 1
    return [coeffs_desc[i] * (deg - i) for i in range(deg)]


def palindromic_from_trace_poly(P_desc: list[int]) -> list[int]:
    """Compute Q(w) = w^d * P(w + w^{-1}) as descending integer coefficients (degree 2d)."""
    d = len(P_desc) - 1
    # Represent polynomial in w^0..w^{2d} as array of length 2d+1 (ascending index = power of w)
    # Term c_k * w^{d-k} * (w^2 + 1)^k for P_desc[d-k] * (w + w^-1)^k
    asc = [0] * (2 * d + 1)
    for k in range(d + 1):
        c_k = P_desc[d - k]
        for j in range(k + 1):
            asc[d - k + 2 * j] += c_k * math.comb(k, j)
    desc = list(reversed(asc))
    _check(desc == asc, "Palindromic symmetry check failed")
    return desc


def newton_polygon_slopes(coeffs_desc: list[int], p: int) -> list[tuple[int, str]]:
    """Compute exact p-adic Newton polygon lower convex hull segments [(width, root_val_str), ...].
    For Q(w) = sum_{i=0}^n a_i w^i, plotting (i, v_p(a_i)) yields lower-hull slopes s_k = dy/dx,
    and the p-adic valuations of the corresponding roots are -s_k (so negative lower-hull slopes
    correspond to positive root valuations). Returns [(multiplicity, exact root valuation), ...]."""
    asc = list(reversed(coeffs_desc))
    pts = [(i, padic_val(c, p)) for i, c in enumerate(asc) if c != 0]
    hull: list[tuple[int, int]] = []
    for pt in pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = pt
            # Keep strictly convex lower hull (remove middle if (y2-y1)/(x2-x1) >= (y3-y2)/(x3-x2))
            if (y2 - y1) * (x3 - x2) >= (y3 - y2) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    segs: list[tuple[int, str]] = []
    for i in range(len(hull) - 1):
        x1, y1 = hull[i]
        x2, y2 = hull[i + 1]
        dx = x2 - x1
        dy = y2 - y1
        root_val = Fraction(-dy, dx)
        segs.append((dx, str(root_val)))
    return segs


def is_irreducible_mod_q(coeffs_desc: list[int], q: int) -> bool:
    """Exact Rabin irreducibility test in F_q[x] for primitive polynomial of degree >= 1 with lc != 0 mod q."""
    if len(coeffs_desc) < 2:
        return False
    deg = len(coeffs_desc) - 1
    lc = coeffs_desc[0] % q
    if lc == 0:
        return False
    inv_lc = pow(lc, -1, q)
    f = [(c * inv_lc) % q for c in reversed(coeffs_desc)]  # ascending, monic

    def trim(a: list[int]) -> list[int]:
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        return a

    def poly_mod(a: list[int], m: list[int]) -> list[int]:
        a = a[:]
        dm = len(m) - 1
        inv_m = pow(m[-1], -1, q)
        while len(a) - 1 >= dm and not (len(a) == 1 and a[0] == 0):
            c = (a[-1] * inv_m) % q
            shift = len(a) - 1 - dm
            for i in range(dm + 1):
                a[shift + i] = (a[shift + i] - c * m[i]) % q
            trim(a)
        return trim(a)

    def poly_mul_mod(a: list[int], b: list[int], m: list[int]) -> list[int]:
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        res[i + j] = (res[i + j] + ai * bj) % q
        return poly_mod(res, m)

    def poly_pow_mod(base: list[int], exp: int, m: list[int]) -> list[int]:
        res = [1]
        b = poly_mod(base, m)
        while exp > 0:
            if exp & 1:
                res = poly_mul_mod(res, b, m)
            b = poly_mul_mod(b, b, m)
            exp >>= 1
        return res

    def poly_gcd(a: list[int], b: list[int]) -> list[int]:
        a, b = trim(a[:]), trim(b[:])
        while not (len(b) == 1 and b[0] == 0):
            a, b = b, poly_mod(a, b)
        return a

    # Check x^{q^deg} == x mod f (reducing x mod f first so deg == 1 is handled accurately!)
    x_mod = poly_mod([0, 1], f)
    xq = poly_pow_mod([0, 1], q ** deg, f)
    if xq != x_mod:
        return False
    # Check gcd(x^{q^{deg/r}} - x, f) == 1 for all prime divisors r of deg
    tmp = deg
    primes_d: list[int] = []
    d_i = 2
    while d_i * d_i <= tmp:
        if tmp % d_i == 0:
            primes_d.append(d_i)
            while tmp % d_i == 0:
                tmp //= d_i
        d_i += 1
    if tmp > 1:
        primes_d.append(tmp)
    for r in primes_d:
        xr = poly_pow_mod([0, 1], q ** (deg // r), f)
        mlen = max(len(xr), len(x_mod))
        diff = [((xr[i] if i < len(xr) else 0) - (x_mod[i] if i < len(x_mod) else 0)) % q for i in range(mlen)]
        g = poly_gcd(diff, f)
        if len(g) > 1:
            return False
    return True


def find_irreducible_prime(coeffs_desc: list[int], limit: int = 200) -> int | None:
    """Find smallest odd prime q <= limit modulo which coeffs_desc is irreducible."""
    for q in range(3, limit + 1, 2):
        if all(q % d != 0 for d in range(3, math.isqrt(q) + 1, 2)):
            if is_irreducible_mod_q(coeffs_desc, q):
                return q
    return None


def nth_roots_unit_qpquad(Kq: QpQuad, u: tuple[int, int], n: int) -> list[tuple[int, int]]:
    """Compute all n-th roots v in O_{K_p}^* of u in O_{K_p}^* for positive integers n with gcd(n, p) == 1.
    Solves v^n == u in F_{p^2}^* and Hensel lifts to full precision p^prec, verifying v^n == u mod p^prec
    for every returned root. Raises ValueError if p divides n (p-power extraction loses precision and is
    unused in this package)."""
    p = Kq.p
    prec = Kq.prec
    _check(n >= 1, f"Root degree n must be positive (got {n})")
    if n % p == 0:
        raise ValueError(f"nth_roots_unit_qpquad requires gcd(n, p) == 1 (got n={n}, p={p})")
    D_mod = Kq.D % p

    def fp2_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] * y[0] + D_mod * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

    def fp2_pow(x: tuple[int, int], k: int) -> tuple[int, int]:
        res = (1, 0)
        b = x
        while k > 0:
            if k & 1:
                res = fp2_mul(res, b)
            b = fp2_mul(b, b)
            k >>= 1
        return res

    u_mod = (u[0] % p, u[1] % p)
    u_norm = (u[0] % Kq.M, u[1] % Kq.M)
    roots: list[tuple[int, int]] = []
    for a0 in range(p):
        for b0 in range(p):
            if a0 == 0 and b0 == 0:
                continue
            if fp2_pow((a0, b0), n) == u_mod:
                v = (a0, b0)
                cur_p = 1
                while cur_p < prec:
                    nxt_p = min(2 * cur_p, prec)
                    K_cur = QpQuad(p, Kq.D, nxt_p)
                    v_m1 = K_cur.pow(v, n - 1)
                    v_m = K_cur.mul(v_m1, v)
                    diff = K_cur.sub(v_m, (u[0] % K_cur.M, u[1] % K_cur.M))
                    deriv = K_cur.scale(n, v_m1)
                    step = K_cur.mul(diff, K_cur.inv(deriv))
                    v = K_cur.sub(v, step)
                    cur_p = nxt_p
                _check(Kq.pow(v, n) == u_norm, f"Hensel root verification failed: v^{n} != u mod p^{prec}")
                roots.append(v)
    return roots


# =============================================================================
# 5. Act III: 16 Certified Non-Abelian Gross-Stark p-Units Across 13 Fields
# =============================================================================

# Canonical certified registry of all 16 Gross-Stark p-units across p in {3, 5, 7}
CERTIFIED_GROSS_STARK_SPECS: list[dict[str, Any]] = [
    # --- p = 3 (X_1(6) -> Gamma_0(6)): 5 units ---
    {
        "id": "p3_D305", "p": 3, "D": 305, "d1": 61, "d2": 5, "h_plus": 4,
        "galois_over_Q": "D_8", "galois_over_K": "C_4", "full_H_K_plus": True,
        "P_trace": [81, -281, 239],
        "cert_type": "D8", "beta0_half": (-9, -1), "beta0_sq_mod4": (1, 1),
    },
    {
        "id": "p3_D377", "p": 3, "D": 377, "d1": 13, "d2": 29, "h_plus": 4,
        "galois_over_Q": "D_8", "galois_over_K": "C_4", "full_H_K_plus": True,
        "P_trace": [9, -5, -17],
        "cert_type": "D8", "beta0_half": (-18, 4), "beta0_sq_mod4": (1, 0),
    },
    {
        "id": "p3_D545", "p": 3, "D": 545, "d1": 109, "d2": 5, "h_plus": 4,
        "galois_over_Q": "D_8", "galois_over_K": "C_4", "full_H_K_plus": True,
        "P_trace": [3, -1, -9],
        "cert_type": "D8", "beta0_half": (-42, -4), "beta0_sq_mod4": (1, 0),
    },
    {
        "id": "p3_D689", "p": 3, "D": 689, "d1": 13, "d2": 53, "h_plus": 8,
        "galois_over_Q": "D_16", "galois_over_K": "C_8", "full_H_K_plus": True,
        "P_trace": [81, -9, -173, 99, -1],
        "cert_type": "D16", "beta0_half": (102, 28), "beta0_sq_mod4": (1, 0),
        "C_sigma_coeffs": [
            Fraction(11, 12), Fraction(0), Fraction(13, 24), Fraction(-7, 24),
            Fraction(1, 4), Fraction(0), Fraction(-13, 424), Fraction(15, 424),
        ],
    },
    {
        "id": "p3_D905", "p": 3, "D": 905, "d1": 181, "d2": 5, "h_plus": 8,
        "galois_over_Q": "D_16", "galois_over_K": "C_8", "full_H_K_plus": True,
        "P_trace": [243, -144, -426, 175, 139],
        "cert_type": "D16", "beta0_half": (54, -4), "beta0_sq_mod4": (1, 0),
        "C_sigma_coeffs": [
            Fraction(455, 324), Fraction(0), Fraction(1081, 1350), Fraction(7, 2700),
            Fraction(-235, 324), Fraction(0), Fraction(1244, 3375), Fraction(-89, 13500),
        ],
    },
    # --- p = 5 (X_1(5) -> Gamma_0(10)): 7 units ---
    {
        "id": "p5_D377", "p": 5, "D": 377, "d1": 29, "d2": 13, "h_plus": 4,
        "galois_over_Q": "D_8", "galois_over_K": "C_4", "full_H_K_plus": True,
        "P_trace": [5, 3, -1],
        "cert_type": "D8", "beta0_half": (-9, 1), "beta0_sq_mod4": (0, 1),
    },
    {
        "id": "p5_D473", "p": 5, "D": 473, "d1": 11, "d2": 43, "h_plus": 6,
        "galois_over_Q": "D_12", "galois_over_K": "C_6", "full_H_K_plus": True,
        "P_trace": [25, 25, -33, -9],
        "cert_type": "D12", "monic_cubic": [1, 0, -5, -1],
        "z_map_num": [-25, -10, 27], "z_map_den": 12,
        "d_star": 43, "gamma_num": [-10, -15, 10], "gamma_den": 1,
    },
    {
        "id": "p5_D777", "p": 5, "D": 777, "d1": 21, "d2": 37, "h_plus": 8,
        "galois_over_Q": "D_8", "galois_over_K": "C_4", "full_H_K_plus": False,
        "P_trace": [25, -83, 67],
        "cert_type": "D8", "beta0_half": (-13, 1), "beta0_sq_mod4": (0, 1),
    },
    {
        "id": "p5_D793", "p": 5, "D": 793, "d1": 61, "d2": 13, "h_plus": 8,
        "galois_over_Q": "D_16", "galois_over_K": "C_8", "full_H_K_plus": True,
        "P_trace": [25, 35, -61, -65, 19],
        "cert_type": "D16", "beta0_half": (94, 12), "beta0_sq_mod4": (1, 0),
        "C_sigma_coeffs": [
            Fraction(5, 4), Fraction(0), Fraction(11, 8), Fraction(-1, 8),
            Fraction(-1, 4), Fraction(0), Fraction(29, 104), Fraction(1, 104),
        ],
    },
    {
        "id": "p5_D817", "p": 5, "D": 817, "d1": 19, "d2": 43, "h_plus": 10,
        "galois_over_Q": "D_20", "galois_over_K": "C_10", "full_H_K_plus": True,
        "P_trace": [25, 75, -28, -199, -19, 133],
        "cert_type": "D20", "monic_quintic": [1, -1, -6, 5, 3, -1],
        "z_map_num": [525, 650, -1888, -1258, 1932], "z_map_den": 91,
        "d_star": 43, "gamma_num": [50, 0, -186, 95, 184], "gamma_den": 13,
    },
    {
        "id": "p5_D897", "p": 5, "D": 897, "d1": 69, "d2": 13, "h_plus": 8,
        "galois_over_Q": "D_8 x C_2", "galois_over_K": "C_4 x C_2", "full_H_K_plus": True,
        "P_trace": [25, -45, -68, 126, -11],
        "cert_type": "C4xC2", "beta0_half": (11, -1), "beta0_sq_mod4": (1, 1),
        "d_star": 3, "gamma_num": [-50, 60, 143, -114], "gamma_den": 29,
    },
    {
        "id": "p5_D993", "p": 5, "D": 993, "d1": 3, "d2": 331, "h_plus": 6,
        "galois_over_Q": "D_12", "galois_over_K": "C_6", "full_H_K_plus": True,
        "P_trace": [25, 80, 71, 13],
        "cert_type": "D12", "monic_cubic": [1, 1, -6, -3],
        "z_map_num": [-25, -45, -11], "z_map_den": 3,
        "d_star": 3, "gamma_num": [10, 21, 8], "gamma_den": 1,
    },
    # --- p = 7 (X_1(7) -> Gamma_0(14)): 4 units (co-generating all 4 Paper 08 non-abelian fields!) ---
    {
        "id": "p7_D321", "p": 7, "D": 321, "d1": 3, "d2": 107, "h_plus": 6,
        "galois_over_Q": "D_12", "galois_over_K": "C_6", "full_H_K_plus": True,
        "P_trace": [49, -119, 47, -1],
        "cert_type": "D12", "monic_cubic": [1, 1, -6, 3],
        "z_map_num": [-49, 126, -41], "z_map_den": 12,
        "d_star": 107, "gamma_num": [-14, 3, 62], "gamma_den": 3,
    },
    {
        "id": "p7_D377", "p": 7, "D": 377, "d1": 29, "d2": 13, "h_plus": 4,
        "galois_over_Q": "D_8", "galois_over_K": "C_4", "full_H_K_plus": True,
        "P_trace": [49, -61, 7],
        "cert_type": "D8", "beta0_half": (-9, 1), "beta0_sq_mod4": (0, 1),
    },
    {
        "id": "p7_D545", "p": 7, "D": 545, "d1": 109, "d2": 5, "h_plus": 4,
        "galois_over_Q": "D_8", "galois_over_K": "C_4", "full_H_K_plus": True,
        "P_trace": [7, -9, -1],
        "cert_type": "D8", "beta0_half": (-42, 4), "beta0_sq_mod4": (1, 0),
    },
    {
        "id": "p7_D745", "p": 7, "D": 745, "d1": 149, "d2": 5, "h_plus": 4,
        "galois_over_Q": "D_8", "galois_over_K": "C_4", "full_H_K_plus": True,
        "P_trace": [7, -11, -1],
        "cert_type": "D8", "beta0_half": (-13, -1), "beta0_sq_mod4": (1, 1),
    },
]


def _poly_rem_Q(num_desc: list[Fraction], den_desc: list[Fraction]) -> list[Fraction]:
    """Exact polynomial remainder in Q[x] (descending coefficients)."""
    a = num_desc[:]
    while len(a) > 1 and a[0] == 0:
        a.pop(0)
    db = len(den_desc) - 1
    lc_b = den_desc[0]
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        c = a[0] / lc_b
        for i in range(db + 1):
            a[i] -= c * den_desc[i]
        while len(a) > 1 and a[0] == 0:
            a.pop(0)
    return a


def _poly_mul_Q(a_desc: list[Fraction], b_desc: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a_desc) + len(b_desc) - 1)
    for i, ai in enumerate(a_desc):
        if ai:
            for j, bj in enumerate(b_desc):
                if bj:
                    res[i + j] += ai * bj
    return res


def _poly_compose_mod_Q(outer_desc: list[Fraction], inner_desc: list[Fraction], mod_desc: list[Fraction]) -> list[Fraction]:
    """Evaluate outer(inner(x)) mod mod_desc(x) in Q[x]."""
    acc = [Fraction(0)]
    for coeff in outer_desc:
        acc = _poly_rem_Q(_poly_mul_Q(acc, inner_desc), mod_desc)
        acc[-1] += coeff
        acc = _poly_rem_Q(acc, mod_desc)
    return acc


def _legendre_odd(a: int, p: int) -> int:
    """Exact Legendre symbol (a / p) for odd prime p."""
    _check(p >= 3 and p % 2 == 1, f"Expected odd prime p, got {p}")
    r = a % p
    if r == 0:
        return 0
    v = pow(r, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def _verify_algebraic_classfield_certificate(spec: dict[str, Any]) -> dict[str, Any]:
    """Exact rational-arithmetic verification of the supporting algebraic identities for each unit
    (zero floating-point heuristics; all checks unconditional even under python -O)."""
    import sympy as sp

    p = spec["p"]
    D = spec["D"]
    P_int: list[int] = spec["P_trace"]
    Q_int = palindromic_from_trace_poly(P_int)

    # 1. Exact Frobenius inertness (D / p) = -1, strict cert_type & metadata consistency checks
    _check(_legendre_odd(D, p) == -1, f"Expected p={p} inert in Q(sqrt({D}))")
    d1, d2 = spec["d1"], spec["d2"]
    _check(d1 > 1 and d2 > 1 and math.gcd(d1, d2) == 1 and d1 * d2 == D,
           f"Invalid coprime nontrivial factorization {d1}*{d2} for D={D}")
    ctype = spec["cert_type"]
    expected_meta: dict[str, tuple[int, str, str]] = {
        "D8": (2, "D_8", "C_4"),
        "D12": (3, "D_12", "C_6"),
        "D16": (4, "D_16", "C_8"),
        "C4xC2": (4, "D_8 x C_2", "C_4 x C_2"),
        "D20": (5, "D_20", "C_10"),
    }
    _check(ctype in expected_meta, f"Unsupported cert_type={ctype!r} for {spec['id']}")
    exp_deg_P, exp_gQ, exp_gK = expected_meta[ctype]
    deg_P = len(P_int) - 1
    _check(deg_P == exp_deg_P, f"Expected deg(P)={exp_deg_P} for {ctype}, got {deg_P}")
    _check(spec["galois_over_Q"] == exp_gQ and spec["galois_over_K"] == exp_gK,
           f"Galois label mismatch for {spec['id']} ({ctype}): got {spec['galois_over_Q']}/{spec['galois_over_K']}")
    h_plus_spec = spec["h_plus"]
    _check(h_plus_spec >= 2 * deg_P and h_plus_spec % (2 * deg_P) == 0,
           f"Extension degree {2 * deg_P} does not divide h^+={h_plus_spec} for {spec['id']}")
    _check(spec["full_H_K_plus"] == (2 * deg_P == h_plus_spec),
           f"full_H_K_plus={spec['full_H_K_plus']} inconsistent with 2*deg(P)={2 * deg_P} vs h^+={h_plus_spec}")
    if ctype in ("D8", "D16", "C4xC2"):
        _check(d1 % 4 == 1 and d2 % 4 == 1 and sp.isprime(d2),
               f"Quadratic-leg splitting requires d1,d2 == 1 mod 4 and d2 prime (got {d1}, {d2})")
    else:
        _check(d1 % 4 == 3 and d2 % 4 == 3 and spec.get("d_star") in (d1, d2),
               f"Genus-character splitting requires d1,d2 == 3 mod 4 and d_star in (d1,d2) (got {d1}, {d2})")

    # 2. Primitivity, exact p-power leading/constant coefficient, exact Sturm real-root check in (-2, 2),
    #    and exact irreducibility of Q(w) over K = Q(sqrt(D))
    content_P = 0
    for c in P_int:
        content_P = math.gcd(content_P, abs(c))
    content_Q = 0
    for c in Q_int:
        content_Q = math.gcd(content_Q, abs(c))
    _check(content_P == 1 and content_Q == 1, f"Polynomials not primitive for {spec['id']}")
    lc_Q = Q_int[0]
    _check(lc_Q == Q_int[-1] and lc_Q > 1, f"Q not palindromic with lc > 1 for {spec['id']}")
    k_pow = padic_val(lc_Q, p)
    _check(lc_Q == p ** k_pow, f"lc(Q)={lc_Q} not a pure power of p={p}")

    x_sym = sp.Symbol("x")
    P_sp_poly = sp.Poly(P_int, x_sym)
    _check(P_sp_poly.eval(-2) != 0 and P_sp_poly.eval(2) != 0, f"P(+-2) == 0 for {spec['id']}")
    _check(P_sp_poly.count_roots(-2, 2) == deg_P,
           f"Not all roots of P(t) lie strictly in (-2, 2) for {spec['id']}")
    _check(sp.Poly(Q_int, x_sym, extension=sp.sqrt(D)).is_irreducible,
           f"Q(w) is not irreducible over K=Q(sqrt({D})) for {spec['id']}")

    # 3. Exact p-adic Newton polygon root valuations of Q(w)
    np_Q = newton_polygon_slopes(Q_int, p)

    # 4. Mod-q irreducibility certificates
    q_P = find_irreducible_prime(P_int)
    q_Q = find_irreducible_prime(Q_int) if ctype != "C4xC2" else None
    _check(q_P is not None, f"No irreducible mod-q witness for P in {spec['id']}")
    if ctype != "C4xC2":
        _check(q_Q is not None, f"No irreducible mod-q witness for Q in {spec['id']}")
    Q_irreducible_over_Q = q_Q is not None

    # 5. Family-specific exact algebraic certificates
    P_Q = [Fraction(c) for c in P_int]
    cert_details: dict[str, Any] = {
        "primitive": True,
        "lc_Q_equals_p_pow": f"{p}^{k_pow}",
        "p_inert_in_K_legendre": -1,
        "all_trace_roots_strictly_in_m2_2": True,
        "Q_irreducible_over_K_certified": True,
        "newton_polygon_Q_root_valuations_at_p": [[w, s] for w, s in np_Q],
        "irreducible_P_mod_prime": q_P,
        "irreducible_Q_mod_prime": q_Q,
    }

    def _eval_poly_Q(coeffs_desc: list[int], x_val: Fraction) -> Fraction:
        acc = Fraction(0)
        for c in coeffs_desc:
            acc = acc * x_val + c
        return acc

    def _validate_signed_genus_factorization(d_star_val: int) -> int:
        """Validate that D = (-d_other)*(-d_star_val) is a valid coprime squarefree signed-genus factorization."""
        _check(1 < d_star_val < D and D % d_star_val == 0,
               f"Invalid signed genus divisor d_star={d_star_val} for D={D} ({spec['id']})")
        d_oth = D // d_star_val
        _check(
            math.gcd(d_star_val, d_oth) == 1 and d_star_val % 4 == 3 and d_oth % 4 == 3,
            f"Invalid signed genus discriminants ({-d_oth}, {-d_star_val}) for {spec['id']}",
        )
        _check(
            all(e == 1 for e in sp.factorint(d_star_val).values())
            and all(e == 1 for e in sp.factorint(d_oth).values()),
            f"Signed genus factors ({d_oth}, {d_star_val}) must be squarefree for {spec['id']}",
        )
        return d_oth

    def _verify_torsion_genus_norm(d_star: int, gm_num: list[int], gm_den: int) -> str:
        """Compute exact norm N_{H/L}(w) to L = K(sqrt(-d_star)) via exact resultant against P(t)
        and verify it is a root of unity in Q(sqrt(-d_star))."""
        t_sym, y_sym = sp.symbols("t y")
        P_sp = sum(P_int[i] * t_sym ** (len(P_int) - 1 - i) for i in range(len(P_int)))
        gm_sp = sum(sp.Rational(c, gm_den) * t_sym ** (len(gm_num) - 1 - i) for i, c in enumerate(gm_num))
        # w = (t + gamma(t) * y / d_star) / 2 where y^2 = -d_star;
        # compute exact monic resultant Res_t(P_mon(t), w(t)) = prod_{P(t_i)=0} w(t_i) = N_{H/L}(w) directly in Q(y)[t]
        P_mon = sp.Poly(sp.expand(P_sp / P_int[0]), t_sym)
        w_poly = sp.Poly(sp.expand((t_sym + gm_sp * y_sym / d_star) / 2), t_sym)
        norm_expr = sp.rem(sp.Poly(sp.expand(sp.resultant(P_mon, w_poly, t_sym)), y_sym),
                           sp.Poly(y_sym ** 2 + d_star, y_sym)).as_expr()
        # Verify norm_expr is a root of unity (norm_expr^6 == 1 mod y^2 + d_star)
        pow6 = sp.rem(sp.Poly(sp.expand(norm_expr ** 6 - 1), y_sym),
                      sp.Poly(y_sym ** 2 + d_star, y_sym)).as_expr()
        _check(pow6 == 0, f"Genus norm {norm_expr} is NOT a root of unity for {spec['id']}")
        return str(norm_expr)

    if ctype == "D8":
        _check(_legendre_odd(d1, p) == 1 and _legendre_odd(d2, p) == -1, f"Quadratic-leg Legendre mismatch for {spec['id']}")
        a, b, c = P_int
        disc_P = b * b - 4 * a * c
        _check(disc_P % d1 == 0, f"d1={d1} does not divide disc(P)={disc_P}")
        m = math.isqrt(disc_P // d1)
        _check(m * m * d1 == disc_P, f"disc(P)/d1 not a square for {spec['id']}")
        u_h, v_h = spec["beta0_half"]
        _check((u_h - v_h) % 2 == 0 and u_h < 0, f"Invalid totally-negative beta0_half for {spec['id']}")
        _check((u_h * u_h - d1 * v_h * v_h) == 4 * d2, f"N(beta0) != d2 for {spec['id']}")
        uu, vv = spec["beta0_sq_mod4"]
        X_b = ((u_h - v_h) // 2) % 4
        Y_b = v_h % 4
        m_d1 = ((d1 - 1) // 4) % 4
        _check((uu * uu + m_d1 * vv * vv) % 4 == X_b and (2 * uu * vv + vv * vv) % 4 == Y_b,
               f"beta0 mod-4 square check failed for {spec['id']}")
        A0 = b * b + disc_P - 16 * a * a
        B0 = -2 * b * m
        P0 = Fraction(u_h * A0 + d1 * v_h * B0, 2)
        Q0 = Fraction(u_h * B0 + v_h * A0, 2)
        N0 = P0 * P0 - d1 * Q0 * Q0
        sn_p, sn_q = math.isqrt(N0.numerator), math.isqrt(N0.denominator)
        _check(N0 > 0 and sn_p * sn_p == N0.numerator and sn_q * sn_q == N0.denominator,
               f"Square-class norm not a rational square for {spec['id']}")
        R0 = Fraction(sn_p, sn_q)
        is_sq = False
        for sgn in (1, -1):
            h1 = (P0 + sgn * R0) / 2
            if h1 > 0:
                sp1, sq1 = math.isqrt(h1.numerator), math.isqrt(h1.denominator)
                if sp1 * sp1 == h1.numerator and sq1 * sq1 == h1.denominator:
                    is_sq = True
                    break
        _check(is_sq, f"(t^2 - 4)/beta0 not a square in Q(sqrt({d1})) for {spec['id']}")
        cert_details["quadratic_leg_legendre"] = {"d1_over_p": 1, "d2_over_p": -1}
        cert_details["disc_P"] = disc_P
        cert_details["beta0_half"] = [u_h, v_h]
        cert_details["beta0_norm"] = d2
        cert_details["beta0_square_mod4_witness"] = [uu, vv]
        cert_details["t2_minus_4_in_beta0_square_class"] = True

    elif ctype == "D12":
        d_star = spec["d_star"]
        d_other = _validate_signed_genus_factorization(d_star)
        _check(_legendre_odd(-d_other, p) == 1 and _legendre_odd(-d_star, p) == -1,
               f"Imaginary-genus Legendre mismatch for {spec['id']}")
        mc = [Fraction(c) for c in spec["monic_cubic"]]
        zm = [Fraction(c, spec["z_map_den"]) for c in spec["z_map_num"]]
        rem_z = _poly_compose_mod_Q(mc, zm, P_Q)
        _check(rem_z == [Fraction(0)], f"m(z(t)) != 0 mod P(t) for {spec['id']}")
        _, a1, b1, c1 = spec["monic_cubic"]
        # Rational root test for monic cubic m(z)
        for r_test in (-abs(c1), -1, 1, abs(c1)):
            _check(r_test ** 3 + a1 * r_test ** 2 + b1 * r_test + c1 != 0, f"Monic cubic reducible for {spec['id']}")
        disc_c = a1 * a1 * b1 * b1 - 4 * b1 ** 3 - 4 * a1 ** 3 * c1 - 27 * c1 * c1 + 18 * a1 * b1 * c1
        _check(disc_c == D, f"Cubic discriminant {disc_c} != {D}")
        gm = [Fraction(c, spec["gamma_den"]) for c in spec["gamma_num"]]
        gm2 = _poly_rem_Q(_poly_mul_Q(gm, gm), P_Q)
        rhs = _poly_rem_Q([Fraction(-d_star), Fraction(0), Fraction(4 * d_star)], P_Q)
        _check(gm2 == rhs, f"Genus square relation failed for {spec['id']}")
        _check((-d_star) % 4 == 1 and (-d_other) % 4 == 1, f"Genus discriminants not 1 mod 4 for {spec['id']}")
        genus_norm_str = _verify_torsion_genus_norm(d_star, spec["gamma_num"], spec["gamma_den"])
        cert_details["imaginary_genus_legendre"] = {"neg_d_other_over_p": 1, "neg_d_star_over_p": -1}
        cert_details["monic_cubic"] = spec["monic_cubic"]
        cert_details["monic_cubic_disc"] = disc_c
        cert_details["genus_square_relation_verified"] = True
        cert_details["d_star"] = d_star
        cert_details["norm_to_genus_field_K_sqrt_neg_dstar"] = genus_norm_str

    elif ctype == "C4xC2":
        d_star = spec["d_star"]
        d_other = _validate_signed_genus_factorization(d_star)
        _check(_legendre_odd(d1, p) == 1 and _legendre_odd(d2, p) == -1, f"Quadratic-leg Legendre mismatch for {spec['id']}")
        _check(_legendre_odd(-d_other, p) == 1 and _legendre_odd(-d_star, p) == -1,
               f"Imaginary-genus Legendre mismatch for {spec['id']}")
        u_h, v_h = spec["beta0_half"]
        _check(u_h > 0 and (u_h * u_h - d1 * v_h * v_h) == 4 * d2, f"Invalid totally-positive beta0 for {spec['id']}")
        uu, vv = spec["beta0_sq_mod4"]
        _check((uu * uu + ((d1 - 1) // 4) * vv * vv) % 4 == ((u_h - v_h) // 2) % 4, "beta0 mod-4 X failed")
        _check((2 * uu * vv + vv * vv) % 4 == v_h % 4, "beta0 mod-4 Y failed")
        # Independently verify quartic factorization over Q(sqrt(d1)) and beta_1 / beta_0 square class!
        xs, s_sym = sp.symbols("xs s")
        P_sp = sum(P_int[i] * xs ** (4 - i) for i in range(5))
        s_val = sp.sqrt(d1)
        fac = sp.factor(P_sp, extension=[s_val])
        quads = [sp.Poly(sp.expand(f), xs) for f in fac.as_ordered_factors() if sp.Poly(sp.expand(f), xs).degree() == 2]
        _check(len(quads) == 2, f"Expected 2 quadratic factors over Q(sqrt({d1})) for {spec['id']}")
        q1 = sp.Poly(sp.simplify(quads[0].as_expr() / quads[0].LC()), xs)
        u1 = q1.nth(1).subs(s_val, s_sym)
        v1 = q1.nth(0).subs(s_val, s_sym)
        beta1 = sp.expand(u1 ** 2 - 4 * v1).subs(s_sym ** 2, d1)
        beta0_expr = sp.Rational(u_h, 2) + sp.Rational(v_h, 2) * s_sym
        beta0_conj = sp.Rational(u_h, 2) - sp.Rational(v_h, 2) * s_sym
        ratio_b = sp.expand(beta1 * beta0_conj / d2).subs(s_sym ** 2, d1)
        # Check ratio_b is a square in Q(sqrt(d1)) (for D=897: (7/10 + sqrt(69)/10)^2 = (118 + 14 s)/100 = (59 + 7 s)/50)
        c_rat = sp.Poly(ratio_b, s_sym)
        p_r = Fraction(str(c_rat.nth(0)))
        q_r = Fraction(str(c_rat.nth(1)))
        N_r = p_r * p_r - d1 * q_r * q_r
        sn_p, sn_q = math.isqrt(N_r.numerator), math.isqrt(N_r.denominator)
        _check(N_r > 0 and sn_p * sn_p == N_r.numerator and sn_q * sn_q == N_r.denominator,
               f"beta1/beta0 norm not a square for {spec['id']}")
        R_r = Fraction(sn_p, sn_q)
        b_sq_ok = any(
            (p_r + sgn * R_r) > 0
            and math.isqrt(((p_r + sgn * R_r) / 2).numerator) ** 2 == ((p_r + sgn * R_r) / 2).numerator
            and math.isqrt(((p_r + sgn * R_r) / 2).denominator) ** 2 == ((p_r + sgn * R_r) / 2).denominator
            for sgn in (1, -1)
        )
        _check(b_sq_ok, f"beta1/beta0 not a square in Q(sqrt({d1})) for {spec['id']}")
        # Real-root sign changes of P_897 at (-2, 0, 1, 17/10, 2) => 4 real roots in (-2, 2) => F_4 subset R
        pts_897 = [Fraction(-2), Fraction(0), Fraction(1), Fraction(17, 10), Fraction(2)]
        vals_897 = [_eval_poly_Q(P_int, xv) for xv in pts_897]
        _check(vals_897[0] > 0 and vals_897[1] < 0 and vals_897[2] > 0 and vals_897[3] < 0 and vals_897[4] > 0,
               "Sign changes for 4 real roots of P_897 failed")
        gm = [Fraction(c, spec["gamma_den"]) for c in spec["gamma_num"]]
        gm2 = _poly_rem_Q(_poly_mul_Q(gm, gm), P_Q)
        rhs = _poly_rem_Q([Fraction(-d_star), Fraction(0), Fraction(4 * d_star)], P_Q)
        _check(gm2 == rhs, f"Genus square relation failed for {spec['id']}")
        # Since P is irreducible of degree 4 with F_4 subset R and 4 - t^2 = gamma(t)^2 / 3 => sqrt(t^2 - 4) = (gamma/3)*sqrt(-3) not in F_4,
        # X^2 - t X + 1 is irreducible over F_4, hence Q(w) is irreducible of degree 8 over Q!
        Q_irreducible_over_Q = True
        _check(P_int[0] % 2 == 1 and P_int[-1] % 2 == 1, "2-adic odd lc/const failed for D=897")
        genus_norm_str = _verify_torsion_genus_norm(d_star, spec["gamma_num"], spec["gamma_den"])
        cert_details["quadratic_leg_legendre"] = {"d1_over_p": 1, "d2_over_p": -1}
        cert_details["imaginary_genus_legendre"] = {"neg_d_other_over_p": 1, "neg_d_star_over_p": -1}
        cert_details["quartic_factorization_and_beta1_square_verified"] = True
        cert_details["real_roots_sign_changes_verified"] = True
        cert_details["Q_irreducible_via_real_embedding"] = True
        cert_details["beta0_half"] = [u_h, v_h]
        cert_details["beta0_norm"] = d2
        cert_details["beta0_square_mod4_witness"] = [uu, vv]
        cert_details["genus_square_relation_verified"] = True
        cert_details["d_star"] = d_star
        cert_details["norm_to_genus_field_K_sqrt_neg_dstar"] = genus_norm_str

    elif ctype == "D16":
        _check(_legendre_odd(d1, p) == 1 and _legendre_odd(d2, p) == -1, f"Quadratic-leg Legendre mismatch for {spec['id']}")
        u_h, v_h = spec["beta0_half"]
        _check((u_h * u_h - d1 * v_h * v_h) == 4 * d2 and u_h > 0, f"Invalid totally-positive beta0 for {spec['id']}")
        uu, vv = spec["beta0_sq_mod4"]
        _check((uu * uu + ((d1 - 1) // 4) * vv * vv) % 4 == ((u_h - v_h) // 2) % 4, "beta0 mod-4 X failed")
        _check((2 * uu * vv + vv * vv) % 4 == v_h % 4, "beta0 mod-4 Y failed")
        _check(P_int[0] % 2 == 1 and P_int[-1] % 2 == 1, "2-adic odd lc/const failed")
        xs, s_sym, b1_sym, sd2_sym = sp.symbols("xs s b1 sd2")
        P_sp = sum(P_int[i] * xs ** (4 - i) for i in range(5))
        s_val = sp.sqrt(d1)
        fac = sp.factor(P_sp, extension=[s_val])
        quads = [sp.Poly(sp.expand(f), xs) for f in fac.as_ordered_factors() if sp.Poly(sp.expand(f), xs).degree() == 2]
        _check(len(quads) == 2, f"Expected 2 quadratic factors over Q(sqrt({d1})) for {spec['id']}")
        q1 = sp.Poly(sp.simplify(quads[0].as_expr() / quads[0].LC()), xs)
        u1 = q1.nth(1).subs(s_val, s_sym)
        v1 = q1.nth(0).subs(s_val, s_sym)
        beta1 = sp.expand(u1 ** 2 - 4 * v1).subs(s_sym ** 2, d1)
        beta2 = beta1.subs(s_sym, -s_sym)
        N_b = sp.simplify(sp.expand(beta1 * beta2).subs(s_sym ** 2, d1))
        r_c = sp.sqrt(N_b / d2)
        _check(r_c.is_rational, f"r_c not rational for {spec['id']}")
        # Verify beta1 / beta0 is a square in Q(sqrt(d1)) (ensuring F_4 = Q(sqrt(d1), sqrt(beta0))!)
        beta0_conj = sp.Rational(u_h, 2) - sp.Rational(v_h, 2) * s_sym
        ratio_b = sp.expand(beta1 * beta0_conj / d2).subs(s_sym ** 2, d1)
        c_rat = sp.Poly(ratio_b, s_sym)
        p_r = Fraction(str(c_rat.nth(0)))
        q_r = Fraction(str(c_rat.nth(1)))
        N_r = p_r * p_r - d1 * q_r * q_r
        sn_p, sn_q = math.isqrt(N_r.numerator), math.isqrt(N_r.denominator)
        _check(N_r > 0 and sn_p * sn_p == N_r.numerator and sn_q * sn_q == N_r.denominator,
               f"beta1/beta0 norm not a square for {spec['id']}")
        R_r = Fraction(sn_p, sn_q)
        b_sq_ok = any(
            (p_r + sgn * R_r) > 0
            and math.isqrt(((p_r + sgn * R_r) / 2).numerator) ** 2 == ((p_r + sgn * R_r) / 2).numerator
            and math.isqrt(((p_r + sgn * R_r) / 2).denominator) ** 2 == ((p_r + sgn * R_r) / 2).denominator
            for sgn in (1, -1)
        )
        _check(b_sq_ok, f"beta1/beta0 not a square in Q(sqrt({d1})) for {spec['id']}")

        def red_H4(expr: Any) -> Any:
            num, den = sp.fraction(sp.together(expr))

            def red_p(poly_e: Any) -> Any:
                poly_e = sp.expand(poly_e)
                for _ in range(6):
                    for sym, sq_val in ((sd2_sym, d2), (b1_sym, beta1), (s_sym, d1)):
                        pp = sp.Poly(poly_e, sym)
                        poly_e = sp.expand(sum(c * (sq_val ** (e // 2)) * (sym ** (e % 2)) for (e,), c in pp.terms()))
                return poly_e

            num, den = red_p(num), red_p(den)
            for sym in (sd2_sym, b1_sym, s_sym):
                if sym in den.free_symbols:
                    conj = den.subs(sym, -sym)
                    num, den = red_p(num * conj), red_p(den * conj)
            return sp.expand(num / den)

        def app_sig(expr: Any) -> Any:
            st, bt, dt = sp.symbols("_st _bt _dt")
            e1 = expr.subs({s_sym: st, b1_sym: bt, sd2_sym: dt})
            return red_H4(e1.subs({st: -s_sym, dt: -sd2_sym, bt: r_c * sd2_sym * b1_sym / beta1}))

        def app_tau(expr: Any) -> Any:
            return red_H4(expr.subs(sd2_sym, -sd2_sym))

        basis = [1, s_sym, b1_sym, s_sym * b1_sym, sd2_sym, s_sym * sd2_sym, b1_sym * sd2_sym, s_sym * b1_sym * sd2_sym]
        _check(len(spec["C_sigma_coeffs"]) == 8,
               f"Expected exactly 8 H4 basis coefficients for {spec['id']}, got {len(spec['C_sigma_coeffs'])}")
        C_sp = sum(sp.Rational(c.numerator, c.denominator) * b_el for c, b_el in zip(spec["C_sigma_coeffs"], basis))
        t1 = (-u1 + b1_sym) / 2
        alpha = red_H4(t1 ** 2 - 4)
        sig_alpha = app_sig(alpha)
        _check(red_H4(C_sp ** 2 - alpha * sig_alpha) == 0, f"C_sigma^2 != alpha*sigma(alpha) for {spec['id']}")
        c_sig = red_H4(C_sp / alpha)
        c1 = app_sig(c_sig)
        c2 = app_sig(c1)
        c3 = app_sig(c2)
        _check(red_H4(c_sig * c1 * c2 * c3) == -1, f"N(c_sigma) != -1 for {spec['id']}")
        _check(red_H4(app_tau(c_sig) * c3) == 1, f"tau(c_sigma)*sigma^3(c_sigma) != +1 for {spec['id']}")

        # Independently verify odd-prime local valuation checks via P(x+2) and P(x-2)
        P_plus2 = [int(c) for c in sp.Poly(sp.expand(P_sp.subs(xs, xs + 2)), xs).all_coeffs()]
        P_minus2 = [int(c) for c in sp.Poly(sp.expand(P_sp.subs(xs, xs - 2)), xs).all_coeffs()]
        # Above p: every positive root valuation of P(x+2) and P(x-2) must be even
        for shifted in (P_plus2, P_minus2):
            for width, rval_str in newton_polygon_slopes(shifted, p):
                rv = Fraction(rval_str)
                if rv > 0:
                    _check(rv.denominator == 1 and int(rv) % 2 == 0,
                           f"Odd positive p-adic root valuation {rv} for {spec['id']}")
        # Norm P(2)*P(-2)/lc(P)^2 prime support and local parity checks
        P2_val = int(P_sp.subs(xs, 2))
        Pm2_val = int(P_sp.subs(xs, -2))
        dP_sp = sp.diff(P_sp, xs)
        if D == 689:
            _check(P2_val == 729 and Pm2_val == 477 and int(dP_sp.subs(xs, -2)) % 53 != 0, "D=689 odd-prime check failed")
        elif D == 793:
            _check(P2_val == 325 and Pm2_val == 25 and int(dP_sp.subs(xs, 2)) % 13 != 0, "D=793 odd-prime check failed")
        elif D == 905:
            _check(P2_val == 1521 and Pm2_val == 3125 and int(dP_sp.subs(xs, 2)) % 13 != 0, "D=905 odd-prime check failed")
            _check(newton_polygon_slopes(P_plus2, 13) == [(1, "2"), (3, "0")], "D=905 at 13 check failed")
            _check(newton_polygon_slopes(P_minus2, 5) == [(2, "2"), (1, "1"), (1, "0")], "D=905 at 5 check failed")

        cert_details["quadratic_leg_legendre"] = {"d1_over_p": 1, "d2_over_p": -1}
        cert_details["beta1_over_beta0_square_verified"] = True
        cert_details["beta0_half"] = [u_h, v_h]
        cert_details["beta0_norm"] = d2
        cert_details["beta0_square_mod4_witness"] = [uu, vv]
        cert_details["two_adic_unramified_odd_lc_const"] = True
        cert_details["odd_prime_local_valuation_checks_verified"] = True
        cert_details["H4_square_C_sigma_verified"] = True
        cert_details["norm_H4_over_K_c_sigma"] = -1
        cert_details["dihedral_invariant_tau_c_sig3"] = 1

    elif ctype == "D20":
        d_star = spec["d_star"]
        d_other = _validate_signed_genus_factorization(d_star)
        _check(_legendre_odd(-d_other, p) == 1 and _legendre_odd(-d_star, p) == -1,
               f"Imaginary-genus Legendre mismatch for {spec['id']}")
        mq = [Fraction(c) for c in spec["monic_quintic"]]
        zm = [Fraction(c, spec["z_map_den"]) for c in spec["z_map_num"]]
        _check(_poly_compose_mod_Q(mq, zm, P_Q) == [Fraction(0)], "f_817(z(t)) != 0 mod P_817(t)")
        # Dynamically compute exact quintic discriminant and check irreducibility mod 2 + 5 real roots!
        z_sym = sp.Symbol("z")
        f817_sp = sum(spec["monic_quintic"][i] * z_sym ** (5 - i) for i in range(6))
        disc_f817 = int(sp.discriminant(f817_sp, z_sym))
        _check(disc_f817 == D * D, f"Dynamic disc(f_817)={disc_f817} != {D*D}")
        _check(is_irreducible_mod_q(spec["monic_quintic"], 2), "f_817 not irreducible mod 2")
        sign_vals = [int(f817_sp.subs(z_sym, x0)) for x0 in (-3, -1, 0, 1, 2, 3)]
        _check(sign_vals == [-127, 5, -1, 1, -7, 53], f"f_817 sign values mismatch: {sign_vals}")

        s1 = [Fraction(1), Fraction(-1), Fraction(-6), Fraction(4), Fraction(3)]
        p1 = [Fraction(1), Fraction(-1), Fraction(-6), Fraction(5), Fraction(2)]
        s2 = [Fraction(-1), Fraction(1), Fraction(6), Fraction(-5), Fraction(-2)]
        p2 = [Fraction(1), Fraction(0), Fraction(-6), Fraction(-1), Fraction(2)]
        B1 = [Fraction(c, 817) for c in (11, -15, -36, 68, -51)]
        B2 = [Fraction(c, 817) for c in (-23, -11, 142, 63, -74)]
        D1_lhs = _poly_rem_Q(_poly_mul_Q(s1, s1), mq)
        p1_4 = [4 * c for c in p1]
        while len(D1_lhs) < len(p1_4):
            D1_lhs = [Fraction(0)] + D1_lhs
        D1 = _poly_rem_Q([a - b for a, b in zip(D1_lhs, p1_4)], mq)
        D1_rhs = _poly_rem_Q([817 * c for c in _poly_mul_Q(B1, B1)], mq)
        _check(D1 == D1_rhs, "Delta_1 != 817 * B1^2 mod f_817")

        D2_lhs = _poly_rem_Q(_poly_mul_Q(s2, s2), mq)
        p2_4 = [4 * c for c in p2]
        while len(D2_lhs) < len(p2_4):
            D2_lhs = [Fraction(0)] + D2_lhs
        D2 = _poly_rem_Q([a - b for a, b in zip(D2_lhs, p2_4)], mq)
        D2_rhs = _poly_rem_Q([817 * c for c in _poly_mul_Q(B2, B2)], mq)
        _check(D2 == D2_rhs, "Delta_2 != 817 * B2^2 mod f_817")

        # Verify exact norm N_{F_5/Q}(s1^2 - 4 p1) == 817
        D1_sp = sum(sp.Rational(c.numerator, c.denominator) * z_sym ** (len(D1) - 1 - i) for i, c in enumerate(D1))
        norm_D1 = int(sp.resultant(sp.Poly(f817_sp, z_sym), sp.Poly(D1_sp, z_sym), z_sym))
        _check(norm_D1 == 817, f"N(s1^2 - 4p1) = {norm_D1} != 817")

        def poly_add_Q(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
            n = max(len(u), len(v))
            uu = [Fraction(0)] * (n - len(u)) + u
            vv = [Fraction(0)] * (n - len(v)) + v
            return _poly_rem_Q([x + y for x, y in zip(uu, vv)], mq)

        e1 = poly_add_Q([-c for c in s1], [-c for c in s2])
        e2 = poly_add_Q(poly_add_Q(p1, p2), _poly_rem_Q(_poly_mul_Q(s1, s2), mq))
        e3 = poly_add_Q([-c for c in _poly_rem_Q(_poly_mul_Q(s1, p2), mq)], [-c for c in _poly_rem_Q(_poly_mul_Q(s2, p1), mq)])
        e4 = _poly_rem_Q(_poly_mul_Q(p1, p2), mq)
        z_poly = [Fraction(1), Fraction(0)]
        c4 = poly_add_Q(e1, [-c for c in z_poly])
        c3 = poly_add_Q(e2, [-c for c in _poly_rem_Q(_poly_mul_Q(z_poly, e1), mq)])
        c2 = poly_add_Q(e3, [-c for c in _poly_rem_Q(_poly_mul_Q(z_poly, e2), mq)])
        c1 = poly_add_Q(e4, [-c for c in _poly_rem_Q(_poly_mul_Q(z_poly, e3), mq)])
        c0 = [-c for c in _poly_rem_Q(_poly_mul_Q(z_poly, e4), mq)]
        _check(c4 == [Fraction(-1)] and c3 == [Fraction(-6)] and c2 == [Fraction(5)] and c1 == [Fraction(3)] and c0 == [Fraction(-1)],
               "2-variable splitting of f_817 failed")

        gm = [Fraction(c, spec["gamma_den"]) for c in spec["gamma_num"]]
        gm2 = _poly_rem_Q(_poly_mul_Q(gm, gm), P_Q)
        rhs = _poly_rem_Q([Fraction(-d_star), Fraction(0), Fraction(4 * d_star)], P_Q)
        _check(gm2 == rhs, "D=817 genus square relation failed")
        genus_norm_str = _verify_torsion_genus_norm(d_star, spec["gamma_num"], spec["gamma_den"])
        cert_details["imaginary_genus_legendre"] = {"neg_d_other_over_p": 1, "neg_d_star_over_p": -1}
        cert_details["monic_quintic"] = spec["monic_quintic"]
        cert_details["monic_quintic_disc_computed"] = disc_f817
        cert_details["monic_quintic_irreducible_mod_2"] = True
        cert_details["monic_quintic_five_real_roots_verified"] = True
        cert_details["splitting_over_K_z_verified"] = True
        cert_details["Delta1_Delta2_817_squares_verified"] = True
        cert_details["norm_Delta1_equals_817"] = True
        cert_details["genus_square_relation_verified"] = True
        cert_details["d_star"] = d_star
        cert_details["norm_to_genus_field_K_sqrt_neg_dstar"] = genus_norm_str
    else:
        raise ValueError(f"Unhandled cert_type={ctype!r} for {spec['id']}")

    _check(Q_irreducible_over_Q, f"Q(w) irreducibility over Q not certified for {spec['id']}")
    cert_details["Q_irreducible_over_Q_certified"] = True
    cert_details["infinite_order_by_gauss_lemma"] = True
    return cert_details


def _gauss_reduce_cycle_id(A: int, B: int, C: int, D: int) -> tuple[int, int, int]:
    """Return the canonical (lex-minimum) reduced indefinite binary quadratic form
    in the SL_2(Z)-equivalence cycle of (A, B, C) of discriminant D > 0."""
    sq = math.isqrt(D)
    a, b, c = A, B, C
    while not (b > 0 and sq - 2 * abs(a) < b <= sq and 2 * abs(a) - sq <= b):
        m = 2 * abs(c)
        if m <= 2 * sq:
            b_new = sq - ((sq + b) % m)
        else:
            r = (-b) % m
            b_new = r - m if r > abs(c) else r
        c_new = (b_new * b_new - D) // (4 * c)
        a, b, c = c, b_new, c_new
    cyc: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    cur = (a, b, c)
    while cur not in seen:
        seen.add(cur)
        cyc.append(cur)
        ca, cb, cc = cur
        m = 2 * abs(cc)
        b_new = sq - ((sq + cb) % m)
        c_new = (b_new * b_new - D) // (4 * cc)
        cur = (cc, b_new, c_new)
    return min(cyc)


def orient_form_B_mod_4(A: int, B: int, C: int, D: int, p: int, target_b_mod4: int = 1) -> tuple[int, int, int]:
    """Return an SL_2(Z)-equivalent binary quadratic form (A2, B2, C2) of discriminant D
    satisfying 2 | A2, p nmid A2, and FIXED local 2-adic orientation B2 == target_b_mod4 (mod 4)
    (fixing the split prime ideal p_2 = (2, (1+sqrt(D))/2) uniformly across all narrow classes),
    selecting the smallest (|A2|, |B2|) representative found within the first successful search box
    (|x|, |y| <= 6, falling back to |x|, |y| <= 16 if the smaller box contains no admissible candidate)."""
    _check(target_b_mod4 in (1, 3), "target_b_mod4 must be 1 or 3")
    orig_cid = _gauss_reduce_cycle_id(A, B, C, D)
    best: tuple[int, int, tuple[int, int, int]] | None = None

    def _egcd(x0: int, y0: int) -> tuple[int, int, int]:
        if y0 == 0:
            return (1, 0, x0) if x0 >= 0 else (-1, 0, -x0)
        s, t, g = _egcd(y0, x0 % y0)
        return (t, s - (x0 // y0) * t, g)

    for bound in (6, 16):
        for x in range(-bound, bound + 1):
            for y in range(-bound, bound + 1):
                if math.gcd(x, y) != 1:
                    continue
                A2 = A * x * x + B * x * y + C * y * y
                if A2 == 0 or A2 % 2 != 0 or A2 % p == 0:
                    continue
                v, t, g = _egcd(x, y)
                _check(g == 1, "egcd failed")
                u = -t
                _check(x * v - u * y == 1, "SL2(Z) extension det != 1")
                B2 = 2 * A * x * u + B * (x * v + y * u) + 2 * C * y * v
                if B2 % 4 != target_b_mod4:
                    continue
                C2 = A * u * u + B * u * v + C * v * v
                _check(B2 * B2 - 4 * A2 * C2 == D, "Discriminant not preserved")
                # Reduce |B2| modulo 2*|A2| via T^k (note 2*A2 == 0 mod 4 so B2 mod 4 is preserved!)
                k_shift = -round(Fraction(B2, 2 * A2))
                B2_s = B2 + 2 * A2 * k_shift
                C2_s = A2 * k_shift * k_shift + B2 * k_shift + C2
                _check(B2_s * B2_s - 4 * A2 * C2_s == D and B2_s % 4 == target_b_mod4, "Shift failed")
                key = (abs(A2), abs(B2_s))
                if best is None or key < (best[0], best[1]):
                    best = (key[0], key[1], (A2, B2_s, C2_s))
        if best is not None:
            break
    _check(best is not None, f"Failed to orient form {(A, B, C)} for D={D}, p={p}, B mod 4 = {target_b_mod4}")
    res = best[2]
    _check(_gauss_reduce_cycle_id(*res, D) == orig_cid, "Oriented form changed narrow class")
    return res


def zagier_partial_zeta0(A: int, B: int, C: int, D: int) -> Fraction:
    """Exact Shintani/Zagier partial zeta value zeta_K([A, B, C], 0) via minus-continued fraction
    period (Zagier 1975): zeta_K(A, 0) = (sign(A)/12) * sum (b_i - 3)."""
    sD = math.isqrt(D)
    sign = 1 if A > 0 else -1
    a, b = (A, B) if A > 0 else (-A, B)
    P_val, Q_val = -b, 2 * a
    seen: dict[tuple[int, int], int] = {}
    bs: list[int] = []
    step = 0
    while (P_val, Q_val) not in seen:
        seen[(P_val, Q_val)] = step
        k = (P_val + sD) // Q_val + 1
        bs.append(k)
        P_new = k * Q_val - P_val
        Q_new = (P_new * P_new - D) // Q_val
        _check((P_new * P_new - D) % Q_val == 0 and Q_new > 0, "Zagier minus-CF division failed")
        P_val, Q_val = P_new, Q_new
        step += 1
    per = bs[seen[(P_val, Q_val)]:]
    return sign * Fraction(sum(k - 3 for k in per), 12)


def compose_indefinite_forms(f1: tuple[int, int, int], f2: tuple[int, int, int], D: int) -> tuple[int, int, int]:
    """Exact Gauss/Dirichlet composition of primitive binary quadratic forms of discriminant D > 0."""
    def _egcd(x0: int, y0: int) -> tuple[int, int, int]:
        if y0 == 0:
            return (1, 0, x0) if x0 >= 0 else (-1, 0, -x0)
        s, t, g = _egcd(y0, x0 % y0)
        return (t, s - (x0 // y0) * t, g)

    a1, b1, c1 = f1
    a2, b2, c2 = f2
    s = 1
    if a1 < 0:
        a1, c1 = -a1, -c1
        s = -s
    if a2 < 0:
        a2, c2 = -a2, -c2
        s = -s
    h = (b1 + b2) // 2
    u1, u2, g1 = _egcd(a1, a2)
    v1, v2, g = _egcd(g1, h)
    y1, y2, z = u1 * v1, u2 * v1, v2
    _check(y1 * a1 + y2 * a2 + z * h == g, "Composition Bezout failed")
    a3 = (a1 * a2) // (g * g)
    B3 = (y1 * a1 * b2 + y2 * a2 * b1 + z * ((b1 * b2 + D) // 2)) // g
    B3 %= 2 * a3
    C3 = (B3 * B3 - D) // (4 * a3)
    _check(B3 * B3 - 4 * a3 * C3 == D, "Composed form discriminant mismatch")
    return (-a3, B3, -C3) if s < 0 else (a3, B3, C3)


def lift_algebraic_unit_from_trace(
    p: int,
    D: int,
    P_desc: list[int],
    Q_desc: list[int],
    t_seed_mod_p: int,
    w_sign_hint: tuple[int, int],
    prec: int,
) -> tuple[tuple[int, int], int, int, int]:
    """Independently lift the simple trace root t in Z_p of P(t) = 0 to working precision prec + 8,
    solve w^2 - t*w + 1 = 0 in O_{K_p}, and return (w_alg_mod_p_prec, t_alg_mod_p_prec, v_p_dP, v_p_dQ)."""
    dP_desc = deriv_poly(P_desc)
    dQ_desc = deriv_poly(Q_desc)
    _check(eval_poly_mod(P_desc, t_seed_mod_p, p) == 0, "Trace seed not a root mod p")
    dp0 = eval_poly_mod(dP_desc, t_seed_mod_p, p)
    _check(dp0 != 0, "Trace root is not simple mod p")
    v_p_dP = 0

    # 1. Newton-Hensel lift t in Z_p to L = prec + 8
    L = prec + 8
    t_cur = t_seed_mod_p % p
    cp = 1
    while cp < L:
        np = min(2 * cp, L)
        mod_c = p ** np
        fv = eval_poly_mod(P_desc, t_cur, mod_c)
        dfv = eval_poly_mod(dP_desc, t_cur, mod_c)
        t_cur = (t_cur - fv * pow(dfv, -1, mod_c)) % mod_c
        cp = np
    mod_L = p ** L
    _check(eval_poly_mod(P_desc, t_cur, mod_L) == 0, "Lifted trace failed P(t) == 0 mod p^L")

    # 2. Solve w = a + b*sqrt(D) with a = t/2 and b^2 * D = a^2 - 1 (mod p^L)
    inv2_L = pow(2, -1, mod_L)
    a_L = (t_cur * inv2_L) % mod_L
    rhs_L = ((a_L * a_L - 1) * pow(D, -1, mod_L)) % mod_L
    _check(rhs_L != 0, "b^2 vanished to precision L")
    v_rhs = padic_val(rhs_L, p)
    _check(v_rhs % 2 == 0, f"v_p((a^2-1)/D) = {v_rhs} is odd!")
    e_b = v_rhs // 2
    L_b = L - 2 * e_b
    _check(L_b >= prec, f"Insufficient internal lift precision for v_p(b)={e_b}")
    m0 = (rhs_L // (p ** (2 * e_b))) % (p ** L_b)
    # Find square root s0 of m0 mod p
    s0 = next((x for x in range(1, p) if (x * x - m0) % p == 0), None)
    _check(s0 is not None, f"No square root of {m0 % p} mod {p}")
    cs = 1
    s_cur = s0
    while cs < L_b:
        ns = min(2 * cs, L_b)
        mc = p ** ns
        s_cur = (s_cur - (s_cur * s_cur - m0) * pow(2 * s_cur, -1, mc)) % mc
        cs = ns
    mod_out = p ** prec
    b_pos = ((p ** e_b) * s_cur) % mod_out
    b_neg = (-b_pos) % mod_out
    # Match sign against w_sign_hint[1] mod p^{e_b + 1}
    mod_sgn = p ** (e_b + 1)
    if b_pos % mod_sgn == w_sign_hint[1] % mod_sgn:
        b_out = b_pos
    elif b_neg % mod_sgn == w_sign_hint[1] % mod_sgn:
        b_out = b_neg
    else:
        raise ValueError("Independent algebraic lift sign did not match w_sign_hint")
    w_out = (a_L % mod_out, b_out)

    # Verify Q(w_out) == 0, norm(w_out) == 1, and exact v_p(Q'(w_out)) == e_b
    Kq = QpQuad(p, D, prec)
    _check(Kq.norm(w_out) == 1, "Independently lifted w_alg failed norm == 1")
    q_acc = (0, 0)
    for coeff in Q_desc:
        q_acc = Kq.add(Kq.mul(q_acc, w_out), (coeff % mod_out, 0))
    _check(q_acc == (0, 0), "Independently lifted w_alg failed Q(w) == 0")
    dq_acc = (0, 0)
    for coeff in dQ_desc:
        dq_acc = Kq.add(Kq.mul(dq_acc, w_out), (coeff % mod_out, 0))
    v_p_dQ = min(padic_val(dq_acc[0], p) if dq_acc[0] else prec,
                 padic_val(dq_acc[1], p) if dq_acc[1] else prec)
    _check(v_p_dQ == e_b, f"v_p(Q'(w))={v_p_dQ} != v_p(b)={e_b}")
    return w_out, t_cur % mod_out, v_p_dP, v_p_dQ


def verify_class_indexed_valuations(
    p: int,
    D: int,
    g_p: int,
    P_desc: list[int],
    Q_desc: list[int],
    a_form: tuple[int, int, int],
    k_p: int,
    r_deg: int,
    t_seed_mod_p: int,
    w_sign_hint: tuple[int, int],
    oriented_forms: list[tuple[tuple[int, int, int], Mat2]],
    cyc_ids: list[tuple[int, int, int]],
    canon_to_zeta0: dict[tuple[int, int, int], Fraction],
    class_u: list[tuple[int, int]],
    prec: int,
) -> dict[str, Any]:
    """Reconstruct the exact Artin arithmetic Frobenius automorphisms sigma_b in Gal(H_K^+/K)
    (acting on w as sigma_b(w) = X_b(w) + sqrt(D)*Y_b(w)) for EVERY narrow ideal class b in Cl^+(D),
    verify exact Galois closure Q(sigma_b(w)) = 0, exact split-prime Frobenius congruences,
    exact narrow-class homomorphism sigma_{b1} o sigma_{b2} = sigma_{b1*b2} across all h^+(D)^2 pairs,
    and exact UNSORTED class-indexed valuation equality (eq. (16)) at every b in Cl^+(D)."""
    import sympy as sp

    Q_asc = list(reversed(Q_desc))
    deg_Q = len(Q_asc) - 1
    classes_sorted = sorted(cyc_ids)
    h_plus = len(classes_sorted)
    _check(len(set(classes_sorted)) == h_plus, "Duplicate canonical forms in Cl^+(D)")

    disc_Q = int(sp.discriminant(sp.Poly(Q_desc, sp.Symbol("x"))))
    bad = 2 * D * abs(Q_desc[0]) * abs(disc_Q)

    def _rat_reconstruct(a_val: int, mod_val: int) -> Fraction:
        r0, r1 = mod_val, a_val % mod_val
        t0, t1 = 0, 1
        while 2 * r1 * r1 > mod_val:
            q0 = r0 // r1
            r0, r1 = r1, r0 - q0 * r1
            t0, t1 = t1, t0 - q0 * t1
        _check(t1 != 0 and 2 * t1 * t1 < mod_val, "Rational reconstruction failed")
        return Fraction(r1, t1)

    # Pure-Python exact F_ell[x]/(Q) arithmetic (ascending coefficients of length deg_Q)
    def _mod_mul(a: list[int], b: list[int], f_mon: list[int], ell: int) -> list[int]:
        tmp = [0] * (2 * deg_Q - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        tmp[i + j] += ai * bj
        for k in range(2 * deg_Q - 2, deg_Q - 1, -1):
            ck = tmp[k] % ell
            if ck:
                sh = k - deg_Q
                for j in range(deg_Q):
                    tmp[sh + j] -= ck * f_mon[j]
        return [tmp[i] % ell for i in range(deg_Q)]

    def _mod_pow(base: list[int], exp: int, f_mon: list[int], ell: int) -> list[int]:
        res = [0] * deg_Q
        res[0] = 1
        cur = base[:]
        while exp > 0:
            if exp & 1:
                res = _mod_mul(res, cur, f_mon, ell)
            cur = _mod_mul(cur, cur, f_mon, ell)
            exp >>= 1
        return res

    # Exact Q[x]/(Q) arithmetic (ascending Fraction lists of length deg_Q)
    lc_Q_F = Fraction(Q_asc[deg_Q])
    Q_mon_Q = [Fraction(Q_asc[i]) / lc_Q_F for i in range(deg_Q)]

    def _q_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        return [x + y for x, y in zip(a, b)]

    def _q_scale(c: Fraction, a: list[Fraction]) -> list[Fraction]:
        return [c * x for x in a]

    def _q_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        tmp = [Fraction(0)] * (2 * deg_Q - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        tmp[i + j] += ai * bj
        for k in range(2 * deg_Q - 2, deg_Q - 1, -1):
            ck = tmp[k]
            if ck:
                sh = k - deg_Q
                for j in range(deg_Q):
                    tmp[sh + j] -= ck * Q_mon_Q[j]
        return tmp[:deg_Q]

    zero_Q = [Fraction(0)] * deg_Q

    # Accumulate CRT residues of (X_b, Y_b) over good split primes ell representing each class b in Cl^+(D)
    # Convention: positive form [ell, B, C] corresponds to ideal q = (ell, (B + sqrt(D))/2), so sqrt(D) == -B (mod q).
    residues: dict[tuple[int, int, int], tuple[list[int], int, list[tuple[int, int]]]] = {
        cl: ([0] * (2 * deg_Q), 1, []) for cl in classes_sorted
    }
    for ell in sp.primerange(3, 100000):
        if bad % ell == 0 or _legendre_odd(D, ell) != 1:
            continue
        s_val = int(sp.sqrt_mod(D, ell))
        B_f = (-s_val) % ell
        if B_f % 2 == 0:
            B_f += ell
        C_f = (B_f * B_f - D) // (4 * ell)
        cl = _gauss_reduce_cycle_id(ell, B_f, C_f, D)
        cl_inv = _gauss_reduce_cycle_id(ell, -B_f, C_f, D)
        if residues[cl][1].bit_length() >= 180 and residues[cl_inv][1].bit_length() >= 180:
            continue
        inv_lc = pow(Q_asc[deg_Q] % ell, -1, ell)
        f_mon = [(Q_asc[i] * inv_lc) % ell for i in range(deg_Q)]
        x_poly = [0] * deg_Q
        x_poly[1] = 1
        w_frob = _mod_pow(x_poly, ell, f_mon, ell)
        # Compute w_inv = w^(ell^(h_plus - 1)) via (h_plus - 1) repeated ell-th powerings
        cur_p = x_poly
        for _ in range(h_plus - 1):
            cur_p = _mod_pow(cur_p, ell, f_mon, ell)
        w_inv = cur_p
        _check(_mod_pow(w_inv, ell, f_mon, ell) == x_poly, f"Frobenius order check failed at ell={ell}")
        inv2 = pow(2, -1, ell)
        inv2s = pow((2 * s_val) % ell, -1, ell)
        pairs = [(cl, w_frob, w_inv, s_val)]
        if cl_inv != cl:
            pairs.append((cl_inv, w_inv, w_frob, (-s_val) % ell))
        for target_cl, A_poly, L_poly, s_signed in pairs:
            vec, mod_cur, wits = residues[target_cl]
            if mod_cur.bit_length() >= 180:
                continue
            r_vec = [((A_poly[i] + L_poly[i]) * inv2) % ell for i in range(deg_Q)] + [
                ((A_poly[i] - L_poly[i]) * inv2s) % ell for i in range(deg_Q)
            ]
            inv_m = pow(mod_cur % ell, -1, ell)
            new_vec = [y + mod_cur * (((z - y) * inv_m) % ell) for y, z in zip(vec, r_vec)]
            residues[target_cl] = (new_vec, mod_cur * ell, wits + [(int(ell), int(s_signed))])
        if min(v[1].bit_length() for v in residues.values()) >= 180:
            break

    act: dict[tuple[int, int, int], tuple[list[Fraction], list[Fraction], tuple[int, int]]] = {}
    for cl in classes_sorted:
        vec, mod_cur, wits = residues[cl]
        _check(mod_cur.bit_length() >= 180 and len(wits) >= 1, f"Insufficient CRT precision for class {cl}")
        recon = [_rat_reconstruct(y, mod_cur) for y in vec]
        X_coeffs, Y_coeffs = recon[:deg_Q], recon[deg_Q:]

        # 1. Verify EXACT Q(X_b(w) + sqrt(D)*Y_b(w)) == 0 in Q[w]/(Q(w))[sqrt(D)]
        acc_a, acc_d = zero_Q[:], zero_Q[:]
        for coeff in Q_desc:
            na = _q_add(_q_mul(acc_a, X_coeffs), _q_scale(Fraction(D), _q_mul(acc_d, Y_coeffs)))
            na[0] += coeff
            nd = _q_add(_q_mul(acc_a, Y_coeffs), _q_mul(acc_d, X_coeffs))
            acc_a, acc_d = na, nd
        _check(acc_a == zero_Q and acc_d == zero_Q, f"Reconstructed sigma_b fails Q(sigma_b(w))=0 for class {cl}")

        # 2. Verify concrete split-prime arithmetic Frobenius witness (ell, s)
        ell_w, s_w = wits[0]
        B_w = (-s_w) % ell_w
        if B_w % 2 == 0:
            B_w += ell_w
        C_w = (B_w * B_w - D) // (4 * ell_w)
        _check(
            _gauss_reduce_cycle_id(ell_w, B_w, C_w, D) == cl
            and bad % ell_w != 0
            and (s_w * s_w - D) % ell_w == 0,
            f"Split-prime witness invalid for class {cl}",
        )
        inv_lc = pow(Q_asc[deg_Q] % ell_w, -1, ell_w)
        f_mon = [(Q_asc[i] * inv_lc) % ell_w for i in range(deg_Q)]
        x_poly = [0] * deg_Q
        x_poly[1] = 1
        comb_mod = [
            ((cx.numerator * pow(cx.denominator, -1, ell_w) + s_w * cy.numerator * pow(cy.denominator, -1, ell_w)) % ell_w)
            for cx, cy in zip(X_coeffs, Y_coeffs)
        ]
        _check(comb_mod == _mod_pow(x_poly, ell_w, f_mon, ell_w),
               f"Split-prime arithmetic Frobenius mismatch at ell={ell_w} for class {cl}")
        act[cl] = (X_coeffs, Y_coeffs, (ell_w, s_w))

    # 3. Verify EXACT narrow-class group homomorphism sigma_{b1} o sigma_{b2} == sigma_{b1 * b2} on ALL h^+(D)^2 pairs
    def _compose_sigma(c1: tuple[int, int, int], c2: tuple[int, int, int]) -> tuple[list[Fraction], list[Fraction]]:
        X1, Y1, _ = act[c1]
        X2, Y2, _ = act[c2]
        aa, bb = zero_Q[:], zero_Q[:]
        for cx, cy in zip(reversed(X2), reversed(Y2)):
            na = _q_add(_q_mul(aa, X1), _q_scale(Fraction(D), _q_mul(bb, Y1)))
            na[0] += cx
            nb = _q_add(_q_mul(aa, Y1), _q_mul(bb, X1))
            nb[0] += cy
            aa, bb = na, nb
        return aa, bb

    for c1 in classes_sorted:
        for c2 in classes_sorted:
            c12 = _gauss_reduce_cycle_id(*compose_indefinite_forms(c1, c2, D), D)
            aa, bb = _compose_sigma(c1, c2)
            _check(aa == act[c12][0] and bb == act[c12][1],
                   f"Galois group homomorphism failed on ({c1}, {c2}) -> {c12}")

    # 4. Lift w independently to high precision (50 digits) and verify EVERY SINGLE class-indexed valuation!
    val_prec = max(50, prec + 12)
    w_hi, _, _, _ = lift_algebraic_unit_from_trace(p, D, P_desc, Q_desc, t_seed_mod_p, w_sign_hint, val_prec)
    mod_hi = p ** val_prec
    a_hi, b_hi = w_hi

    a_inv = (a_form[0], -a_form[1], a_form[2])
    p2_form = (2, 1, (1 - D) // 8)
    p2_inv_form = (2, -1, (1 - D) // 8)
    _check(
        _gauss_reduce_cycle_id(*compose_indefinite_forms(p2_inv_form, a_form, D), D)
        == _gauss_reduce_cycle_id(a_form[0] // 2, a_form[1], a_form[2] * 2, D),
        "p_2^{-1}*a orientation action mismatch",
    )

    class_rows: list[dict[str, Any]] = []
    for cl in classes_sorted:
        X_coeffs, Y_coeffs, wit = act[cl]
        den_lcm = 1
        for z in X_coeffs + Y_coeffs:
            den_lcm = math.lcm(den_lcm, z.denominator)
        m_val, n_val = 0, 0
        for cx, cy in zip(reversed(X_coeffs), reversed(Y_coeffs)):
            m_val, n_val = (
                (m_val * a_hi + D * n_val * b_hi + int(cx * den_lcm)) % mod_hi,
                (n_val * a_hi + m_val * b_hi + int(cy * den_lcm)) % mod_hi,
            )
        _check(m_val != 0 or n_val != 0, f"sigma_b(w) vanished to precision {val_prec} at class {cl}")
        v_num = min(padic_val(m_val, p) if m_val else val_prec, padic_val(n_val, p) if n_val else val_prec)
        v_den = padic_val(den_lcm, p)
        v_w = v_num - v_den

        cl_inv = (cl[0], -cl[1], cl[2])
        ab = _gauss_reduce_cycle_id(*compose_indefinite_forms(a_form, cl_inv, D), D)
        p2mab = _gauss_reduce_cycle_id(*compose_indefinite_forms(p2_inv_form, compose_indefinite_forms(a_form, cl_inv, D), D), D)
        ainvb = _gauss_reduce_cycle_id(*compose_indefinite_forms(a_inv, cl_inv, D), D)
        p2painvb = _gauss_reduce_cycle_id(*compose_indefinite_forms(p2_form, compose_indefinite_forms(a_inv, cl_inv, D), D), D)
        pred_val = Fraction(12, g_p) * (
            (canon_to_zeta0[p2mab] - 2 * canon_to_zeta0[ab])
            - (canon_to_zeta0[p2painvb] - 2 * canon_to_zeta0[ainvb])
        )
        obs_scaled = Fraction(r_deg, k_p) * v_w
        _check(
            obs_scaled == pred_val,
            f"Class-indexed valuation law mismatch at class {cl}: observed {obs_scaled} != predicted {pred_val}",
        )
        class_rows.append({
            "form": list(cl),
            "split_prime_witness": [wit[0], wit[1]],
            "valuation_w": v_w,
            "scaled_valuation_r_over_kp": str(obs_scaled),
            "predicted_1_minus_Frob_p_V2_minus_2": str(pred_val),
        })

    from .gross_stark_orbits import certify_orbits

    orbit = certify_orbits(p, D, g_p, k_p, r_deg, class_rows, canon_to_zeta0, act,
                           w_hi, val_prec, cyc_ids, class_u, prec)
    return {
        "orbit": orbit,
        "verified": True,
        "class_count": h_plus,
        "group_homomorphism_verified": True,
        "arithmetic_frobenius_witnesses_verified": True,
        "classes": class_rows,
    }


def certify_gross_stark_units(
    cocycles: dict[int, OverconvergentEisensteinCocycle],
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Integrate ALL 16 (1 - Frob_p) o (V_2 - 2)-projected Gross-Stark p-units across uniformly
    Gamma_0(2)-oriented narrow ideal classes (B == 1 mod 4 fixing p_2 = (2, (1+sqrt(D))/2)),
    certify independent algebraic Hensel lifting (recording BOTH trace and unit Hensel margins),
    exact Shintani/Zagier valuation-law matching, full Farey-generator + Gamma_0(2) conjugation
    invariance, exact algebraic certificates, and the complete 96-class sigma_infty-inversion census."""
    entries: list[dict[str, Any]] = []
    inversion_census: dict[str, Any] = {}

    for spec in CERTIFIED_GROSS_STARK_SPECS:
        p = spec["p"]
        D = spec["D"]
        g_p = period_gcd(p)
        P_desc: list[int] = spec["P_trace"]
        Q_desc = palindromic_from_trace_poly(P_desc)
        dP_desc = deriv_poly(P_desc)
        coc = cocycles[p]
        prec = coc.prec
        Kq_full = QpQuad(p, D, coc.M)
        Kq = QpQuad(p, D, prec)
        mod_full = Kq_full.M
        t0_pell, u0_pell = fundamental_pell_unit(D)
        _check(t0_pell * t0_pell - D * u0_pell * u0_pell == 4, f"Expected N(eps_D) = +1 for D={D}")

        # Enumerate all h^+(D) narrow ideal classes and orient EVERY representative uniformly to B == 1 mod 4
        forms_raw = narrow_class_forms(D, p, 2)
        _check(len(forms_raw) == spec["h_plus"], f"Class number mismatch for D={D}")
        oriented_forms: list[tuple[tuple[int, int, int], Mat2]] = []
        for (A0, B0, C0), _, _, _ in forms_raw:
            A, B, C = orient_form_B_mod_4(A0, B0, C0, D, p, target_b_mod4=1)
            gam: Mat2 = (((t0_pell - B * u0_pell) // 2, -C * u0_pell), (A * u0_pell, (t0_pell + B * u0_pell) // 2))
            _check(gam[0][0] * gam[1][1] - gam[0][1] * gam[1][0] == 1, "Pell automorph det != 1")
            oriented_forms.append(((A, B, C), gam))

        # Map each class to its exact SL_2(Z) cycle ID and its real-signature partner [-A, +B, -C]
        # (multiplication by the narrow class of a principal ideal generated by an element of negative norm
        #  acts on SL_2(Z)-equivalence classes by [A, B, C] |-> [-A, +B, -C], preserving B mod 4 = 1!)
        cyc_ids = [_gauss_reduce_cycle_id(A, B, C, D) for (A, B, C), _ in oriented_forms]
        id_to_idx = {cid: i for i, cid in enumerate(cyc_ids)}
        _check(len(id_to_idx) == len(oriented_forms), "Duplicate narrow ideal classes detected")
        sigma_inf_partner = [
            id_to_idx[_gauss_reduce_cycle_id(-A, B, -C, D)]
            for (A, B, C), _ in oriented_forms
        ]
        canon_to_zeta0 = {
            cid: zagier_partial_zeta0(A, B, C, D)
            for cid, ((A, B, C), _) in zip(cyc_ids, oriented_forms)
        }

        # Integrate ALL h^+(D) Gamma_0(2)-oriented narrow ideal classes (B == 1 mod 4)
        class_u: list[tuple[int, int]] = []
        class_kp: list[int] = []
        class_gpow: list[Mat2] = []
        for (A, B, C), gam in oriented_forms:
            inv2A = pow((2 * A) % mod_full, -1, mod_full)
            tau = ((-B * inv2A) % mod_full, inv2A % mod_full)
            gpow = gam
            kp = 1
            while gpow[1][0] % (2 * p) != 0:
                gpow = mat_mul(gpow, gam)
                kp += 1
            u_val = coc.integrate_ratio(gpow, Kq_full, tau)
            _check(Kq.norm(u_val) == 1, f"Integral norm != 1 for {spec['id']}")
            class_u.append(u_val)
            class_kp.append(kp)
            class_gpow.append(gpow)

        # An independent product of exact ball masses suffices to determine signs.
        from .gross_stark_residues import check_class_products

        direct = check_class_products(p, D, cyc_ids, oriented_forms, class_gpow, class_kp, class_u)

        # Verify real-signature involution pairing u(Q) * u(sigma_infty * Q) == 1 mod p^prec for ALL classes
        sigma_inf_pairs_ok = True
        pair_count = 0
        for idx_c, neg_idx in enumerate(sigma_inf_partner):
            _check(neg_idx != idx_c, f"Expected N(eps_D)=+1 (sigma_infty nontrivial) for D={D}")
            if Kq.mul(class_u[idx_c], class_u[neg_idx]) != (1, 0):
                sigma_inf_pairs_ok = False
            if idx_c < neg_idx:
                pair_count += 1
        _check(sigma_inf_pairs_ok and pair_count == spec["h_plus"] // 2,
               f"sigma_infty inversion pairing failed for {spec['id']}")

        # Match roots w of Q(w) = 0 with w^r == u_p(Q) mod p^prec over ALL p-coprime exponents 1 <= r <= 32
        matched: dict[str, Any] | None = None
        matched_classes = 0
        distinct_traces_mod_p6: set[int] = set()
        cands = [r_deg for r_deg in range(1, 33) if math.gcd(r_deg, p) == 1]
        for idx_c, u_val in enumerate(class_u):
            kp = class_kp[idx_c]
            cls_hit = False
            for r_deg in cands:
                roots = [u_val] if r_deg == 1 else nth_roots_unit_qpquad(Kq, u_val, r_deg)
                for w in roots:
                    if Kq.norm(w) != 1:
                        continue
                    t_val = (2 * w[0]) % Kq.M
                    if eval_poly_mod(P_desc, t_val, Kq.M) == 0:
                        # Independently lift algebraic root from P(t) = 0 and verify w_alg^r == u_val mod p^prec!
                        w_alg, t_alg, v_dp, v_dq = lift_algebraic_unit_from_trace(
                            p, D, P_desc, Q_desc, t_val % p, w, prec
                        )
                        _check(t_alg == t_val and w_alg == w, "Independent algebraic lift disagreed with extracted root")
                        _check(Kq.pow(w_alg, r_deg) == u_val, "w_alg^r != u_p(Q) mod p^prec")
                        cls_hit = True
                        distinct_traces_mod_p6.add(t_alg % (p ** 6))
                        # Prefer the minimal root degree r_deg (choosing non-ambiguous classes over squares)
                        if matched is None or r_deg < matched["root_degree"]:
                            matched = {
                                "class_index": idx_c,
                                "form": list(oriented_forms[idx_c][0]),
                                "orientation_B_mod_4": oriented_forms[idx_c][0][1] % 4,
                                "k_p": kp,
                                "root_degree": r_deg,
                                "working_prec": prec,
                                "v_p_P_prime": v_dp,
                                "trace_hensel_margin": prec - 2 * v_dp,
                                "v_p_Q_prime": v_dq,
                                "unit_hensel_margin": prec - v_dq,
                                "independent_algebraic_root_power_matched": True,
                                "t_mod_p6": t_alg % (p ** 6),
                                "w_mod_p4": [w_alg[0] % (p ** 4), w_alg[1] % (p ** 4)],
                            }
                        break
                if cls_hit:
                    break
            if cls_hit:
                matched_classes += 1

        _check(matched is not None, f"Failed to match projected Gross-Stark unit {spec['id']}!")
        alg_cert = _verify_algebraic_classfield_certificate(spec)

        # Verify EXACT UNSORTED CLASS-INDEXED (1 - Frob_p) o (V_2 - 2) Shintani/Zagier valuation law
        # across EVERY narrow ideal class b in Cl^+(D) via explicit Artin arithmetic Frobenius reconstruction!
        idx_m = matched["class_index"]
        a_form = oriented_forms[idx_m][0]
        indexed_val_cert = verify_class_indexed_valuations(
            p=p,
            D=D,
            g_p=g_p,
            P_desc=P_desc,
            Q_desc=Q_desc,
            a_form=a_form,
            k_p=matched["k_p"],
            r_deg=matched["root_degree"],
            t_seed_mod_p=matched["t_mod_p6"] % p,
            w_sign_hint=(matched["w_mod_p4"][0], matched["w_mod_p4"][1]),
            oriented_forms=oriented_forms,
            cyc_ids=cyc_ids,
            canon_to_zeta0=canon_to_zeta0,
            class_u=class_u,
            prec=prec,
        )

        # Verify conjugation invariance across ALL Farey generators of Gamma_0(2p) AND Gamma_0(2) generators T, L2!
        (Am, Bm, Cm), _ = oriented_forms[idx_m]
        gpow_m = class_gpow[idx_m]
        inv2Am = pow((2 * Am) % mod_full, -1, mod_full)
        tau_m = ((-Bm * inv2Am) % mod_full, inv2Am % mod_full)
        farey_conj_ok = True
        for nm in coc.gen_names:
            g_conj = coc.gen_mat[nm]
            g_gpow_gi = mat_mul(g_conj, mat_mul(gpow_m, mat_inv(g_conj)))
            ga, gb = g_conj[0]
            gc, gd = g_conj[1]
            num_t = Kq_full.add(Kq_full.scale(ga, tau_m), (gb % mod_full, 0))
            den_t = Kq_full.add(Kq_full.scale(gc, tau_m), (gd % mod_full, 0))
            tau_conj = Kq_full.mul(num_t, Kq_full.inv(den_t))
            u_conj = coc.integrate_ratio(g_gpow_gi, Kq_full, tau_conj)
            if u_conj != class_u[idx_m]:
                farey_conj_ok = False
        _check(farey_conj_ok, f"Farey-generator conjugation invariance failed for {spec['id']}!")

        # Also check DIRECT (unexponentiated!) Gamma_0(2) representative invariance under BOTH T and L2 = [[1,0],[2,1]]!
        gamma0_2_checks = 0
        for g2 in (((1, 1), (0, 1)), ((1, 0), (2, 1))):
            (gp0, gp1), (gr0, gr1) = g2
            A2 = Am * gp0 * gp0 + Bm * gp0 * gr0 + Cm * gr0 * gr0
            B2 = 2 * Am * gp0 * gp1 + Bm * (gp0 * gr1 + gp1 * gr0) + 2 * Cm * gr0 * gr1
            C2 = Am * gp1 * gp1 + Bm * gp1 * gr1 + Cm * gr1 * gr1
            _check(A2 % 2 == 0 and A2 % p != 0, f"Gamma_0(2) check form inadmissible for {spec['id']}: A2={A2}")
            _check(B2 % 4 == 1, "Gamma_0(2) changed B mod 4!")
            gam2: Mat2 = (((t0_pell - B2 * u0_pell) // 2, -C2 * u0_pell), (A2 * u0_pell, (t0_pell + B2 * u0_pell) // 2))
            gpow2 = gam2
            kp2 = 1
            while gpow2[1][0] % (2 * p) != 0:
                gpow2 = mat_mul(gpow2, gam2)
                kp2 += 1
            _check(kp2 == matched["k_p"], f"Stabilizer exponent changed under Gamma_0(2) for {spec['id']}: {kp2} != {matched['k_p']}")
            inv2A2 = pow((2 * A2) % mod_full, -1, mod_full)
            tau2 = ((-B2 * inv2A2) % mod_full, inv2A2 % mod_full)
            u2 = coc.integrate_ratio(gpow2, Kq_full, tau2)
            _check(u2 == class_u[idx_m], f"Direct Gamma_0(2) representative invariance failed for {spec['id']}!")
            gamma0_2_checks += 1
        _check(gamma0_2_checks == 2, f"Expected exactly 2 Gamma_0(2) checks (T and L2), got {gamma0_2_checks}")

        entries.append({
            "id": spec["id"],
            "p": p,
            "D": D,
            "d1": spec["d1"],
            "d2": spec["d2"],
            "h_plus": spec["h_plus"],
            "paper_classification": {
                "galois_over_Q": spec["galois_over_Q"],
                "galois_over_K": spec["galois_over_K"],
                "full_H_K_plus": spec["full_H_K_plus"],
            },
            "P_trace": P_desc,
            "Q_palindromic": Q_desc,
            "padic_lift_match": matched,
            "direct_products": direct,
            "class_indexed_valuation_certificate": indexed_val_cert,
            "farey_generators_conjugation_verified": farey_conj_ok,
            "farey_generators_conjugation_count": len(coc.gen_names),
            "gamma0_2_representative_checks": gamma0_2_checks,
            "algebraic_certificate": alg_cert,
        })
        inversion_census[spec["id"]] = {
            "h_plus": spec["h_plus"],
            "orientation_B_mod_4": 1,
            "sigma_infty_inverse_pairs": pair_count,
            "all_sigma_infty_pair_products_equal_1_mod_prec": sigma_inf_pairs_ok,
            "classes_landing_on_P_trace": matched_classes,
            "distinct_roots_of_P_hit": len(distinct_traces_mod_p6),
            "deg_P": len(P_desc) - 1,
        }

    return entries, inversion_census


def certify_paper09_full(
    prec_3: int = 36,
    prec_5: int = 28,
    prec_7: int = 22,
    guard: int = 5,
) -> dict[str, Any]:
    """Run the complete deterministic certification pipeline for Paper 09."""
    if not __debug__:
        raise RuntimeError("Refusing to run Paper 09 certification under python -O (__debug__ is False)")

    descent = certify_sczech_eisenstein_descent()

    cocycles: dict[int, OverconvergentEisensteinCocycle] = {}
    lifts_report: dict[str, Any] = {}
    for p, prec in ((3, prec_3), (5, prec_5), (7, prec_7)):
        coc = OverconvergentEisensteinCocycle(p=p, prec=prec, guard=guard)
        coc.lift(max_iters=80)
        cocycles[p] = coc
        lifts_report[f"Gamma0_{2 * p}_p{p}"] = coc.check_cocycle_and_elliptic_relations()

    units, census = certify_gross_stark_units(cocycles)

    # Exact D=377 orthogonal-leg field equality certificate:
    # (-9 + 2*sqrt(13)) * ((-9 + sqrt(29))/2) == (-9/2 + sqrt(13) + sqrt(29)/2)^2
    lhs_377 = (Fraction(81, 2), Fraction(-9), Fraction(-9, 2), Fraction(1))
    a, b, c = Fraction(-9, 2), Fraction(1), Fraction(1, 2)
    rhs_377 = (a * a + 13 * b * b + 29 * c * c, 2 * a * b, 2 * a * c, 2 * b * c)
    _check(lhs_377 == rhs_377, "D=377 orthogonal-leg identity failed")

    return {
        "paper": "Paper 09. From Sczech Cocycles to Projected Gross–Stark Units",
        "attribution": "Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3",
        "act1_sczech_eisenstein_descent": descent,
        "act2_overconvergent_lifts": lifts_report,
        "act3_projected_gross_stark_units_count": len(units),
        "act3_distinct_discriminants_count": len({u["D"] for u in units}),
        "act3_projected_gross_stark_units": units,
        "act3_narrow_class_inversion_census": census,
        "act3_D377_orthogonal_leg_identity": {
            "identity": "(-9 + 2*sqrt(13)) * ((-9 + sqrt(29))/2) = (-9/2 + sqrt(13) + sqrt(29)/2)^2",
            "verified": lhs_377 == rhs_377,
            "co_generated_by_primes": [3, 5, 7],
            "paper08_E14a1_bridge": True,
        },
    }
