"""Linking numbers from holonomy and integral Sczech characters (Paper 03).

Exact arithmetic for the discriminant -7 symbol, its ideal of values and Smith
forms, and the Gaussian branch identities. For each of the links 6_2^2 and
6_3^2, the direct evaluator corrects the matrix using a fixed transversal.
The power evaluator supplies a separate check. Inputs are assumed to lie in
the specified link group. The residue checks alone do not prove membership.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from math import gcd

from .arithmetic import eisenstein_mul
from .bianchi_knots import (
    E_I,
    E_S,
    E_T1,
    EMat,
    G_I,
    GInt,
    GMat,
    _exact_rational_rank_and_det,
    build_eisenstein_schreier_generators,
    build_gaussian_schreier_generators,
    emat_inv,
    emat_key12,
    emat_mul,
    emat_pow,
    emat_vec,
    eval_k_neg4_cocycle_128,
    eval_w_scz_gaussian_128,
    gauss_add,
    gauss_canon8,
    gauss_mul,
    gauss_neg,
    gauss_sub,
    gmat_inv,
    gmat_mod8,
    gmat_mul,
)
from .reciprocity import eval_j_neg3_euclidean_with_divisions

O7Int = tuple[int, int]
O7Mat = tuple[tuple[O7Int, O7Int], tuple[O7Int, O7Int]]
EInt = tuple[int, int]


# =============================================================================
# 1. Exact O_{-7} = Z[tau_7] and SL_2(O_{-7}) Arithmetic
# =============================================================================

def o7_add(a: O7Int, b: O7Int) -> O7Int:
    return (a[0] + b[0], a[1] + b[1])


def o7_sub(a: O7Int, b: O7Int) -> O7Int:
    return (a[0] - b[0], a[1] - b[1])


def o7_neg(a: O7Int) -> O7Int:
    return (-a[0], -a[1])


def o7_conj(a: O7Int) -> O7Int:
    """Complex conjugation on Z[tau_7]: conj(a + b*tau_7) = (a + b) - b*tau_7."""
    return (a[0] + a[1], -a[1])


def o7_mul(a: O7Int, b: O7Int) -> O7Int:
    """Multiplication in Z[tau_7] where tau_7^2 = tau_7 - 2."""
    return (
        a[0] * b[0] - 2 * a[1] * b[1],
        a[0] * b[1] + a[1] * b[0] + a[1] * b[1],
    )


def o7_norm(a: O7Int) -> int:
    """Field norm N(a + b*tau_7) = a^2 + ab + 2b^2."""
    return a[0] * a[0] + a[0] * a[1] + 2 * a[1] * a[1]


def o7_divmod_nearest(a: O7Int, b: O7Int) -> tuple[O7Int, O7Int]:
    """Exact nearest-quotient Euclidean division in O_{-7} = Z[tau_7].

    Checks all four lattice corners around the exact rational quotient a*conj(b)/N(b),
    guaranteeing minimal remainder norm N(r) <= (4/7) N(b).
    """
    nb = o7_norm(b)
    if nb == 0:
        raise ZeroDivisionError("division by zero in O_{-7}")
    num = o7_mul(a, o7_conj(b))
    q0 = num[0] // nb
    q1 = num[1] // nb
    best_q = (q0, q1)
    best_r = o7_sub(a, o7_mul(best_q, b))
    best_n = o7_norm(best_r)
    for d0, d1 in ((1, 0), (0, 1), (1, 1)):
        qc = (q0 + d0, q1 + d1)
        rc = o7_sub(a, o7_mul(qc, b))
        nc = o7_norm(rc)
        if nc < best_n:
            best_n = nc
            best_q = qc
            best_r = rc
    return best_q, best_r


def o7_egcd(a: O7Int, b: O7Int) -> tuple[O7Int, O7Int, O7Int]:
    """Extended Euclidean algorithm in O_{-7}: returns (g, x, y) with x*a + y*b = g."""
    x0, x1 = (1, 0), (0, 0)
    y0, y1 = (0, 0), (1, 0)
    while b != (0, 0):
        q, r = o7_divmod_nearest(a, b)
        a, b = b, r
        x0, x1 = x1, o7_sub(x0, o7_mul(q, x1))
        y0, y1 = y1, o7_sub(y0, o7_mul(q, y1))
    return a, x0, y0


def o7_canon8(z: O7Int) -> O7Int:
    """Canonical representative of z in O_{-7} / (2*tau_7) (8 elements: u in 0..3, v in 0..1).

    Since 2*tau_7 = (0, 2) and 2*tau_7*(1 - tau_7) = 4 = (4, 0), {4, 2*tau_7} is a Z-basis
    of the ideal (2*tau_7) of norm 8.
    """
    return (z[0] & 3, z[1] & 1)


def o7_div_tau(z: O7Int) -> O7Int:
    """Exact division z / tau_7 in O_{-7} (valid iff 2 | z[0])."""
    if z[0] & 1:
        raise ValueError(f"{z} is not divisible by tau_7 in O_{{-7}}")
    half = z[0] >> 1
    return (z[1] + half, -half)


def m7_mul(A: O7Mat, B: O7Mat) -> O7Mat:
    return (
        (
            o7_add(o7_mul(A[0][0], B[0][0]), o7_mul(A[0][1], B[1][0])),
            o7_add(o7_mul(A[0][0], B[0][1]), o7_mul(A[0][1], B[1][1])),
        ),
        (
            o7_add(o7_mul(A[1][0], B[0][0]), o7_mul(A[1][1], B[1][0])),
            o7_add(o7_mul(A[1][0], B[0][1]), o7_mul(A[1][1], B[1][1])),
        ),
    )


def m7_inv(M: O7Mat) -> O7Mat:
    """Inverse in SL_2(O_{-7})."""
    return ((M[1][1], o7_neg(M[0][1])), (o7_neg(M[1][0]), M[0][0]))


def m7_vec(M: O7Mat, v: tuple[O7Int, O7Int]) -> tuple[O7Int, O7Int]:
    return (
        o7_add(o7_mul(M[0][0], v[0]), o7_mul(M[0][1], v[1])),
        o7_add(o7_mul(M[1][0], v[0]), o7_mul(M[1][1], v[1])),
    )


def m7_pow(M: O7Mat, k: int) -> O7Mat:
    if k < 0:
        return m7_pow(m7_inv(M), -k)
    res: O7Mat = O7_I
    base = M
    while k > 0:
        if k & 1:
            res = m7_mul(res, base)
        base = m7_mul(base, base)
        k >>= 1
    return res


def m7_comm(A: O7Mat, B: O7Mat) -> O7Mat:
    return m7_mul(m7_mul(A, B), m7_mul(m7_inv(A), m7_inv(B)))


def m7_mod8(M: O7Mat) -> O7Mat:
    return (
        (o7_canon8(M[0][0]), o7_canon8(M[0][1])),
        (o7_canon8(M[1][0]), o7_canon8(M[1][1])),
    )


def m7_j_tau_conj(M: O7Mat) -> O7Mat:
    """Exact involution J_{tau_7} M J_{tau_7}^{-1} = [[d, c/tau_7], [tau_7*b, a]]
    for M = [[a, b], [c, d]] in Gamma_{6_3^2} < SL_2(O_{-7}) (where tau_7 | c).
    Swaps L632_X <-> L632_Y^{-1}.
    """
    return (
        (M[1][1], o7_div_tau(M[1][0])),
        (o7_mul((0, 1), M[0][1]), M[0][0]),
    )


O7_I: O7Mat = (((1, 0), (0, 0)), ((0, 0), (1, 0)))
O7_S: O7Mat = (((0, 0), (-1, 0)), ((1, 0), (0, 0)))
O7_T1: O7Mat = (((1, 0), (1, 0)), ((0, 0), (1, 0)))
O7_TTAU: O7Mat = (((1, 0), (0, 1)), ((0, 0), (1, 0)))

# Arithmetic two-bridge link 6_3^2 = S(12, 5) canonical holonomy in SL_2(O_{-7})
L632_X: O7Mat = (((1, 0), (1, 0)), ((0, 0), (1, 0)))
L632_Y: O7Mat = (((1, 0), (0, 0)), ((0, -1), (1, 0)))

# Arithmetic two-bridge link 6_2^2 = S(10, 3) canonical holonomy in SL_2(Z[omega])
L622_X: EMat = (((1, 0), (1, 0)), ((0, 0), (1, 0)))
L622_Y: EMat = (((1, 0), (0, 0)), ((-1, 1), (1, 0)))


def eisenstein_div_theta(z: EInt) -> EInt:
    """Exact division z / theta in Z[omega], where theta = 1 - omega (valid iff 3 | (z[0]+z[1]))."""
    s = z[0] + z[1]
    if s % 3 != 0:
        raise ValueError(f"{z} is not divisible by theta = 1 - omega in Z[omega]")
    v = s // 3
    return (z[0] - v, v)


def emat_j_theta_conj(M: EMat) -> EMat:
    """Exact involution J_theta M J_theta^{-1} = [[d, c/theta], [theta*b, a]]
    for M = [[a, b], [c, d]] in Gamma_{6_2^2} < SL_2(Z[omega]) (where theta | c).
    Swaps L622_X <-> L622_Y^{-1}.
    """
    return (
        (M[1][1], eisenstein_div_theta(M[1][0])),
        (eisenstein_mul((1, -1), M[0][1]), M[0][0]),
    )


# =============================================================================
# 2. Pure-Algebraic Exact Sczech 1-Cocycle Tables on E_{-7}[2*tau_7]
# =============================================================================
# On E_{-7}: y^2 = x^3 - 35x + 98 (g_2 = 140, g_3 = -392, wp'' = 6 wp^2 - 70):
#   2-torsion: e_0 = -7, e_1 = 3 + tau_7, e_2 = 4 - tau_7 = -sqrt(-7)*tau_7;
#   G_2^* = -e_2 / (tau_7 * sqrt(-7)) = +1 (exact, from H_{tau_7}(z) = Z(tau_7 z) - conj(tau_7) Z(z));
#   Marked 4-torsion point U = 1/tau_7^2 = (1 + tau_7)/(2*tau_7):
#     wp(U) = sqrt(-7) = -1 + 2*tau_7, wp(U + T_0) = 7 - 2*sqrt(-7) = 9 - 4*tau_7;
#     2*U = 2*(U + T_0) = T_2 in E[2] => Z(P) = -wp''(P)/(4 wp'(P)), giving
#       8*Z(U)^2 = 4 + 6*tau_7, 8*Z(U+T_0)^2 = 44 - 18*tau_7,
#       8*Z(U)*Z(U+T_0) = 8*(Z(U)^2 - wp''(U)/(8*(wp(U) - e_0))) = 20 + 2*tau_7;
#   r_j = Res_{T_j}(1/f_U) = (e_j - wp(U)) / prod_{k!=j}(e_j - e_k) =>
#     56*r_0 = -3 - tau_7, 56*r_1 = -1 - 5*tau_7, 56*r_2 = 4 + 6*tau_7 (sum = 0).
#   Minimal common denominator clearing ALL r_j*{F_2, wp, G_2^*, Z*Z} into O_{-7} is 224.

_ELEMS8_E7: tuple[O7Int, ...] = tuple((u, v) for v in (0, 1) for u in (0, 1, 2, 3))
_IDX8_E7: dict[O7Int, int] = {e: idx for idx, e in enumerate(_ELEMS8_E7)}
_NEG8_E7: tuple[int, ...] = tuple(_IDX8_E7[o7_canon8(o7_neg(e))] for e in _ELEMS8_E7)
_ADD8_E7: tuple[tuple[int, ...], ...] = tuple(
    tuple(_IDX8_E7[o7_canon8(o7_add(e1, e2))] for e2 in _ELEMS8_E7) for e1 in _ELEMS8_E7
)
_MUL8_E7: tuple[tuple[int, ...], ...] = tuple(
    tuple(_IDX8_E7[o7_canon8(o7_mul(e1, e2))] for e2 in _ELEMS8_E7) for e1 in _ELEMS8_E7
)


def _q7_add(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (x[0] + y[0], x[1] + y[1])


def _q7_sub(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (x[0] - y[0], x[1] - y[1])


def _q7_mul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (
        x[0] * y[0] - 2 * x[1] * y[1],
        x[0] * y[1] + x[1] * y[0] + x[1] * y[1],
    )


def _q7_inv(x: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    n = x[0] * x[0] + x[0] * x[1] + 2 * x[1] * x[1]
    return ((x[0] + x[1]) / n, -x[1] / n)


def _q7_div(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return _q7_mul(x, _q7_inv(y))


def _build_e7_algebraic_tables() -> tuple[
    tuple[tuple[O7Int, ...], ...],
    tuple[tuple[O7Int, ...], ...],
    tuple[O7Int, ...],
    tuple[tuple[tuple[O7Int, ...], ...], ...],
]:
    Q = lambda a, b=0: (Fraction(a), Fraction(b))
    e0, e1, e2 = Q(-7), Q(3, 1), Q(4, -1)
    xU, xUT0 = Q(-1, 2), Q(9, -4)
    poly_y2 = lambda x: _q7_add(_q7_sub(_q7_mul(_q7_mul(x, x), x), _q7_mul(Q(35), x)), Q(98))
    wp_pp = lambda x: _q7_sub(_q7_mul(Q(6), _q7_mul(x, x)), Q(70))

    z2_u = _q7_div(_q7_mul(wp_pp(xU), wp_pp(xU)), _q7_mul(Q(64), poly_y2(xU)))
    z2_ut0 = _q7_div(_q7_mul(wp_pp(xUT0), wp_pp(xUT0)), _q7_mul(Q(64), poly_y2(xUT0)))
    z_u_ut0 = _q7_sub(z2_u, _q7_div(wp_pp(xU), _q7_mul(Q(8), _q7_sub(xU, e0))))
    f2_u = _q7_mul(Q(Fraction(1, 2)), _q7_sub(z2_u, xU))
    f2_ut0 = _q7_mul(Q(Fraction(1, 2)), _q7_sub(z2_ut0, xUT0))

    wp_t = {0: Q(0), 1: xUT0, 2: e2, 3: xUT0, 4: e0, 5: xU, 6: e1, 7: xU}
    f2_t = {
        0: Q(0),
        1: f2_ut0,
        2: _q7_mul(Q(Fraction(-1, 2)), e2),
        3: f2_ut0,
        4: _q7_mul(Q(Fraction(-1, 2)), e0),
        5: f2_u,
        6: _q7_mul(Q(Fraction(-1, 2)), e1),
        7: f2_u,
    }
    zz_t: dict[tuple[int, int], tuple[Fraction, Fraction]] = {}
    for i in range(8):
        for k in range(8):
            if i in (0, 2, 4, 6) or k in (0, 2, 4, 6):
                zz_t[(i, k)] = Q(0)
            else:
                sgn = (1 if i in (1, 5) else -1) * (1 if k in (1, 5) else -1)
                if i in (1, 3) and k in (1, 3):
                    val = z2_ut0
                elif i in (5, 7) and k in (5, 7):
                    val = z2_u
                else:
                    val = z_u_ut0
                zz_t[(i, k)] = _q7_mul(Q(sgn), val)

    es = (e0, e1, e2)
    rs = tuple(
        _q7_div(_q7_sub(es[j], xU), _q7_mul(_q7_sub(es[j], es[(j + 1) % 3]), _q7_sub(es[j], es[(j + 2) % 3])))
        for j in range(3)
    )
    scale = Q(224)

    def to_o7(v: tuple[Fraction, Fraction]) -> O7Int:
        if v[0].denominator != 1 or v[1].denominator != 1:
            raise AssertionError(f"Non-integral 224*table entry: {v}")
        return (int(v[0]), int(v[1]))

    f2_tab = tuple(tuple(to_o7(_q7_mul(scale, _q7_mul(rs[j], f2_t[i]))) for i in range(8)) for j in range(3))
    wp_tab = tuple(tuple(to_o7(_q7_mul(scale, _q7_mul(rs[j], wp_t[i]))) for i in range(8)) for j in range(3))
    g2_tab = tuple(to_o7(_q7_mul(scale, rs[j])) for j in range(3))  # G_2^* = +1
    zz_tab = tuple(
        tuple(tuple(to_o7(_q7_mul(scale, _q7_mul(rs[j], zz_t[(i, k)]))) for k in range(8)) for i in range(8))
        for j in range(3)
    )
    return f2_tab, wp_tab, g2_tab, zz_tab


F2_TAB_E7, WP_TAB_E7, G2_TAB_E7, ZZ_TAB_E7 = _build_e7_algebraic_tables()

_CW_LIST_E7: tuple[tuple[O7Int, int], ...] = (((0, 0), 2), ((1, 1), -1), ((3, 1), -1))
_DK_LIST_E7: tuple[tuple[O7Int, int], ...] = (((0, 0), -2), ((1, 1), 1), ((3, 1), 1))
_TJ_LIST_E7: tuple[O7Int, ...] = ((0, 1), (2, 1), (2, 0))  # T_0, T_1, T_2

_INIT_STATES_E7: dict[tuple[int, int], tuple[tuple[int, int, int, int], ...]] = {}
for _ia0, _a0 in enumerate(_ELEMS8_E7):
    for _ic0, _c0 in enumerate(_ELEMS8_E7):
        _st: list[tuple[int, int, int, int]] = []
        for _j, _Tj in enumerate(_TJ_LIST_E7):
            _d: dict[tuple[int, int], int] = {}
            for _w, _cw in _CW_LIST_E7:
                _u0 = _IDX8_E7[o7_canon8(o7_mul(_c0, o7_sub(_w, _Tj)))]
                for _uk, _dk in _DK_LIST_E7:
                    _v0 = _IDX8_E7[o7_canon8(o7_add(o7_mul(_a0, _Tj), _uk))]
                    _d[(_u0, _v0)] = _d.get((_u0, _v0), 0) + _cw * _dk
            for (_u0, _v0), _coeff in _d.items():
                if _coeff != 0:
                    _st.append((_j, _u0, _v0, _coeff))
        _INIT_STATES_E7[(_ia0, _ic0)] = tuple(_st)


def factor_sl2_o7_with_divisions(M: O7Mat) -> tuple[list[tuple[str, O7Int | None]], int]:
    """Factor any M in SL_2(O_{-7}) into generators T_q and S using <= floor(log_{7/4} N(c)) + 1
    nearest-quotient O_{-7} divisions.
    """
    a, b = M[0]
    c, d = M[1]
    if o7_sub(o7_mul(a, d), o7_mul(b, c)) != (1, 0):
        raise ValueError(f"Matrix is not in SL_2(O_{{-7}}): det != 1 for {M}")
    gens: list[tuple[str, O7Int | None]] = []
    divs = 0
    while c != (0, 0):
        divs += 1
        q, r = o7_divmod_nearest(a, c)
        if q != (0, 0):
            gens.append(("T", q))
            a = r
            b = o7_sub(b, o7_mul(q, d))
        gens.append(("S", None))
        a, b, c, d = c, d, o7_neg(a), o7_neg(b)
    q_end = o7_mul(d, b)
    if a == (1, 0):
        pass
    elif a == (-1, 0):
        gens.extend([("S", None), ("S", None)])
    else:
        raise ValueError(f"Unexpected diagonal unit in SL_2(O_{{-7}}): {a}")
    if q_end != (0, 0):
        gens.append(("T", q_end))
    return gens, divs


def _accum_sczech_e7(gens: list[tuple[str, O7Int | None]], ia0: int, ic0: int) -> O7Int:
    tr = 0
    ti = 0
    for j, u, v, coeff in _INIT_STATES_E7[(ia0, ic0)]:
        ar = 0
        ai = 0
        F2j = F2_TAB_E7[j]
        WPj = WP_TAB_E7[j]
        G2j = G2_TAB_E7[j]
        ZZj = ZZ_TAB_E7[j]
        for typ, q in gens:
            if typ == "S":
                zr, zi = ZZj[u][v]
                ar += zr
                ai += zi
                u, v = v, _NEG8_E7[u]
            else:
                assert q is not None
                qc = o7_conj(q)
                if u != 0:
                    pr, pi = o7_mul(qc, F2j[u])
                    ar -= pr
                    ai -= pi
                else:
                    if v != 0:
                        pr, pi = o7_mul(q, WPj[v])
                        ar -= pr
                        ai -= pi
                    dq = o7_sub(q, qc)
                    gr, gi = o7_mul(dq, G2j)
                    ar += gr
                    ai += gi
                iq = _IDX8_E7[o7_canon8(q)]
                v = _ADD8_E7[_MUL8_E7[iq][u]][v]
        tr += coeff * ar
        ti += coeff * ai
    return (tr, ti)


def eval_w_scz_o7_896(M: O7Mat, a0: O7Int = (1, 0), c0: O7Int = (1, 0)) -> O7Int:
    """Evaluate W_{896}(M; a0, c0) := 896 * W_Scz^{E_{-7}, U}(M; a0, c0) in O_{-7}.

    On Gamma(2*tau_7) <| SL_2(O_{-7}), M |-> eval_w_scz_o7_896(M, a0, c0) is an exact
    zero-defect group homomorphism into (O_{-7}, +) for every (a0, c0) mod 2*tau_7.
    """
    gens, _ = factor_sl2_o7_with_divisions(M)
    return _accum_sczech_e7(gens, _IDX8_E7[o7_canon8(a0)], _IDX8_E7[o7_canon8(c0)])


def eval_k_neg7_cocycle(a: O7Int, c: O7Int) -> tuple[O7Int, int]:
    """Pure-integer O(log N(c)) evaluator returning (K_{-7}(a, c) in O_{-7}, euc_divisions).

    Valid for all coprime admissible pairs (a, c) in O_{-7}^2 with c != 0, gcd(c, 2*tau_7) = 1
    (equivalently 2 nmid N(c)), and a*U in {+/-U} (equivalently a mod 2*tau_7 in
    {(1,0), (3,0), (1,1), (3,1)}, i.e., a == +/-1 mod tau_7^2).
    Uses <= floor(log_{7/4} N(c)) + 1 nearest-quotient O_{-7} divisions.
    """
    if c == (0, 0):
        raise ValueError("modulus c must be nonzero")
    if (o7_norm(c) & 1) != 1:
        raise ValueError(f"admissible modulus requires 2 nmid N(c); got c={c} (N={o7_norm(c)})")
    au = o7_canon8(o7_mul(a, (1, 1)))
    if au not in ((1, 1), (3, 1)):
        raise ValueError(f"admissible numerator requires a*U = +/-U (a == +/-1 mod tau_7^2); got a={a}")
    gens: list[tuple[str, O7Int | None]] = []
    aa, cc = a, c
    steps = 0
    while cc != (0, 0):
        steps += 1
        q, r = o7_divmod_nearest(aa, cc)
        if q != (0, 0):
            gens.append(("T", q))
            aa = r
        gens.append(("S", None))
        aa, cc = cc, o7_neg(aa)
    if o7_norm(aa) != 1:
        raise ValueError(f"arguments a={a}, c={c} are not coprime in O_{{-7}} (gcd={aa})")
    if aa == (-1, 0):
        gens.extend([("S", None), ("S", None)])
    val = _accum_sczech_e7(gens, _IDX8_E7[o7_canon8(a)], _IDX8_E7[o7_canon8(c)])
    if val[0] % 896 != 0 or val[1] % 896 != 0:
        raise AssertionError(f"O_{{-7}}-integrality violation: 896*K={val} at a={a}, c={c}")
    u, v = val[0] // 896, val[1] // 896
    if (u + 2 * v) % 4:
        raise AssertionError(f"K={u,v} outside (tau^2) at a={a}, c={c}")
    return (u, v), steps


def eval_k_neg7_plus(k: int | O7Int, c: O7Int) -> tuple[O7Int, int]:
    """Evaluate positive-branch symbol K_{-7,+}(k, c) in O_{-7} for primary c == 1 (mod 2*tau_7),
    choosing the unique representative a == k (mod c), a == 1 (mod 2*tau_7) (so aU = +U).
    """
    if o7_canon8(c) != (1, 0):
        raise ValueError(f"modulus c={c} must be primary (c == 1 mod 2*tau_7)")
    kv: O7Int = (int(k), 0) if isinstance(k, int) else (int(k[0]), int(k[1]))
    dk = o7_canon8(o7_sub((1, 0), kv))
    a = o7_add(kv, o7_mul(dk, c))
    return eval_k_neg7_cocycle(a, c)


# =============================================================================
# 3. Complete O(log ||gamma||) Linking-Number Evaluators for 6_2^2 and 6_3^2
# =============================================================================

# Link 6_2^2 = S(10, 3) on Gamma_{6_2^2} < SL_2(Z[omega]):
# 4-term pure-J_{-3} conjugators g_1..g_4:
L622_G1: EMat = E_I
L622_G2: EMat = E_S
L622_G3: EMat = (((1, 0), (-1, 1)), ((0, 0), (1, 0)))     # T_{-theta}
L622_G4: EMat = (((1, 1), (0, 1)), ((1, 0), (1, 0)))      # [[1+omega, omega], [1, 1]]
_L622_CONJS: tuple[tuple[EMat, EMat], ...] = tuple((g, emat_inv(g)) for g in (L622_G1, L622_G2, L622_G3, L622_G4))

# Link 6_3^2 = S(12, 5) on Gamma_{6_3^2} < SL_2(O_{-7}):
# 3-term pure-K_{-7} conjugators g_1, g_2, g_3:
L632_G1: O7Mat = (((1, 0), (-1, 0)), ((1, 0), (0, 0)))    # T_1 S
L632_G2: O7Mat = (((1, 1), (-1, 0)), ((1, 0), (0, 0)))    # T_{1+tau_7} S
L632_G3: O7Mat = (((1, 1), (0, 1)), ((1, 0), (1, 0)))     # T_{tau_7} L_1
_L632_CONJS: tuple[tuple[O7Mat, O7Mat], ...] = tuple((g, m7_inv(g)) for g in (L632_G1, L632_G2, L632_G3))


def link_6_2_2_phi_X_detailed(gamma: EMat) -> tuple[int, dict[str, int]]:
    """Four-term integral character Phi_{6_2^2, X}, equal to lk_X on the link subgroup,
    for gamma in Gamma(2*theta) < SL_2(Z[omega]):
      u_j + v_j*omega := J_{-3}(g_j * gamma * g_j^{-1} (2, 1)^T),
      Phi_{6_2^2, X}(gamma) = (3/2) * [(-u_1 + 2*v_1) - (u_2 + v_2) + u_3 - 2*u_4].
    """
    if emat_key12(gamma) != emat_key12(E_I):
        raise ValueError("gamma must lie in Gamma(2*theta)")
    uvs: list[EInt] = []
    tot_iter = 0
    tot_core = 0
    tot_gcd = 0
    for g, ginv in _L622_CONJS:
        M = emat_mul(emat_mul(g, gamma), ginv)
        a, c = emat_vec(M, ((2, 0), (1, 0)))
        J, st, _, core_d, gcd_d = eval_j_neg3_euclidean_with_divisions(a, c)
        uvs.append(J)
        tot_iter += st
        tot_core += core_d
        tot_gcd += gcd_d
    (u1, v1), (u2, v2), (u3, _v3), (u4, _v4) = uvs
    num = 3 * ((-u1 + 2 * v1) - (u2 + v2) + u3 - 2 * u4)
    if num & 1:
        raise AssertionError(f"Non-integral Phi_{{6_2^2, X}} numerator: {num}")
    return num // 2, {
        "iterations": tot_iter,
        "core_divisions": tot_core,
        "gcd_divisions": tot_gcd,
        "total_divisions": tot_core + tot_gcd,
    }


def link_6_2_2_linking_numbers_detailed(M: EMat) -> tuple[tuple[int, int], int, dict[str, int]]:
    """Compute exact 2-component linking numbers (lk_X, lk_Y) in Z^2 for ANY M in Gamma_{6_2^2}
    in O(log ||M||) Eisenstein-Euclidean divisions via the 4-term pure-J_{-3} functional and
    the exact J_theta-involution symmetry lk_Y(M) = -lk_X(J_theta M J_theta^{-1}).

    Note: |Gamma_{6_2^2} mod 2*theta| = 30, with element orders in {1, 2, 3, 5, 6, 15}.
    Returns ((lk_X, lk_Y), power_m, division_stats).
    """
    P = M
    m = 1
    id_key = emat_key12(E_I)
    while emat_key12(P) != id_key:
        P = emat_mul(P, M)
        m += 1
        if m > 15:
            raise ValueError("Matrix order mod 2*theta exceeds 15 (not in Gamma_{6_2^2})")
    phi_x, st_x = link_6_2_2_phi_X_detailed(P)
    # Exact J_theta-involution symmetry: lk_Y(M) = -lk_X(J_theta M J_theta^{-1})
    Mj = emat_j_theta_conj(M)
    Pj = Mj
    my = 1
    while emat_key12(Pj) != id_key:
        Pj = emat_mul(Pj, Mj)
        my += 1
        if my > 15:
            raise ValueError("J_theta-conjugated matrix order mod 2*theta exceeds 15")
    phi_y_neg, st_y = link_6_2_2_phi_X_detailed(Pj)
    if phi_x % m != 0 or phi_y_neg % my != 0:
        raise AssertionError(f"Non-integral 6_2^2 linking numbers ({phi_x}/{m}, {-phi_y_neg}/{my})")
    stats = {k: st_x[k] + st_y[k] for k in ("iterations", "core_divisions", "gcd_divisions", "total_divisions")}
    return (phi_x // m, -(phi_y_neg // my)), max(m, my), stats


def link_6_2_2_linking_numbers(M: EMat) -> tuple[tuple[int, int], int, int]:
    """Compute exact (lk_X, lk_Y) in Z^2 for ANY M in Gamma_{6_2^2}.

    Returns ((lk_X, lk_Y), power_m, total_eisenstein_divisions).
    """
    lks, m, stats = link_6_2_2_linking_numbers_detailed(M)
    return lks, m, stats["total_divisions"]


def link_6_3_2_phi_X(gamma: O7Mat) -> tuple[int, int]:
    """Three-term integral character Phi_{6_3^2, X}, equal to lk_X on the link subgroup,
    for gamma in Gamma(2*tau_7) < SL_2(O_{-7}):
      u_j + v_j*tau_7 := K_{-7}(g_j * gamma * g_j^{-1} (1, 1)^T),
      Phi_{6_3^2, X}(gamma) = -(u_1 + u_2 + u_3) / 2.
    Returns (lk_X, total_o7_divisions).
    """
    if m7_mod8(gamma) != O7_I:
        raise ValueError("gamma must lie in Gamma(2*tau_7)")
    u_sum = 0
    tot_steps = 0
    for g, ginv in _L632_CONJS:
        M = m7_mul(m7_mul(g, gamma), ginv)
        a, c = m7_vec(M, ((1, 0), (1, 0)))
        kv, st = eval_k_neg7_cocycle(a, c)
        u_sum += kv[0]
        tot_steps += st
    if u_sum & 1:
        raise AssertionError(f"Non-integral Phi_{{6_3^2, X}} numerator: {-u_sum}")
    return -u_sum // 2, tot_steps


def link_6_3_2_linking_numbers(M: O7Mat) -> tuple[tuple[int, int], int, int]:
    """Compute exact 2-component linking numbers (lk_X, lk_Y) in Z^2 for ANY M in Gamma_{6_3^2}
    in O(log ||M||) O_{-7}-Euclidean divisions via the 3-term pure-K_{-7} functional and
    the exact J_{tau_7}-involution symmetry lk_Y(M) = -lk_X(J_{tau_7} M J_{tau_7}^{-1}).

    Note: |Gamma_{6_3^2} mod 2*tau_7| = 48, with element orders in {1, 2, 3, 4, 6, 12}.
    Returns ((lk_X, lk_Y), power_m, total_o7_divisions).
    """
    P = M
    m = 1
    while m7_mod8(P) != O7_I:
        P = m7_mul(P, M)
        m += 1
        if m > 12:
            raise ValueError("Matrix order mod 2*tau_7 exceeds 12 (not in Gamma_{6_3^2})")
    phi_x, st_x = link_6_3_2_phi_X(P)
    # Exact J_{tau_7}-involution symmetry: lk_Y(M) = -lk_X(J_{tau_7} M J_{tau_7}^{-1})
    Mj = m7_j_tau_conj(M)
    Pj = Mj
    my = 1
    while m7_mod8(Pj) != O7_I:
        Pj = m7_mul(Pj, Mj)
        my += 1
        if my > 12:
            raise ValueError("J_{tau_7}-conjugated matrix order mod 2*tau_7 exceeds 12")
    phi_y_neg, st_y = link_6_3_2_phi_X(Pj)
    if phi_x % m != 0 or phi_y_neg % my != 0:
        raise AssertionError(f"Non-integral 6_3^2 linking numbers ({phi_x}/{m}, {-phi_y_neg}/{my})")
    return (phi_x // m, -(phi_y_neg // my)), max(m, my), st_x + st_y


def _link_transversal(X, Y, mul, inv, power, key, i_range, j_range, k_range) -> dict:
    """Lift each residue to t = [X,Y]^i X^j Y^k and retain its X exponent j."""
    C = mul(mul(X, Y), mul(inv(X), inv(Y)))
    lifts = {}
    for i in i_range:
        Ci = power(C, i)
        for j in j_range:
            CiXj = mul(Ci, power(X, j))
            for k in k_range:
                t = mul(CiXj, power(Y, k))
                q = key(t)
                if q in lifts:
                    raise AssertionError(f"Repeated link residue at {(i, j, k)}")
                lifts[q] = (t, j)
    return lifts


_L622_LIFTS = _link_transversal(
    L622_X, L622_Y, emat_mul, emat_inv, emat_pow, emat_key12,
    range(-2, 3), range(-2, 4), range(1),
)
_L632_LIFTS = _link_transversal(
    L632_X, L632_Y, m7_mul, m7_inv, m7_pow, m7_mod8,
    range(-2, 4), range(-1, 3), range(2),
)


def _link_direct(M, lifts, key, mul, inv, conjugate, phi) -> tuple[tuple[int, int], int]:
    # The involution need not preserve the congruence kernel. Reduce each
    # matrix separately before applying the same X-character to both.
    def x_coordinate(A):
        try:
            t, j = lifts[key(A)]
        except KeyError as exc:
            raise ValueError("Residue outside the image of the link group") from exc
        value, divisions = phi(mul(A, inv(t)))
        return value + j, divisions

    x, dx = x_coordinate(M)
    minus_y, dy = x_coordinate(conjugate(M))
    return (x, -minus_y), dx + dy


def _l622_phi_with_divisions(gamma: EMat) -> tuple[int, int]:
    value, stats = link_6_2_2_phi_X_detailed(gamma)
    return value, stats["total_divisions"]


def link_6_2_2_linking_numbers_direct(M: EMat) -> tuple[tuple[int, int], int]:
    """Return ((lk_X, lk_Y), Eisenstein divisions) for M in the 6_2^2 group.

    Right multiplication by an inverse lift replaces powering M. The count
    includes the gcd pass, as in link_6_2_2_linking_numbers.
    """
    return _link_direct(
        M, _L622_LIFTS, emat_key12, emat_mul, emat_inv, emat_j_theta_conj, _l622_phi_with_divisions,
    )


def link_6_3_2_linking_numbers_direct(M: O7Mat) -> tuple[tuple[int, int], int]:
    """Return ((lk_X, lk_Y), O_{-7} divisions) for M in the 6_3^2 group without powering M."""
    return _link_direct(
        M, _L632_LIFTS, m7_mod8, m7_mul, m7_inv, m7_j_tau_conj, link_6_3_2_phi_X,
    )


def _certify_link_transversal(X, Y, lifts, key, mul, inv, conjugate, phi, direct, p, q, linking) -> dict:
    """Check all positive Schreier edges and the oriented peripheral words of S(p,q)."""
    identity = mul(X, inv(X))
    id_key = key(identity)
    if lifts[id_key] != (identity, 0):
        raise AssertionError("The identity must lift to the empty word")
    orders = {}
    edges = set()
    checked = 0
    for t, j in lifts.values():
        A = t
        for m in range(1, len(lifts) + 1):
            if key(A) == id_key:
                orders[str(m)] = orders.get(str(m), 0) + 1
                break
            A = mul(A, t)
        else:
            raise AssertionError(f"Missing congruence order for {t}")
        for g, delta in ((X, 1), (Y, 0)):
            tg = mul(t, g)
            target, j_next = lifts[key(tg)]
            edge = mul(tg, inv(target))
            # Evaluate the character on the kernel itself, independently
            # of either linking-number algorithm. Reverse edges negate it.
            if key(edge) != id_key or phi(edge)[0] != j + delta - j_next:
                raise AssertionError(f"Failed Schreier edge at lift {t}, meridian {g}")
            if edge != identity:
                edges.add(edge)
            checked += 1

    # The Schubert word starts with Y. Remove its X framing, then invert
    # the conjugate longitude because J interchanges the inverse meridians.
    longitude = identity
    framing = 0
    for i in range(1, p):
        g = Y if i % 2 else X
        negative = (i * q // p) % 2
        longitude = mul(longitude, inv(g) if negative else g)
        if i % 2 == 0:
            framing += -1 if negative else 1
    for _ in range(abs(framing)):
        longitude = mul(longitude, inv(X) if framing > 0 else X)
    longitudes = (longitude, inv(conjugate(longitude)))
    for meridian, peripheral in zip((X, Y), longitudes):
        if mul(meridian, peripheral) != mul(peripheral, meridian):
            raise AssertionError(f"Peripheral words do not commute for S({p},{q})")
    meridian_values = [list(direct(g)[0]) for g in (X, Y)]
    longitude_values = [list(direct(g)[0]) for g in longitudes]
    if meridian_values != [[1, 0], [0, 1]] or longitude_values != [[0, linking], [linking, 0]]:
        raise AssertionError(f"Incorrect peripheral values for S({p},{q})")
    return {
        "normal_forms": len(lifts),
        "order_distribution": orders,
        "max_abs_coordinate": max(
            abs(z) for t, _ in lifts.values() for row in t for entry in row for z in entry
        ),
        "edges_checked": checked,
        "distinct_nonidentity_edges": len(edges),
        "meridians": meridian_values,
        "preferred_longitudes": longitude_values,
    }


def certify_link_transversals() -> dict:
    """Verify both finite normal forms and all 60 + 96 linking-character identities."""
    return {
        "link_6_2_2": _certify_link_transversal(
            L622_X, L622_Y, _L622_LIFTS, emat_key12, emat_mul, emat_inv, emat_j_theta_conj,
            _l622_phi_with_divisions, link_6_2_2_linking_numbers_direct, 10, 3, 3,
        ),
        "link_6_3_2": _certify_link_transversal(
            L632_X, L632_Y, _L632_LIFTS, m7_mod8, m7_mul, m7_inv, m7_j_tau_conj,
            link_6_3_2_phi_X, link_6_3_2_linking_numbers_direct, 12, 5, 2,
        ),
    }


# =============================================================================
# 4. Unconditional Schreier-Lemma & Cusp-Boundary Certificates
# =============================================================================

def build_o7_schreier_generators() -> tuple[dict[O7Mat, O7Mat], list[O7Mat]]:
    """Build all 288 coset reps of SL_2(O_{-7}) / Gamma(2*tau_7) and all 178 distinct
    non-trivial Schreier generators of Gamma(2*tau_7) from <S, T_1, T_{tau_7}>.
    """
    sl2_gens = (O7_S, O7_T1, O7_TTAU)
    reps: dict[O7Mat, O7Mat] = {O7_I: O7_I}
    queue: list[O7Mat] = [O7_I]
    while queue:
        k = queue.pop(0)
        r = reps[k]
        for x in sl2_gens:
            rx = m7_mul(r, x)
            kx = m7_mod8(rx)
            if kx not in reps:
                reps[kx] = rx
                queue.append(kx)
    schreier: list[O7Mat] = []
    seen: set[O7Mat] = set()
    for r in reps.values():
        for x in sl2_gens:
            rx = m7_mul(r, x)
            s = m7_mul(rx, m7_inv(reps[m7_mod8(rx)]))
            if s != O7_I and s not in seen:
                seen.add(s)
                schreier.append(s)
    return reps, schreier


def certify_o7_schreier_theorems() -> dict:
    """Run the unconditional Schreier-Lemma proofs on Gamma(2*tau_7) <| SL_2(O_{-7}):
      1. K_{-7}(a, c) in O_{-7} for ALL admissible coprime pairs (2 nmid N(c), aU = +/-U);
      2. 3-term Link 6_3^2 = S(12, 5) linking-number formula Phi_{6_3^2, X} on all of Gamma(2*tau_7).
    """
    reps, schreier = build_o7_schreier_generators()
    admiss_a = tuple(e for e in _ELEMS8_E7 if o7_canon8(o7_mul(e, (1, 1))) in ((1, 1), (3, 1)))
    admiss_c = tuple(e for e in _ELEMS8_E7 if (o7_norm(e) & 1) == 1)

    # tau -> 2 (mod 4) has kernel (tau^2). Two values of determinant
    # four witness the whole ideal on each admissible residue column.
    images = {(a, c): set() for a in admiss_a for c in admiss_c}
    int_schreier_fails = 0
    for s in schreier:
        for a0 in admiss_a:
            for c0 in admiss_c:
                w = eval_w_scz_o7_896(s, a0, c0)
                if w[0] % 896 != 0 or w[1] % 896 != 0:
                    int_schreier_fails += 1
                    continue
                u, v = w[0] // 896, w[1] // 896
                if (u + 2 * v) % 4:
                    raise AssertionError("Schreier value outside (tau^2)")
                images[a0, c0].add((u, v))
    if len(images) != 8 or any(not {(-2, 1), (0, 2)} <= values for values in images.values()):
        raise AssertionError("Missing ideal generators")
    rep_values = {}

    int_rep_checked = 0
    int_rep_fails = 0
    for k, r in reps.items():
        a0, c0 = k[0][0], k[1][0]
        if a0 in admiss_a and c0 in admiss_c:
            int_rep_checked += 1
            w = eval_w_scz_o7_896(r, a0, c0)
            if w[0] % 896 != 0 or w[1] % 896 != 0:
                int_rep_fails += 1
                continue
            u, v = w[0] // 896, w[1] // 896
            if (u + 2 * v) % 4:
                raise AssertionError("Coset value outside (tau^2)")
            label = f"({u},{v})"
            rep_values[label] = rep_values.get(label, 0) + 1
    if int_schreier_fails or int_rep_fails or int_rep_checked != 64:
        raise AssertionError("Incomplete ideal certificate")

    l632_fails = 0
    for h in (L632_X, L632_Y):
        hinv = m7_inv(h)
        for s in schreier:
            hsh = m7_mul(m7_mul(h, s), hinv)
            if link_6_3_2_phi_X(hsh)[0] != link_6_3_2_phi_X(s)[0]:
                l632_fails += 1

    norm_x4 = link_6_3_2_phi_X(m7_pow(L632_X, 4))[0]
    norm_y2 = link_6_3_2_phi_X(m7_pow(L632_Y, 2))[0]
    return {
        "index_sl2_o7": len(reps),
        "schreier_generators": len(schreier),
        "exact_ideal_classes": len(images),
        "admissible_rep_values": rep_values,
        "k7_integrality_schreier_pairs": len(schreier) * len(admiss_a) * len(admiss_c),
        "k7_integrality_schreier_fails": int_schreier_fails,
        "k7_integrality_admissible_reps": int_rep_checked,
        "k7_integrality_admissible_rep_fails": int_rep_fails,
        "link_6_3_2_conjugation_pairs": len(schreier) * 2,
        "link_6_3_2_conjugation_fails": l632_fails,
        "link_6_3_2_phi_X_on_X4_Y2": [norm_x4, norm_y2],
    }


def certify_6_2_2_schreier_theorem() -> dict:
    """Run the unconditional Schreier-Lemma proof for the 4-term Link 6_2^2 = S(10, 3)
    linking-number formula Phi_{6_2^2, X} across all 886 Schreier generators of Gamma(2*theta).
    """
    reps, schreier = build_eisenstein_schreier_generators()
    fails = 0
    for h in (L622_X, L622_Y):
        hinv = emat_inv(h)
        for s in schreier:
            hsh = emat_mul(emat_mul(h, s), hinv)
            if link_6_2_2_phi_X_detailed(hsh)[0] != link_6_2_2_phi_X_detailed(s)[0]:
                fails += 1
    norm_x6 = link_6_2_2_phi_X_detailed(emat_pow(L622_X, 6))[0]
    norm_y2 = link_6_2_2_phi_X_detailed(emat_pow(L622_Y, 2))[0]
    return {
        "index_sl2_zw": len(reps),
        "cusp_table": certify_eisenstein_cusp_table(),
        "schreier_generators": len(schreier),
        "link_6_2_2_conjugation_pairs": len(schreier) * 2,
        "link_6_2_2_conjugation_fails": fails,
        "link_6_2_2_phi_X_on_X6_Y2": [norm_x6, norm_y2],
    }


def _exclude_shorter_formulas(rows: list[list[int]], target: list[int], terms: int) -> int:
    """Test every support of size 'terms' by exact row reduction over Q.

    Each conjugate supplies both integer coordinate rows. Zero coefficients
    are allowed, so this also excludes every smaller support. Integer pivot
    operations preserve the rational span even when a pivot is not a unit.
    """
    def extend(basis, vector):
        for pivot, row in basis:
            a = vector[pivot]
            if a:
                b = row[pivot]
                d = gcd(a, b)
                a, b = a // d, b // d
                vector = [b * x - a * y for x, y in zip(vector, row)]
        for pivot, value in enumerate(vector):
            if value:
                return basis + [(pivot, vector)]
        return basis

    checked = 0
    pairs = list(zip(rows[::2], rows[1::2]))
    for support in combinations(pairs, terms):
        basis = []
        for u, v in support:
            basis = extend(extend(basis, u), v)
        if len(extend(basis, target)) == len(basis):
            raise AssertionError(f"Found a linking formula with at most {terms} terms")
        checked += 1
    return checked


def _eisenstein_cusp_label(v):
    """Cusp in P¹(F₄) × P¹(F₃) and exponent of the slope multiplier ω^(2e)."""
    # Encode 0,1,ω,ω²,∞ by 0,1,2,3,4 in the first factor, ∞ by 3 in the second.
    a, c = (x % 2 + 2 * (y % 2) for x, y in v)
    b, d = ((x + y) % 3 for x, y in v)
    e = (c or a) - 1  # nonzero first-factor scaling unit is ω^e
    i = 4 if not c else (1 + (a - 1 - e) % 3 if a else 0)
    j = b * d % 3 if d else 3
    return i, j, 2 * e % 3


def certify_eisenstein_cusp_table() -> dict:
    """Check the 20-cusp table and its twisted orbit."""
    reps, _ = build_eisenstein_schreier_generators()

    def chi(p):
        a, c = emat_vec(p, ((2, 0), (1, 0)))
        return eval_j_neg3_euclidean_with_divisions(a, c)[0]

    cusps = {}
    for g in reps.values():
        i, j, k = _eisenstein_cusp_label((g[0][0], g[1][0]))
        if k == 0:
            cusps.setdefault((i, j), g)
    if len(cusps) != 20:
        raise AssertionError("Expected 20 cusps modulo Eisenstein units")

    # Slopes 2θ, 2θω. Row 0 has support {0,∞}, all others {1,−1}.
    A = ((0, 1), (1, 0))
    rows = (((-2, -2), (2, 0)), A, ((-1, -1), (0, 1)), ((1, 0), (-1, -1)), A)
    target = ((0, -3), (0, -3), (-3, 3), (-3, 3), (3, 0))

    def table(i, j):
        return rows[i] if (i == 0) == (j in (0, 3)) else ((0, 0), (0, 0))

    phi = []
    for (i, j), g in cusps.items():
        for z, value, x in zip(((2, -2), (2, 4)), table(i, j), target[i]):
            shear = (((1, 0), z), ((0, 0), (1, 0)))
            p = emat_mul(emat_mul(g, shear), emat_inv(g))
            if chi(p) != value or link_6_2_2_phi_X_detailed(p)[0] != x:
                raise AssertionError(f"Incorrect Eisenstein table at {i}, {j}, {z}")
            phi.append(x)

    def signature(h):
        values = []
        for g in cusps.values():
            i, j, k = _eisenstein_cusp_label(emat_vec(h, (g[0][0], g[1][0])))
            s, t = table(i, j)
            for _ in range(k):
                s, t = t, (-s[0] - t[0], -s[1] - t[1])
            values.extend((s, t))
        return tuple(values)

    orbit = {signature(h) for h in reps.values()}
    raw = [list(row) for values in orbit for row in zip(*values)]
    factors = _smith_factors(raw)
    augmented = _smith_factors(raw + [phi])
    if len(orbit) != 90 or factors != [1] * 12 + [2] * 8 or augmented != [1] * 13 + [2] * 7:
        raise AssertionError("Unexpected Eisenstein cusp orbit or lattice")
    return {
        "peripheral_values_checked": len(phi),
        "three_term_supports_excluded": _exclude_shorter_formulas(raw, phi, 3),
        "orbit_size": len(orbit),
        "smith_factors": factors,
        "smith_factors_with_phi_x": augmented,
    }


def _o7_relation_pivots(reps: dict[O7Mat, O7Mat]) -> int:
    """Upper bound on the abelianization from four verified projective relations.

    Lift the words at every vertex of the projective quotient graph. A negative
    letter traverses the positive edge at its predecessor with coefficient -1.
    Only unit pivots are used, so each elimination splits off a free summand.
    """
    def projective(m: O7Mat) -> O7Mat:
        (a, b), (c, d) = m
        negative = ((o7_neg(a), o7_neg(b)), (o7_neg(c), o7_neg(d)))
        return min(m7_mod8(m), m7_mod8(negative))

    vertices = sorted({projective(m) for m in reps})
    if len(vertices) != 144:
        raise AssertionError("Unexpected projective quotient")
    index = {x: i for i, x in enumerate(vertices)}
    generators = (O7_S, O7_T1, O7_TTAU)
    action = {}
    for j, g in enumerate(generators, start=1):
        for letter, step in ((j, g), (-j, m7_inv(g))):
            action[letter] = [index[projective(m7_mul(x, step))] for x in vertices]

    words = ((1, 1), (1, 2) * 3, (2, 3, -2, -3), (1, 3, 1, 2, -3) * 2)
    rows = []
    for word in words:
        product = O7_I
        for letter in word:
            g = generators[abs(letter) - 1]
            product = m7_mul(product, g if letter > 0 else m7_inv(g))
        if product not in (O7_I, m7_pow(O7_S, 2)):
            raise AssertionError(f"Invalid relation {word}")
        for start in range(len(vertices)):
            vertex = start
            row = {}
            for letter in word:
                target = action[letter][vertex]
                edge = (vertex if letter > 0 else target, abs(letter))
                row[edge] = row.get(edge, 0) + (1 if letter > 0 else -1)
                if not row[edge]:
                    del row[edge]
                vertex = target
            if vertex != start:
                raise AssertionError("Lift of relation did not close")
            rows.append(row)

    pivots = 0
    while True:
        rows = [r for r in rows if r]
        if not rows:
            return pivots
        pivot = min(((len(r), i, e) for i, r in enumerate(rows)
                     for e, v in r.items() if abs(v) == 1), default=None)
        if pivot is None:
            raise AssertionError("The remaining relation matrix has no unit pivot")
        _, i, edge = pivot
        base = rows.pop(i)
        for row in rows:
            if edge in row:
                scale = row[edge] * base[edge]
                for e, v in base.items():
                    row[e] = row.get(e, 0) - scale * v
                    if not row[e]:
                        del row[e]
        pivots += 1


def _smith_factors(rows: list[list[int]]) -> list[int]:
    """Nonzero integral Smith factors, with positive signs."""
    from sympy import Matrix, ZZ
    from sympy.matrices.normalforms import smith_normal_form

    diagonal = smith_normal_form(Matrix(rows), domain=ZZ).diagonal()
    return [abs(int(x)) for x in diagonal if x]


def _o7_cusp_label(v):
    """Primitive column modulo sign in P¹(Z/4) × P¹(F₂), by τ ↦ (2,1)."""
    row = tuple((a + 2*b) % 4 for a, b in v)
    return min(row, tuple(-x % 4 for x in row)), tuple((a + b) % 2 for a, b in v)


def certify_o7_cusp_table() -> dict:
    """Compare one character with the cusp table, then use permutations only."""
    # The two entries at each cusp are χ on g T_4 g⁻¹ and g T_{2τ} g⁻¹.
    # Columns (0,1) and (1,0) agree. Column (1,1) is distinguished.
    zero = ((0, 0), (0, 0))
    A = (zero, ((4, 0), (0, 2)))
    B = (((0, 0), (0, 2)), ((4, -4), (0, 2)))
    C = (((-4, 2), (-2, 3)), zero)
    table = {(0, 1): A, (1, 0): A, (1, 2): B, (2, 1): B, (1, 1): C, (1, 3): C}
    reps, _ = build_o7_schreier_generators()
    cusps = {}
    for g in reps.values():
        cusps.setdefault(_o7_cusp_label((g[0][0], g[1][0])), g)
    if len(cusps) != 18:
        raise AssertionError("Expected 18 primitive columns modulo sign")
    for (row, col), g in cusps.items():
        for z, value in zip(((4, 0), (0, 2)), table[row][col == (1, 1)]):
            shear = (((1, 0), z), ((0, 0), (1, 0)))
            p = m7_mul(m7_mul(g, shear), m7_inv(g))
            a, c = m7_vec(p, ((1, 0), (1, 0)))
            if eval_k_neg7_cocycle(a, c)[0] != value:
                raise AssertionError(f"Incorrect cusp table at {row}, {col}, {z}")

    def signature(h):
        values = []
        for g in cusps.values():
            r, j = _o7_cusp_label(m7_vec(h, (g[0][0], g[1][0])))
            values.extend(table[r][j == (1, 1)])
        return tuple(values)

    orbit = sorted({signature(h) for h in reps.values()})
    if len(orbit) != 36:
        raise AssertionError("Incorrect size of the cusp table orbit")
    raw, normalized = [], []
    for vals in orbit:
        raw.extend(map(list, zip(*vals)))
        divided = [o7_div_tau(o7_div_tau(v)) for v in vals]
        normalized.extend(map(list, zip(*divided)))

    # The X-character only depends on the first row label modulo 2.
    phi = []
    for (u, v), _ in cusps:
        at_infinity = (u % 2, v % 2) == (1, 0)
        phi.extend((4, 2) if at_infinity else (-2, 0))
    for k, triple in enumerate(zip(*(signature(g) for g, _ in _L632_CONJS))):
        if sum(x for x, _ in triple) != -2 * phi[k]:
            raise AssertionError("Peripheral formula for the X-character failed")

    factors = _smith_factors(raw)
    augmented = _smith_factors(raw + [phi])
    primitive = _smith_factors(normalized)
    if factors != [1] * 6 + [2] + [4] * 11 or augmented != [1] * 6 + [2] * 2 + [4] * 10:
        raise AssertionError("Unexpected cusp lattice or linking augmentation")
    if primitive != [1] * 12 + [2] * 4 + [4] * 2 or _smith_factors(normalized + [phi]) != primitive:
        raise AssertionError("Unexpected normalized cusp lattice")
    return {
        "peripheral_values_checked": 2 * len(cusps),
        "two_term_supports_excluded": _exclude_shorter_formulas(raw, phi, 2),
        "orbit_size": len(orbit),
        "smith_factors": factors,
        "smith_factors_with_phi_x": augmented,
        "smith_factors_divided_by_tau_squared": primitive,
    }


def certify_o7_cusp_boundary_ranks() -> dict:
    """Certify the integral and rational span of the level 2*tau_7 characters."""
    reps, schreier = build_o7_schreier_generators()
    # Enumerate the 18 cusps of Gamma(2*tau_7) = orbits of +/- first column mod 2*tau_7
    cusps: dict[tuple[O7Int, O7Int], O7Mat] = {}
    for k, r in reps.items():
        col = (k[0][0], k[1][0])
        neg_col = (o7_canon8(o7_neg(col[0])), o7_canon8(o7_neg(col[1])))
        key = min(col, neg_col)
        if key not in cusps:
            cusps[key] = r
    # Build the 36 peripheral parabolics g T_4 g^{-1}, g T_{2*tau_7} g^{-1}
    T4: O7Mat = (((1, 0), (4, 0)), ((0, 0), (1, 0)))
    T2t: O7Mat = (((1, 0), (0, 2)), ((0, 0), (1, 0)))
    parabolics: list[O7Mat] = []
    for g in cusps.values():
        ginv = m7_inv(g)
        for T in (T4, T2t):
            parabolics.append(m7_mul(m7_mul(g, T), ginv))

    # Deduplicate on the generating set itself, before restriction to the cusps.
    full_rows: list[list[int]] = []
    cusp_rows: list[list[int]] = []
    seen = set()
    for g in reps.values():
        ginv = m7_inv(g)

        def evaluate(points):
            values = []
            for matrix in points:
                a, c = m7_vec(m7_mul(m7_mul(g, matrix), ginv), ((1, 0), (1, 0)))
                values.append(eval_k_neg7_cocycle(a, c)[0])
            return tuple(values)

        signature = evaluate(schreier)
        if signature not in seen:
            seen.add(signature)
            full_rows.extend(map(list, zip(*signature)))
            cusp_rows.extend(map(list, zip(*evaluate(parabolics))))

    cusp_rank, _, _, cusp_det = _exact_rational_rank_and_det(cusp_rows)
    full_rank, _, _, _ = _exact_rational_rank_and_det(full_rows)
    pivots = _o7_relation_pivots(reps)
    rank_bound = 3 * 144 - (144 - 1) - pivots
    if not (len(cusps) == 18 and len(seen) == 36 and cusp_rank == full_rank == rank_bound == 18):
        raise AssertionError("The independent upper and lower bounds do not match")

    def normalized(rows):
        result = []
        for u, v in zip(rows[::2], rows[1::2]):
            pairs = [o7_div_tau(o7_div_tau(z)) for z in zip(u, v)]
            result.extend(map(list, zip(*pairs)))
        return result

    normal = _smith_factors(normalized(full_rows))
    if normal != [1] * 12 + [2] * 4 + [4] * 2 or _smith_factors(normalized(cusp_rows)) != normal:
        raise AssertionError("Unexpected Smith factors after division by tau^2")
    factors = _smith_factors(full_rows)
    phi = [link_6_3_2_phi_X(s)[0] for s in schreier]
    augmented = _smith_factors(full_rows + [phi])
    if factors != [1] * 6 + [2] + [4] * 11 or _smith_factors(cusp_rows) != factors:
        raise AssertionError("Unexpected Smith factors of the symbol lattice")
    if augmented != [1] * 6 + [2] * 2 + [4] * 10:
        raise AssertionError("Unexpected lattice after adjoining the linking character")
    return {
        "num_cusps": len(cusps),
        "num_parabolics": len(parabolics),
        "num_conjugators": len(seen),
        "num_schreier_generators": len(schreier),
        "cusp_boundary_rank": cusp_rank,
        "cusp_minor_det": cusp_det,
        "full_h1_rank_on_schreier": full_rank,
        "kernel_of_boundary_dim": full_rank - cusp_rank,
        "unit_pivots": pivots,
        "abelianization_rank_bound": rank_bound,
        "cusp_table": certify_o7_cusp_table(),
        "smith_factors": factors,
        "normalized_smith_factors": normal,
        "smith_factors_with_phi_x": augmented,
    }


# =============================================================================
# 5. Universal Gaussian Unipotent Quasi-Periodicity & Imaginary Branch
# =============================================================================

def gaussian_unipotent_shift_matrix(r: GInt, q: GInt) -> GMat:
    """Build the unipotent shift matrix N_{r, q} in Gamma(2(1+i)) < SL_2(Z[i]):
      N_{r, q} = [[1 + 2(1+i)(1-r)q, -2(1+i)(1-r)^2 q], [2(1+i)q, 1 - 2(1+i)(1-r)q]].
    Satisfies det(N_{r, q}) = 1, N_{r, q1 + q2} = N_{r, q1} * N_{r, q2}, and
      N_{r, q} (r + (1-r)c, c)^T = (r + (1-r)(c + 2(1+i)rq), c + 2(1+i)rq)^T.
    """
    m1r = gauss_sub((1, 0), r)
    t = gauss_mul((2, 2), q)
    tm1r = gauss_mul(t, m1r)
    return (
        (gauss_add((1, 0), tm1r), gauss_neg(gauss_mul(tm1r, m1r))),
        (t, gauss_sub((1, 0), tm1r)),
    )


def eval_k_neg4_imaginary_cocycle(a: GInt, c: GInt) -> tuple[int, int]:
    """Pure-integer O(log N(c)) evaluator on the imaginary admissible branch:
    coprime a == 1 (mod 2), c == i (mod 2) in Z[i], returning (m, euc_steps)
    where K_{-4}(a, c) = m * i in i*Z.
    """
    if (a[0] & 1) != 1 or (a[1] & 1) != 0 or (c[0] & 1) != 0 or (c[1] & 1) != 1:
        raise ValueError(f"Imaginary branch requires a == 1 (mod 2), c == i (mod 2); got a={a}, c={c}")
    val, steps = eval_k_neg4_cocycle_128(a, c)
    if val[0] != 0 or (val[1] & 127) != 0:
        raise AssertionError(f"Imaginary-branch integrality violation: 128*K={val} at a={a}, c={c}")
    return val[1] // 128, steps


def certify_gaussian_imaginary_branch_and_unipotent() -> dict:
    """Certify unconditionally via Schreier's Lemma:
      1. K_{-4}(a, c) in i*Z for all coprime a == 1 (mod 2), c == i (mod 2);
      2. Universal Gaussian unipotent shift slopes across all 8 classes r mod 2(1+i).
    """
    reps, schreier = build_gaussian_schreier_generators()
    odd_a = ((1, 0), (3, 0))
    imag_c = ((0, 1), (2, 1))
    Ji: GMat = (((0, 0), (0, -1)), ((0, -1), (0, 0)))  # det = +1, maps (a,c)^T -> (-ic, -ia)^T
    Ji_inv = gmat_inv(Ji)
    sch_fails = 0
    sch_rec_fails = 0
    for s in schreier:
        s_conj = gmat_mul(gmat_mul(Ji, s), Ji_inv)
        for a0 in odd_a:
            for c0 in imag_c:
                w = eval_w_scz_gaussian_128(s, a0, c0)
                if w[0] != 0 or (w[1] & 127) != 0:
                    sch_fails += 1
                a0p = gauss_canon8(gauss_mul((0, -1), c0))
                c0p = gauss_canon8(gauss_mul((0, -1), a0))
                if eval_w_scz_gaussian_128(s_conj, a0p, c0p) != w:
                    sch_rec_fails += 1
    rep_checked = 0
    rep_fails = 0
    rep_rec_fails = 0
    for k, r in reps.items():
        a0, c0 = k[0][0], k[1][0]
        if a0 in odd_a and c0 in imag_c:
            rep_checked += 1
            w = eval_w_scz_gaussian_128(r, a0, c0)
            if w[0] != 0 or (w[1] & 127) != 0:
                rep_fails += 1
            a0p = gauss_canon8(gauss_mul((0, -1), c0))
            c0p = gauss_canon8(gauss_mul((0, -1), a0))
            if eval_w_scz_gaussian_128(gmat_mul(Ji, r), a0p, c0p) != w:
                rep_rec_fails += 1

    slopes: dict[str, list[int]] = {}
    for v in (0, 1):
        for u in (0, 1, 2, 3):
            r = (u, v)
            s_pair: list[int] = []
            for q in ((1, 0), (0, 1)):
                N = gaussian_unipotent_shift_matrix(r, q)
                if gmat_mod8(N) != G_I:
                    raise AssertionError(f"N_{{r,q}} not in Gamma(2(1+i)) for r={r}, q={q}")
                w = eval_w_scz_gaussian_128(N, (1, 0), (1, 0))
                if w[1] != 0 or (w[0] & 127) != 0:
                    raise AssertionError(f"Non-integral unipotent slope {w} at r={r}, q={q}")
                s_pair.append(w[0] // 128)
            slopes[f"({u},{v})"] = s_pair

    return {
        "imaginary_schreier_pairs": len(schreier) * 4,
        "imaginary_schreier_fails": sch_fails,
        "imaginary_reciprocity_schreier_fails": sch_rec_fails,
        "imaginary_reps_checked": rep_checked,
        "imaginary_rep_fails": rep_fails,
        "imaginary_reciprocity_rep_fails": rep_rec_fails,
        "unipotent_slopes_mod_2_1pi": slopes,
    }
