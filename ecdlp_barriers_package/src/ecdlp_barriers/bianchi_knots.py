"""Universal Zero-Boundary Bianchi Homomorphisms, Pure-Integer O(log N) Gaussian K_{-4}
Reciprocity, and O(log ||gamma||) Hyperbolic Knot & Link Linking-Number Algorithms.

Implements zero-floating-point exact algebraic algorithms for:
  1. Pure-integer O(log N(c)) evaluation of the Gaussian reciprocity symbol K_{-4}(a, c) in Z
     via the exact algebraic Sczech 1-cocycle tables on E_{-4}[2(1 + i)] (zero mpmath dependency).
  2. Exact 4-term O(log ||gamma||) linking-number formula for the Figure-Eight Knot (4_1)
     on the Riley group Gamma_fig8 < SL_2(Z[omega]) via J_{-3}.
  3. Exact minimal-term O(log ||gamma||) linking-number formulas for the Whitehead Link (5_1^2)
     on Gamma_WL < SL_2(Z[i]) via K_{-4}.
  4. Exact 2-term M_3-symmetric O(log ||gamma||) linking-number formulas for the Borromean Rings
     (6_2^3) on the Wielenberg index-24 subgroup Gamma_BR < SL_2(Z[i]) via K_{-4}.
  5. Unconditional Schreier-Lemma group-theoretic certification on all Schreier generators of
     Gamma(2(1 + i)) <| SL_2(Z[i]) and Gamma(2*theta) <| SL_2(Z[omega]).
"""
from __future__ import annotations

from fractions import Fraction

from .arithmetic import eisenstein_mul, eisenstein_norm
from .reciprocity import eval_j_neg3_euclidean

GInt = tuple[int, int]
GMat = tuple[tuple[GInt, GInt], tuple[GInt, GInt]]
EInt = tuple[int, int]
EMat = tuple[tuple[EInt, EInt], tuple[EInt, EInt]]


# =============================================================================
# 1. Exact Gaussian Integer & SL_2(Z[i]) Arithmetic
# =============================================================================

def gauss_add(a: GInt, b: GInt) -> GInt:
    return (a[0] + b[0], a[1] + b[1])


def gauss_sub(a: GInt, b: GInt) -> GInt:
    return (a[0] - b[0], a[1] - b[1])


def gauss_neg(a: GInt) -> GInt:
    return (-a[0], -a[1])


def gauss_conj(a: GInt) -> GInt:
    return (a[0], -a[1])


def gauss_mul(a: GInt, b: GInt) -> GInt:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_norm(a: GInt) -> int:
    return a[0] * a[0] + a[1] * a[1]


def gauss_divmod_nearest(a: GInt, b: GInt) -> tuple[GInt, GInt]:
    """Exact nearest Gaussian integer quotient and remainder a = q * b + r (N(r) <= N(b)/2)."""
    nb = gauss_norm(b)
    if nb == 0:
        raise ZeroDivisionError("division by zero in Z[i]")
    num = gauss_mul(a, gauss_conj(b))
    q = ((2 * num[0] + nb) // (2 * nb), (2 * num[1] + nb) // (2 * nb))
    return q, gauss_sub(a, gauss_mul(q, b))


def gauss_egcd(a: GInt, b: GInt) -> tuple[GInt, GInt, GInt]:
    """Extended Euclidean algorithm in Z[i]: returns (g, x, y) with x*a + y*b = g."""
    x0, x1 = (1, 0), (0, 0)
    y0, y1 = (0, 0), (1, 0)
    while b != (0, 0):
        q, r = gauss_divmod_nearest(a, b)
        a, b = b, r
        x0, x1 = x1, gauss_sub(x0, gauss_mul(q, x1))
        y0, y1 = y1, gauss_sub(y0, gauss_mul(q, y1))
    return a, x0, y0


def gauss_canon8(z: GInt) -> GInt:
    """Canonical representative of z in Z[i] / (2 + 2i) (8 elements: u in 0..3, v in 0..1)."""
    u = z[0] & 3
    v = z[1] & 3
    if v >= 2:
        u = (u - 2) & 3
        v -= 2
    return (u, v)


def gmat_mul(A: GMat, B: GMat) -> GMat:
    return (
        (
            gauss_add(gauss_mul(A[0][0], B[0][0]), gauss_mul(A[0][1], B[1][0])),
            gauss_add(gauss_mul(A[0][0], B[0][1]), gauss_mul(A[0][1], B[1][1])),
        ),
        (
            gauss_add(gauss_mul(A[1][0], B[0][0]), gauss_mul(A[1][1], B[1][0])),
            gauss_add(gauss_mul(A[1][0], B[0][1]), gauss_mul(A[1][1], B[1][1])),
        ),
    )


def gmat_inv(M: GMat) -> GMat:
    """Inverse in SL_2(Z[i])."""
    return ((M[1][1], gauss_neg(M[0][1])), (gauss_neg(M[1][0]), M[0][0]))


def gmat_vec(M: GMat, v: tuple[GInt, GInt]) -> tuple[GInt, GInt]:
    return (
        gauss_add(gauss_mul(M[0][0], v[0]), gauss_mul(M[0][1], v[1])),
        gauss_add(gauss_mul(M[1][0], v[0]), gauss_mul(M[1][1], v[1])),
    )


def gmat_pow(M: GMat, k: int) -> GMat:
    if k < 0:
        return gmat_pow(gmat_inv(M), -k)
    res: GMat = (((1, 0), (0, 0)), ((0, 0), (1, 0)))
    base = M
    while k > 0:
        if k & 1:
            res = gmat_mul(res, base)
        base = gmat_mul(base, base)
        k >>= 1
    return res


def gmat_comm(A: GMat, B: GMat) -> GMat:
    return gmat_mul(gmat_mul(A, B), gmat_mul(gmat_inv(A), gmat_inv(B)))


def gmat_mod8(M: GMat) -> GMat:
    return (
        (gauss_canon8(M[0][0]), gauss_canon8(M[0][1])),
        (gauss_canon8(M[1][0]), gauss_canon8(M[1][1])),
    )


G_I: GMat = (((1, 0), (0, 0)), ((0, 0), (1, 0)))
G_S: GMat = (((0, 0), (-1, 0)), ((1, 0), (0, 0)))
G_T1: GMat = (((1, 0), (1, 0)), ((0, 0), (1, 0)))
G_TI: GMat = (((1, 0), (0, 1)), ((0, 0), (1, 0)))

# Whitehead Link (5_1^2) canonical hyperbolic holonomy in SL_2(Z[i])
WL_X: GMat = (((1, 0), (1, 0)), ((0, 0), (1, 0)))
WL_Y: GMat = (((1, 0), (0, 0)), ((-1, -1), (1, 0)))

# Symmetric Borromean Rings (6_2^3) canonical Wielenberg index-24 holonomy in SL_2(Z[i])
BR_A: GMat = (((1, 0), (-1, 1)), ((0, 0), (1, 0)))
BR_B: GMat = (((1, 0), (0, 0)), ((1, -1), (1, 0)))
BR_C: GMat = (((2, -1), (-1, 1)), ((1, -1), (0, 1)))
BR_M3: GMat = (((0, 0), (-1, 0)), ((1, 0), (-1, 0)))


# =============================================================================
# 2. Pure-Algebraic Exact Sczech 1-Cocycle Tables on E_{-4}[2(1 + i)]
# =============================================================================
# On E_{-4} (scaled to y^2 = x^3 - x, e_1 = 1, e_2 = -1, e_3 = 0, U = (1-i)/4):
#   wp(U) = i, wp'(U) = 2(1-i), wp''(U) = -8 => Z(U) = -wp''(U)/(4 wp'(U)) = (1+i)/2,
#   Z(U)^2 = i/2, F_2(U) = (Z(U)^2 - wp(U))/2 = -i/4;
#   r_j = Res_{T_j}(1/f_U) = (i, (1-i)/2, (-1-i)/2) => 32 * r_j / (4i) = (8, -4-4i, -4+4i).
# Every entry of F2_TAB, WP_TAB, ZZ_TAB below is derived purely algebraically (Lean 4
# e4_two_torsion_residue_zero_sum & e4_duplication_zeta_and_f2_exact).

_ELEMS8: tuple[GInt, ...] = tuple((u, v) for v in (0, 1) for u in (0, 1, 2, 3))
_IDX8: dict[GInt, int] = {e: idx for idx, e in enumerate(_ELEMS8)}
_NEG8: tuple[int, ...] = tuple(_IDX8[gauss_canon8(gauss_neg(e))] for e in _ELEMS8)
_ADD8: tuple[tuple[int, ...], ...] = tuple(
    tuple(_IDX8[gauss_canon8(gauss_add(e1, e2))] for e2 in _ELEMS8) for e1 in _ELEMS8
)
_MUL8: tuple[tuple[int, ...], ...] = tuple(
    tuple(_IDX8[gauss_canon8(gauss_mul(e1, e2))] for e2 in _ELEMS8) for e1 in _ELEMS8
)

_WP_4: dict[GInt, GInt] = {
    (0, 0): (0, 0),
    (2, 0): (0, 0),
    (1, 1): (4, 0),
    (3, 1): (-4, 0),
    (1, 0): (0, 4),
    (3, 0): (0, 4),
    (0, 1): (0, -4),
    (2, 1): (0, -4),
}
_Z_2: dict[GInt, GInt] = {
    (0, 0): (0, 0),
    (2, 0): (0, 0),
    (1, 1): (0, 0),
    (3, 1): (0, 0),
    (1, 0): (1, 1),
    (3, 0): (-1, -1),
    (0, 1): (1, -1),
    (2, 1): (-1, 1),
}
_F2_4: dict[GInt, GInt] = {
    (0, 0): (0, 0),
    (2, 0): (0, 0),
    (1, 1): (-2, 0),
    (3, 1): (2, 0),
    (1, 0): (0, -1),
    (3, 0): (0, -1),
    (0, 1): (0, 1),
    (2, 1): (0, 1),
}
_FAC_DIV4: tuple[GInt, ...] = ((2, 0), (-1, -1), (-1, 1))  # (32 * r_j / (4i)) / 4

F2_TAB_E4: tuple[tuple[GInt, ...], ...] = tuple(
    tuple(gauss_mul(_FAC_DIV4[j], _F2_4[e]) for e in _ELEMS8) for j in range(3)
)
WP_TAB_E4: tuple[tuple[GInt, ...], ...] = tuple(
    tuple(gauss_mul(_FAC_DIV4[j], _WP_4[e]) for e in _ELEMS8) for j in range(3)
)
ZZ_TAB_E4: tuple[tuple[tuple[GInt, ...], ...], ...] = tuple(
    tuple(
        tuple(gauss_mul(_FAC_DIV4[j], gauss_mul(_Z_2[eu], _Z_2[ev])) for ev in _ELEMS8)
        for eu in _ELEMS8
    )
    for j in range(3)
)

_CW_LIST: tuple[tuple[GInt, int], ...] = (((0, 0), 2), ((1, 0), -1), ((3, 0), -1))
_DK_LIST: tuple[tuple[GInt, int], ...] = (((0, 0), -2), ((1, 0), 1), ((3, 0), 1))
_TJ_LIST: tuple[GInt, ...] = ((2, 0), (1, 1), (3, 1))

_INIT_STATES_E4: dict[tuple[int, int], tuple[tuple[int, int, int, int], ...]] = {}
for _ia0, _a0 in enumerate(_ELEMS8):
    for _ic0, _c0 in enumerate(_ELEMS8):
        _st: list[tuple[int, int, int, int]] = []
        for _j, _Tj in enumerate(_TJ_LIST):
            _d: dict[tuple[int, int], int] = {}
            for _w, _cw in _CW_LIST:
                _u0 = _IDX8[gauss_canon8(gauss_mul(_c0, gauss_sub(_w, _Tj)))]
                for _uk, _dk in _DK_LIST:
                    _v0 = _IDX8[gauss_canon8(gauss_add(gauss_mul(_a0, _Tj), _uk))]
                    _d[(_u0, _v0)] = _d.get((_u0, _v0), 0) + _cw * _dk
            for (_u0, _v0), _coeff in _d.items():
                if _coeff != 0:
                    _st.append((_j, _u0, _v0, _coeff))
        _INIT_STATES_E4[(_ia0, _ic0)] = tuple(_st)


def factor_sl2_zi(M: GMat) -> list[tuple[str, GInt | None]]:
    """Factor any M in SL_2(Z[i]) into <= log_2(N(c)) + O(1) generators T_q and S."""
    a, b = M[0]
    c, d = M[1]
    if gauss_sub(gauss_mul(a, d), gauss_mul(b, c)) != (1, 0):
        raise ValueError(f"Matrix is not in SL_2(Z[i]): det != 1 for {M}")
    gens: list[tuple[str, GInt | None]] = []
    while c != (0, 0):
        q, r = gauss_divmod_nearest(a, c)
        if q != (0, 0):
            gens.append(("T", q))
            a = r
            b = gauss_sub(b, gauss_mul(q, d))
        gens.append(("S", None))
        a, b, c, d = c, d, gauss_neg(a), gauss_neg(b)
    q_end = gauss_mul(d, b)
    if a == (1, 0):
        pass
    elif a == (-1, 0):
        gens.extend([("S", None), ("S", None)])
    elif a == (0, -1):
        gens.extend([
            ("T", (0, 1)), ("S", None), ("T", (0, -1)), ("S", None), ("T", (0, 1)), ("S", None)
        ])
    elif a == (0, 1):
        gens.extend([
            ("T", (0, 1)), ("S", None), ("T", (0, -1)), ("S", None), ("T", (0, 1)),
            ("S", None), ("S", None), ("S", None),
        ])
    else:
        raise ValueError(f"Unexpected diagonal unit in SL_2(Z[i]): {a}")
    if q_end != (0, 0):
        gens.append(("T", q_end))
    return gens


def _accum_sczech_e4(
    gens: list[tuple[str, GInt | None]],
    ia0: int,
    ic0: int,
) -> GInt:
    tr = 0
    ti = 0
    for j, u, v, coeff in _INIT_STATES_E4[(ia0, ic0)]:
        ar = 0
        ai = 0
        F2j = F2_TAB_E4[j]
        WPj = WP_TAB_E4[j]
        ZZj = ZZ_TAB_E4[j]
        for typ, q in gens:
            if typ == "S":
                zr, zi = ZZj[u][v]
                ar += zr
                ai += zi
                u, v = v, _NEG8[u]
            else:
                assert q is not None
                qr, qi = q
                if u != 0:
                    fr, fi = F2j[u]
                    ar -= qr * fr + qi * fi
                    ai -= qr * fi - qi * fr
                elif v != 0:
                    wr, wi = WPj[v]
                    ar -= qr * wr - qi * wi
                    ai -= qr * wi + qi * wr
                iq = _IDX8[gauss_canon8(q)]
                v = _ADD8[_MUL8[iq][u]][v]
        tr += coeff * ar
        ti += coeff * ai
    return (tr, ti)


def eval_w_scz_gaussian_128(M: GMat, a0: GInt = (1, 0), c0: GInt = (1, 0)) -> GInt:
    """Evaluate 128 * W_Scz(M; a0, c0) in Z[i] for M in SL_2(Z[i]).

    On Gamma(2(1 + i)), M |-> eval_w_scz_gaussian_128(M, a0, c0) is an exact zero-defect
    group homomorphism into (Z[i], +).
    """
    gens = factor_sl2_zi(M)
    return _accum_sczech_e4(gens, _IDX8[gauss_canon8(a0)], _IDX8[gauss_canon8(c0)])


def eval_k_neg4_cocycle_128(a: GInt, c: GInt) -> tuple[GInt, int]:
    """Pure-integer O(log N(c)) evaluator returning (128 * K_{-4}(a, c), euc_steps).

    Valid for any coprime (a, c) in Z[i] with c != 0. Uses only the Gaussian Euclidean
    algorithm on (a, c) (<= floor(log_2 N(c)) + 1 divisions), requiring no extended gcd.
    """
    if c == (0, 0):
        raise ValueError("modulus c must be nonzero")
    gens: list[tuple[str, GInt | None]] = []
    aa, cc = a, c
    steps = 0
    while cc != (0, 0):
        steps += 1
        q, r = gauss_divmod_nearest(aa, cc)
        if q != (0, 0):
            gens.append(("T", q))
            aa = r
        gens.append(("S", None))
        aa, cc = cc, gauss_neg(aa)
    if gauss_norm(aa) != 1:
        raise ValueError(f"arguments a={a}, c={c} are not coprime in Z[i] (gcd={aa})")
    if aa == (-1, 0):
        gens.extend([("S", None), ("S", None)])
    elif aa == (0, -1):
        gens.extend([
            ("T", (0, 1)), ("S", None), ("T", (0, -1)), ("S", None), ("T", (0, 1)), ("S", None)
        ])
    elif aa == (0, 1):
        gens.extend([
            ("T", (0, 1)), ("S", None), ("T", (0, -1)), ("S", None), ("T", (0, 1)),
            ("S", None), ("S", None), ("S", None),
        ])
    val = _accum_sczech_e4(gens, _IDX8[gauss_canon8(a)], _IDX8[gauss_canon8(c)])
    return val, steps


def eval_k_neg4_cocycle(a: GInt, c: GInt) -> tuple[int, int]:
    """Exact pure-integer O(log N(c)) evaluator returning (K_{-4}(a, c) in Z, euc_steps)
    for coprime a == c == 1 (mod 2) in Z[i].
    """
    if (a[0] & 1) != 1 or (a[1] & 1) != 0 or (c[0] & 1) != 1 or (c[1] & 1) != 0:
        raise ValueError(f"K_{{-4}} in Z requires a == c == 1 (mod 2); got a={a}, c={c}")
    val, steps = eval_k_neg4_cocycle_128(a, c)
    if val[1] != 0 or (val[0] & 127) != 0:
        raise AssertionError(f"Integrality violation: 128*K={val} at a={a}, c={c}")
    return val[0] // 128, steps


def eval_k_plus_cocycle(k: int | GInt, c: GInt) -> tuple[int, int]:
    """Evaluate positive-branch Gaussian symbol K_+(k, c) in Z for primary c == 1 mod 2(1+i)."""
    if gauss_canon8(c) != (1, 0):
        raise ValueError(f"modulus c={c} must be primary (c == 1 mod 2(1+i))")
    kv: GInt = (int(k), 0) if isinstance(k, int) else (int(k[0]), int(k[1]))
    dk = gauss_canon8(gauss_sub((1, 0), kv))
    a = gauss_add(kv, gauss_mul(dk, c))
    return eval_k_neg4_cocycle(a, c)


# =============================================================================
# 3. O(log ||gamma||) Hyperbolic Linking-Number Algorithms (4_1, 5_1^2, 6_2^3)
# =============================================================================

def _eadd(a: EInt, b: EInt) -> EInt:
    return (a[0] + b[0], a[1] + b[1])


def emat_mul(A: EMat, B: EMat) -> EMat:
    return (
        (
            _eadd(eisenstein_mul(A[0][0], B[0][0]), eisenstein_mul(A[0][1], B[1][0])),
            _eadd(eisenstein_mul(A[0][0], B[0][1]), eisenstein_mul(A[0][1], B[1][1])),
        ),
        (
            _eadd(eisenstein_mul(A[1][0], B[0][0]), eisenstein_mul(A[1][1], B[1][0])),
            _eadd(eisenstein_mul(A[1][0], B[0][1]), eisenstein_mul(A[1][1], B[1][1])),
        ),
    )


def emat_inv(M: EMat) -> EMat:
    return (
        (M[1][1], (-M[0][1][0], -M[0][1][1])),
        ((-M[1][0][0], -M[1][0][1]), M[0][0]),
    )


def emat_vec(M: EMat, v: tuple[EInt, EInt]) -> tuple[EInt, EInt]:
    return (
        _eadd(eisenstein_mul(M[0][0], v[0]), eisenstein_mul(M[0][1], v[1])),
        _eadd(eisenstein_mul(M[1][0], v[0]), eisenstein_mul(M[1][1], v[1])),
    )


def emat_pow(M: EMat, k: int) -> EMat:
    if k < 0:
        return emat_pow(emat_inv(M), -k)
    res: EMat = (((1, 0), (0, 0)), ((0, 0), (1, 0)))
    base = M
    while k > 0:
        if k & 1:
            res = emat_mul(res, base)
        base = emat_mul(base, base)
        k >>= 1
    return res


def _ekey12(z: EInt) -> tuple[int, int, int]:
    return (z[0] & 1, z[1] & 1, (z[0] + z[1]) % 3)


def emat_key12(M: EMat) -> tuple[tuple[tuple[int, int, int], tuple[int, int, int]], tuple[tuple[int, int, int], tuple[int, int, int]]]:
    return (
        (_ekey12(M[0][0]), _ekey12(M[0][1])),
        (_ekey12(M[1][0]), _ekey12(M[1][1])),
    )


E_I: EMat = (((1, 0), (0, 0)), ((0, 0), (1, 0)))
E_S: EMat = (((0, 0), (-1, 0)), ((1, 0), (0, 0)))
E_T1: EMat = (((1, 0), (1, 0)), ((0, 0), (1, 0)))
E_TW: EMat = (((1, 0), (0, 1)), ((0, 0), (1, 0)))
_E_I_KEY = emat_key12(E_I)

# Riley Figure-Eight Knot (4_1) generators in SL_2(Z[omega])
FIG8_X: EMat = (((1, 0), (1, 0)), ((0, 0), (1, 0)))
FIG8_Y: EMat = (((1, 0), (0, 0)), ((0, -1), (1, 0)))

# Exact 4-term Figure-Eight Knot conjugators: g_1=Y^-1, g_2=X^2, g_3=X^-1, g_4=XY
_FIG8_CONJS: tuple[tuple[EMat, EMat], ...] = tuple(
    (g, emat_inv(g))
    for g in (
        emat_inv(FIG8_Y),
        emat_mul(FIG8_X, FIG8_X),
        emat_inv(FIG8_X),
        emat_mul(FIG8_X, FIG8_Y),
    )
)
_FIG8_V0: tuple[EInt, EInt] = ((2, 0), (1, 0))


def figure_eight_linking_number_congruence(gamma: EMat) -> tuple[int, int]:
    """Evaluate the 4-term exact linking-number homomorphism Phi_{4_1}(gamma) in Z
    for gamma in Gamma(2*theta) < SL_2(Z[omega]). Returns (lk, total_euc_steps).
    """
    if emat_key12(gamma) != _E_I_KEY:
        raise ValueError("gamma must lie in Gamma(2*theta)")
    vals: list[EInt] = []
    tot_steps = 0
    for g, ginv in _FIG8_CONJS:
        M = emat_mul(emat_mul(g, gamma), ginv)
        a, c = emat_vec(M, _FIG8_V0)
        J, st, _ = eval_j_neg3_euclidean(a, c)
        vals.append(J)
        tot_steps += st
    (u1, v1), (u2, v2), (u3, v3), (u4, v4) = vals
    num = 3 * (2 * v1 + u2 + (u3 + v3) + (u4 + v4))
    if num & 1:
        raise AssertionError(f"Phi_{{4_1}} numerator not even: {num}")
    return num // 2, tot_steps


def figure_eight_linking_number(M: EMat) -> tuple[int, int, int]:
    """Compute exact abelianization / linking number lk(M, 4_1) in Z for ANY M in Gamma_fig8
    in O(log ||M||) Eisenstein-Euclidean operations.

    Returns (lk, power_m, total_euc_steps) where m in {1,2,3,4,5,6,10,15,20,30} is the exact
    order of M mod 2*theta.
    """
    P = M
    m = 1
    while emat_key12(P) != _E_I_KEY:
        P = emat_mul(P, M)
        m += 1
        if m > 60:
            raise ValueError("Matrix order mod 2*theta exceeds 60 (not in Gamma_fig8)")
    val, steps = figure_eight_linking_number_congruence(P)
    if val % m != 0:
        raise AssertionError(f"Non-integral linking number {val}/{m} (matrix not in Gamma_fig8)")
    return val // m, m, steps


# Whitehead Link (5_1^2) exact conjugators
_WL_XINV = gmat_inv(WL_X)
_WL_X2 = gmat_mul(WL_X, WL_X)
_WL_X2INV = gmat_inv(_WL_X2)
_WL_CONJS_X: tuple[tuple[GMat, GMat], ...] = tuple(
    (g, gmat_inv(g))
    for g in (WL_X, _WL_XINV, gmat_mul(WL_X, WL_Y), gmat_mul(_WL_XINV, WL_Y))
)
_BR_M3_2 = gmat_mul(BR_M3, BR_M3)
_WL_CONJS_Y_PURE: tuple[tuple[GMat, GMat, int], ...] = (
    (G_I, G_I, -2),
    (WL_X, _WL_XINV, 2),
    (_WL_XINV, WL_X, -2),
    (_WL_X2, _WL_X2INV, 2),
    (_BR_M3_2, BR_M3, 4),
)

# Borromean Rings (6_2^3) exact 2-term universal conjugator g_2 = T_i * M_3^2
_BR_G2 = gmat_mul(G_TI, _BR_M3_2)
_BR_G2_INV = gmat_inv(_BR_G2)


def whitehead_link_linking_numbers_congruence(
    gamma: GMat,
    *,
    use_3term_y: bool = True,
) -> tuple[tuple[int, int], int]:
    """Evaluate exact (lk_X, lk_Y) in Z^2 for gamma in Gamma(2(1+i)) < SL_2(Z[i]).
    Returns ((lk_X, lk_Y), total_euc_steps).
    """
    if gmat_mod8(gamma) != G_I:
        raise ValueError("gamma must lie in Gamma(2(1+i))")
    tot_steps = 0
    lk_x = 0
    for g, ginv in _WL_CONJS_X:
        M = gmat_mul(gmat_mul(g, gamma), ginv)
        a, c = gmat_vec(M, ((1, 0), (1, 0)))
        kv, st = eval_k_neg4_cocycle(a, c)
        lk_x -= 2 * kv
        tot_steps += st
    if use_3term_y:
        a0, c0 = gmat_vec(gamma, ((1, 0), (1, 0)))
        k0, st0 = eval_k_neg4_cocycle(a0, c0)
        M1 = gmat_mul(gmat_mul(_WL_X2, gamma), _WL_X2INV)
        a1, c1 = gmat_vec(M1, ((1, 0), (1, 0)))
        k1, st1 = eval_k_neg4_cocycle(a1, c1)
        w_i1 = eval_w_scz_gaussian_128(gamma, (0, 1), (1, 0))
        num_y = 2 * (k0 + k1) * 64 - 2 * w_i1[0]
        if num_y % 64 != 0:
            raise AssertionError(f"Non-integral lk_Y numerator: {num_y}")
        lk_y = num_y // 64
        tot_steps += st0 + st1 + len(factor_sl2_zi(gamma))
    else:
        lk_y = 0
        for g, ginv, coeff in _WL_CONJS_Y_PURE:
            M = gmat_mul(gmat_mul(g, gamma), ginv)
            a, c = gmat_vec(M, ((1, 0), (1, 0)))
            kv, st = eval_k_neg4_cocycle(a, c)
            lk_y += coeff * kv
            tot_steps += st
    return (lk_x, lk_y), tot_steps


def whitehead_link_linking_numbers(
    M: GMat,
    *,
    use_3term_y: bool = True,
) -> tuple[tuple[int, int], int, int]:
    """Compute exact 2-component linking numbers (lk_X, lk_Y) in Z^2 for ANY M in Gamma_WL
    in O(log ||M||) Gaussian-Euclidean operations.

    Returns ((lk_X, lk_Y), power_m, total_euc_steps) where m in {1, 2, 4, 8}.
    """
    P = M
    m = 1
    while gmat_mod8(P) != G_I:
        P = gmat_mul(P, M)
        m += 1
        if m > 8:
            raise ValueError("Matrix order mod 2(1+i) exceeds 8 (not in Gamma_WL)")
    (lx, ly), steps = whitehead_link_linking_numbers_congruence(P, use_3term_y=use_3term_y)
    if lx % m != 0 or ly % m != 0:
        raise AssertionError(f"Non-integral linking numbers ({lx}/{m}, {ly}/{m})")
    return (lx // m, ly // m), m, steps


def borromean_rings_phi_A(gamma: GMat) -> tuple[int, int]:
    """Universal 2-term Borromean Rings functional Phi_{6_2^3}(gamma) = lk_A(gamma) in Z
    for gamma in Gamma(2(1+i)) < SL_2(Z[i]):
      Phi_{6_2^3}(gamma) = 2 * K_{-4}(T_i M_3^2 gamma M_3 T_i^{-1} (1,1)^T) - 2 * K_{-4}(gamma (1,1)^T).
    Returns (lk_A, total_euc_steps).
    """
    if gmat_mod8(gamma) != G_I:
        raise ValueError("gamma must lie in Gamma(2(1+i))")
    a1, c1 = gmat_vec(gamma, ((1, 0), (1, 0)))
    k1, st1 = eval_k_neg4_cocycle(a1, c1)
    M2 = gmat_mul(gmat_mul(_BR_G2, gamma), _BR_G2_INV)
    a2, c2 = gmat_vec(M2, ((1, 0), (1, 0)))
    k2, st2 = eval_k_neg4_cocycle(a2, c2)
    return 2 * (k2 - k1), st1 + st2


def borromean_rings_linking_numbers(M: GMat) -> tuple[tuple[int, int, int], int, int]:
    """Compute exact 3-component linking numbers (lk_A, lk_B, lk_C) in Z^3 for ANY M in Gamma_BR
    via the 2-term universal functional Phi_{6_2^3} and 3-fold M_3 cyclic conjugation.

    Returns ((lk_A, lk_B, lk_C), power_m, total_euc_steps) where m in {1, 2, 4}.
    """
    P = M
    m = 1
    while gmat_mod8(P) != G_I:
        P = gmat_mul(P, M)
        m += 1
        if m > 4:
            raise ValueError("Matrix order mod 2(1+i) exceeds 4 (not in Gamma_BR)")
    la, st_a = borromean_rings_phi_A(P)
    lb, st_b = borromean_rings_phi_A(gmat_mul(gmat_mul(_BR_M3_2, P), BR_M3))
    lc, st_c = borromean_rings_phi_A(gmat_mul(gmat_mul(BR_M3, P), _BR_M3_2))
    if la % m != 0 or lb % m != 0 or lc % m != 0:
        raise AssertionError(f"Non-integral Borromean linking numbers ({la},{lb},{lc})/{m}")
    return (la // m, lb // m, lc // m), m, st_a + st_b + st_c


# =============================================================================
# 4. Unconditional Schreier-Lemma Group-Theoretic Certificates
# =============================================================================

def build_gaussian_schreier_generators() -> tuple[dict[GMat, GMat], list[GMat]]:
    """Build all 384 coset reps of SL_2(Z[i]) / Gamma(2(1+i)) and all distinct non-trivial
    Schreier generators of Gamma(2(1+i)) from <S, T_1, T_i>."""
    sl2_gens = (G_S, G_T1, G_TI)
    reps: dict[GMat, GMat] = {G_I: G_I}
    queue: list[GMat] = [G_I]
    while queue:
        k = queue.pop(0)
        r = reps[k]
        for x in sl2_gens:
            rx = gmat_mul(r, x)
            kx = gmat_mod8(rx)
            if kx not in reps:
                reps[kx] = rx
                queue.append(kx)
    schreier: list[GMat] = []
    seen: set[GMat] = set()
    for r in reps.values():
        for x in sl2_gens:
            rx = gmat_mul(r, x)
            s = gmat_mul(rx, gmat_inv(reps[gmat_mod8(rx)]))
            if s != G_I and s not in seen:
                seen.add(s)
                schreier.append(s)
    return reps, schreier


def build_eisenstein_schreier_generators() -> tuple[dict, list[EMat]]:
    """Build all 1,440 coset reps of SL_2(Z[omega]) / Gamma(2*theta) and all distinct
    non-trivial Schreier generators of Gamma(2*theta) from <S, T_1, T_omega>."""
    sl2_gens = (E_S, E_T1, E_TW)
    reps: dict = {_E_I_KEY: E_I}
    queue = [_E_I_KEY]
    while queue:
        k = queue.pop(0)
        r = reps[k]
        for x in sl2_gens:
            rx = emat_mul(r, x)
            kx = emat_key12(rx)
            if kx not in reps:
                reps[kx] = rx
                queue.append(kx)
    schreier: list[EMat] = []
    seen: set[EMat] = set()
    for r in reps.values():
        for x in sl2_gens:
            rx = emat_mul(r, x)
            s = emat_mul(rx, emat_inv(reps[emat_key12(rx)]))
            if s != E_I and s not in seen:
                seen.add(s)
                schreier.append(s)
    return reps, schreier


def certify_gaussian_schreier_theorems() -> dict:
    """Run the unconditional Schreier-Lemma proofs for:
      1. K_{-4}(a, c) in Z for all coprime a == c == 1 (mod 2) in Z[i];
      2. 2-term Borromean Rings (6_2^3) linking-number formula on all of Gamma(2(1+i));
      3. Whitehead Link (5_1^2) linking-number formulas (both 3-term and pure-K) on all of Gamma(2(1+i)).
    """
    reps, schreier = build_gaussian_schreier_generators()
    odd_classes = ((1, 0), (3, 0))

    int_schreier_fails = 0
    for s in schreier:
        for a0 in odd_classes:
            for c0 in odd_classes:
                v = eval_w_scz_gaussian_128(s, a0, c0)
                if v[1] != 0 or (v[0] & 127) != 0:
                    int_schreier_fails += 1

    int_rep_checked = 0
    int_rep_fails = 0
    for k, r in reps.items():
        a0, c0 = k[0][0], k[1][0]
        if a0 in odd_classes and c0 in odd_classes:
            int_rep_checked += 1
            v = eval_w_scz_gaussian_128(r, a0, c0)
            if v[1] != 0 or (v[0] & 127) != 0:
                int_rep_fails += 1

    br_fails = 0
    for h in (BR_A, BR_B, BR_C):
        hinv = gmat_inv(h)
        for s in schreier:
            if borromean_rings_phi_A(gmat_mul(gmat_mul(h, s), hinv))[0] != borromean_rings_phi_A(s)[0]:
                br_fails += 1

    wl_fails = 0
    for h in (WL_X, WL_Y):
        hinv = gmat_inv(h)
        for s in schreier:
            hsh = gmat_mul(gmat_mul(h, s), hinv)
            v0_3, _ = whitehead_link_linking_numbers_congruence(s, use_3term_y=True)
            v1_3, _ = whitehead_link_linking_numbers_congruence(hsh, use_3term_y=True)
            v0_p, _ = whitehead_link_linking_numbers_congruence(s, use_3term_y=False)
            v1_p, _ = whitehead_link_linking_numbers_congruence(hsh, use_3term_y=False)
            if v0_3 != v1_3 or v0_p != v1_p or v0_3 != v0_p:
                wl_fails += 1

    br_norms = (
        borromean_rings_phi_A(gmat_pow(BR_A, 2))[0],
        borromean_rings_phi_A(gmat_pow(BR_B, 2))[0],
        borromean_rings_phi_A(gmat_pow(BR_C, 2))[0],
    )
    wl_norms = (
        whitehead_link_linking_numbers_congruence(gmat_pow(WL_X, 4))[0],
        whitehead_link_linking_numbers_congruence(gmat_pow(WL_Y, 2))[0],
    )
    return dict(
        index_sl2_zi=len(reps),
        schreier_generators=len(schreier),
        k4_integrality_schreier_pairs=len(schreier) * 4,
        k4_integrality_schreier_fails=int_schreier_fails,
        k4_integrality_odd_reps=int_rep_checked,
        k4_integrality_odd_rep_fails=int_rep_fails,
        borromean_conjugation_pairs=len(schreier) * 3,
        borromean_conjugation_fails=br_fails,
        borromean_generator_squares=list(br_norms),
        whitehead_conjugation_pairs=len(schreier) * 2,
        whitehead_conjugation_fails=wl_fails,
        whitehead_generator_powers=[list(wl_norms[0]), list(wl_norms[1])],
    )


def certify_figure_eight_schreier_theorem() -> dict:
    """Run the unconditional Schreier-Lemma proof for the 4-term Figure-Eight Knot (4_1)
    formula across all Schreier generators of Gamma(2*theta) <| SL_2(Z[omega])."""
    reps, schreier = build_eisenstein_schreier_generators()
    fails = 0
    for h in (FIG8_X, FIG8_Y):
        hinv = emat_inv(h)
        for s in schreier:
            hsh = emat_mul(emat_mul(h, s), hinv)
            if figure_eight_linking_number_congruence(hsh)[0] != figure_eight_linking_number_congruence(s)[0]:
                fails += 1
    x6 = figure_eight_linking_number_congruence(emat_pow(FIG8_X, 6))[0]
    y6 = figure_eight_linking_number_congruence(emat_pow(FIG8_Y, 6))[0]
    return dict(
        index_sl2_zw=len(reps),
        schreier_generators=len(schreier),
        fig8_conjugation_pairs=len(schreier) * 2,
        fig8_conjugation_fails=fails,
        fig8_X6=x6,
        fig8_Y6=y6,
    )
