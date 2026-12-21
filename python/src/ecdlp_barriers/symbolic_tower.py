"""Exact characteristic-0 symbolic rational-function & CM-curve verification for Paper 07.

Computes all 1,848 generator entries of the modular-curve Sczech 1-cocycles
W_5 (200 entries), W_6 (288 entries), W_7 (392 entries), and genus-1 W_11 (968 entries)
directly inside the exact characteristic-0 function fields:
  - Q(s) for X_1(5), Q(t) for X_1(6), Q(d) for X_1(7);
  - Q(X)[Y] / (Y^2 + Y - X^3 + X^2) for genus-1 X_1(11) ~= E_{11a3},
using exact primitive-integer polynomial arithmetic over ZZ[t] via SymPy's exact ZZ
polynomial GCD/division with all coefficients normalized to built-in Python int
(zero modular interpolation, zero floating point).

Checks the full coordinate lattices and cocycle relations, including all ten
coordinates at level 11. The Lean tables use the scalar projection at that
level and all coordinates at levels 5, 6, 7. Also derives the Gaussian E_{-4}
lookup tables and the 27 initial states over Q(i) and compares them to Lean.
"""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import re
from typing import Any, TypeVar

from flint import fmpz_mat, nmod_mat, nmod_poly
from sympy.polys.densearith import dup_exquo
from sympy.polys.domains import ZZ
from sympy.polys.euclidtools import dup_gcd


# ==============================================================================
# Exact primitive-integer polynomial & rational function field Q(t)
# ==============================================================================

def _p_trim(a: list[int] | tuple[int, ...]) -> tuple[int, ...]:
    i = len(a) - 1
    while i > 0 and a[i] == 0:
        i -= 1
    return tuple(int(c) for c in a[: i + 1])


def _p_content(a: tuple[int, ...]) -> int:
    g = 0
    for c in a:
        if c:
            g = math.gcd(g, abs(int(c)))
            if g == 1:
                return 1
    return g


def _p_prim(a: tuple[int, ...]) -> tuple[int, ...]:
    a = _p_trim(a)
    if len(a) == 1 and a[0] == 0:
        return (0,)
    g = _p_content(a)
    if a[-1] < 0:
        g = -g
    return tuple(int(c) // g for c in a)


def _p_add(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    n = max(len(a), len(b))
    return _p_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def _p_sub(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    n = max(len(a), len(b))
    return _p_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def _p_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return (0,)
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] += ai * bj
    return _p_trim(res)


def _p_prem(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    al = list(_p_trim(a))
    b = _p_trim(b)
    db = len(b) - 1
    lb = b[-1]
    while len(al) - 1 >= db and not (len(al) == 1 and al[0] == 0):
        c = al[-1]
        sh = len(al) - 1 - db
        g = math.gcd(abs(c), abs(lb))
        m_a = lb // g
        m_b = c // g
        for i in range(len(al)):
            al[i] *= m_a
        for i in range(db + 1):
            al[sh + i] -= m_b * b[i]
        while len(al) > 1 and al[-1] == 0:
            al.pop()
    return _p_trim(al)


def _p_gcd(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    a = _p_trim(a)
    b = _p_trim(b)
    if len(a) == 1 and a[0] == 0:
        return _p_prim(b)
    if len(b) == 1 and b[0] == 0:
        return _p_prim(a)
    fa = [ZZ(c) for c in reversed(a)]
    fb = [ZZ(c) for c in reversed(b)]
    g = dup_gcd(fa, fb, ZZ)
    return _p_prim(tuple(int(c) for c in reversed(g))) if g else (0,)


def _p_exact_div(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    a = _p_trim(a)
    b = _p_trim(b)
    if len(a) == 1 and a[0] == 0:
        return (0,)
    q = dup_exquo([ZZ(c) for c in reversed(a)], [ZZ(c) for c in reversed(b)], ZZ)
    return _p_trim(tuple(int(c) for c in reversed(q))) if q else (0,)


class RF:
    """Exact element of Q(t) stored as reduced pair (num, den) of integer polynomials."""

    __slots__ = ("num", "den")

    def __init__(self, num: tuple[int, ...], den: tuple[int, ...] = (1,)) -> None:
        num = _p_trim(num)
        den = _p_trim(den)
        if len(den) == 1 and den[0] == 0:
            raise ZeroDivisionError("zero denominator in Q(t)")
        if len(num) == 1 and num[0] == 0:
            self.num = (0,)
            self.den = (1,)
            return
        if den[-1] < 0:
            num = tuple(-c for c in num)
            den = tuple(-c for c in den)
        gc = math.gcd(_p_content(num), _p_content(den))
        if gc > 1:
            num = tuple(c // gc for c in num)
            den = tuple(c // gc for c in den)
        if len(den) > 1 and len(num) > 1:
            gp = _p_gcd(num, den)
            if len(gp) > 1:
                num = _p_exact_div(num, gp)
                den = _p_exact_div(den, gp)
                gc = math.gcd(_p_content(num), _p_content(den))
                if gc > 1:
                    num = tuple(c // gc for c in num)
                    den = tuple(c // gc for c in den)
        if den[-1] < 0:
            num = tuple(-c for c in num)
            den = tuple(-c for c in den)
        self.num = num
        self.den = den

    @classmethod
    def from_int(cls, n: int) -> RF:
        return cls((n,), (1,))

    @classmethod
    def var(cls) -> RF:
        return cls((0, 1), (1,))

    def is_zero(self) -> bool:
        return len(self.num) == 1 and self.num[0] == 0

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, RF):
            return False
        return self.num == other.num and self.den == other.den

    def __neg__(self) -> RF:
        return RF(tuple(-c for c in self.num), self.den)

    def __add__(self, other: RF) -> RF:
        if self.is_zero():
            return other
        if other.is_zero():
            return self
        if self.den == other.den:
            return RF(_p_add(self.num, other.num), self.den)
        return RF(_p_add(_p_mul(self.num, other.den), _p_mul(other.num, self.den)), _p_mul(self.den, other.den))

    def __sub__(self, other: RF) -> RF:
        if other.is_zero():
            return self
        if self.den == other.den:
            return RF(_p_sub(self.num, other.num), self.den)
        return RF(_p_sub(_p_mul(self.num, other.den), _p_mul(other.num, self.den)), _p_mul(self.den, other.den))

    def __mul__(self, other: RF) -> RF:
        if self.is_zero() or other.is_zero():
            return RF_ZERO
        return RF(_p_mul(self.num, other.num), _p_mul(self.den, other.den))

    def __truediv__(self, other: RF) -> RF:
        if other.is_zero():
            raise ZeroDivisionError("division by zero in Q(t)")
        if self.is_zero():
            return RF_ZERO
        return RF(_p_mul(self.num, other.den), _p_mul(self.den, other.num))

    def eval_rat(self, t: Fraction) -> Fraction:
        nv = Fraction(0)
        for c in reversed(self.num):
            nv = nv * t + c
        dv = Fraction(0)
        for c in reversed(self.den):
            dv = dv * t + c
        return nv / dv


RF_ZERO = RF((0,), (1,))
RF_ONE = RF((1,), (1,))
RF_X = RF.var()
RF_X3_M_X2 = RF((0, 0, -1, 1), (1,))  # X^3 - X^2


class E11Elem:
    """Exact element of Q(X_1(11)) = Q(X)[Y] / (Y^2 + Y - (X^3 - X^2)), stored as a + b*Y."""

    __slots__ = ("a", "b")

    def __init__(self, a: RF, b: RF = RF_ZERO) -> None:
        self.a = a
        self.b = b

    @classmethod
    def from_int(cls, n: int) -> E11Elem:
        return cls(RF.from_int(n), RF_ZERO)

    def is_zero(self) -> bool:
        return self.a.is_zero() and self.b.is_zero()

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, E11Elem):
            return False
        return self.a == other.a and self.b == other.b

    def __neg__(self) -> E11Elem:
        return E11Elem(-self.a, -self.b)

    def __add__(self, other: E11Elem) -> E11Elem:
        return E11Elem(self.a + other.a, self.b + other.b)

    def __sub__(self, other: E11Elem) -> E11Elem:
        return E11Elem(self.a - other.a, self.b - other.b)

    def __mul__(self, other: E11Elem) -> E11Elem:
        # (a + bY)(c + dY) = ac + (ad + bc)Y + bd(X^3 - X^2 - Y)
        bd = self.b * other.b
        return E11Elem(
            self.a * other.a + bd * RF_X3_M_X2,
            self.a * other.b + self.b * other.a - bd,
        )

    def __truediv__(self, other: E11Elem) -> E11Elem:
        if other.is_zero():
            raise ZeroDivisionError("division by zero in Q(X_1(11))")
        if other.b.is_zero():
            return E11Elem(self.a / other.a, self.b / other.a)
        # Conjugate of c + dY is (c - d) - dY; norm = c^2 - cd - d^2(X^3 - X^2)
        c, d = other.a, other.b
        norm = c * c - c * d - d * d * RF_X3_M_X2
        num = self * E11Elem(c - d, -d)
        return E11Elem(num.a / norm, num.b / norm)


F = TypeVar("F", RF, E11Elem)


# ==============================================================================
# Polymorphic polynomial arithmetic over an exact characteristic-0 field F
# ==============================================================================

def _fpoly_trim(p: list[F], zero: F) -> list[F]:
    while len(p) > 1 and p[-1].is_zero():
        p.pop()
    return p


def _fpoly_add(a: list[F], b: list[F], zero: F) -> list[F]:
    n = max(len(a), len(b))
    return _fpoly_trim([(a[i] if i < len(a) else zero) + (b[i] if i < len(b) else zero) for i in range(n)], zero)


def _fpoly_sub(a: list[F], b: list[F], zero: F) -> list[F]:
    n = max(len(a), len(b))
    return _fpoly_trim([(a[i] if i < len(a) else zero) - (b[i] if i < len(b) else zero) for i in range(n)], zero)


def _fpoly_mul(a: list[F], b: list[F], zero: F) -> list[F]:
    res = [zero] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if not ai.is_zero():
            for j, bj in enumerate(b):
                if not bj.is_zero():
                    res[i + j] = res[i + j] + ai * bj
    return _fpoly_trim(res, zero)


def _fpoly_rem(a: list[F], m: list[F], zero: F) -> list[F]:
    a = _fpoly_trim(list(a), zero)
    dm = len(m) - 1
    lc = m[-1]
    while len(a) - 1 >= dm and not (len(a) == 1 and a[0].is_zero()):
        c = a[-1] / lc
        sh = len(a) - 1 - dm
        for i in range(dm + 1):
            a[sh + i] = a[sh + i] - c * m[i]
        _fpoly_trim(a, zero)
    return a


def _fpoly_inv_mod(a: list[F], m: list[F], zero: F, one: F) -> list[F]:
    r0, r1 = list(m), _fpoly_rem(a, m, zero)
    t0, t1 = [zero], [one]
    while not (len(r1) == 1 and r1[0].is_zero()):
        ac = list(r0)
        d1 = len(r1) - 1
        lc = r1[-1]
        q = [zero] * max(1, len(ac) - d1)
        while len(ac) - 1 >= d1 and not (len(ac) == 1 and ac[0].is_zero()):
            c = ac[-1] / lc
            sh = len(ac) - 1 - d1
            q[sh] = c
            for i in range(d1 + 1):
                ac[sh + i] = ac[sh + i] - c * r1[i]
            _fpoly_trim(ac, zero)
        _fpoly_trim(q, zero)
        r0, r1 = r1, ac
        t0, t1 = t1, _fpoly_sub(t0, _fpoly_mul(q, t1, zero), zero)
    assert len(r0) == 1 and not r0[0].is_zero()
    inv0 = one / r0[0]
    return _fpoly_rem([x * inv0 for x in t0], m, zero)


def _build_W_symbolic(
    N: int,
    b_val: F,
    c_val: F,
    from_int: Any,
    is_even: bool = False,
) -> tuple[dict[tuple[int, int, int, int], F], dict[tuple[int, int, int, int], F]]:
    """Compute exact symbolic Sczech generator tables (W_S, W_T) in characteristic-0 function field F."""
    zero: F = from_int(0)
    one: F = from_int(1)
    two: F = from_int(2)
    four: F = from_int(4)
    six: F = from_int(6)
    twelve: F = from_int(12)

    a1 = one - c_val
    a2 = -b_val
    a3 = -b_val
    b2 = a1 * a1 + four * a2
    b4 = a1 * a3
    b6 = a3 * a3
    c4 = b2 * b2 - from_int(24) * b4
    c6 = -(b2 * b2 * b2) + from_int(36) * b2 * b4 - from_int(216) * b6
    g2 = c4 / twelve
    g3 = c6 / from_int(216)

    def ec_add(P: tuple[F, F] | None, Q: tuple[F, F] | None) -> tuple[F, F] | None:
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2).is_zero():
                return None
            m = (twelve * x1 * x1 - g2) / (four * y1)
        else:
            m = (y2 - y1) / (two * (x2 - x1))
        x3 = m * m - x1 - x2
        return (x3, two * m * (x1 - x3) - y1)

    U: tuple[F, F] = (b2 / twelve, a3)
    qU: list[tuple[F, F] | None] = [None] * N
    qU[1] = U
    for q in range(2, N):
        qU[q] = ec_add(qU[q - 1], U)
        assert qU[q] is not None
    assert ec_add(qU[N - 1], U) is None

    Z_qU: list[F] = [zero] * N
    wp_qU: list[F] = [zero] * N
    F2_qU: list[F] = [zero] * N
    for q in range(1, N):
        ord_q = N // math.gcd(N, q)
        P = qU[q]
        assert P is not None
        wp_qU[q] = P[0]
        if ord_q == 2:
            Z_qU[q] = zero
        else:
            tot = (six * P[0] * P[0] - g2 / two) / (two * P[1])
            Q = P
            for _ in range(2, ord_q - 1):
                Q = ec_add(Q, P)
                assert Q is not None
                tot = tot + (Q[1] - P[1]) / (two * (Q[0] - P[0]))
            Z_qU[q] = -tot / from_int(ord_q)
        F2_qU[q] = (Z_qU[q] * Z_qU[q] - wp_qU[q]) / two

    def make_branch(mod_poly: list[F], s_pow: list[F], ex_q: int | None):
        def tr(poly: list[F]) -> F:
            poly = _fpoly_rem(poly, mod_poly, zero)
            acc = zero
            for i, c in enumerate(poly):
                acc = acc + c * s_pow[i]
            return acc

        r_poly = _fpoly_rem(
            _fpoly_mul(
                [-four * U[0], four],
                _fpoly_inv_mod([-g2, zero, twelve], mod_poly, zero, one),
                zero,
            ),
            mod_poly,
            zero,
        )
        Zp: dict[tuple[int, int], list[F]] = {}
        wpp: dict[tuple[int, int], list[F]] = {}
        F2p: dict[tuple[int, int], list[F]] = {}
        for q in range(N):
            Zp[(0, q)] = [Z_qU[q]]
            wpp[(0, q)] = [wp_qU[q]]
            F2p[(0, q)] = [F2_qU[q]]
            if q == 0:
                Zp[(1, 0)] = [zero]
                wpp[(1, 0)] = _fpoly_rem([zero, one], mod_poly, zero)
                F2p[(1, 0)] = _fpoly_rem([zero, -one / two], mod_poly, zero)
            elif ex_q is not None and q == ex_q:
                Zp[(1, q)] = [zero]
                wpp[(1, q)] = [zero]
                F2p[(1, q)] = [zero]
            elif is_even and q == N // 2:
                P_h = qU[N // 2]
                assert P_h is not None
                e1 = P_h[0]
                Zp[(1, q)] = [zero]
                wpp[(1, q)] = _fpoly_rem([-e1, -one], mod_poly, zero)
                F2p[(1, q)] = _fpoly_rem([e1 / two, one / two], mod_poly, zero)
            else:
                P = qU[q]
                assert P is not None
                Xq, Yq = P
                m_q = _fpoly_rem(
                    _fpoly_mul(
                        [Yq / two],
                        _fpoly_inv_mod([Xq, -one], mod_poly, zero, one),
                        zero,
                    ),
                    mod_poly,
                    zero,
                )
                Z_tq = _fpoly_add([Z_qU[q]], m_q, zero)
                wp_tq = _fpoly_rem(_fpoly_sub(_fpoly_mul(m_q, m_q, zero), [Xq, one], zero), mod_poly, zero)
                F2_tq = _fpoly_rem(
                    _fpoly_mul([one / two], _fpoly_sub(_fpoly_mul(Z_tq, Z_tq, zero), wp_tq, zero), zero),
                    mod_poly,
                    zero,
                )
                Zp[(1, q)], wpp[(1, q)], F2p[(1, q)] = Z_tq, wp_tq, F2_tq
        return r_poly, Zp, F2p, wpp, tr, ex_q

    if not is_even:
        mp_b = [-g3, -g2, zero, four]
        s_pow = [from_int(3), zero, g2 / two]
        branches = [make_branch(mp_b, s_pow, None)]
    else:
        P_half = qU[N // 2]
        assert P_half is not None
        e1 = P_half[0]
        br1 = make_branch([-e1, one], [one, e1], N // 2)
        br2 = make_branch([four * e1 * e1 - g2, four * e1, four], [two, -e1], None)
        branches = [br1, br2]

    # Check Tr(r(e)) == 0 identically in function field F!
    tr_r = zero
    for (rp, _, _, _, tr, _) in branches:
        tr_r = tr_r + tr(rp)
    assert tr_r.is_zero(), "2-torsion residue trace failed to vanish identically!"

    # Precompute bilinear trace Gram matrix G_ij = tr(r(e) * e^i * e^j) and
    # linear traces tr(r(e) * F2p[s]), tr(r(e) * wpp[s]) once per branch!
    branch_data = []
    for (rp, Zp, F2p, wpp, tr, ex_q) in branches:
        # Determine branch degree d = deg(mod_poly) from s_pow length
        d = max(len(rp), max(len(p) for p in Zp.values()))
        # Compute basis powers e^k (k = 0..d-1)
        gram = []
        for i in range(d):
            row = []
            for j in range(d):
                mono = [zero] * (i + j) + [one]
                row.append(tr(_fpoly_mul(rp, mono, zero)))
            gram.append(row)
        # Precompute right-multiplied vector G * Zp[s] for each 2N state s = (p, q)
        G_Zp: dict[tuple[int, int], list[F]] = {}
        Zp_pad: dict[tuple[int, int], list[F]] = {}
        tr_F2: dict[tuple[int, int], F] = {}
        tr_wp: dict[tuple[int, int], F] = {}
        for p in (0, 1):
            for q in range(N):
                st_key = (p, q)
                zv = Zp[st_key]
                zp = [zv[i] if i < len(zv) else zero for i in range(d)]
                Zp_pad[st_key] = zp
                gv = []
                for i in range(d):
                    acc = zero
                    for j in range(d):
                        if not zp[j].is_zero():
                            acc = acc + gram[i][j] * zp[j]
                    gv.append(acc)
                G_Zp[st_key] = gv
                tr_F2[st_key] = tr(_fpoly_mul(rp, F2p[st_key], zero))
                tr_wp[st_key] = tr(_fpoly_mul(rp, wpp[st_key], zero))
        branch_data.append((d, Zp_pad, G_Zp, tr_F2, tr_wp, ex_q))

    WS: dict[tuple[int, int, int, int], F] = {}
    WT: dict[tuple[int, int, int, int], F] = {}
    states = [(p, q) for p in (0, 1) for q in range(N)]
    for i1, (p1, q1) in enumerate(states):
        for i2, (p2, q2) in enumerate(states):
            if i2 < i1:
                WS[(p1, p2, q1, q2)] = WS[(p2, p1, q2, q1)]
            else:
                vs = zero
                for (d, Zp_pad, G_Zp, _tr_F2, _tr_wp, _ex_q) in branch_data:
                    zp1 = Zp_pad[(p1, q1)]
                    gv2 = G_Zp[(p2, q2)]
                    for idx in range(d):
                        if not zp1[idx].is_zero() and not gv2[idx].is_zero():
                            vs = vs + zp1[idx] * gv2[idx]
                WS[(p1, p2, q1, q2)] = vs
            vt = zero
            for (_d, _Zp_pad, _G_Zp, tr_F2, tr_wp, ex_q) in branch_data:
                is_O = (p1 == 0 and q1 == 0) or (ex_q is not None and p1 == 1 and q1 == ex_q)
                vt = vt - (tr_wp[(p2, q2)] if is_O else tr_F2[(p1, q1)])
            WT[(p1, p2, q1, q2)] = vt
    return WS, WT


def _parse_lean_nested_table(lean_text: str, def_name: str, N: int, is_vec: bool) -> dict[tuple[int, int, int, int], Any]:
    """Parse a depth-3 nested match table from Paper7/ModularCurveTower.lean directly."""
    m = re.search(rf"^def {re.escape(def_name)}\b.*?:=\n(.*?)(?=\n(?:def |theorem |lemma |private |/--|/-!))", lean_text, re.M | re.S)
    assert m, f"Could not locate def {def_name} in ModularCurveTower.lean"
    body = m.group(1)
    # Extract every leaf value in order across p_idx in 0..3, q1 in 0..N-1, q2 in 0..N-1
    if is_vec:
        # Match tuple literal like (a, b) or (a, b, c) or (a, b, c, d)
        vals = [tuple(int(x.strip()) for x in g.split(",")) for g in re.findall(r"=>\s*\((-?\d+(?:,\s*-?\d+)+)\)", body)]
    else:
        vals = [int(x) for x in re.findall(r"(?:\| \d+|\| _) => (-?\d+)", body)]
    assert len(vals) == 4 * N * N, f"{def_name}: parsed {len(vals)} entries, expected {4*N*N}"
    out = {}
    idx = 0
    for p1 in (0, 1):
        for p2 in (0, 1):
            for q1 in range(N):
                for q2 in range(N):
                    out[(p1, p2, q1, q2)] = vals[idx]
                    idx += 1
    return out


def _derive_gaussian_e4_tables_exact_Qi() -> tuple[
    list[tuple[int, int]],
    list[tuple[int, int]],
    list[tuple[int, int]],
    list[tuple[int, int]],
    list[tuple[int, int, int, int]],
]:
    """Independently derive wp4Tab, z2Tab, f24Tab, facDiv4, and st11 directly from
    E_{-4} : Y^2 = 4 X^3 - 4 X (g_2 = 4, g_3 = 0) over exact Q(i) arithmetic."""
    Qi = tuple[Fraction, Fraction]
    Q0: Qi = (Fraction(0), Fraction(0))
    Q1: Qi = (Fraction(1), Fraction(0))
    QI: Qi = (Fraction(0), Fraction(1))

    def q_add(a: Qi, b: Qi) -> Qi:
        return (a[0] + b[0], a[1] + b[1])

    def q_sub(a: Qi, b: Qi) -> Qi:
        return (a[0] - b[0], a[1] - b[1])

    def q_neg(a: Qi) -> Qi:
        return (-a[0], -a[1])

    def q_mul(a: Qi, b: Qi) -> Qi:
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def q_scale(c: Fraction, a: Qi) -> Qi:
        return (c * a[0], c * a[1])

    def q_inv(a: Qi) -> Qi:
        n = a[0] * a[0] + a[1] * a[1]
        assert n != 0
        return (a[0] / n, -a[1] / n)

    def q_div(a: Qi, b: Qi) -> Qi:
        return q_mul(a, q_inv(b))

    def q_to_gint(a: Qi) -> tuple[int, int]:
        assert a[0].denominator == 1 and a[1].denominator == 1, f"Non-integral Q(i): {a}"
        return (int(a[0].numerator), int(a[1].numerator))

    # Short Weierstrass E_{-4}: Y^2 = 4 X^3 - 4 X (g_2 = 4, g_3 = 0)
    g2: Qi = (Fraction(4), Fraction(0))

    def ec_add(P: tuple[Qi, Qi] | None, Q: tuple[Qi, Qi] | None) -> tuple[Qi, Qi] | None:
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if q_add(y1, y2) == Q0:
                return None
            # Tangent slope m = (12 x1^2 - g2) / (4 y1)
            m = q_div(q_sub(q_scale(Fraction(12), q_mul(x1, x1)), g2), q_scale(Fraction(4), y1))
        else:
            m = q_div(q_sub(y2, y1), q_scale(Fraction(2), q_sub(x2, x1)))
        x3 = q_sub(q_sub(q_mul(m, m), x1), x2)
        y3 = q_sub(q_mul(q_scale(Fraction(2), m), q_sub(x1, x3)), y1)
        return (x3, y3)

    def ec_cm_i(P: tuple[Qi, Qi] | None) -> tuple[Qi, Qi] | None:
        if P is None:
            return None
        return (q_neg(P[0]), q_mul(QI, P[1]))

    def ec_mul_int(n: int, P: tuple[Qi, Qi] | None) -> tuple[Qi, Qi] | None:
        res: tuple[Qi, Qi] | None = None
        for _ in range(n):
            res = ec_add(res, P)
        return res

    # Generator U = (i, 2 - 2i) on Y^2 = 4 X^3 - 4 X
    U: tuple[Qi, Qi] = (QI, (Fraction(2), Fraction(-2)))
    assert q_mul(U[1], U[1]) == q_sub(
        q_scale(Fraction(4), q_mul(U[0], q_mul(U[0], U[0]))),
        q_scale(Fraction(4), U[0]),
    )
    iU = ec_cm_i(U)
    # Check [2(1+i)]U = O
    U_1pi = ec_add(U, iU)
    assert U_1pi is not None and ec_add(U_1pi, U_1pi) is None

    # Canonical 8 representatives of Z[i] / (2(1+i)) in the exact Paper 07 Lean index order:
    elems8 = [(u, v) for v in (0, 1) for u in (0, 1, 2, 3)]
    idx8 = {e: idx for idx, e in enumerate(elems8)}

    def canon8(z: tuple[int, int]) -> tuple[int, int]:
        u = z[0] & 3
        v = z[1] & 3
        if v >= 2:
            u = (u - 2) & 3
            v -= 2
        return (u, v)

    wp4_derived: list[tuple[int, int]] = []
    z2_derived: list[tuple[int, int]] = []
    f24_derived: list[tuple[int, int]] = []

    pts8: dict[tuple[int, int], tuple[Qi, Qi] | None] = {}
    for u, v in elems8:
        P = ec_add(ec_mul_int(u, U), ec_mul_int(v, iU))
        pts8[(u, v)] = P
        if P is None:
            wp_P = Q0
            Z_P = Q0
            F2_P = Q0
        else:
            wp_P = P[0]
            # Find exact additive order m of P
            cur = P
            m = 1
            while cur is not None:
                cur = ec_add(cur, P)
                m += 1
            if m == 2:
                Z_P = Q0
            else:
                # Z(P) = -(1/m) * ( (6 X(P)^2 - g2/2)/(2 Y(P)) + sum_{k=2}^{m-2} (Y(kP)-Y(P))/(2(X(kP)-X(P))) )
                tot = q_div(
                    q_sub(q_scale(Fraction(6), q_mul(P[0], P[0])), q_scale(Fraction(1, 2), g2)),
                    q_scale(Fraction(2), P[1]),
                )
                Q_pt = P
                for _ in range(2, m - 1):
                    Q_pt = ec_add(Q_pt, P)
                    assert Q_pt is not None
                    tot = q_add(tot, q_div(q_sub(Q_pt[1], P[1]), q_scale(Fraction(2), q_sub(Q_pt[0], P[0]))))
                Z_P = q_scale(Fraction(-1, m), tot)
            F2_P = q_scale(Fraction(1, 2), q_sub(q_mul(Z_P, Z_P), wp_P))
        wp4_derived.append(q_to_gint(q_scale(Fraction(4), wp_P)))
        z2_derived.append(q_to_gint(q_scale(Fraction(2), Z_P)))
        f24_derived.append(q_to_gint(q_scale(Fraction(4), F2_P)))

    # Three 2-torsion points T_j = ([2]U, [1+i]U, [3+i]U) and residues r_j = 4(e_j - x_U)/(12 e_j^2 - g2)
    tj_list = [(2, 0), (1, 1), (3, 1)]
    r_list: list[Qi] = []
    fac_derived: list[tuple[int, int]] = []
    for tj in tj_list:
        Tj_pt = pts8[tj]
        assert Tj_pt is not None and Tj_pt[1] == Q0
        ej = Tj_pt[0]
        rj = q_div(
            q_scale(Fraction(4), q_sub(ej, U[0])),
            q_sub(q_scale(Fraction(12), q_mul(ej, ej)), g2),
        )
        r_list.append(rj)
        # facDiv4[j] = (32 * r_j / (4i)) / 4 = 2 * r_j / i
        fac_derived.append(q_to_gint(q_div(q_scale(Fraction(2), rj), QI)))
    assert q_add(q_add(r_list[0], r_list[1]), r_list[2]) == Q0, "E_{-4} 2-torsion residue sum != 0!"

    # Initial 27 divisor-translate states st11 at (a0, c0) = (1, 1) from D_0 = 2(O) - (U) - (-U)
    cw_list = [((0, 0), 2), ((1, 0), -1), ((3, 0), -1)]
    dk_list = [((0, 0), -2), ((1, 0), 1), ((3, 0), 1)]
    st11_derived: list[tuple[int, int, int, int]] = []
    for j, tj in enumerate(tj_list):
        d_acc: dict[tuple[int, int], int] = {}
        for w, cw in cw_list:
            u0 = idx8[canon8((w[0] - tj[0], w[1] - tj[1]))]
            for uk, dk in dk_list:
                v0 = idx8[canon8((tj[0] + uk[0], tj[1] + uk[1]))]
                d_acc[(u0, v0)] = d_acc.get((u0, v0), 0) + cw * dk
        for (u0, v0), coeff in d_acc.items():
            if coeff != 0:
                st11_derived.append((j, u0, v0, coeff))
    assert len(st11_derived) == 27
    return wp4_derived, z2_derived, f24_derived, fac_derived, st11_derived


def _reduced_image(N: int, rows: list[list[int]]) -> list[list[int]]:
    """Reduce at the marked prime and compute the entire normalized image.

    Write each rational basis element as factor * numerator / denominator.
    Clear the denominator and check every polynomial division before taking
    row spans. The quotient by factor is polynomial only on the entry span.
    """
    t = nmod_poly([0, 1], N)
    if N == 5:
        den = t
        basis = [t, t**0]
        factor = t - 3
    elif N == 7:
        den = t*(t-1)**2
        basis = [den, t*(t-1), t, (t-1)**2]
        factor = (t-5)**2
    elif N == 11:
        # The reduction of Y^2+Y=X^3-X^2 is nodal at (8,5).
        X, Y = 7+t**2, 5+t*(t**2-1)
        assert Y**2+Y == X**3-X**2
        den = X**3*(X-1)*Y**2*(Y+1)
        basis = [
            den, X*den, den//X, den//(Y+1), den//(X**2), Y*(den//X),
            Y*(den//(X-1)), den//(X*(Y+1)), den//(X**3), (Y-X+1)*(den//(Y**2)),
        ]
        factor = (t-4)*(t-2)**3*(t-1)**2*(t+1)**3*(t+2)**2*(t+4)**3
        assert den*(t-1)**2*(t+1)**3 == factor*(t-4)*(t-2)**4*(t+2)**3
    else:
        raise ValueError("Expected level 5, 7 or 11")
    width = max(v.degree() for v in basis) + 1
    basis_mat = nmod_mat([[int(v[j]) for j in range(width)] for v in basis], N)
    assert basis_mat.rank() == len(basis)
    products = nmod_mat(rows, N) * basis_mat
    quotients = []
    for row in products.tolist():
        q, r = divmod(nmod_poly([int(c) for c in row], N), factor)
        assert not r
        quotients.append([int(q[j]) for j in range(width - factor.degree())])
    rref, rank = nmod_mat(quotients, N).rref()
    return [[int(c) for c in row] for row in rref.tolist()[:rank]]


def _coordinate_certificate(N: int, S: dict, T: dict) -> dict:
    """Exact presentation check and Smith factors for the scaled rows."""
    def s(x):
        i, j, a, b = x
        return j, (-i) % 2, b, (-a) % N

    def t(x):
        i, j, a, b = x
        return i, (i+j) % 2, a, (a+b) % N

    assert S.keys() == T.keys() and len(S) == 4*N*N
    for x in S:
        assert S[s(x)] == tuple(-a for a in S[x])
        assert T[x] == T[s(s(x))] == T[t(x)]
        y = x
        terms = []
        for _ in range(3):
            terms.extend((S[y], T[s(y)]))
            y = t(s(y))
        assert y == s(s(x))
        assert all(sum(col) == 0 for col in zip(*terms, strict=True))

    rows = [list(v) for table in (S, T) for v in table.values()]
    matrix = fmpz_mat(rows)
    rank = matrix.rank()
    assert rank == matrix.ncols()
    smith = matrix.snf()
    return {
        "rank": rank,
        "smith": [int(smith[i, i]) for i in range(rank)],
        "cocycle_states": len(S),
        "reduced_image_rref": _reduced_image(N, rows) if N != 6 else None,
    }


def verify_exact_symbolic_tables_Q(repo_root: Path | None = None) -> dict[str, Any]:
    """Symbolically compute and verify ALL 1,848 generator entries in characteristic-0 Q(X_1(N))
    for N in {5, 6, 7, 11} (zero modular interpolation, zero floating point), comparing
    the level-11 projection and other full vectors with Lean. Independently derive all
    Gaussian E_{-4} tables over Q(i) directly against Paper7/GaussianTables.lean and
    Paper7/GaussianExtremality.lean."""
    if not __debug__:
        raise RuntimeError("Run without -O to enable the exact table checks")
    if repo_root is None:
        repo_root = Path(__file__).resolve().parents[3]
    tower_lean = (repo_root / "preprints" / "explicit-class-field-theory" / "07-modular-curve-reciprocity-tower" / "lean" / "Paper7" / "ModularCurveTower.lean").read_text(encoding="utf-8")

    t = RF_X
    one = RF_ONE

    # --- Level 5: Q(s), b = c = s, basis [1, 1/s], scale 10 ---
    WS5, WT5 = _build_W_symbolic(5, t, t, RF.from_int, is_even=False)
    b5 = [one, one / t]
    L5S = _parse_lean_nested_table(tower_lean, "W5S", 5, is_vec=True)
    L5T = _parse_lean_nested_table(tower_lean, "W5T", 5, is_vec=True)
    for k, val in WS5.items():
        vec = L5S[k]
        rhs = (RF.from_int(vec[0]) * b5[0] + RF.from_int(vec[1]) * b5[1]) / RF.from_int(10)
        assert val == rhs, f"X1(5) S mismatch at {k}"
    for k, val in WT5.items():
        vec = L5T[k]
        rhs = (RF.from_int(vec[0]) * b5[0] + RF.from_int(vec[1]) * b5[1]) / RF.from_int(10)
        assert val == rhs, f"X1(5) T mismatch at {k}"

    # --- Level 6: Q(t), b = t + t^2, c = t, basis [1, 1/t, 1/t^2], scale 12 ---
    WS6, WT6 = _build_W_symbolic(6, t + t * t, t, RF.from_int, is_even=True)
    b6 = [one, one / t, one / (t * t)]
    L6S = _parse_lean_nested_table(tower_lean, "W6S", 6, is_vec=True)
    L6T = _parse_lean_nested_table(tower_lean, "W6T", 6, is_vec=True)
    for k, val in WS6.items():
        vec = L6S[k]
        rhs = (RF.from_int(vec[0]) * b6[0] + RF.from_int(vec[1]) * b6[1] + RF.from_int(vec[2]) * b6[2]) / RF.from_int(12)
        assert val == rhs, f"X1(6) S mismatch at {k}"
    for k, val in WT6.items():
        vec = L6T[k]
        rhs = (RF.from_int(vec[0]) * b6[0] + RF.from_int(vec[1]) * b6[1] + RF.from_int(vec[2]) * b6[2]) / RF.from_int(12)
        assert val == rhs, f"X1(6) T mismatch at {k}"
    # Explicit H1 check: N=6, t=1, state (1, 0; 3, 1) -> -3/2 (scaled -18)
    ex_n6_t1 = WT6[(1, 0, 3, 1)].eval_rat(Fraction(1, 1))
    assert ex_n6_t1 == Fraction(-3, 2)

    # --- Level 7: Q(d), b = d^3 - d^2, c = d^2 - d, basis [1, 1/(d-1), 1/(d-1)^2, 1/d], scale 14 ---
    WS7, WT7 = _build_W_symbolic(7, t * t * t - t * t, t * t - t, RF.from_int, is_even=False)
    dm1 = t - one
    b7 = [one, one / dm1, one / (dm1 * dm1), one / t]
    L7S = _parse_lean_nested_table(tower_lean, "W7S", 7, is_vec=True)
    L7T = _parse_lean_nested_table(tower_lean, "W7T", 7, is_vec=True)
    L7ScS = _parse_lean_nested_table(tower_lean, "W7ScS", 7, is_vec=False)
    L7ScT = _parse_lean_nested_table(tower_lean, "W7ScT", 7, is_vec=False)
    for k, val in WS7.items():
        vec = L7S[k]
        assert vec[1] == L7ScS[k]
        rhs = (
            RF.from_int(vec[0]) * b7[0] + RF.from_int(vec[1]) * b7[1]
            + RF.from_int(vec[2]) * b7[2] + RF.from_int(vec[3]) * b7[3]
        ) / RF.from_int(14)
        assert val == rhs, f"X1(7) S mismatch at {k}"
    for k, val in WT7.items():
        vec = L7T[k]
        assert vec[1] == L7ScT[k]
        rhs = (
            RF.from_int(vec[0]) * b7[0] + RF.from_int(vec[1]) * b7[1]
            + RF.from_int(vec[2]) * b7[2] + RF.from_int(vec[3]) * b7[3]
        ) / RF.from_int(14)
        assert val == rhs, f"X1(7) T mismatch at {k}"

    # --- Level 11: Genus-1 Q(X)[Y] / (Y^2 + Y - X^3 + X^2), scale 22 ---
    X = E11Elem(RF_X, RF_ZERO)
    Y = E11Elem(RF_ZERO, RF_ONE)
    e1 = E11Elem.from_int(1)
    s11 = e1 / (e1 - X)
    xm1 = X - e1
    r11 = -(E11Elem.from_int(2) * X * X + X * Y - E11Elem.from_int(2) * X + e1) / (xm1 * xm1 * xm1)
    c11 = s11 * (r11 - e1)
    b11 = c11 * r11
    WS11, WT11 = _build_W_symbolic(11, b11, c11, E11Elem.from_int, is_even=False)

    # Exact 10-element basis of H^0(X_1(11), O(D_11)) in Q(X)[Y]/(Y^2+Y-X^3+X^2):
    # [1, X, X^{-1}, (Y+1)^{-1}, X^{-2}, Y*X^{-1}, Y*(X-1)^{-1}, X^{-1}*(Y+1)^{-1}, X^{-3}, (Y-X+1)*Y^{-2}]
    b11_vec = [
        e1,
        X,
        e1 / X,
        e1 / (Y + e1),
        e1 / (X * X),
        Y / X,
        Y / xm1,
        e1 / (X * (Y + e1)),
        e1 / (X * X * X),
        (Y - X + e1) / (Y * Y),
    ]
    clear_den = RF((0, 0, 0, 0, 0, 1, -2, 1), (1,))  # X^5 * (X - 1)^2
    clear_e11 = E11Elem(clear_den, RF_ZERO)

    def to_poly_coords(elem: E11Elem) -> dict[tuple[int, int], Fraction]:
        prod = elem * clear_e11
        assert len(prod.a.den) == 1 and len(prod.b.den) == 1, f"Unexpected pole outside X^5(X-1)^2: {prod.a.den}, {prod.b.den}"
        da, db = int(prod.a.den[0]), int(prod.b.den[0])
        coords: dict[tuple[int, int], Fraction] = {}
        for deg, c in enumerate(prod.a.num):
            if c:
                coords[(0, deg)] = Fraction(int(c), da)
        for deg, c in enumerate(prod.b.num):
            if c:
                coords[(1, deg)] = Fraction(int(c), db)
        return coords

    basis_coords = [to_poly_coords(bv) for bv in b11_vec]
    monomials = sorted({m for d in basis_coords for m in d.keys()})
    mat_B = [[bc.get(m, Fraction(0)) for m in monomials] for bc in basis_coords]
    piv_cols: list[int] = []
    for col in range(len(monomials)):
        sub = [[mat_B[r][c] for c in piv_cols + [col]] for r in range(10)]
        tmp = [list(row) for row in sub]
        rk = 0
        for c_i in range(len(tmp[0])):
            pv = next((r for r in range(rk, 10) if tmp[r][c_i] != 0), None)
            if pv is None:
                continue
            tmp[rk], tmp[pv] = tmp[pv], tmp[rk]
            inv_v = Fraction(1) / tmp[rk][c_i]
            tmp[rk] = [x * inv_v for x in tmp[rk]]
            for r in range(10):
                if r != rk and tmp[r][c_i] != 0:
                    f = tmp[r][c_i]
                    tmp[r] = [tmp[r][j] - f * tmp[rk][j] for j in range(len(tmp[0]))]
            rk += 1
        if rk > len(piv_cols):
            piv_cols.append(col)
        if len(piv_cols) == 10:
            break
    assert len(piv_cols) == 10

    aug = [[mat_B[j][piv_cols[i]] for j in range(10)] + [Fraction(1 if i == j else 0) for j in range(10)] for i in range(10)]
    for col in range(10):
        pv = next(r for r in range(col, 10) if aug[r][col] != 0)
        aug[col], aug[pv] = aug[pv], aug[col]
        inv_v = Fraction(1) / aug[col][col]
        aug[col] = [x * inv_v for x in aug[col]]
        for r in range(10):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][j] - f * aug[col][j] for j in range(20)]
    M_inv = [row[10:] for row in aug]

    L11S = _parse_lean_nested_table(tower_lean, "W11ScS", 11, is_vec=False)
    L11T = _parse_lean_nested_table(tower_lean, "W11ScT", 11, is_vec=False)

    # Verify EVERY ONE of the 968 entries of W_11 is an EXACT Q-linear combination of the 10 basis elements
    # with denominator dividing 22, AND its exact 22*(1/X - 4X) projection matches Lean directly!
    full11_S, full11_T = {}, {}
    for is_T, sym_tbl, lean_tbl, coords in [
        (False, WS11, L11S, full11_S),
        (True, WT11, L11T, full11_T),
    ]:
        for k, elem in sym_tbl.items():
            ec = to_poly_coords(elem)
            rhs_piv = [ec.get(monomials[c], Fraction(0)) for c in piv_cols]
            coeffs = [sum(M_inv[i][j] * rhs_piv[j] for j in range(10)) for i in range(10)]
            rebuilt_coords: dict[tuple[int, int], Fraction] = {}
            for ci, bc in zip(coeffs, basis_coords):
                if ci:
                    for m_k, mv in bc.items():
                        rebuilt_coords[m_k] = rebuilt_coords.get(m_k, Fraction(0)) + ci * mv
            rebuilt_coords = {m_k: mv for m_k, mv in rebuilt_coords.items() if mv != 0}
            assert rebuilt_coords == ec, f"X1(11) {'T' if is_T else 'S'} symbolic basis residual at {k}"
            for ci in coeffs:
                assert (22 * ci).denominator == 1, f"X1(11) denom 22 failed at {k}: {ci}"
            coords[k] = tuple(int(22 * ci) for ci in coeffs)
            proj_exact = int((22 * (coeffs[2] - 4 * coeffs[1])).numerator)
            assert proj_exact == lean_tbl[k], f"X1(11) proj mismatch at {k}"

    # --- Gaussian E_{-4} tables independently derived over exact Q(i) and matched against Lean ---
    wp4_q, z2_q, f24_q, fac_q, st11_q = _derive_gaussian_e4_tables_exact_Qi()
    gauss_lean = (repo_root / "preprints" / "explicit-class-field-theory" / "07-modular-curve-reciprocity-tower" / "lean" / "Paper7" / "GaussianTables.lean").read_text(encoding="utf-8")
    ext_lean = (repo_root / "preprints" / "explicit-class-field-theory" / "07-modular-curve-reciprocity-tower" / "lean" / "Paper7" / "GaussianExtremality.lean").read_text(encoding="utf-8")

    def _parse_gint_tab(text: str, name: str, count: int) -> list[tuple[int, int]]:
        m = re.search(rf"^def {re.escape(name)}\b.*?\n(.*?)(?=\n(?:def |@\[|theorem |lemma ))", text, re.M | re.S)
        assert m, f"Missing {name}"
        pairs = [(int(a), int(b)) for a, b in re.findall(r"=>\s*\((-?\d+),\s*(-?\d+)\)", m.group(1))]
        assert len(pairs) == count, f"{name}: parsed {len(pairs)} != {count}"
        return pairs

    assert _parse_gint_tab(gauss_lean, "wp4Tab", 8) == wp4_q
    assert _parse_gint_tab(gauss_lean, "z2Tab", 8) == z2_q
    assert _parse_gint_tab(gauss_lean, "f24Tab", 8) == f24_q
    assert _parse_gint_tab(gauss_lean, "facDiv4", 3) == fac_q

    m_st = re.search(r"^def st11\b.*?:=\s*\[(.*?)\n\]", ext_lean, re.M | re.S)
    assert m_st, "Missing st11"
    st11_lean = [
        (int(j), int(u), int(v), int(c))
        for j, u, v, c in re.findall(
            r"\(⟨(\d+),\s*by decide⟩,\s*⟨(\d+),\s*by decide⟩,\s*⟨(\d+),\s*by decide⟩,\s*(-?\d+)\)",
            m_st.group(1),
        )
    ]
    assert len(st11_lean) == 27 and st11_lean == st11_q

    return {
        "coordinate_lattices": {
            "5": _coordinate_certificate(5, L5S, L5T),
            "6": _coordinate_certificate(6, L6S, L6T),
            "7": _coordinate_certificate(7, L7S, L7T),
            "11": _coordinate_certificate(11, full11_S, full11_T),
        },
        "characteristic": 0,
        "uses_modular_interpolation": False,
        "method": "exact_symbolic_function_fields_Q_t_Q_X_Y_and_E_neg4_Qi",
        "X1_5_exact_entries_verified": len(WS5) + len(WT5),
        "X1_6_exact_entries_verified": len(WS6) + len(WT6),
        "X1_6_state_1_0_3_1_at_t1": str(ex_n6_t1),
        "X1_7_exact_entries_verified": len(WS7) + len(WT7),
        "X1_11_exact_entries_verified": len(WS11) + len(WT11),
        "total_symbolic_entries_verified": 200 + 288 + 392 + 968,
        "all_lean_tables_exact_match": True,
        "gaussian_e4_tables_and_27_init_states_derived_exact_Qi": True,
    }
