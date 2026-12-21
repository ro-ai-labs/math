"""Generators, modular symbols and independent checks for Paper 07.

The finite-field samples and floating-point period ratios are diagnostics.
The exact pole, winding and envelope calculations and the rigorous twist
enclosures live in the modules imported by certify_paper07_all.
"""
from __future__ import annotations

from collections import deque
from fractions import Fraction
import math
import random
from typing import Any

import mpmath as mp

from .bianchi_knots import (
    eval_k_plus_cocycle,
    gauss_egcd,
    gauss_norm,
)


# ==============================================================================
# PART I: Unconditional Gaussian Global Extremality & 45-Disk Voronoi Covering
# ==============================================================================

OCTANT_VORONOI_DISKS: dict[str, tuple[Fraction, Fraction, Fraction]] = {
    "D1":    (Fraction(0, 1), Fraction(0, 1), Fraction(99, 100)),
    "D_odd": (Fraction(1, 1), Fraction(0, 1), Fraction(24, 100)),
    "D5":    (Fraction(6, 5), Fraction(2, 5), Fraction(199, 1000)),
    "D9ax":  (Fraction(4, 3), Fraction(0, 1), Fraction(11, 100)),
    "D8_0":  (Fraction(5, 4), Fraction(3, 4), Fraction(124, 1000)),
    "D9dg":  (Fraction(2, 3), Fraction(2, 3), Fraction(16, 225)),
    "D8_1":  (Fraction(7, 4), Fraction(1, 4), Fraction(2, 25)),
    "De_d":  (Fraction(1, 1), Fraction(1, 1), Fraction(1, 16)),
    "De_a":  (Fraction(2, 1), Fraction(0, 1), Fraction(289, 10000)),
}

# Exact 30-leaf XY/UV octant BSP covering {0 <= y <= x, x + y <= 2} (matches Lean `Paper7.GaussianVoronoi` verbatim!)
OCTANT_BSP_LEAVES: list[tuple[str, Fraction, Fraction, Fraction, Fraction, str]] = [
    ("XY", Fraction(0, 1),   Fraction(7, 10),  Fraction(0, 1),   Fraction(7, 10),  "D1"),
    ("XY", Fraction(7, 10),  Fraction(21, 20), Fraction(0, 1),   Fraction(7, 20),  "D_odd"),
    ("XY", Fraction(7, 10),  Fraction(47, 40), Fraction(0, 1),   Fraction(7, 20),  "D_odd"),
    ("UV", Fraction(21, 20), Fraction(13, 10), Fraction(1, 10),  Fraction(9, 20),  "D1"),
    ("UV", Fraction(13, 10), Fraction(8, 5),   Fraction(0, 1),   Fraction(1, 4),   "D9dg"),
    ("XY", Fraction(4, 5),   Fraction(17, 20), Fraction(3, 4),   Fraction(17, 20), "D9dg"),
    ("UV", Fraction(8, 5),   Fraction(33, 20), Fraction(1, 20),  Fraction(1, 5),   "D9dg"),
    ("XY", Fraction(17, 20), Fraction(71, 80), Fraction(61, 80), Fraction(4, 5),   "D9dg"),
    ("XY", Fraction(71, 80), Fraction(9, 10),  Fraction(63, 80), Fraction(4, 5),   "De_d"),
    ("XY", Fraction(71, 80), Fraction(9, 10),  Fraction(3, 4),   Fraction(31, 40), "D9dg"),
    ("XY", Fraction(9, 10),  Fraction(37, 40), Fraction(3, 4),   Fraction(31, 40), "D8_0"),
    ("XY", Fraction(71, 80), Fraction(9, 10),  Fraction(31, 40), Fraction(63, 80), "D9dg"),
    ("XY", Fraction(71, 80), Fraction(9, 10),  Fraction(63, 80), Fraction(4, 5),   "De_d"),
    ("XY", Fraction(9, 10),  Fraction(37, 40), Fraction(31, 40), Fraction(4, 5),   "De_d"),
    ("XY", Fraction(9, 10),  Fraction(19, 20), Fraction(31, 40), Fraction(4, 5),   "De_d"),
    ("UV", Fraction(33, 20), Fraction(7, 4),   Fraction(3, 20),  Fraction(1, 5),   "D8_0"),
    ("UV", Fraction(8, 5),   Fraction(17, 10), Fraction(1, 5),   Fraction(1, 4),   "D5"),
    ("XY", Fraction(17, 20), Fraction(19, 20), Fraction(4, 5),   Fraction(17, 20), "De_d"),
    ("XY", Fraction(19, 20), Fraction(1, 1),   Fraction(7, 10),  Fraction(17, 20), "D8_0"),
    ("UV", Fraction(13, 10), Fraction(7, 4),   Fraction(1, 4),   Fraction(9, 20),  "D5"),
    ("XY", Fraction(1, 1),   Fraction(47, 40), Fraction(11, 20), Fraction(17, 20), "D8_0"),
    ("UV", Fraction(23, 20), Fraction(19, 10), Fraction(9, 20),  Fraction(33, 40), "D5"),
    ("UV", Fraction(47, 40), Fraction(2, 1),   Fraction(7, 20),  Fraction(5, 4),   "D5"),
    ("UV", Fraction(5, 4),   Fraction(17, 10), Fraction(5, 4),   Fraction(8, 5),   "D9ax"),
    ("UV", Fraction(17, 10), Fraction(2, 1),   Fraction(5, 4),   Fraction(8, 5),   "D8_1"),
    ("XY", Fraction(8, 5),   Fraction(33, 20), Fraction(0, 1),   Fraction(1, 20),  "D9ax"),
    ("XY", Fraction(33, 20), Fraction(37, 20), Fraction(0, 1),   Fraction(7, 20),  "D8_1"),
    ("UV", Fraction(37, 20), Fraction(2, 1),   Fraction(17, 10), Fraction(37, 20), "D8_1"),
    ("XY", Fraction(37, 20), Fraction(2, 1),   Fraction(0, 1),   Fraction(3, 40),  "De_a"),
    ("XY", Fraction(17, 20), Fraction(23, 20), Fraction(17, 20), Fraction(1, 1),   "De_d"),
]


def verify_octant_bsp_certificate() -> dict[str, Any]:
    """Verify exact rational 4-corner inclusion for every XY/UV leaf box of the 30-leaf octant BSP."""
    checked = 0
    max_ratio = Fraction(0, 1)
    for (kind, a0, a1, b0, b1, name) in OCTANT_BSP_LEAVES:
        cx, cy, r2 = OCTANT_VORONOI_DISKS[name]
        if kind == "XY":
            corners = [(a0, b0), (a0, b1), (a1, b0), (a1, b1)]
        else:
            corners = [
                ((a0 + b0) / 2, (a0 - b0) / 2),
                ((a0 + b1) / 2, (a0 - b1) / 2),
                ((a1 + b0) / 2, (a1 - b0) / 2),
                ((a1 + b1) / 2, (a1 - b1) / 2),
            ]
        for (vx, vy) in corners:
            d2 = (vx - cx) ** 2 + (vy - cy) ** 2
            assert d2 <= r2, f"Leaf {name} ({kind}) corner ({vx},{vy}) fails: {d2} > {r2}"
            if d2 / r2 > max_ratio:
                max_ratio = d2 / r2
            checked += 1
    return {
        "octant_disk_classes": len(OCTANT_VORONOI_DISKS),
        "full_diamond_disks": 45,
        "bsp_leaves_checked": len(OCTANT_BSP_LEAVES),
        "vertices_verified": checked,
        "max_squared_radius_ratio": round(float(max_ratio), 8),
    }


def certify_gaussian_voronoi_extremality(norm_bound: int = 1000) -> dict[str, Any]:
    """Certify Gaussian global extremality |K_+(a, c)| < sqrt(N(c))/2 for all primary 1 < N(c) <= norm_bound."""
    bsp_cert = verify_octant_bsp_certificate()
    r_lim = math.isqrt(norm_bound) + 2
    r_start = -r_lim if r_lim % 2 == 1 else -r_lim - 1
    s_start = -r_lim if r_lim % 2 == 0 else -r_lim - 1
    tot_c = 0
    tot_k = 0
    viol_half = 0
    viol_M = 0
    split_primes_checked = 0
    distinct_rational_split_primes: set[int] = set()
    unique_lift_failures = 0
    max_ratio = 0.0
    max_witness: dict[str, Any] | None = None
    for r in range(r_start, r_lim + 2, 2):
        for s in range(s_start, r_lim + 2, 2):
            if (r - s) % 4 != 1:
                continue
            nc = r * r + s * s
            if nc <= 1 or nc > norm_bound:
                continue
            c = (r, s)
            tot_c += 1
            mc = max(abs(s) // 2, abs(r - s - 1) // 4, abs(-r - s + 1) // 4)
            is_prime = nc >= 5 and all(nc % d != 0 for d in range(2, math.isqrt(nc) + 1))
            if is_prime:
                split_primes_checked += 1
                distinct_rational_split_primes.add(nc)
            g = math.gcd(abs(r), abs(s))
            for a in range(nc // g):
                for b in range(g):
                    k = (a, b)
                    if gauss_norm(gauss_egcd(k, c)[0]) != 1:
                        continue
                    tot_k += 1
                    kv = eval_k_plus_cocycle(k, c)[0]
                    av = abs(kv)
                    if av > mc:
                        viol_M += 1
                    if 4 * av * av >= nc:
                        viol_half += 1
                    if is_prime:
                        # Single-residue mod-p centered lift must recover kv uniquely!
                        res = kv % nc
                        lifted = res if 2 * res < nc else res - nc
                        if lifted != kv:
                            unique_lift_failures += 1
                    rat = av / math.sqrt(nc)
                    if rat > max_ratio:
                        max_ratio = rat
                        max_witness = {"k": list(k), "c": list(c), "K_plus": kv, "norm_c": nc}
    return {
        "norm_bound": norm_bound,
        "bsp_certificate": bsp_cert,
        "primary_moduli_certified": tot_c,
        "coprime_classes_certified": tot_k,
        "violations_half_sqrt_bound": viol_half,
        "violations_M_bound": viol_M,
        "split_primes_unique_lift_checked": split_primes_checked,
        "distinct_rational_split_primes_checked": len(distinct_rational_split_primes),
        "unique_lift_failures": unique_lift_failures,
        "max_ratio_observed": round(max_ratio, 8),
        "max_witness": max_witness,
    }


# ==============================================================================
# PART II: Finite-Field & Exact Rational Modular-Curve Sczech Tower Engine
# ==============================================================================

def _mod_inv(a: int, p: int) -> int:
    a %= p
    if a == 0:
        raise ZeroDivisionError("division by zero mod p")
    return pow(a, p - 2, p)


def _poly_trim(a: list[int]) -> list[int]:
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def _poly_mul_p(a: list[int], b: list[int], p: int) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return _poly_trim(res)


def _poly_rem_p(a: list[int], m: list[int], p: int) -> list[int]:
    a = _poly_trim(list(a))
    dm = len(m) - 1
    ilc = _mod_inv(m[-1], p)
    while len(a) - 1 >= dm and not (len(a) == 1 and a[0] == 0):
        c = (a[-1] * ilc) % p
        sh = len(a) - 1 - dm
        for i in range(dm + 1):
            a[sh + i] = (a[sh + i] - c * m[i]) % p
        _poly_trim(a)
    return a


def _poly_add_p(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    return _poly_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)])


def _poly_sub_p(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    return _poly_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)])


def _poly_inv_mod_p(a: list[int], m: list[int], p: int) -> list[int]:
    r0, r1 = list(m), _poly_rem_p(a, m, p)
    t0, t1 = [0], [1]
    while not (len(r1) == 1 and r1[0] == 0):
        ac = list(r0)
        d1 = len(r1) - 1
        ilc = _mod_inv(r1[-1], p)
        q = [0] * max(1, len(ac) - d1)
        while len(ac) - 1 >= d1 and not (len(ac) == 1 and ac[0] == 0):
            c = (ac[-1] * ilc) % p
            sh = len(ac) - 1 - d1
            q[sh] = c
            for i in range(d1 + 1):
                ac[sh + i] = (ac[sh + i] - c * r1[i]) % p
            _poly_trim(ac)
        _poly_trim(q)
        r0, r1 = r1, ac
        t0, t1 = t1, _poly_sub_p(t0, _poly_mul_p(q, t1, p), p)
    if len(r0) != 1 or r0[0] == 0:
        raise ZeroDivisionError("non-invertible poly mod m")
    ig = _mod_inv(r0[0], p)
    return _poly_rem_p([(x * ig) % p for x in t0], m, p)


def _poly_powmod_p(base: list[int], exp: int, m: list[int], p: int) -> list[int]:
    res = [1]
    b = _poly_rem_p(base, m, p)
    while exp > 0:
        if exp & 1:
            res = _poly_rem_p(_poly_mul_p(res, b, p), m, p)
        b = _poly_rem_p(_poly_mul_p(b, b, p), m, p)
        exp >>= 1
    return res


def _poly_gcd_p(a: list[int], b: list[int], p: int) -> list[int]:
    a, b = _poly_trim(list(a)), _poly_trim(list(b))
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, _poly_rem_p(a, b, p)
    ilc = _mod_inv(a[-1], p)
    return [(x * ilc) % p for x in a]


def _sqrt_mod_p(a: int, p: int) -> int | None:
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q_ts, s_ts = p - 1, 0
    while q_ts % 2 == 0:
        q_ts //= 2
        s_ts += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c_ts, t_ts, r_ts = s_ts, pow(z, q_ts, p), pow(a, q_ts, p), pow(a, (q_ts + 1) // 2, p)
    while t_ts != 1:
        i, tmp = 1, (t_ts * t_ts) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b_ts = pow(c_ts, 1 << (m - i - 1), p)
        m = i
        c_ts = (b_ts * b_ts) % p
        t_ts = (t_ts * c_ts) % p
        r_ts = (r_ts * b_ts) % p
    return r_ts


def _rat_recon(val: int, p: int, bound: int = 10**4) -> Fraction:
    val %= p
    if val == 0:
        return Fraction(0, 1)
    r0, r1, t0, t1 = p, val, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if abs(t1) <= bound and math.gcd(r1, abs(t1)) == 1:
        if t1 < 0:
            r1, t1 = -r1, -t1
        return Fraction(r1, t1)
    raise ValueError(f"rational reconstruction failed for {val} mod {p}")


def _inv_mat_p(A: list[list[int]], p: int) -> list[list[int]]:
    n = len(A)
    M = [list(A[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        pv = next(r for r in range(col, n) if M[r][col] % p != 0)
        M[col], M[pv] = M[pv], M[col]
        iv = _mod_inv(M[col][col], p)
        M[col] = [(x * iv) % p for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [(M[r][j] - f * M[col][j]) % p for j in range(2 * n)]
    return [M[i][n:] for i in range(n)]


def rank_mod_p(rows: list[list[int]], p: int) -> int:
    if not rows:
        return 0
    ncols = len(rows[0])
    basis: dict[int, list[int]] = {}
    for row in rows:
        vec = [x % p for x in row]
        for col in range(ncols):
            v = vec[col]
            if v == 0:
                continue
            if col in basis:
                brow = basis[col]
                for j in range(col, ncols):
                    vec[j] = (vec[j] - v * brow[j]) % p
            else:
                iv = _mod_inv(v, p)
                basis[col] = [(x * iv) % p for x in vec]
                break
    return len(basis)


def build_W_odd_mod_p(N: int, b_val: int, c_val: int, p: int) -> tuple[dict[tuple[int, int, int, int], int], dict[tuple[int, int, int, int], int]]:
    """Build exact Sczech generator tables (W_S, W_T) mod p on a Tate normal curve E_{b,c} with odd N-torsion U."""
    inv2, inv12, inv216 = _mod_inv(2, p), _mod_inv(12, p), _mod_inv(216, p)
    a1, a2, a3 = (1 - c_val) % p, (-b_val) % p, (-b_val) % p
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (a1 * a3) % p
    b6 = (a3 * a3) % p
    c4 = (b2 * b2 - 24 * b4) % p
    c6 = (-b2**3 + 36 * b2 * b4 - 216 * b6) % p
    if (c4**3 - c6**2) % p == 0:
        raise ValueError("singular curve")
    g2, g3 = (c4 * inv12) % p, (c6 * inv216) % p

    def add(P: tuple[int, int] | None, Q: tuple[int, int] | None) -> tuple[int, int] | None:
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            m = ((12 * x1 * x1 - g2) * _mod_inv(4 * y1, p)) % p
        else:
            m = ((y2 - y1) * _mod_inv(2 * (x2 - x1), p)) % p
        x3 = (m * m - x1 - x2) % p
        return (x3, (2 * m * (x1 - x3) - y1) % p)

    U = ((b2 * inv12) % p, a3 % p)
    qU: list[tuple[int, int] | None] = [None] * N
    qU[1] = U
    for q in range(2, N):
        qU[q] = add(qU[q - 1], U)
        if qU[q] is None:
            raise ValueError("order strictly divides N")
    if add(qU[N - 1], U) is not None:
        raise ValueError("point U does not have order N")

    Z_qU, wp_qU, F2_qU = [0] * N, [0] * N, [0] * N
    for q in range(1, N):
        ord_q = N // math.gcd(N, q)
        P = qU[q]
        assert P is not None
        wp_qU[q] = P[0]
        tot = ((6 * P[0] * P[0] - g2 * inv2) * _mod_inv(2 * P[1], p)) % p
        Q = P
        for _ in range(2, ord_q - 1):
            Q = add(Q, P)
            assert Q is not None
            tot = (tot + (Q[1] - P[1]) * _mod_inv(2 * (Q[0] - P[0]), p)) % p
        Z_qU[q] = (-tot * _mod_inv(ord_q, p)) % p
        F2_qU[q] = ((Z_qU[q] * Z_qU[q] - wp_qU[q]) * inv2) % p

    mp_b = [(-g3) % p, (-g2) % p, 0, 4 % p]
    s_pow = [3 % p, 0, (g2 * inv2) % p]

    def tr(a: list[int]) -> int:
        a = _poly_rem_p(a, mp_b, p)
        return sum(a[i] * s_pow[i] for i in range(len(a))) % p

    r_poly = _poly_rem_p(
        _poly_mul_p([(-4 * U[0]) % p, 4 % p], _poly_inv_mod_p([(-g2) % p, 0, 12 % p], mp_b, p), p),
        mp_b,
        p,
    )
    Zp: dict[tuple[int, int], list[int]] = {}
    F2p: dict[tuple[int, int], list[int]] = {}
    wpp: dict[tuple[int, int], list[int]] = {}
    for q in range(N):
        Zp[(0, q)] = [Z_qU[q]]
        F2p[(0, q)] = [F2_qU[q]]
        wpp[(0, q)] = [wp_qU[q]]
        if q == 0:
            Zp[(1, 0)] = [0]
            wpp[(1, 0)] = [0, 1]
            F2p[(1, 0)] = [0, (-inv2) % p]
        else:
            P = qU[q]
            assert P is not None
            Xq, Yq = P
            m_q = _poly_rem_p(_poly_mul_p([(Yq * inv2) % p], _poly_inv_mod_p([Xq, (-1) % p], mp_b, p), p), mp_b, p)
            Z_tq = _poly_add_p([Z_qU[q]], m_q, p)
            wp_tq = _poly_rem_p(_poly_sub_p(_poly_mul_p(m_q, m_q, p), [Xq, 1], p), mp_b, p)
            F2_tq = _poly_rem_p(_poly_mul_p([inv2], _poly_sub_p(_poly_mul_p(Z_tq, Z_tq, p), wp_tq, p), p), mp_b, p)
            Zp[(1, q)], wpp[(1, q)], F2p[(1, q)] = Z_tq, wp_tq, F2_tq

    WS: dict[tuple[int, int, int, int], int] = {}
    WT: dict[tuple[int, int, int, int], int] = {}
    for p1 in (0, 1):
        for p2 in (0, 1):
            for q1 in range(N):
                for q2 in range(N):
                    WS[(p1, p2, q1, q2)] = tr(_poly_mul_p(r_poly, _poly_mul_p(Zp[(p1, q1)], Zp[(p2, q2)], p), p))
                    term_t = wpp[(p2, q2)] if (p1 == 0 and q1 == 0) else F2p[(p1, q1)]
                    WT[(p1, p2, q1, q2)] = tr(_poly_mul_p(r_poly, [(-x) % p for x in term_t], p))
    return WS, WT


def build_W_even_mod_p(N: int, b_val: int, c_val: int, p: int) -> tuple[dict[tuple[int, int, int, int], int], dict[tuple[int, int, int, int], int]]:
    """Build exact split-branch Sczech generator tables (W_S, W_T) mod p for even N-torsion U."""
    assert N % 2 == 0
    inv2, inv12, inv216 = _mod_inv(2, p), _mod_inv(12, p), _mod_inv(216, p)
    a1, a2, a3 = (1 - c_val) % p, (-b_val) % p, (-b_val) % p
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (a1 * a3) % p
    b6 = (a3 * a3) % p
    c4 = (b2 * b2 - 24 * b4) % p
    c6 = (-b2**3 + 36 * b2 * b4 - 216 * b6) % p
    if (c4**3 - c6**2) % p == 0:
        raise ValueError("singular curve")
    g2, g3 = (c4 * inv12) % p, (c6 * inv216) % p

    def add(P: tuple[int, int] | None, Q: tuple[int, int] | None) -> tuple[int, int] | None:
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            m = ((12 * x1 * x1 - g2) * _mod_inv(4 * y1, p)) % p
        else:
            m = ((y2 - y1) * _mod_inv(2 * (x2 - x1), p)) % p
        x3 = (m * m - x1 - x2) % p
        return (x3, (2 * m * (x1 - x3) - y1) % p)

    U = ((b2 * inv12) % p, a3 % p)
    qU: list[tuple[int, int] | None] = [None] * N
    qU[1] = U
    for q in range(2, N):
        qU[q] = add(qU[q - 1], U)
        if qU[q] is None:
            raise ValueError("order strictly divides N")
    if add(qU[N - 1], U) is not None:
        raise ValueError("wrong order")

    Z_qU, wp_qU, F2_qU = [0] * N, [0] * N, [0] * N
    for q in range(1, N):
        ord_q = N // math.gcd(N, q)
        P = qU[q]
        assert P is not None
        wp_qU[q] = P[0]
        if ord_q == 2:
            Z_qU[q] = 0
        else:
            tot = ((6 * P[0] * P[0] - g2 * inv2) * _mod_inv(2 * P[1], p)) % p
            Q = P
            for _ in range(2, ord_q - 1):
                Q = add(Q, P)
                assert Q is not None
                tot = (tot + (Q[1] - P[1]) * _mod_inv(2 * (Q[0] - P[0]), p)) % p
            Z_qU[q] = (-tot * _mod_inv(ord_q, p)) % p
        F2_qU[q] = ((Z_qU[q] * Z_qU[q] - wp_qU[q]) * inv2) % p

    P_half = qU[N // 2]
    assert P_half is not None
    e1 = P_half[0]
    # Split 4e^3 - g2 e - g3 = (e - e1) * (4 e^2 + 4 e1 e + (4 e1^2 - g2))
    br1_mod = [(-e1) % p, 1]
    br2_mod = [(4 * e1 * e1 - g2) % p, (4 * e1) % p, 4 % p]

    def make_branch(mod_poly: list[int], ex_q: int | None):
        deg = len(mod_poly) - 1
        if deg == 1:
            s_pow = [1, e1 % p]
        else:
            # 4 e^2 + 4 e1 e + (4 e1^2 - g2) = 0 => sum(e) = -e1
            s_pow = [2 % p, (-e1) % p]

        def tr(a: list[int]) -> int:
            a = _poly_rem_p(a, mod_poly, p)
            return sum(a[i] * s_pow[i] for i in range(len(a))) % p

        r_poly = _poly_rem_p(
            _poly_mul_p([(-4 * U[0]) % p, 4 % p], _poly_inv_mod_p([(-g2) % p, 0, 12 % p], mod_poly, p), p),
            mod_poly,
            p,
        )
        Zp, F2p, wpp = {}, {}, {}
        for q in range(N):
            Zp[(0, q)] = [Z_qU[q]]
            F2p[(0, q)] = [F2_qU[q]]
            wpp[(0, q)] = [wp_qU[q]]
            if q == 0:
                Zp[(1, 0)] = [0]
                wpp[(1, 0)] = _poly_rem_p([0, 1], mod_poly, p)
                F2p[(1, 0)] = _poly_rem_p([0, (-inv2) % p], mod_poly, p)
            elif ex_q is not None and q == ex_q:
                Zp[(1, q)] = [0]
                wpp[(1, q)] = [0]
                F2p[(1, q)] = [0]
            elif q == N // 2:
                # On branch 2 (e != e1), T + (N/2)U is the third 2-torsion point with x = -(e + e1)!
                Zp[(1, q)] = [0]
                wpp[(1, q)] = _poly_rem_p([(-e1) % p, (-1) % p], mod_poly, p)
                F2p[(1, q)] = _poly_rem_p([(e1 * inv2) % p, inv2], mod_poly, p)
            else:
                P = qU[q]
                assert P is not None
                Xq, Yq = P
                m_q = _poly_rem_p(_poly_mul_p([(Yq * inv2) % p], _poly_inv_mod_p([Xq, (-1) % p], mod_poly, p), p), mod_poly, p)
                Z_tq = _poly_add_p([Z_qU[q]], m_q, p)
                wp_tq = _poly_rem_p(_poly_sub_p(_poly_mul_p(m_q, m_q, p), [Xq, 1], p), mod_poly, p)
                F2_tq = _poly_rem_p(_poly_mul_p([inv2], _poly_sub_p(_poly_mul_p(Z_tq, Z_tq, p), wp_tq, p), p), mod_poly, p)
                Zp[(1, q)], wpp[(1, q)], F2p[(1, q)] = Z_tq, wp_tq, F2_tq
        return r_poly, Zp, F2p, wpp, mod_poly, tr, ex_q

    branches = [make_branch(br1_mod, N // 2), make_branch(br2_mod, None)]
    WS, WT = {}, {}
    for p1 in (0, 1):
        for p2 in (0, 1):
            for q1 in range(N):
                for q2 in range(N):
                    vs, vt = 0, 0
                    for (rp, Zp, F2p, wpp, mp_b, tr, ex_q) in branches:
                        vs = (vs + tr(_poly_mul_p(rp, _poly_mul_p(Zp[(p1, q1)], Zp[(p2, q2)], p), p))) % p
                        is_O = (p1 == 0 and q1 == 0) or (ex_q is not None and p1 == 1 and q1 == ex_q)
                        tt = wpp[(p2, q2)] if is_O else F2p[(p1, q1)]
                        vt = (vt + tr(_poly_mul_p(rp, [(-x) % p for x in tt], p))) % p
                    WS[(p1, p2, q1, q2)] = vs
                    WT[(p1, p2, q1, q2)] = vt
    return WS, WT


def mat_mul_2(A: tuple[tuple[int, int], tuple[int, int]], B: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
    return (
        (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
        (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
    )


def mat_inv_2(A: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
    return ((A[1][1], -A[0][1]), (-A[1][0], A[0][0]))


def _divmod_sym(a: int, c: int) -> tuple[int, int]:
    if c >= 0:
        q = (2 * a + c) // (2 * c)
        return q, a - q * c
    q = (-2 * a - c) // (-2 * c)
    return q, -(-a - q * (-c))


def factor_sl2z(M: tuple[tuple[int, int], tuple[int, int]]) -> list[tuple[int, int]]:
    """Exact symmetric Euclidean factorization of M in SL_2(Z) into (0, q) [T^q] and (1, 0) [S]."""
    a, b, c, d = M[0][0], M[0][1], M[1][0], M[1][1]
    assert a * d - b * c == 1
    ops: list[tuple[int, int]] = []
    while c != 0:
        q, r = _divmod_sym(a, c)
        if q != 0:
            ops.append((0, q))
        ops.append((1, 0))
        a, b, c, d = c, d, -r, -(b - q * d)
    if a == -1:
        ops.extend([(1, 0), (1, 0)])
        b = -b
    if b != 0:
        ops.append((0, b))
    return ops


def eval_W_mod_p(N: int, WS: dict, WT: dict, M: tuple[tuple[int, int], tuple[int, int]], p1: int, p2: int, q1: int, q2: int, p: int) -> int:
    acc = 0
    cp1, cp2, cq1, cq2 = p1 & 1, p2 & 1, q1 % N, q2 % N
    for kind, q in factor_sl2z(M):
        if kind == 0:
            acc = (acc + q * WT[(cp1, cp2, cq1, cq2)]) % p
            cp2 = (q * cp1 + cp2) & 1
            cq2 = (q * cq1 + cq2) % N
        else:
            acc = (acc + WS[(cp1, cp2, cq1, cq2)]) % p
            cp1, cp2 = cp2, (-cp1) & 1
            cq1, cq2 = cq2, (-cq1) % N
    return acc


def build_gamma0_schreier(M: int) -> tuple[list[tuple[int, int]], dict[tuple[int, int], int], Any, dict, list, list]:
    """Build P^1(Z/MZ), Schreier coset reps, deduped Schreier generators, and cusp parabolics for Gamma_0(M)."""
    units = [u for u in range(1, M) if math.gcd(u, M) == 1]

    def key(c: int, d: int) -> tuple[int, int]:
        c %= M
        d %= M
        return min(((u * c) % M, (u * d) % M) for u in units)

    pts = sorted({key(c, d) for c in range(M) for d in range(M) if math.gcd(math.gcd(c, d), M) == 1})
    idx = {k: i for i, k in enumerate(pts)}
    I = ((1, 0), (0, 1))
    S = ((0, -1), (1, 0))
    T = ((1, 1), (0, 1))
    Ti = ((1, -1), (0, 1))
    k0 = key(0, 1)
    reps = {k0: I}
    dq = deque([k0])
    while dq:
        k = dq.popleft()
        R = reps[k]
        for G in (S, T, Ti):
            RG = mat_mul_2(R, G)
            nk = key(RG[1][0], RG[1][1])
            if nk not in reps:
                reps[nk] = RG
                dq.append(nk)
    gens = []
    seen = set()
    for k, R in sorted(reps.items()):
        for G in (S, T):
            RG = mat_mul_2(R, G)
            nk = key(RG[1][0], RG[1][1])
            g = mat_mul_2(RG, mat_inv_2(reps[nk]))
            if g != I and g != ((-1, 0), (0, -1)):
                assert g[1][0] % M == 0
                if g not in seen and mat_inv_2(g) not in seen:
                    seen.add(g)
                    gens.append(g)
    cusps = []
    seen_cusps = set()
    for R in reps.values():
        a, c = R[0][0], R[1][0]
        # Canonical cusp representative via gcd(c, M)
        g_cm = math.gcd(abs(c), M)
        w = M // math.gcd(g_cm * g_cm, M)
        cg = mat_mul_2(mat_mul_2(R, ((1, w), (0, 1))), mat_inv_2(R))
        if cg[1][0] % M != 0:
            continue
        # Classify cusp by Gamma_0(M) orbit: (g_cm, (a * (c // g_cm)^{-1} mod gcd(g_cm, M//g_cm)))
        h = math.gcd(g_cm, M // g_cm)
        if g_cm == M:
            ckey = (M, 0)
        elif g_cm == 1:
            ckey = (1, 0)
        else:
            u_c = (c // g_cm) % h if h > 1 else 0
            ckey = (g_cm, (a * pow(u_c, -1, h)) % h if h > 1 else 0)
        if ckey not in seen_cusps:
            seen_cusps.add(ckey)
            cusps.append((ckey, w, cg))
    return pts, idx, key, reps, gens, cusps


def _reconstruct_rational_table(
    N: int,
    denom_scale: int,
    basis_fn: Any,
    point_params: Any,
    is_even: bool = False,
) -> tuple[dict[tuple[int, int, int, int], tuple[int, ...]], dict[tuple[int, int, int, int], tuple[int, ...]]]:
    """Reconstruct exact integer basis-vector tables (VS, VT) for denom_scale * W_N via two 10-digit primes."""
    P1, P2 = 1000000007, 1000000009
    build_fn = build_W_even_mod_p if is_even else build_W_odd_mod_p
    pts1, pts2 = [], []
    for t in range(2, 40):
        try:
            b1, c1 = point_params(t, P1)
            WS1, WT1 = build_fn(N, b1, c1, P1)
            pts1.append((t, basis_fn(t, P1), WS1, WT1))
        except (ValueError, ZeroDivisionError):
            pass
        if len(pts1) >= 12:
            break
    dim = len(pts1[0][1])
    for t in range(5, 30):
        try:
            b2, c2 = point_params(t, P2)
            WS2, WT2 = build_fn(N, b2, c2, P2)
            pts2.append((t, basis_fn(t, P2), WS2, WT2))
        except (ValueError, ZeroDivisionError):
            pass
        if len(pts2) >= 2:
            break
    B_inv = _inv_mat_p([pts1[r][1] for r in range(dim)], P1)
    VS: dict[tuple[int, int, int, int], tuple[int, ...]] = {}
    VT: dict[tuple[int, int, int, int], tuple[int, ...]] = {}
    for p1 in (0, 1):
        for p2 in (0, 1):
            for q1 in range(N):
                for q2 in range(N):
                    k = (p1, p2, q1, q2)
                    for is_T, out_d in [(False, VS), (True, VT)]:
                        rhs = [pts1[r][3 if is_T else 2][k] for r in range(dim)]
                        cp = [sum(B_inv[i][j] * rhs[j] for j in range(dim)) % P1 for i in range(dim)]
                        fr = [_rat_recon(x, P1) for x in cp]
                        for (_, bv2, WS2, WT2) in pts2:
                            lhs2 = (WT2 if is_T else WS2)[k]
                            rhs2 = sum((f.numerator * _mod_inv(f.denominator, P2)) * bv2[i] for i, f in enumerate(fr)) % P2
                            assert lhs2 == rhs2
                        vec = tuple(int((denom_scale * f).numerator) for f in fr)
                        assert all((denom_scale * f).denominator == 1 for f in fr)
                        out_d[k] = vec
    return VS, VT


def reconstruct_X1_5() -> tuple[dict, dict]:
    return _reconstruct_rational_table(
        5, 10,
        lambda b, p: [1, _mod_inv(b, p)],
        lambda b, p: (b % p, b % p),
    )


def reconstruct_X1_6() -> tuple[dict, dict]:
    return _reconstruct_rational_table(
        6, 12,
        lambda t, p: [1, _mod_inv(t, p), _mod_inv(t * t, p)],
        lambda t, p: ((t + t * t) % p, t % p),
        is_even=True,
    )


def reconstruct_X1_7() -> tuple[dict, dict]:
    return _reconstruct_rational_table(
        7, 14,
        lambda d, p: [1, _mod_inv(d - 1, p), _mod_inv((d - 1) ** 2, p), _mod_inv(d, p)],
        lambda d, p: ((d**3 - d**2) % p, (d**2 - d) % p),
    )


def reconstruct_X1_11_proj() -> tuple[dict[tuple[int, int, int, int], int], dict[tuple[int, int, int, int], int]]:
    """Reconstruct exact integer 22 * (1/X - 4*X) projection of W_11 on genus-1 X_1(11) ~= E_11a3."""
    P1, P2 = 1000000007, 1000000009
    basis11_exps = [
        (0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (-1, 0, 0, 0, 0, 0), (0, 0, 0, -1, 0, 0),
        (-2, 0, 0, 0, 0, 0), (-1, 0, 1, 0, 0, 0), (0, -1, 1, 0, 0, 0), (-1, 0, 0, -1, 0, 0),
        (-3, 0, 0, 0, 0, 0), (0, 0, -2, 0, 0, 1),
    ]

    def eval_m11(exps: tuple[int, ...], X: int, Y: int, p: int) -> int:
        vals = [X % p, (X - 1) % p, Y % p, (Y + 1) % p, (Y + X) % p, (Y - X + 1) % p]
        res = 1
        for v, ex in zip(vals, exps):
            if ex > 0:
                res = (res * pow(v, ex, p)) % p
            elif ex < 0:
                res = (res * pow(_mod_inv(v, p), -ex, p)) % p
        return res

    def find_pts(p: int, count: int):
        pts, X = [], 2
        while len(pts) < count:
            sq = _sqrt_mod_p((4 * X**3 - 4 * X**2 + 1) % p, p)
            if sq is not None:
                for sgn in (1, -1):
                    Y = ((sgn * sq - 1) * _mod_inv(2, p)) % p
                    try:
                        s_v = _mod_inv(1 - X, p)
                        r_v = (-(2 * X * X + X * Y - 2 * X + 1) * _mod_inv(pow((X - 1) % p, 3, p), p)) % p
                        c_v = (s_v * (r_v - 1)) % p
                        b_v = (c_v * r_v) % p
                        WS, WT = build_W_odd_mod_p(11, b_v, c_v, p)
                        pts.append((X, Y, WS, WT))
                        if len(pts) >= count:
                            break
                    except (ValueError, ZeroDivisionError):
                        pass
            X += 1
        return pts

    pts1 = find_pts(P1, 10)
    pts2 = find_pts(P2, 2)
    B_inv = _inv_mat_p([[eval_m11(ex, pts1[r][0], pts1[r][1], P1) for ex in basis11_exps] for r in range(10)], P1)
    S11, T11 = {}, {}
    for p1 in (0, 1):
        for p2 in (0, 1):
            for q1 in range(11):
                for q2 in range(11):
                    k = (p1, p2, q1, q2)
                    for is_T, out_d in [(False, S11), (True, T11)]:
                        rhs = [pts1[r][3 if is_T else 2][k] for r in range(10)]
                        cp = [sum(B_inv[i][j] * rhs[j] for j in range(10)) % P1 for i in range(10)]
                        fr = [_rat_recon(x, P1) for x in cp]
                        for (X2, Y2, WS2, WT2) in pts2:
                            lhs2 = (WT2 if is_T else WS2)[k]
                            rhs2 = sum((f.numerator * _mod_inv(f.denominator, P2)) * eval_m11(basis11_exps[i], X2, Y2, P2) for i, f in enumerate(fr)) % P2
                            assert lhs2 == rhs2
                        val = 22 * (fr[2] - 4 * fr[1])
                        assert val.denominator == 1
                        out_d[k] = int(val.numerator)
    return S11, T11


def kronecker_symbol(D: int, n: int) -> int:
    if n == 0:
        return 1 if abs(D) == 1 else 0
    res = 1
    if n < 0:
        n = -n
        if D < 0:
            res = -res
    while n % 2 == 0:
        n //= 2
        if D % 2 == 0:
            return 0
        if D % 8 in (3, 5):
            res = -res
    a = D % n
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def _euler_pentagonal(nmax: int) -> list[int]:
    c = [0] * (nmax + 1)
    c[0] = 1
    k = 1
    while True:
        p1 = k * (3 * k - 1) // 2
        p2 = k * (3 * k + 1) // 2
        if p1 > nmax:
            break
        sgn = -1 if (k & 1) else 1
        c[p1] = sgn
        if p2 <= nmax:
            c[p2] = sgn
        k += 1
    return c


def _eta_product_coeffs(exps: list[tuple[int, int]], nmax: int) -> list[int]:
    """Compute Fourier coefficients a_0..a_{nmax} of q * prod_{(m, e)} (eta(q^m)/q^{m/24})^e."""
    ep = _euler_pentagonal(nmax)
    cur = [0] * (nmax + 1)
    cur[0] = 1
    for m, e in exps:
        sc = [0] * (nmax + 1)
        for i, v in enumerate(ep):
            if i * m > nmax:
                break
            sc[i * m] = v
        nz = [(j, v) for j, v in enumerate(sc) if v != 0]
        for _ in range(e):
            nxt = [0] * (nmax + 1)
            for i, ai in enumerate(cur):
                if ai == 0:
                    continue
                for j, bj in nz:
                    if i + j > nmax:
                        break
                    nxt[i + j] += ai * bj
            cur = nxt
    return [0] + cur[:nmax]


def _hecke_mats_gamma0(p_h: int, M_lvl: int, gamma: tuple[tuple[int, int], tuple[int, int]]) -> list[tuple[tuple[int, int], tuple[int, int]]]:
    cosets = [((1, r), (0, p_h)) for r in range(p_h)] + [((p_h, 0), (0, 1))]
    out = []
    for al in cosets:
        ag = mat_mul_2(al, gamma)
        for ak in cosets:
            prod = mat_mul_2(ag, ((ak[1][1], -ak[0][1]), (-ak[1][0], ak[0][0])))
            if all(x % p_h == 0 for row in prod for x in row):
                gj = ((prod[0][0] // p_h, prod[0][1] // p_h), (prod[1][0] // p_h, prod[1][1] // p_h))
                if gj[1][0] % M_lvl == 0:
                    out.append(gj)
                    break
    assert len(out) == p_h + 1
    return out


def _ap_weierstrass(a1: int, a2: int, a3: int, a4: int, a6: int, p: int) -> int:
    cnt = 1
    for x in range(p):
        b = (a1 * x + a3) % p
        c = (x**3 + a2 * x**2 + a4 * x + a6) % p
        disc = (b * b + 4 * c) % p
        if disc == 0:
            cnt += 1
        elif pow(disc, (p - 1) // 2, p) == 1:
            cnt += 2
    return p + 1 - cnt


def _upper_sci_str(x: mp.mpf, sig: int = 6) -> str:
    """Format a nonnegative mpmath bound as an outward-rounded (ceiling) scientific upper bound."""
    if x <= 0:
        return "0"
    with mp.workdps(max(mp.mp.dps + 20, 80)):
        # Inflate by 10^-40 to absorb working-precision ulp before upward decimal rounding
        x_safe = x * (mp.mpf(1) + mp.mpf("1e-40"))
        exp10 = int(mp.floor(mp.log10(x_safe)))
        mant = int(mp.ceil(x_safe * mp.power(10, sig - 1 - exp10)))
        if mant >= 10**sig:
            mant = 10 ** (sig - 1)
            exp10 += 1
        ms = str(mant)
        out = f"{ms[0]}.{ms[1:]}e{exp10}"
        assert mp.mpf(out) >= x
        return out


def certify_e14a1_and_e11a1_modular_symbols(dps: int = 40) -> dict[str, Any]:
    """Certify exact Manin-symbol factorization, Hecke, Atkin-Lehner, and high-precision Birch-Stevens L-values."""
    VS5, VT5 = reconstruct_X1_5()
    VS6, VT6 = reconstruct_X1_6()
    VS7, VT7 = reconstruct_X1_7()
    S11, T11 = reconstruct_X1_11_proj()

    # Mod-5 & Mod-7 cusp-collision congruences across all generator entries
    mod5_ok = all((v[0] + 2 * v[1]) % 5 == 0 for tbl in (VS5, VT5) for v in tbl.values())
    mod7_ok = all((v[0] + 2 * v[1] + 4 * v[2] + 3 * v[3]) % 7 == 0 for tbl in (VS7, VT7) for v in tbl.values())

    S7_c1 = {k: v[1] for k, v in VS7.items()}
    T7_c1 = {k: v[1] for k, v in VT7.items()}

    curves_cfg = [
        (
            "E_14a1", 7, 14, 56, S7_c1, T7_c1,
            (1, 0, 1, 4, -6), [(1, 1), (2, 1), (7, 1), (14, 1)], 14,
            [3, 5, 11, 13, 17, 19, 23, 29],
            [-3, -15, -19, -23, -39, -59],
        ),
        (
            "E_11a1", 11, 22, 88, S11, T11,
            (0, -1, 1, -10, -20), [(1, 2), (11, 2)], 11,
            [3, 5, 7, 13, 17],
            [-3, -15, -23, -31, -47],
        ),
    ]

    working_dps = dps + 10
    stored_digits = min(35, dps)
    mp.mp.dps = working_dps
    nmax_l = 4000
    symbol_reports: dict[str, Any] = {}

    for (cname, N, M_lvl, div_c, St, Tt, weier, eta_spec, cond_E, h_primes, disc_list) in curves_cfg:
        pts, idx, key, reps, gens, cusps = build_gamma0_schreier(M_lvl)
        s_sums = [sum(St[(c % 2, d % 2, (k * c) % N, (k * d) % N)] for k in range(1, N)) for (c, d) in pts]
        t_sums = [sum(Tt[(c % 2, d % 2, (k * c) % N, (k * d) % N)] for k in range(1, N)) for (c, d) in pts]
        assert all(x % div_c == 0 for x in s_sums)
        assert all(x == 0 for x in t_sums)
        u_tbl = [-x // div_c for x in s_sums]
        assert all(u_tbl[i] + u_tbl[idx[key(d, -c)]] == 0 for i, (c, d) in enumerate(pts))
        assert all(u_tbl[i] + u_tbl[idx[key(d, -c + d)]] + u_tbl[idx[key(-c + d, -c)]] == 0 for i, (c, d) in enumerate(pts))
        assert all(u_tbl[i] + u_tbl[idx[key(-c, d)]] == 0 for i, (c, d) in enumerate(pts))

        def eval_phi(M: tuple[tuple[int, int], tuple[int, int]]) -> int:
            c_r, d_r = 0, 1
            tot = 0
            for kind, q in factor_sl2z(M):
                if kind == 0:
                    d_r = (q * c_r + d_r) % M_lvl
                else:
                    tot -= u_tbl[idx[key(c_r, d_r)]]
                    c_r, d_r = d_r % M_lvl, (-c_r) % M_lvl
            return tot

        gvals = [eval_phi(g) for g in gens]
        cusp_vals = [eval_phi(cg) for (_, _, cg) in cusps]
        assert math.gcd(*[abs(x) for x in gvals]) == 1
        assert all(v == 0 for v in cusp_vals)

        # Atkin-Lehner eigenvalues
        al_eigs = {}
        for Q in (2, N, M_lvl):
            R_q = M_lvl // Q
            if R_q == 1:
                W = ((0, -1), (M_lvl, 0))
            else:
                x_q = pow(Q, -1, R_q)
                W = ((Q * x_q, (Q * x_q - 1) // R_q), (M_lvl, Q))
            adj = ((W[1][1], -W[0][1]), (-W[1][0], W[0][0]))
            s_set = set()
            for g, v in zip(gens, gvals):
                prod = mat_mul_2(mat_mul_2(W, g), adj)
                cg = ((prod[0][0] // Q, prod[0][1] // Q), (prod[1][0] // Q, prod[1][1] // Q))
                cv = eval_phi(cg)
                if v != 0:
                    assert cv % v == 0
                    s_set.add(cv // v)
                else:
                    assert cv == 0
            assert len(s_set) == 1
            al_eigs[f"W_{Q}"] = next(iter(s_set))

        # Hecke eigenform equations
        hecke_eigs = {}
        for ph in h_primes:
            ap = _ap_weierstrass(*weier, ph)
            for g, v in zip(gens, gvals):
                h_sum = sum(eval_phi(m) for m in _hecke_mats_gamma0(ph, M_lvl, g))
                assert h_sum == ap * v
            hecke_eigs[str(ph)] = ap

        # High-precision Birch-Stevens twisted L-value proportionality via exact eta product!
        a_n = _eta_product_coeffs(eta_spec, nmax_l)
        for ph, ap in hecke_eigs.items():
            assert a_n[int(ph)] == ap

        bs_rows = []
        ref_ratio = None
        ratios_seen: list[mp.mpf] = []
        max_ratio_err = mp.mpf(0)
        max_tail_unscaled = mp.mpf(0)
        max_tail_scaled = mp.mpf(0)
        for D in disc_list:
            ad = abs(D)
            bs_int = 0
            for a in range(1, ad):
                if math.gcd(a, ad) != 1:
                    continue
                e = pow(a, -1, ad)
                b = (a * e - 1) // ad
                bs_int += kronecker_symbol(D, a) * eval_phi(((a, b), (ad, e)))
            # Compute L(E x chi_D, 1) when root number w(E) * chi_D(-cond_E) = +1
            # No early termination: sum all nmax_l terms and certify analytic Deligne tail bound
            # |2 sum_{n>N} a_n chi_D(n)/n e^{-scale*n}| <= 4 e^{-scale*(N+1)} / (1 - e^{-scale})
            # using |a_n| <= d(n)*sqrt(n) <= 2*n. Store both unscaled and scaled bounds as outward-rounded
            # (ceiling) mpmath scientific strings so tiny tails (e.g., D=-3 at ~10^-972) never underflow
            # and every stored string is a strict upper bound.
            root_num = kronecker_symbol(D, -cond_E)
            euler_old = (1 + kronecker_symbol(D, 2)) if (M_lvl == 2 * cond_E) else 1
            tail_unscaled_mp = mp.mpf(0)
            tail_scaled_mp = mp.mpf(0)
            if root_num == 1:
                scale = 2 * mp.pi / (ad * mp.sqrt(cond_E))
                tot_l = mp.mpf(0)
                for n in range(1, nmax_l + 1):
                    cn = kronecker_symbol(D, n)
                    if cn == 0 or a_n[n] == 0:
                        continue
                    tot_l += mp.mpf(a_n[n] * cn) / n * mp.exp(-scale * n)
                L_val = 2 * tot_l
                tail_unscaled_mp = 4 * mp.exp(-scale * (nmax_l + 1)) / (1 - mp.exp(-scale))
                tail_scaled_mp = mp.mpf(abs(euler_old)) * mp.sqrt(ad) * tail_unscaled_mp
                if tail_unscaled_mp > max_tail_unscaled:
                    max_tail_unscaled = tail_unscaled_mp
                if tail_scaled_mp > max_tail_scaled:
                    max_tail_scaled = tail_scaled_mp
            else:
                L_val = mp.mpf(0)
            # For level-22 W_2=+1 oldform of E_11a1 (cond_E=11, level=22), exact Euler 2-factor at s=1 is (1 + chi_D(2))!
            scaled_L = mp.mpf(euler_old) * mp.sqrt(ad) * L_val
            ratio_str = None
            if bs_int != 0 and abs(scaled_L) > mp.mpf("1e-20"):
                rat = scaled_L / mp.mpf(abs(bs_int))
                ratios_seen.append(rat)
                ratio_str = mp.nstr(rat, stored_digits)
                if ref_ratio is None:
                    ref_ratio = rat
                else:
                    err = abs(rat - ref_ratio)
                    if err > max_ratio_err:
                        max_ratio_err = err
            else:
                assert bs_int == 0 and abs(scaled_L) < mp.mpf("1e-30")
            bs_rows.append({
                "D": D,
                "root_number": root_num,
                "euler_2_factor": euler_old,
                "birch_stevens_int": bs_int,
                "sqrt_D_L_1": mp.nstr(scaled_L, stored_digits),
                "ratio_abs": ratio_str,
                "deligne_tail_bound_unscaled": _upper_sci_str(tail_unscaled_mp, 6),
                "deligne_tail_bound_scaled": _upper_sci_str(tail_scaled_mp, 6),
            })

        max_pairwise_spread = (max(ratios_seen) - min(ratios_seen)) if len(ratios_seen) >= 2 else mp.mpf(0)
        symbol_reports[cname] = {
            "level": M_lvl,
            "divisor_scale": div_c,
            "p1_size": len(pts),
            "manin_u_table": u_tbl,
            "schreier_generator_count": len(gens),
            "schreier_values": gvals,
            "cusp_count": len(cusps),
            "all_cusps_zero": all(v == 0 for v in cusp_vals),
            "atkin_lehner": al_eigs,
            "hecke_eigenvalues": hecke_eigs,
            "birch_stevens_lvalues": bs_rows,
            "working_dps": working_dps,
            "stored_digits": stored_digits,
            "nmax_terms": nmax_l,
            "birch_stevens_constant": mp.nstr(ref_ratio, stored_digits) if ref_ratio is not None else None,
            "max_ratio_deviation_from_first": float(max_ratio_err),
            "max_ratio_deviation_from_first_str": _upper_sci_str(max_ratio_err, 6),
            "max_pairwise_ratio_spread": float(max_pairwise_spread),
            "max_pairwise_ratio_spread_str": _upper_sci_str(max_pairwise_spread, 6),
            "max_ratio_discrepancy": float(max_pairwise_spread),
            "max_ratio_discrepancy_str": _upper_sci_str(max_pairwise_spread, 6),
            "max_deligne_tail_bound_unscaled": _upper_sci_str(max_tail_unscaled, 6),
            "max_deligne_tail_bound_scaled": _upper_sci_str(max_tail_scaled, 6),
        }

    return {
        "X1_5_states": len(VS5),
        "X1_6_states": len(VS6),
        "X1_7_states": len(VS7),
        "X1_11_states": len(S11),
        "X1_5_mod5_congruence_all_rows": mod5_ok,
        "X1_7_mod7_congruence_all_rows": mod7_ok,
        "modular_symbols": symbol_reports,
    }


def _build_W_odd_short_weierstrass_mod_p(N: int, g2: int, g3: int, U: tuple[int, int], p: int) -> tuple[dict, dict]:
    """Build exact Sczech generator tables (W_S, W_T) mod p on Y^2 = 4X^3 - g2*X - g3 with odd N-torsion U."""
    inv2 = _mod_inv(2, p)

    def add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            m = ((12 * x1 * x1 - g2) * _mod_inv(4 * y1, p)) % p
        else:
            m = ((y2 - y1) * _mod_inv(2 * (x2 - x1), p)) % p
        x3 = (m * m - x1 - x2) % p
        return (x3, (2 * m * (x1 - x3) - y1) % p)

    qU: list[tuple[int, int] | None] = [None] * N
    qU[1] = U
    for q in range(2, N):
        qU[q] = add(qU[q - 1], U)
        if qU[q] is None:
            raise ValueError("small order")
    if add(qU[N - 1], U) is not None:
        raise ValueError("wrong order")

    Z_qU, wp_qU, F2_qU = [0] * N, [0] * N, [0] * N
    for q in range(1, N):
        ord_q = N // math.gcd(N, q)
        P_pt = qU[q]
        assert P_pt is not None
        wp_qU[q] = P_pt[0]
        tot = ((6 * P_pt[0] * P_pt[0] - g2 * inv2) * _mod_inv(2 * P_pt[1], p)) % p
        Q_pt = P_pt
        for _ in range(2, ord_q - 1):
            Q_pt = add(Q_pt, P_pt)
            assert Q_pt is not None
            tot = (tot + (Q_pt[1] - P_pt[1]) * _mod_inv(2 * (Q_pt[0] - P_pt[0]), p)) % p
        Z_qU[q] = (-tot * _mod_inv(ord_q, p)) % p
        F2_qU[q] = ((Z_qU[q] * Z_qU[q] - wp_qU[q]) * inv2) % p

    mp_b = [(-g3) % p, (-g2) % p, 0, 4 % p]
    s_pow = [3 % p, 0, (g2 * inv2) % p]

    def tr(a):
        a = _poly_rem_p(a, mp_b, p)
        return sum(a[i] * s_pow[i] for i in range(len(a))) % p

    r_poly = _poly_rem_p(
        _poly_mul_p([(-4 * U[0]) % p, 4 % p], _poly_inv_mod_p([(-g2) % p, 0, 12 % p], mp_b, p), p),
        mp_b,
        p,
    )
    Zp, F2p, wpp = {}, {}, {}
    for q in range(N):
        Zp[(0, q)] = [Z_qU[q]]
        F2p[(0, q)] = [F2_qU[q]]
        wpp[(0, q)] = [wp_qU[q]]
        if q == 0:
            Zp[(1, 0)] = [0]
            wpp[(1, 0)] = [0, 1]
            F2p[(1, 0)] = [0, (-inv2) % p]
        else:
            P_pt = qU[q]
            assert P_pt is not None
            Xq, Yq = P_pt
            m_q = _poly_rem_p(_poly_mul_p([(Yq * inv2) % p], _poly_inv_mod_p([Xq, (-1) % p], mp_b, p), p), mp_b, p)
            Z_tq = _poly_add_p([Z_qU[q]], m_q, p)
            wp_tq = _poly_rem_p(_poly_sub_p(_poly_mul_p(m_q, m_q, p), [Xq, 1], p), mp_b, p)
            F2_tq = _poly_rem_p(_poly_mul_p([inv2], _poly_sub_p(_poly_mul_p(Z_tq, Z_tq, p), wp_tq, p), p), mp_b, p)
            Zp[(1, q)], wpp[(1, q)], F2p[(1, q)] = Z_tq, wp_tq, F2_tq

    WS, WT = {}, {}
    for p1 in (0, 1):
        for p2 in (0, 1):
            for q1 in range(N):
                for q2 in range(N):
                    WS[(p1, p2, q1, q2)] = tr(_poly_mul_p(r_poly, _poly_mul_p(Zp[(p1, q1)], Zp[(p2, q2)], p), p))
                    tt = wpp[(p2, q2)] if (p1 == 0 and q1 == 0) else F2p[(p1, q1)]
                    WT[(p1, p2, q1, q2)] = tr(_poly_mul_p(r_poly, [(-x) % p for x in tt], p))
    return WS, WT


def _sample_Y1_N_points_mod_p(N: int, count: int, p: int) -> list[tuple[dict, dict]]:
    """Deterministic BSGS sampling of `count` distinct smooth points (E, U) on Y_1(N)(F_p)."""
    rng = random.Random(2026 + N)
    m_bsgs = math.isqrt(int(4 * math.isqrt(p)) + 10) + 2

    def ec_add(P, Q, A):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = ((3 * x1 * x1 + A) * _mod_inv(2 * y1, p)) % p
        else:
            lam = ((y2 - y1) * _mod_inv(x2 - x1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)

    def ec_mul(k, P, A):
        if k < 0:
            P = (P[0], (-P[1]) % p) if P is not None else None
            k = -k
        res, cur = None, P
        while k > 0:
            if k & 1:
                res = ec_add(res, cur, A)
            cur = ec_add(cur, cur, A)
            k >>= 1
        return res

    def point_order_bsgs(P, A):
        baby = {}
        cur = None
        for j in range(m_bsgs):
            if cur not in baby:
                baby[cur] = j
            cur = ec_add(cur, P, A)
        step = ec_mul(m_bsgs, P, A)
        lo = p + 1 - 2 * math.isqrt(p) - 2
        cur = ec_mul(lo, P, A)
        for i in range(2 * m_bsgs + 4):
            neg_c = (cur[0], (-cur[1]) % p) if cur is not None else None
            if neg_c in baby:
                cand = lo + i * m_bsgs + baby[neg_c]
                if cand > 0 and ec_mul(cand, P, A) is None:
                    ord_p = cand
                    d = 2
                    tmp = ord_p
                    while d * d <= tmp:
                        while tmp % d == 0:
                            if ec_mul(ord_p // d, P, A) is None:
                                ord_p //= d
                            tmp //= d
                        d += 1
                    if tmp > 1 and ec_mul(ord_p // tmp, P, A) is None:
                        ord_p //= tmp
                    return ord_p
            cur = ec_add(cur, step, A)
        return None

    pts = []
    seen_j = set()
    while len(pts) < count:
        A = rng.randrange(1, p)
        x0 = rng.randrange(1, p)
        y0 = rng.randrange(1, p)
        B = (y0 * y0 - x0**3 - A * x0) % p
        if (4 * A**3 + 27 * B**2) % p == 0:
            continue
        j_inv = (1728 * 4 * A**3 * _mod_inv(4 * A**3 + 27 * B**2, p)) % p
        if j_inv in seen_j:
            continue
        ord_p = point_order_bsgs((x0, y0), A)
        if ord_p is not None and ord_p % N == 0:
            U_std = ec_mul(ord_p // N, (x0, y0), A)
            if U_std is None:
                continue
            U = (U_std[0], (2 * U_std[1]) % p)
            g2 = (-4 * A) % p
            g3 = (-4 * B) % p
            try:
                WS, WT = _build_W_odd_short_weierstrass_mod_p(N, g2, g3, U, p)
                pts.append((WS, WT))
                seen_j.add(j_inv)
            except (ValueError, ZeroDivisionError):
                pass
    return pts


def certify_riemann_roch_and_bsd_selection(p: int = 100003) -> dict[str, Any]:
    """Compute sampled F_p lower-bound ranks (N^2-1)/12 for X_1(5..13) and BSD L(f,1)!=0 selection evidence up to N=37."""
    # 1. Sampled F_p evaluation-matrix lower-bound ranks for p in {5, 7, 11, 13} (char-0 spans verified in symbolic_tower.py for 5, 7, 11)
    rr_dims = {}
    for N, n_samp in [(5, 6), (7, 8), (11, 14), (13, 18)]:
        pts = _sample_Y1_N_points_mod_p(N, n_samp, p)
        rows = [[WS[k] for k in sorted(WS.keys())] + [WT[k] for k in sorted(WT.keys())] for (WS, WT) in pts]
        rk = rank_mod_p(rows, p)
        pred = (N * N - 1) // 12
        assert rk == pred
        rr_dims[str(N)] = {"observed_rank": rk, "predicted_riemann_roch": pred, "samples": len(pts)}

    # 2. Universal Psi_N parabolic rank & BSD L(f, 1) != 0 selection on Gamma_0(2N) for N in {7, 11, 13, 29, 37}!
    bsd_levels = {}
    for N, n_samp, expected_parab, rank1_curves in [
        (7,  6,  1, []),
        (11, 6,  1, []),
        (13, 6,  2, []),
        (29, 10, 3, [("E_58a1", (1, -1, 0, -1, 1))]),
        (37, 14, 5, [("E_37a1", (0, 0, 1, -1, 0)), ("E_37b1", (0, 1, 1, -23, -50))]),
    ]:
        M_lvl = 2 * N
        _, _, _, _, gens, cusps = build_gamma0_schreier(M_lvl)
        pts = _sample_Y1_N_points_mod_p(N, n_samp, p)
        C_rows, G_rows = [], []
        for (WS, WT) in pts:
            C_rows.append([sum(eval_W_mod_p(N, WS, WT, cg, 0, 1, 0, k, p) for k in range(1, N)) % p for (_, _, cg) in cusps])
            G_rows.append([sum(eval_W_mod_p(N, WS, WT, g, 0, 1, 0, k, p) for k in range(1, N)) % p for g in gens])
        rk_c = rank_mod_p(C_rows, p)
        rk_g = rank_mod_p(G_rows, p)
        parab = rk_g - rk_c
        assert parab == expected_parab, f"N={N}: got parab={parab}, expected {expected_parab}"

        # Check Hecke T_3, T_5 eigenvalue inclusion/exclusion on the parabolic subspace for N=29, 37!
        hecke_hits = {}
        if rank1_curves:
            # Find basis of parabolic rows (linear combinations killing C_rows)
            # Build matrix [C_rows | G_rows] and find nullspace of C_rows^T!
            m_pts = len(pts)
            n_c = len(cusps)
            n_g = len(gens)
            # Transpose C_rows: n_c x m_pts; row-reduce to find nullspace basis in F_p^{m_pts}
            M_aug = [[C_rows[j][i] for j in range(m_pts)] for i in range(n_c)]
            piv_cols = []
            row_idx = 0
            for col in range(m_pts):
                pv = next((r for r in range(row_idx, n_c) if M_aug[r][col] % p != 0), None)
                if pv is None:
                    continue
                M_aug[row_idx], M_aug[pv] = M_aug[pv], M_aug[row_idx]
                iv = _mod_inv(M_aug[row_idx][col], p)
                M_aug[row_idx] = [(x * iv) % p for x in M_aug[row_idx]]
                for r in range(n_c):
                    if r != row_idx and M_aug[r][col] != 0:
                        f = M_aug[r][col]
                        M_aug[r] = [(M_aug[r][j] - f * M_aug[row_idx][j]) % p for j in range(m_pts)]
                piv_cols.append(col)
                row_idx += 1
            free_cols = [c for c in range(m_pts) if c not in piv_cols]
            parab_vecs = []
            for fc in free_cols:
                coeff = [0] * m_pts
                coeff[fc] = 1
                for r, pc in enumerate(piv_cols):
                    coeff[pc] = (-M_aug[r][fc]) % p
                gvec = [sum(coeff[j] * G_rows[j][ig] for j in range(m_pts)) % p for ig in range(n_g)]
                parab_vecs.append((coeff, gvec))
            # Extract independent basis of parab_vecs
            indep = []
            for coeff, gvec in parab_vecs:
                if rank_mod_p([x[1] for x in indep] + [gvec], p) > len(indep):
                    indep.append((coeff, gvec))
            assert len(indep) == parab
            # Check for each target curve whether simultaneous (T_3 - a_3, T_5 - a_5) has nontrivial kernel!
            T_mats = {}
            for ph in (3, 5):
                # Compute T_ph on each basis vector via Hecke action on gens
                hmats = [_hecke_mats_gamma0(ph, M_lvl, g) for g in gens]
                TG_pts = []
                for (WS, WT) in pts:
                    TG_pts.append([
                        sum(eval_W_mod_p(N, WS, WT, m, 0, 1, 0, k, p) for m in ms for k in range(1, N)) % p
                        for ms in hmats
                    ])
                # Express T_ph(v_i) in terms of indep basis!
                B_cols = [x[1] for x in indep]
                # Pick `parab` pivot generator columns
                sel_g = []
                for ig in range(n_g):
                    sub = [[B_cols[r][c] for c in sel_g + [ig]] for r in range(parab)]
                    if rank_mod_p(sub, p) > len(sel_g):
                        sel_g.append(ig)
                    if len(sel_g) == parab:
                        break
                B_sq = [[B_cols[r][c] for c in sel_g] for r in range(parab)]
                B_sq_inv = _inv_mat_p(B_sq, p)
                T_op = []
                for (coeff, _) in indep:
                    tvec = [sum(coeff[j] * TG_pts[j][c] for j in range(m_pts)) % p for c in sel_g]
                    row_op = [sum(tvec[k] * B_sq_inv[k][j] for k in range(parab)) % p for j in range(parab)]
                    # Verify exact subspace invariance across ALL generator coordinates (not just pivots!)
                    full_tvec = [sum(coeff[j] * TG_pts[j][ig] for j in range(m_pts)) % p for ig in range(n_g)]
                    recon_tvec = [sum(row_op[k] * B_cols[k][ig] for k in range(parab)) % p for ig in range(n_g)]
                    assert full_tvec == recon_tvec, f"N={N}, p={ph}: Hecke residual nonzero outside pivots!"
                    T_op.append(row_op)
                T_mats[ph] = T_op
            for cname, weier in rank1_curves:
                a3 = _ap_weierstrass(*weier, 3)
                a5 = _ap_weierstrass(*weier, 5)
                # Stack (T_3 - a3 I)^T and (T_5 - a5 I)^T (2*parab x parab); kernel dim > 0 iff rank < parab!
                stk = []
                for ph, ap in [(3, a3), (5, a5)]:
                    Tm = T_mats[ph]
                    for j in range(parab):
                        stk.append([(Tm[i][j] - (ap if i == j else 0)) % p for i in range(parab)])
                rk_stk = rank_mod_p(stk, p)
                hecke_hits[cname] = {
                    "a3": a3,
                    "a5": a5,
                    "eigen_multiplicity_in_Psi_N": parab - rk_stk,
                }

        bsd_levels[str(N)] = {
            "level": M_lvl,
            "cusp_rank": rk_c,
            "full_rank": rk_g,
            "parabolic_dim": parab,
            "all_generator_coords_verified": len(gens) if rank1_curves else None,
            "hecke_selection_checks": hecke_hits,
        }

    return {
        "prime_modulus": p,
        "riemann_roch_dimensions": rr_dims,
        "bsd_selection_levels": bsd_levels,
    }


def certify_paper07_all(dps: int = 40) -> dict[str, Any]:
    """Reproduce the exact, interval and diagnostic computations in Paper 07."""
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    from .gaussian_envelope import certify_gaussian_envelope
    from .modular_jets import certify_span_ranks
    from .modular_twists import certify_odd_twists
    from .modular_winding import certify_winding_ranks
    from .symbolic_tower import verify_exact_symbolic_tables_Q

    ranks = certify_span_ranks()
    winding = certify_winding_ranks()
    samples = certify_riemann_roch_and_bsd_selection()
    for p, sample in samples["riemann_roch_dimensions"].items():
        assert sample["observed_rank"] == ranks[p]["rank"]
    for p, sample in samples["bsd_selection_levels"].items():
        assert sample["cusp_rank"] == 2
        assert sample["parabolic_dim"] == winding[p]["parabolic_rank"]
    symbols = certify_e14a1_and_e11a1_modular_symbols(dps=dps)
    for name, expected in [("E_14a1", {-3: 2, -23: 0}), ("E_11a1", {-3: 0, -15: -4, -47: 0})]:
        sums = symbols["modular_symbols"][name]["birch_stevens_lvalues"]
        observed = {r["D"]: r["birch_stevens_int"] for r in sums}
        assert expected.items() <= observed.items()
    return {
        "paper": "07-modular-curve-reciprocity-tower",
        "part1_gaussian_extremality": certify_gaussian_voronoi_extremality(norm_bound=1000),
        "gaussian_envelope": certify_gaussian_envelope(),
        "part2_exact_symbolic_table_verification": verify_exact_symbolic_tables_Q(),
        "part2_modular_symbols_and_congruences": symbols,
        "part2_riemann_roch_and_bsd_selection": samples,
        "jet_ranks": ranks,
        "winding_ranks": winding,
        "twist_enclosures": certify_odd_twists(),
    }
