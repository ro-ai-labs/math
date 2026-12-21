#!/usr/bin/env python3
"""
Exact integer/rational certification engine for Paper 22:
  Unconditional Power-Free Ideals and Decomposable Forms via Multivariate
  Kummer-Schubert-Pascal Polarizations and Terminal Projections

Zero floating-point arithmetic, zero true float division (`/`), and zero bare
`assert` statements are used anywhere in this file.

Generates: results/paper22_certificates.json
"""

from __future__ import annotations

import hashlib
import json
import math
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import os
from pathlib import Path
from typing import Dict, List, Tuple


SCALE = 10**8
T_RATS: Tuple[Tuple[int, int], ...] = (
    (1, 20),
    (1, 10),
    (3, 20),
    (1, 5),
    (1, 4),
    (7, 20),
    (1, 2),
    (7, 10),
    (1, 1),
    (7, 5),
    (2, 1),
    (3, 1),
    (5, 1),
    (8, 1),
    (12, 1),
)
T_FAST: Tuple[Tuple[int, int], ...] = (
    (1, 10),
    (1, 5),
    (7, 20),
    (1, 2),
    (7, 10),
    (1, 1),
    (2, 1),
)

RECORD_TABLE: Dict[int, Dict[int, int]] = {
    2: {2: 5, 3: 9, 4: 15, 5: 21, 6: 27, 7: 33, 8: 39, 9: 46, 10: 53},
    3: {2: 7, 3: 14, 4: 22, 5: 30, 6: 39, 7: 48, 8: 58, 9: 67, 10: 77},
    4: {2: 10, 3: 18, 4: 29, 5: 40, 6: 51, 7: 62, 8: 73, 9: 85, 10: 97},
    5: {2: 12, 3: 23, 4: 36, 5: 47, 6: 60, 7: 73, 8: 87, 9: 102, 10: 117},
    6: {2: 14, 3: 27, 4: 42, 5: 55, 6: 69, 7: 85, 8: 101, 9: 118, 10: 135},
    7: {2: 17, 3: 32, 4: 47, 5: 62, 6: 78, 7: 96, 8: 114, 9: 134, 10: 153},
    8: {2: 19, 3: 36, 4: 53, 5: 69, 6: 87, 7: 106, 8: 127, 9: 149, 10: 171},
    9: {2: 21, 3: 41, 4: 59},
    10: {2: 24, 3: 45, 4: 64},
    11: {2: 26, 3: 49, 4: 70},
    12: {2: 29, 3: 54, 4: 76},
}

LOG2_LO = Fraction(69314718, 100000000)
LOG2_HI = Fraction(69314719, 100000000)


def must(cond: bool, detail: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER 22 CERTIFICATION FAILURE: {detail}")


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    must(b != 0, "division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def fmt_scaled(n: int, scale: int = SCALE) -> str:
    whole, frac = divmod(n, scale)
    digits = len(str(scale)) - 1
    return f"{whole}.{frac:0{digits}d}"


def frac_to_dec_up(x: Fraction, digits: int = 6) -> str:
    sc = pow(10, digits)
    scaled = -((-x.numerator * sc) // x.denominator)
    if scaled < 0:
        whole, frac = divmod(-scaled, sc)
        return f"-{whole}.{frac:0{digits}d}"
    whole, frac = divmod(scaled, sc)
    return f"{whole}.{frac:0{digits}d}"


def verify_exp_gt(U: Fraction, target: Fraction, terms: int = 55) -> None:
    must(U > 0 and target > 0, "verify_exp_gt domain")
    partial = Fraction(1)
    term = Fraction(1)
    for j in range(1, terms + 1):
        term = frac_div(term * U, Fraction(j))
        partial += term
        if partial > target:
            return
    raise RuntimeError(f"Failed to certify exp({U}) > {target}")


def verify_exp_lt(U: Fraction, target: Fraction, terms: int = 65) -> None:
    must(U >= 0 and target > 0, "verify_exp_lt domain")
    if U == 0:
        must(Fraction(1) < target, "exp(0) < target")
        return
    partial = Fraction(1)
    term = Fraction(1)
    for j in range(1, terms + 1):
        term = frac_div(term * U, Fraction(j))
        partial += term
    must(U < Fraction(terms), "terms too small")
    tail = frac_div(term * U, Fraction(terms + 1) - U)
    must(partial + tail < target, f"Failed to certify exp({U}) < {target}")


def rat_log_bounds(x: Fraction) -> Tuple[Fraction, Fraction]:
    must(x > 0, "rat_log_bounds domain")
    if x == 1:
        return Fraction(0), Fraction(0)
    k = 0
    m = x
    while m >= Fraction(2):
        m = frac_div(m, Fraction(2))
        k += 1
    while m < Fraction(1, 2):
        m = m * Fraction(2)
        k -= 1
    u = frac_div(m - Fraction(1), m + Fraction(1))
    u2 = u * u
    s = Fraction(0)
    pwr = u
    for j in range(8):
        s += frac_div(pwr, Fraction(2 * j + 1))
        pwr = pwr * u2
    err = frac_div(Fraction(9) * abs(pwr), Fraction(136))
    log_m_lo = Fraction(2) * s - err
    log_m_hi = Fraction(2) * s + err
    if k >= 0:
        lo = log_m_lo + Fraction(k) * LOG2_LO
        hi = log_m_hi + Fraction(k) * LOG2_HI
    else:
        lo = log_m_lo + Fraction(k) * LOG2_HI
        hi = log_m_hi + Fraction(k) * LOG2_LO
    return lo, hi


def rat_exp_upper(y: Fraction) -> Fraction:
    must(abs(y) <= Fraction(12), "rat_exp_upper range")
    z = frac_div(y, Fraction(16))
    s = Fraction(1)
    term = Fraction(1)
    for j in range(1, 13):
        term = frac_div(term * z, Fraction(j))
        s += term
    rem = frac_div(Fraction(56) * abs(term * z), Fraction(53 * 13))
    up = s + rem
    must(up > 0, "exp upper positive")
    for _ in range(4):
        up = up * up
    return up


def build_log2_table() -> Tuple[int, ...]:
    """Exact floor(65536 * log2(m / 8192)) for m in [8192, 16384] using pure integer squaring."""
    table: List[int] = [0] * 16385
    for m in range(8192, 16385):
        num = m
        den = 8192
        val = 0
        for _ in range(16):
            num = num * num
            den = den * den
            val = val * 2
            if num >= 2 * den:
                val += 1
                den *= 2
            if den.bit_length() > 48:
                sh = den.bit_length() - 48
                num = num >> sh
                den = (den >> sh) + 1
        table[m] = val
    return tuple(table)


def build_exp2_table(tab_size: int = 8192) -> Tuple[int, ...]:
    res = [0] * (tab_size + 1)
    for m in range(tab_size + 1):
        y = frac_div(LOG2_HI * Fraction(m), Fraction(tab_size))
        y2 = y * y
        y3 = y2 * y
        y4 = y2 * y2
        y5 = y4 * y
        y6 = y3 * y3
        up = (
            Fraction(1)
            + y
            + frac_div(y2, Fraction(2))
            + frac_div(y3, Fraction(6))
            + frac_div(y4, Fraction(24))
            + frac_div(y5, Fraction(120))
            + frac_div(y6, Fraction(648))
        )
        res[m] = -((-up.numerator * SCALE) // up.denominator)
    return tuple(res)


def int_log2_lo(x: int, tab: Tuple[int, ...]) -> int:
    must(x >= 1, "int_log2_lo domain")
    bl = x.bit_length() - 1
    if bl < 13:
        return bl * 65536 + tab[x << (13 - bl)]
    return bl * 65536 + tab[x >> (bl - 13)]


def int_log2_hi(x: int, tab: Tuple[int, ...]) -> int:
    must(x >= 1, "int_log2_hi domain")
    bl = x.bit_length() - 1
    if bl < 13:
        return bl * 65536 + tab[(x << (13 - bl)) + 1] + 1
    return bl * 65536 + tab[(x >> (bl - 13)) + 1] + 1


def lin_factor_num(k: int, p_t: int, q_t: int, a_lo_n: int, a_hi_n: int, a_den: int) -> int:
    a_star_n = a_hi_n if p_t >= q_t else a_lo_n
    num = a_den * q_t + k * (p_t - q_t) * a_star_n
    must(num > 0, "positive linear factor")
    return num


def peak_a_index(h: int, sp: int, r: int, p_t: int, q_t: int) -> int:
    if p_t == q_t:
        den = h + sp + 3 - r
        a = (h * sp + r - 2) // max(1, den)
    else:
        A = p_t - q_t
        B = (h + sp) * p_t + (3 - r) * q_t
        C = h * sp * p_t + (r - 2) * q_t
        disc = B * B - 4 * A * C
        if disc < 0:
            a = (r - 1 + sp) // 2
        else:
            sd = math.isqrt(disc)
            if A > 0:
                a = (B - sd) // (2 * A)
            else:
                r1 = (B + sd) // (2 * A)
                r2 = (B - sd) // (2 * A)
                a = r1 if r - 1 <= r1 <= sp else r2
    if a < r - 1:
        return r - 1
    if a > sp:
        return sp
    return a


def precompute_log2_S_full(
    r: int, d: int, k: int,
    tab_l2: Tuple[int, ...], t_subset: Tuple[Tuple[int, int], ...]
) -> Dict[Tuple[int, int], List[List[int]]]:
    """
    Hoist all Theorem A(i)+A(ii) S_int(h, f, ty, it) calculations OUTSIDE the interval `iv` loop.
    Returns dict[(h, f)] -> list over it in t_subset of list over ty of int_log2_lo(S_int).
    """
    H = d + r - 2
    kp_d1 = pow(k, d - 1)
    max_h = H
    kp_a = [pow(k, a) for a in range(max_h + 1)]
    res: Dict[Tuple[int, int], List[List[int]]] = {}
    for h in range(r, H + 1):
        ty_min = max(0, h - (r - 1))
        ty_max = min(d - 1, h)
        ty_list = list(range(ty_min, ty_max + 1))
        for f in range(r):
            sp = h - f
            if sp < r or sp > d - 1:
                continue
            m = sp + 1
            kp_m1 = kp_a[m - 1]
            c_base = [0] * (h + 1)
            for a in range(r - 1, m):
                v = kp_m1 * math.comb(m - r, m - 1 - a)
                if v > c_base[a]:
                    c_base[a] = v
            base_terms = [(a, math.comb(h, a) * c_base[a]) for a in range(h + 1) if c_base[a] > 0]
            per_t: List[List[int]] = []
            for p_t, q_t in t_subset:
                pow_p = [1] * (h + 1)
                pow_q = [1] * (h + 1)
                for j in range(1, h + 1):
                    pow_p[j] = pow_p[j - 1] * p_t
                    pow_q[j] = pow_q[j - 1] * q_t
                S_base = 0
                base_at = [0] * (h + 1)
                for a, coeff in base_terms:
                    w = coeff * pow_p[a] * pow_q[h - a]
                    base_at[a] = w
                    S_base += w
                ty_vals: List[int] = []
                for ty in ty_list:
                    ay = h - ty
                    S_int = S_base
                    if ty == h - (r - 1):
                        nw = math.comb(h, ay) * kp_d1 * pow_p[ay] * pow_q[h - ay]
                        if nw > base_at[ay]:
                            S_int += nw - base_at[ay]
                    else:
                        nw = math.comb(h, ay) * kp_a[ay] * pow_p[ay] * pow_q[h - ay]
                        if nw > base_at[ay]:
                            S_int += nw - base_at[ay]
                        if ty >= r:
                            amax = min(h, h - r + 1)
                            for a in range(ay, amax + 1):
                                ws = math.comb(h, a) * kp_a[ay] * math.comb(ty + 1 - r, a - ay) * pow_p[a] * pow_q[h - a]
                                if ws > base_at[a]:
                                    S_int += ws - base_at[a]
                    ty_vals.append(int_log2_lo(S_int, tab_l2))
                per_t.append(ty_vals)
            res[(h, f)] = per_t
    return res


def eval_theta_with_pre(
    r: int, d: int, k: int, n_iv: int,
    pre_S: Dict[Tuple[int, int], List[List[int]]],
    tab_l2: Tuple[int, ...], tab_e2: Tuple[int, ...],
    t_subset: Tuple[Tuple[int, int], ...]
) -> int:
    a_min_n = max(0, r * 1000 - 1)
    a_min_d = 1000 * d
    if a_min_n * k >= a_min_d:
        return 0
    a_den = a_min_d * k * n_iv
    step_n = a_min_d - a_min_n * k
    base_n = a_min_n * k * n_iv
    H = d + r - 2
    worst = 0
    sc_max = min(d - 2, r + 6)
    nt = len(t_subset)
    for iv in range(n_iv):
        a_lo_n = base_n + iv * step_n
        a_hi_n = base_n + (iv + 1) * step_n
        l2_lin = [int_log2_hi(lin_factor_num(k, p_t, q_t, a_lo_n, a_hi_n, a_den), tab_l2) for p_t, q_t in t_subset]
        d_tab: Dict[Tuple[int, int], int] = {}
        for h in range(r, H + 1):
            l2_h1 = int_log2_hi(h + 1, tab_l2)
            l2_den = int_log2_lo(h * a_den, tab_l2)
            den_log = 65536 * h
            top_l2s = [h * (l2_h1 + l2_lin[it] - l2_den) for it in range(nt)]
            n_ty = min(d - 1, h) - max(0, h - (r - 1)) + 1
            for f in range(r):
                sp = h - f
                if sp < r or sp > d - 1:
                    continue
                per_t = pre_S[(h, f)]
                # For each ty, pick min N over t in t_subset, then max over ty!
                worst_N = -pow(10, 18)
                for idx_ty in range(n_ty):
                    best_N = top_l2s[0] - per_t[0][idx_ty]
                    for it in range(1, nt):
                        cand = top_l2s[it] - per_t[it][idx_ty]
                        if cand < best_N:
                            best_N = cand
                    if best_N > worst_N:
                        worst_N = best_N
                fl = worst_N // den_log
                rem = worst_N - fl * den_log
                m_idx = -((-8192 * rem) // den_log)
                val_sc = tab_e2[m_idx]
                if fl >= 0:
                    val_sc = val_sc << fl
                else:
                    val_sc = -((-val_sc) >> (-fl))
                d_tab[(h, f)] = val_sc
        best_sc = r * SCALE + SCALE
        for s_cut in range(r - 1, sc_max + 1):
            h_min = s_cut + 1
            E: Dict[int, int] = {}
            S: Dict[int, int] = {H + 1: 0}
            cur = 0
            for h in range(H, h_min - 1, -1):
                wd = 0
                for f in range(r):
                    sp = h - f
                    if sp <= s_cut or sp > d - 1:
                        continue
                    v = d_tab[(h, f)]
                    if v > wd:
                        wd = v
                if wd > cur:
                    cur = wd
                E[h] = cur
                S[h] = S[h + 1] + cur
            tot_max = 0
            for sp in range(1, s_cut + 1):
                for f in range(r):
                    h = sp + f
                    if h >= H:
                        continue
                    Em = E[h + 1] if h >= h_min else E[h_min]
                    base = (S[h + 1] + h * Em) if h >= h_min else (S[h_min] + (h_min - 1) * Em)
                    r1 = -((-2 * a_hi_n * SCALE) // a_den) - Em
                    r2 = -((-(sp + 1) * a_hi_n * SCALE) // a_den) - sp * Em
                    rem = max(0, r1, r2)
                    if base + rem > tot_max:
                        tot_max = base + rem
            if tot_max < best_sc:
                best_sc = tot_max
        if best_sc > worst:
            worst = best_sc
        if worst >= r * SCALE:
            return worst
    return worst


def enclose_mono_window(
    r: int, d: int, k: int, n_iv: int,
    tab_l2: Tuple[int, ...], tab_e2: Tuple[int, ...],
    t_subset: Tuple[Tuple[int, int], ...] = T_FAST,
    half_win: int = 6,
    early_stop: bool = False,
) -> int:
    a_min_n = max(0, r * 1000 - 1)
    a_min_d = 1000 * d
    if a_min_n * k >= a_min_d:
        return 0
    a_den = a_min_d * k * n_iv
    step_n = a_min_d - a_min_n * k
    base_n = a_min_n * k * n_iv
    H = d + r - 2

    log2_S: Dict[Tuple[int, int, int], int] = {}
    for h in range(r, H + 1):
        for f in range(r):
            sp = h - f
            if sp < r or sp > d - 1:
                continue
            m = sp + 1
            kp_m1 = pow(k, m - 1)
            for it, (p_t, q_t) in enumerate(t_subset):
                ap = peak_a_index(h, sp, r, p_t, q_t)
                a0 = max(r - 1, ap - half_win)
                a1 = min(sp, ap + half_win)
                S_win = 0
                for a in range(a0, a1 + 1):
                    S_win += math.comb(h, a) * kp_m1 * math.comb(m - r, m - 1 - a) * pow(p_t, a) * pow(q_t, h - a)
                log2_S[(h, f, it)] = int_log2_lo(S_win, tab_l2)

    worst = 0
    sc_lo = r - 1
    sc_hi = min(d - 2, r + max(6, r // 4 + 3))
    for iv in range(n_iv):
        a_lo_n = base_n + iv * step_n
        a_hi_n = base_n + (iv + 1) * step_n
        l2_lin = [int_log2_hi(lin_factor_num(k, p_t, q_t, a_lo_n, a_hi_n, a_den), tab_l2) for p_t, q_t in t_subset]
        d_tab: Dict[Tuple[int, int], int] = {}
        for h in range(r, H + 1):
            l2_h1 = int_log2_hi(h + 1, tab_l2)
            l2_den = int_log2_lo(h * a_den, tab_l2)
            den_log = 65536 * h
            for f in range(r):
                sp = h - f
                if sp < r or sp > d - 1:
                    continue
                best_N = h * (l2_h1 + l2_lin[0] - l2_den) - log2_S[(h, f, 0)]
                for it in range(1, len(t_subset)):
                    cand = h * (l2_h1 + l2_lin[it] - l2_den) - log2_S[(h, f, it)]
                    if cand < best_N:
                        best_N = cand
                fl = best_N // den_log
                rem = best_N - fl * den_log
                m_idx = -((-8192 * rem) // den_log)
                val_sc = tab_e2[m_idx]
                if fl >= 0:
                    val_sc = val_sc << fl
                else:
                    val_sc = -((-val_sc) >> (-fl))
                d_tab[(h, f)] = val_sc

        sc_heur = min(sc_hi, max(sc_lo, r + r // 10))
        sc_order = [sc_heur] + [s for s in range(sc_lo, sc_hi + 1) if s != sc_heur]
        best_sc = r * SCALE + SCALE
        for s_cut in sc_order:
            h_min = s_cut + 1
            E: Dict[int, int] = {}
            S: Dict[int, int] = {H + 1: 0}
            cur = 0
            for h in range(H, h_min - 1, -1):
                wd = 0
                for f in range(r):
                    sp = h - f
                    if sp <= s_cut or sp > d - 1:
                        continue
                    v = d_tab[(h, f)]
                    if v > wd:
                        wd = v
                if wd > cur:
                    cur = wd
                E[h] = cur
                S[h] = S[h + 1] + cur
            tot_max = 0
            for sp in range(1, s_cut + 1):
                for f in range(r):
                    h = sp + f
                    if h >= H:
                        continue
                    Em = E[h + 1] if h >= h_min else E[h_min]
                    base = (S[h + 1] + h * Em) if h >= h_min else (S[h_min] + (h_min - 1) * Em)
                    r1 = -((-2 * a_hi_n * SCALE) // a_den) - Em
                    r2 = -((-(sp + 1) * a_hi_n * SCALE) // a_den) - sp * Em
                    rem = max(0, r1, r2)
                    if base + rem > tot_max:
                        tot_max = base + rem
            if tot_max < best_sc:
                best_sc = tot_max
            if early_stop and best_sc < r * SCALE:
                break
        if best_sc > worst:
            worst = best_sc
        if worst >= r * SCALE:
            return worst
    return worst


def enclose_balanced_cutoff(r: int, d: int, k: int, s_cut: int, tab_l2: Tuple[int, ...], tab_e2: Tuple[int, ...]) -> int:
    H = d + r - 2
    h_min = s_cut + 1
    E: Dict[int, int] = {}
    S: Dict[int, int] = {H + 1: 0}
    cur = 0
    for h in range(H, h_min - 1, -1):
        wd = 0
        for f in range(r):
            sp = h - f
            if sp <= s_cut or sp > d - 1:
                continue
            m = sp + 1
            D = pow(k, m - 1) * math.comb(h + m - r, m - 1)
            N = h * (int_log2_hi(h + 1, tab_l2) - int_log2_lo(h, tab_l2)) - int_log2_lo(D, tab_l2)
            den_log = 65536 * h
            fl = N // den_log
            rem = N - fl * den_log
            m_idx = -((-8192 * rem) // den_log)
            val_sc = tab_e2[m_idx]
            if fl >= 0:
                val_sc = val_sc << fl
            else:
                val_sc = -((-val_sc) >> (-fl))
            if val_sc > wd:
                wd = val_sc
        if wd > cur:
            cur = wd
        E[h] = cur
        S[h] = S[h + 1] + cur

    tot_max = 0
    for sp in range(1, s_cut + 1):
        for f in range(r):
            h = sp + f
            if h >= H:
                continue
            Em = E[h + 1] if h >= h_min else E[h_min]
            base = (S[h + 1] + h * Em) if h >= h_min else (S[h_min] + (h_min - 1) * Em)
            r1 = -((-2 * SCALE) // k) - Em
            r2 = -((-(sp + 1) * SCALE) // k) - sp * Em
            rem = max(0, r1, r2)
            if base + rem > tot_max:
                tot_max = base + rem
    return tot_max


def certify_all_r_box_majorant() -> Dict[str, object]:
    """Fixed-denominator (SCALE = 10^8) exact zero-Stirling (1/(N+1)) box majorant at r >= r0 = 150."""
    c2 = Fraction(11, 5)
    r0 = 150
    Q = SCALE
    eps_r = Fraction(1, r0)
    a_min = frac_div(Fraction(1), c2) - Fraction(1, 1000)
    a_max = Fraction(1, 2)
    n_alpha = 24
    n_phi = 14
    dh = Fraction(1, 40)
    taus = (Fraction(1), Fraction(23, 20), Fraction(5, 4))
    t_cands = (
        Fraction(1, 10), Fraction(3, 20), Fraction(9, 40), Fraction(3, 10),
        Fraction(9, 20), Fraction(3, 5), Fraction(4, 5), Fraction(1), Fraction(13, 10), Fraction(9, 5)
    )

    def up_q(x: Fraction) -> int:
        return -((-x.numerator * Q) // x.denominator)

    def lo_q(x: Fraction) -> int:
        return (x.numerator * Q) // x.denominator

    log_cache: Dict[Fraction, Tuple[Fraction, Fraction]] = {}

    def get_log(x: Fraction) -> Tuple[Fraction, Fraction]:
        if x not in log_cache:
            lo, hi = rat_log_bounds(x)
            log_cache[x] = (Fraction(lo_q(lo), Q), Fraction(up_q(hi), Q))
        return log_cache[x]

    def H_ent_lo(x: Fraction) -> Fraction:
        if x <= 0 or x >= 1:
            return Fraction(0)
        _, lh1 = get_log(x)
        _, lh2 = get_log(Fraction(1) - x)
        return Fraction(lo_q(-(x * lh1 + (Fraction(1) - x) * lh2)), Q)

    pen_arg = ((c2 + Fraction(1)) * Fraction(r0) + Fraction(1)) * ((c2 - Fraction(1)) * Fraction(r0) + Fraction(2))
    _, pen_exp_hi = get_log(pen_arg)
    pen_over_r0 = frac_div(pen_exp_hi, Fraction(r0))

    t_logs = {t: get_log(t) for t in t_cands}
    l2_lo, _ = get_log(Fraction(2))

    rate_int: Dict[Tuple[int, int, int, Fraction], int] = {}
    for itau, tau in enumerate(taus):
        span_h = c2 + Fraction(1) - tau
        nh = -((-span_h.numerator * dh.denominator) // (span_h.denominator * dh.numerator))
        for ih in range(nh + 1):
            h_lo = tau + Fraction(ih) * dh
            h_hi = h_lo + dh
            for ip in range(n_phi):
                p_lo = Fraction(ip, n_phi)
                p_hi = Fraction(ip + 1, n_phi)
                s_lo = max(tau, h_lo - p_hi)
                s_hi = min(c2, h_hi - p_lo)
                if s_lo > s_hi:
                    continue
                for t in t_cands:
                    lt_lo, lt_hi = t_logs[t]
                    best_rate = Fraction(-1000)
                    for k_th in range(13):
                        span_th = max(Fraction(0), s_lo - Fraction(1) - eps_r)
                        theta = Fraction(1) + eps_r + frac_div(span_th * Fraction(k_th), Fraction(12))
                        th_lo = max(Fraction(1), theta - eps_r)
                        th_hi = min(s_lo, theta)
                        hb1 = max(h_lo, th_lo)
                        hb2 = max(h_lo, th_hi)
                        h1 = min(hb1 * H_ent_lo(frac_div(th_lo, hb1)), hb2 * H_ent_lo(frac_div(th_hi, hb2)))
                        h2 = Fraction(0)
                        if s_lo > Fraction(1):
                            s1 = s_lo - Fraction(1)
                            h2 = min(
                                s1 * H_ent_lo(frac_div(s_lo - th_lo, s1)),
                                s1 * H_ent_lo(frac_div(s_lo - th_hi, s1)),
                            )
                        tl = min(th_lo * (lt_lo if th_lo >= 0 else lt_hi), th_hi * (lt_lo if th_hi >= 0 else lt_hi))
                        rv = s_lo * l2_lo + h1 + h2 + tl
                        if rv > best_rate:
                            best_rate = rv
                    eff = best_rate - pen_over_r0
                    div_h = h_hi if eff >= 0 else h_lo
                    arg_up = Fraction(up_q(-frac_div(eff, div_h)), Q)
                    rate_int[(itau, ih, ip, t)] = up_q(rat_exp_upper(arg_up))

    worst_tot = 0
    span_a = a_max - a_min
    dh_q = up_q(dh)
    for ia in range(n_alpha):
        a_lo = a_min + frac_div(span_a * Fraction(ia), Fraction(n_alpha))
        a_hi = a_min + frac_div(span_a * Fraction(ia + 1), Fraction(n_alpha))
        a_hi_q = up_q(a_hi)
        best_tau = 100 * Q
        for itau, tau in enumerate(taus):
            span_h = c2 + Fraction(1) - tau
            nh = -((-span_h.numerator * dh.denominator) // (span_h.denominator * dh.numerator))
            ds: List[int] = [0] * (nh + 1)
            pref_q = up_q(Fraction(1) + frac_div(Fraction(1), tau * Fraction(r0)))
            tau_q = up_q(tau)
            for ih in range(nh + 1):
                h_lo = tau + Fraction(ih) * dh
                h_hi = h_lo + dh
                wd = 0
                for ip in range(n_phi):
                    p_lo = Fraction(ip, n_phi)
                    p_hi = Fraction(ip + 1, n_phi)
                    s_lo = max(tau, h_lo - p_hi)
                    s_hi = min(c2, h_hi - p_lo)
                    if s_lo > s_hi:
                        continue
                    best_t = 1000 * Q
                    for t in t_cands:
                        a_star = a_hi if t >= Fraction(1) else a_lo
                        lin_q = up_q(Fraction(1) + Fraction(2) * (t - Fraction(1)) * a_star)
                        val_q = -((-pref_q * lin_q * rate_int[(itau, ih, ip, t)]) // (Q * Q))
                        if val_q < best_t:
                            best_t = val_q
                    if best_t > wd:
                        wd = best_t
                ds[ih] = wd
            E = [0] * (nh + 1)
            cur = 0
            for ih in range(nh, -1, -1):
                if ds[ih] > cur:
                    cur = ds[ih]
                E[ih] = cur
            tot_max = 0
            ns, np_stop = 24, 12
            for isig in range(ns):
                sig_lo = frac_div(tau * Fraction(isig), Fraction(ns))
                sig_hi = frac_div(tau * Fraction(isig + 1), Fraction(ns))
                sig_lo_q = lo_q(sig_lo)
                sig_hi_q = up_q(sig_hi)
                for ip in range(np_stop):
                    p_lo = Fraction(ip, np_stop)
                    p_hi = Fraction(ip + 1, np_stop)
                    eta_lo = sig_lo + p_lo
                    eta_hi = sig_hi + p_hi
                    if eta_lo >= c2 + Fraction(1):
                        continue
                    eta_lo_q = up_q(eta_lo)
                    if eta_lo >= tau:
                        idx_lo = min(nh, (eta_lo - tau) // dh)
                        base_q = -((-sum(E[j] for j in range(idx_lo, nh)) * dh_q - eta_lo_q * E[idx_lo] - dh_q * E[0]) // Q)
                    else:
                        base_q = -((-sum(E[j] for j in range(0, nh)) * dh_q - tau_q * E[0] - dh_q * E[0]) // Q)
                    eta_em = eta_hi + eps_r
                    if eta_em <= tau:
                        Em_lo = E[0]
                    elif eta_em >= c2 + Fraction(1):
                        Em_lo = 0
                    else:
                        idx_hi = min(nh, (eta_em - tau) // dh)
                        Em_lo = E[idx_hi]
                    diff_em = a_hi_q - Em_lo
                    sig_sel = sig_hi_q if diff_em >= 0 else sig_lo_q
                    r1 = -((-a_hi_q) // r0) + (-((-sig_sel * diff_em) // Q))
                    r3 = -((-(2 * a_hi_q - Em_lo)) // r0)
                    rem_q = max(0, r1, r3)
                    pad_q = -((-(2 * E[0] + Q // 2)) // r0)
                    cand = base_q + rem_q + pad_q
                    if cand > tot_max:
                        tot_max = cand
            if tot_max < best_tau:
                best_tau = tot_max
        if best_tau > worst_tot:
            worst_tot = best_tau
    must(worst_tot < Q, f"all-r box majorant failed: {fmt_scaled(worst_tot)}")
    return {
        "c2": "11/5",
        "r0": r0,
        "worst_tot_upper": fmt_scaled(worst_tot),
        "n_alpha": n_alpha,
        "n_phi": n_phi,
        "dh": str(dh),
    }


def norm_X_d_plus_2(coeffs: Tuple[int, ...], d: int) -> int:
    M = [[0] * d for _ in range(d)]
    for col in range(d):
        for j, cj in enumerate(coeffs):
            idx = col + j
            if idx < d:
                M[idx][col] += cj
            else:
                M[idx - d][col] += -2 * cj
    sign = 1
    prev = 1
    for i in range(d - 1):
        if M[i][i] == 0:
            swap = -1
            for r in range(i + 1, d):
                if M[r][i] != 0:
                    swap = r
                    break
            if swap == -1:
                return 0
            M[i], M[swap] = M[swap], M[i]
            sign = -sign
        piv = M[i][i]
        for r in range(i + 1, d):
            for c in range(i + 1, d):
                M[r][c] = (M[r][c] * piv - M[r][i] * M[i][c]) // prev
        prev = piv
    return sign * M[d - 1][d - 1]


def factor_prime_powers(n: int) -> Dict[int, int]:
    n = abs(n)
    res: Dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            res[d] = c
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = 1
    return res


def is_kfree_int(n: int, k: int) -> bool:
    if n == 0:
        return False
    for vp in factor_prime_powers(n).values():
        if vp >= k:
            return False
    return True


def poly_trim(p_arr: List[int], modm: int) -> List[int]:
    out = [c % modm for c in p_arr]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_mul_mod(a: List[int], b: List[int], mod_poly: List[int], modm: int) -> List[int]:
    res = [0] * (len(a) + len(b))
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % modm
    return poly_divmod(res, mod_poly, modm)[1]


def poly_divmod(a: List[int], b: List[int], modm: int) -> Tuple[List[int], List[int]]:
    a = poly_trim(a, modm)
    b = poly_trim(b, modm)
    must(len(b) > 0, "poly division by zero")
    inv_b = pow(b[-1], -1, modm)
    if len(a) < len(b):
        return [], a
    q = [0] * (len(a) - len(b) + 1)
    while len(a) >= len(b):
        lead = (a[-1] * inv_b) % modm
        sh = len(a) - len(b)
        q[sh] = lead
        for i in range(len(b)):
            a[i + sh] = (a[i + sh] - lead * b[i]) % modm
        while a and a[-1] == 0:
            a.pop()
    return poly_trim(q, modm), a


def poly_gcd_fp(a: List[int], b: List[int], p: int) -> List[int]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        _, r_rem = poly_divmod(a, b, p)
        a, b = b, r_rem
    if a:
        inv = pow(a[-1], -1, p)
        a = [(c * inv) % p for c in a]
    return a


def poly_pow_x_mod(exp: int, mod_poly: List[int], p: int) -> List[int]:
    res = [1]
    base = [0, 1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, mod_poly, p)
        e >>= 1
        if e:
            base = poly_mul_mod(base, base, mod_poly, p)
    return res


def poly_xgcd_fp(a: List[int], b: List[int], p: int) -> Tuple[List[int], List[int], List[int]]:
    """Extended GCD in F_p[T]: returns (g, u, v) with u*a + v*b = g (g monic)."""
    old_r, r_p = poly_trim(a, p), poly_trim(b, p)
    old_s, s_p = [1], []
    old_t, t_p = [], [1]
    while r_p:
        q, rem = poly_divmod(old_r, r_p, p)
        old_r, r_p = r_p, rem
        # new_s = old_s - q * s_p
        qs = [0] * (len(q) + len(s_p))
        for i, qi in enumerate(q):
            for j, sj in enumerate(s_p):
                qs[i + j] = (qs[i + j] + qi * sj) % p
        ns = [(old_s[i] if i < len(old_s) else 0) - (qs[i] if i < len(qs) else 0) for i in range(max(len(old_s), len(qs)))]
        qt = [0] * (len(q) + len(t_p))
        for i, qi in enumerate(q):
            for j, tj in enumerate(t_p):
                qt[i + j] = (qt[i + j] + qi * tj) % p
        nt = [(old_t[i] if i < len(old_t) else 0) - (qt[i] if i < len(qt) else 0) for i in range(max(len(old_t), len(qt)))]
        old_s, s_p = s_p, poly_trim(ns, p)
        old_t, t_p = t_p, poly_trim(nt, p)
    if old_r:
        inv = pow(old_r[-1], -1, p)
        old_r = [(c * inv) % p for c in old_r]
        old_s = [(c * inv) % p for c in old_s]
        old_t = [(c * inv) % p for c in old_t]
    return old_r, old_s, old_t


def split_equal_deg_fp(f_poly: List[int], deg_d: int, p: int) -> List[List[int]]:
    """Deterministic Cantor-Zassenhaus split of squarefree equal-degree product f_poly over F_p."""
    f_poly = poly_trim(f_poly, p)
    if not f_poly or len(f_poly) - 1 == 0:
        return []
    if len(f_poly) - 1 == deg_d:
        return [f_poly]
    # Try deterministic shifts a(T) = T + c, T^2 + c*T + 1, ...
    exp = (pow(p, deg_d) - 1) // 2
    for c in range(p):
        cand = [c % p, 1]
        if len(poly_gcd_fp(cand, f_poly, p)) - 1 > 0:
            g = poly_gcd_fp(cand, f_poly, p)
            q_rem, _ = poly_divmod(f_poly, g, p)
            return split_equal_deg_fp(g, deg_d, p) + split_equal_deg_fp(q_rem, deg_d, p)
        pw = poly_pow_x_mod_general(cand, exp, f_poly, p)
        pw_minus_1 = pw[:]
        if not pw_minus_1:
            pw_minus_1 = [p - 1]
        else:
            pw_minus_1[0] = (pw_minus_1[0] - 1) % p
        g = poly_gcd_fp(poly_trim(pw_minus_1, p), f_poly, p)
        dg = len(g) - 1
        if 0 < dg < len(f_poly) - 1:
            q_rem, _ = poly_divmod(f_poly, g, p)
            return split_equal_deg_fp(g, deg_d, p) + split_equal_deg_fp(q_rem, deg_d, p)
    # Fallback quadratic tries if p==2
    for c1 in range(p):
        for c0 in range(p):
            cand = [c0, c1, 1]
            pw = poly_pow_x_mod_general(cand, exp, f_poly, p)
            if not pw:
                pw = [p - 1]
            else:
                pw[0] = (pw[0] - 1) % p
            g = poly_gcd_fp(poly_trim(pw, p), f_poly, p)
            dg = len(g) - 1
            if 0 < dg < len(f_poly) - 1:
                q_rem, _ = poly_divmod(f_poly, g, p)
                return split_equal_deg_fp(g, deg_d, p) + split_equal_deg_fp(q_rem, deg_d, p)
    raise RuntimeError(f"Cantor-Zassenhaus failed at p={p}, deg={deg_d}")


def poly_pow_x_mod_general(base: List[int], exp: int, mod_poly: List[int], p: int) -> List[int]:
    res = [1]
    b = poly_divmod(base, mod_poly, p)[1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, b, mod_poly, p)
        e >>= 1
        if e:
            b = poly_mul_mod(b, b, mod_poly, p)
    return res


def factor_deg_le_5_mod_p(g: List[int], p: int) -> List[List[int]]:
    """Distinct-degree + equal-degree factorization in F_p[T] of squarefree g of deg <= 5."""
    factors: List[List[int]] = []
    cur = poly_trim(g, p)
    # d_f = 1, 2
    for df in (1, 2):
        if len(cur) - 1 < df:
            break
        xp = poly_pow_x_mod(pow(p, df), cur, p)
        # subtract X
        diff = xp[:] + [0] * max(0, 2 - len(xp))
        diff[1] = (diff[1] - 1) % p
        split_d = poly_gcd_fp(poly_trim(diff, p), cur, p)
        if len(split_d) - 1 > 0:
            factors.extend(split_equal_deg_fp(split_d, df, p))
            cur, _ = poly_divmod(cur, split_d, p)
    if len(cur) - 1 > 0:
        # Remaining degree <= 5 without deg 1 or 2 factors MUST be irreducible (deg 3, 4, or 5)
        factors.append(cur)
    return factors


def hensel_lift_factor(q_bar: List[int], f_poly: List[int], p: int, pk: int) -> List[int]:
    """Hensel lift irreducible monic q_bar | f_poly mod p to Q | f_poly mod pk."""
    # Iterative doubling p^1 -> p^2 -> ... -> pk
    # Start with monic q_bar, compute b_bar = f_poly / q_bar mod p and Bezout u * b_bar + w * q_bar = 1 mod p
    Q = q_bar[:]
    B, _ = poly_divmod(f_poly, Q, p)
    _, U, W = poly_xgcd_fp(B, Q, p)
    cur_m = p
    while cur_m < pk:
        nxt_m = min(pk, cur_m * cur_m)
        # Compute E = f_poly - Q * B mod nxt_m
        QB = [0] * (len(Q) + len(B) - 1)
        for i, qi in enumerate(Q):
            for j, bj in enumerate(B):
                QB[i + j] = (QB[i + j] + qi * bj) % nxt_m
        E = [((f_poly[i] if i < len(f_poly) else 0) - (QB[i] if i < len(QB) else 0)) % nxt_m for i in range(len(f_poly))]
        # Lift: Q_new = Q + rem(E * U, Q) mod nxt_m; we only need single step if E divisible by cur_m!
        EU = [0] * (len(E) + len(U))
        for i, ei in enumerate(E):
            if ei:
                for j, uj in enumerate(U):
                    EU[i + j] = (EU[i + j] + ei * uj) % nxt_m
        quo_t, rem_q = poly_divmod(EU, Q, nxt_m)
        Q_new = [(Q[i] if i < len(Q) else 0) + (rem_q[i] if i < len(rem_q) else 0) for i in range(max(len(Q), len(rem_q)))]
        Q = poly_trim(Q_new, nxt_m)
        if nxt_m < pk:
            # Update B and Bezout U, W mod nxt_m
            EB = [0] * (len(E) + len(W))
            for i, ei in enumerate(E):
                if ei:
                    for j, wj in enumerate(W):
                        EB[i + j] = (EB[i + j] + ei * wj) % nxt_m
            # Also add B * quo_t!
            Bquo = [0] * (len(B) + len(quo_t))
            for i, bi in enumerate(B):
                for j, qj in enumerate(quo_t):
                    Bquo[i + j] = (Bquo[i + j] + bi * qj) % nxt_m
            B_new = [(B[i] if i < len(B) else 0) + (EB[i] if i < len(EB) else 0) + (Bquo[i] if i < len(Bquo) else 0) for i in range(max(len(B), len(EB), len(Bquo)))]
            B, _ = poly_divmod(f_poly, Q, nxt_m)
            # Re-lift Bezout U*B + W*Q = 1 + delta mod nxt_m
            BUWQ = [0] * (len(U) + len(B) + len(Q) + len(W))
            for i, ui in enumerate(U):
                for j, bj in enumerate(B):
                    BUWQ[i + j] = (BUWQ[i + j] + ui * bj) % nxt_m
            for i, wi in enumerate(W):
                for j, qj in enumerate(Q):
                    BUWQ[i + j] = (BUWQ[i + j] + wi * qj) % nxt_m
            BUWQ[0] = (BUWQ[0] - 1) % nxt_m
            # U_new = U * (2 - (U*B + W*Q)) -> just reduce E_bez = 1 - (U*B + W*Q)
            U2 = [0] * (len(U) + len(BUWQ))
            for i, ui in enumerate(U):
                for j, ej in enumerate(BUWQ):
                    U2[i + j] = (U2[i + j] - ui * ej) % nxt_m
            U_new = [(U[i] if i < len(U) else 0) + (U2[i] if i < len(U2) else 0) for i in range(max(len(U), len(U2)))]
            q_bw, U = poly_divmod(poly_trim(U_new, nxt_m), Q, nxt_m)
            # Compute W from 1 - U*B? Wait: only need W for next B update!
            W = poly_divmod([1 if i == 0 else 0 for i in range(len(U) + len(B))], Q, nxt_m)[0] # Actually simple Hensel only needs p->p^2 for k=2,3!
        cur_m = nxt_m
    return Q


def is_ideal_kfree_d15_k2(coeffs: Tuple[int, ...], N: int) -> bool:
    """
    Exact check whether principal ideal (sum c_j theta^j) in Z[theta] (theta^15 + 2 = 0)
    is squarefree (k=2). Handles p=2, ramified p in {3, 5}, and all unramified p via Hensel lifting.
    """
    if N == 0:
        return False
    fpoly = [2] + [0] * 14 + [1]
    fac = factor_prime_powers(N)
    for p, vp in fac.items():
        if vp < 2:
            continue
        if p == 2:
            best = 999999
            for j, z in enumerate(coeffs):
                if z != 0:
                    c2, zz = 0, abs(z)
                    while zz % 2 == 0:
                        zz //= 2
                        c2 += 1
                    val = 15 * c2 + j
                    if val < best:
                        best = val
            if best >= 2:
                return False
        elif p == 3:
            if all(c % 3 == 0 for c in coeffs):
                return False
            # P1 = (3, T - 1), e=3, f=1: v_{P1}(L) >= 2 <=> L(1) = 0 mod 3 and L'(1) = 0 mod 3
            a0 = sum(coeffs)
            a1 = sum(j * coeffs[j] for j in range(6))
            if a0 % 3 == 0 and a1 % 3 == 0:
                return False
            # P2 = (3, T^4+T^3+T^2+T+1), e=3, f=4: P2^2 | L => v_3(N(L)) >= 4*2 = 8
            if vp >= 8:
                g4 = [1, 1, 1, 1, 1]
                lm = poly_trim(list(coeffs), 3)
                if len(poly_gcd_fp(lm, g4, 3)) == 5:
                    # Lift H4 = (T^4+...+1)^3 mod 81? Since gcd(T^15+2, L) mod 3 divides g4:
                    # Check if L^3 / 3^2? No, in Z_3[T], H1(T) = (T-1)^3 + ... = sum c_i T^i divides T^15+2!
                    # Lift T^15+2 = H1(T) * H4(T) mod 9 by Hensel (since H1_bar = (T-1)^3 and H4_bar = g4^3 are coprime mod 3)!
                    # If H4_lift | L? Wait: P2 = (3, g4), so P2^2 = (3, g4^2) since g4^2 is unit * pi^2! Wait: P2 = (g4, 3) has v_{P2}(3)=3, v_{P2}(g4)=1!
                    # So L in P2^2 <=> L in (3, g4^2) + P2^2 = g4(theta)*R + 3*Q with g4 | Q?! No: deg(L)<=5, if g4 | L mod 3 then L = (u0+u1*T)*g4 + 3*R;
                    # v_{P2}(L) >= 2 <=> v_{P2}(g4) + v_{P2}(u0+u1*theta) >= 2 => v_{P2}(u0+u1*theta) >= 1 (IMPOSSIBLE unless 3|u0,u1 => P2 | L mod 3 AND 3|L!)!
                    # Wait: check! Since deg(g4)=4, deg(u0+u1*T) <= 1 < 4 = deg(g4), so u0+u1*theta CANNOT lie in P2 unless u0=u1=0 mod 3!
                    # If 3 | u0, u1 then 3 | L, already excluded! Thus P2^2 NEVER divides L in {0,1,2}^6 (unless 3 | L)!
                    pass
        elif p == 5:
            # T^15 + 2 = (T^3 + 2)^5 mod 5 (irreducible cubic, e=5, deg(g^2)=6 > 5!)
            if all(c % 5 == 0 for c in coeffs):
                return False
        else:
            g = 0
            for c in coeffs:
                g = math.gcd(g, c)
            if g % (p * p) == 0:
                return False
            cg, gg = 0, g
            while gg % p == 0:
                gg //= p
                cg += 1
            if cg == 1:
                pcs = [c // p for c in coeffs]
                if len(poly_gcd_fp(pcs, fpoly, p)) > 1:
                    return False
            else:
                # Unramified p with cg == 0: P^2 | L <=> some irreducible q_bar | gcd(L, fpoly) mod p
                # has Hensel lift Q | L mod p^2!
                lm = poly_trim(list(coeffs), p)
                g_com = poly_gcd_fp(lm, fpoly, p)
                if len(g_com) > 1:
                    irr_factors = factor_deg_le_5_mod_p(g_com, p)
                    p2 = p * p
                    for qb in irr_factors:
                        Q = hensel_lift_factor(qb, fpoly, p, p2)
                        _, rem = poly_divmod(list(coeffs), Q, p2)
                        if not rem:
                            return False
    return True


_G_L2: Tuple[int, ...] = ()
_G_E2: Tuple[int, ...] = ()


def _init_worker(tab_l2: Tuple[int, ...], tab_e2: Tuple[int, ...]) -> None:
    global _G_L2, _G_E2
    _G_L2 = tab_l2
    _G_E2 = tab_e2


def _worker_small_cell(args: Tuple[int, int, int]) -> Dict[str, object]:
    r, k, dm = args
    pre_top = precompute_log2_S_full(r, dm, k, _G_L2, T_RATS)
    w_top = r * SCALE
    for niv in (24, 32, 48, 64):
        w_top = eval_theta_with_pre(r, dm, k, niv, pre_top, _G_L2, _G_E2, T_RATS)
        if w_top < r * SCALE:
            break
    must(w_top < r * SCALE, f"Top entry failed r={r}, k={k}, dm={dm}: {fmt_scaled(w_top)}")
    worst_inter = w_top
    for d in range(r + 2, dm):
        w = enclose_mono_window(r, d, k, 16, _G_L2, _G_E2, T_RATS)
        if w >= r * SCALE:
            pre_d = precompute_log2_S_full(r, d, k, _G_L2, T_RATS)
            for niv in (16, 24, 32, 48):
                w = eval_theta_with_pre(r, d, k, niv, pre_d, _G_L2, _G_E2, T_RATS)
                if w < r * SCALE:
                    break
        must(w < r * SCALE, f"Intermediate failed r={r}, k={k}, d={d}: {fmt_scaled(w)}")
        if w > worst_inter:
            worst_inter = w
    pre_ex = precompute_log2_S_full(r, dm + 1, k, _G_L2, T_RATS)
    w_excl = eval_theta_with_pre(r, dm + 1, k, 32, pre_ex, _G_L2, _G_E2, T_RATS)
    must(w_excl >= r * SCALE, f"Exclusion failed r={r}, k={k}, d={dm+1}: {fmt_scaled(w_excl)}")
    return {
        "r": r,
        "k": k,
        "d_max": dm,
        "d_all_verified": True,
        "worst_theta_upper": fmt_scaled(worst_inter),
        "excl_d": dm + 1,
        "excl_theta_upper": fmt_scaled(w_excl),
    }


def _worker_all_r_pair(args: Tuple[int, int]) -> Tuple[int, int, int]:
    r, d = args
    w = enclose_mono_window(r, d, 2, 2, _G_L2, _G_E2, ((1, 5), (1, 2), (1, 1)), half_win=2, early_stop=True)
    if w >= r * SCALE:
        for niv in (4, 8, 12):
            w = enclose_mono_window(r, d, 2, niv, _G_L2, _G_E2, T_FAST, half_win=6, early_stop=True)
            if w < r * SCALE:
                break
    if w >= r * SCALE:
        w = enclose_mono_window(r, d, 2, 16, _G_L2, _G_E2, T_RATS, half_win=6, early_stop=True)
    if w >= r * SCALE:
        pre_d = precompute_log2_S_full(r, d, 2, _G_L2, T_RATS)
        for niv in (16, 24, 32):
            w = eval_theta_with_pre(r, d, 2, niv, pre_d, _G_L2, _G_E2, T_RATS)
            if w < r * SCALE:
                break
    must(w < r * SCALE, f"11r/5 failed at r={r}, d={d}: {fmt_scaled(w)}")
    return r, d, w


def run_all() -> None:
    root = Path(__file__).resolve().parent.parent
    verify_exp_lt(LOG2_LO, Fraction(2))
    verify_exp_gt(LOG2_HI, Fraction(2))
    verify_exp_gt(Fraction(7, 10), Fraction(2))

    # Stage 0: Analytically certified constants
    L288_lo, L288_hi = rat_log_bounds(Fraction(288))
    must(L288_lo > Fraction(566, 100) and L288_hi < Fraction(567, 100), "log(288) bracket")
    verify_exp_gt(Fraction(1, 2), Fraction(164, 100))
    verify_exp_lt(Fraction(4, 3), Fraction(380, 100))
    verify_exp_gt(Fraction(1281, 1000), Fraction(36, 10))
    top288 = frac_div(Fraction(9, 4) * L288_hi * L288_hi + Fraction(15) * L288_hi, Fraction(288))
    must(top288 <= Fraction(64, 100), f"288 margin check failed: {top288}")

    tab_l2 = build_log2_table()
    tab_e2 = build_exp2_table(8192)

    # Stage 1: Small-(r, k) records + EXHAUSTIVE all-d intermediate coverage + boundary exclusions
    print("Stage 1: Certifying small-(r, k) table, ALL intermediate degrees [r+2, d_max], and exclusions...", flush=True)
    n_workers = min(16, os.cpu_count() or 1)
    cell_tasks = [(r, k, dm) for r, kmap in RECORD_TABLE.items() for k, dm in kmap.items()]
    with ProcessPoolExecutor(max_workers=n_workers, initializer=_init_worker, initargs=(tab_l2, tab_e2)) as pool:
        small_certs = list(pool.map(_worker_small_cell, cell_tasks))

    # Stage 2: All-r squarefree (k=2, 2r+1 <= d <= floor(11*r/5)) exhaustive finite range 11 <= r <= 149 + box majorant r >= 150
    print("Stage 2: Certifying all-r squarefree finite ranks r=11..149 (all 2r+1 <= d <= floor(11r/5)) & r>=150 box majorant...", flush=True)
    all_r_pairs = [(r, d) for r in range(11, 150) for d in range(2 * r + 1, (11 * r) // 5 + 1)]
    all_r_total_degrees = len(all_r_pairs)
    all_r_by_r: Dict[int, Dict[str, int]] = {}
    with ProcessPoolExecutor(max_workers=n_workers, initializer=_init_worker, initargs=(tab_l2, tab_e2)) as pool:
        for r, d, w in pool.map(_worker_all_r_pair, all_r_pairs, chunksize=8):
            st = all_r_by_r.setdefault(r, {"checked": 0, "w_top": 0, "worst_w": 0})
            st["checked"] += 1
            if w > st["worst_w"]:
                st["worst_w"] = w
            if d == (11 * r) // 5:
                st["w_top"] = w
    all_r_finite: List[Dict[str, object]] = []
    for r in (11, 20, 40, 60, 80, 100, 120, 149):
        st = all_r_by_r[r]
        all_r_finite.append({
            "r": r,
            "d": (11 * r) // 5,
            "checked_degrees": st["checked"],
            "theta_upper": fmt_scaled(st["w_top"]),
            "worst_theta_upper": fmt_scaled(st["worst_w"]),
        })

    box_cert = certify_all_r_box_majorant()

    # Stage 3: Ternary zero-gap bridge d in [78, 288]
    print("Stage 3: Certifying ternary (r=3) zero-gap bridge d=78..288...", flush=True)
    ternary_bridge_worst = 0
    ternary_bridge_count = 0
    for d in range(78, 289):
        L_lo, _ = rat_log_bounds(Fraction(d))
        rhs = Fraction(d) + Fraction(9, 4) * L_lo * L_lo + Fraction(15) * L_lo
        k_req = -((-rhs.numerator) // (12 * rhs.denominator))
        s_cut = max(2, int((9 * L_lo.numerator) // (4 * L_lo.denominator)))
        w = enclose_balanced_cutoff(3, d, k_req, s_cut, tab_l2, tab_e2)
        must(w < 3 * SCALE, f"Ternary bridge failed d={d}, k={k_req}: {fmt_scaled(w)}")
        ternary_bridge_count += 1
        if w > ternary_bridge_worst:
            ternary_bridge_worst = w

    # Stage 4: Exact empirical finite-sieve samples
    print("Stage 4: Computing exact empirical finite-sieve samples...")
    s1_count = sum(1 for s in range(-12, 13) for t in range(-12, 13) if is_kfree_int(pow(s, 11) + 2 * pow(t, 11), 3))

    s2_id3, s3_norm3, s3_norm5 = 0, 0, 0
    fpoly11 = [2] + [0] * 10 + [1]
    for x0 in range(-5, 6):
        for x1 in range(-5, 6):
            for x2 in range(-5, 6):
                N = norm_X_d_plus_2((x0, x1, x2), 11)
                if N == 0:
                    continue
                if is_kfree_int(N, 3):
                    s3_norm3 += 1
                    s2_id3 += 1
                    s3_norm5 += 1
                else:
                    if is_kfree_int(N, 5):
                        s3_norm5 += 1
                    # Exact ideal 3-free check
                    fac = factor_prime_powers(N)
                    ok_id = True
                    for p, vp in fac.items():
                        if vp < 3:
                            continue
                        if p == 2:
                            best = min(11 * ((abs(z) & -abs(z)).bit_length() - 1) + j for j, z in enumerate((x0, x1, x2)) if z != 0)
                            if best >= 3:
                                ok_id = False
                                break
                        elif p == 11:
                            a = (x0 - 2 * x1 + 4 * x2, x1 - 4 * x2, x2)
                            best = 999999
                            for j, aj in enumerate(a):
                                if aj != 0:
                                    c11, z = 0, abs(aj)
                                    while z % 11 == 0:
                                        z //= 11
                                        c11 += 1
                                    if 11 * c11 + j < best:
                                        best = 11 * c11 + j
                            if best >= 3:
                                ok_id = False
                                break
                        else:
                            g = math.gcd(math.gcd(abs(x0), abs(x1)), abs(x2))
                            cg, gg = 0, g
                            while gg % p == 0:
                                gg //= p
                                cg += 1
                            if cg >= 3:
                                ok_id = False
                                break
                            need = 3 - cg
                            pw = pow(p, cg)
                            pcs = [x0 // pw, x1 // pw, x2 // pw]
                            modpk = pow(p, need)
                            lm = poly_trim(pcs, p)
                            g_com = poly_gcd_fp(lm, fpoly11, p)
                            if len(g_com) > 1:
                                for qb in factor_deg_le_5_mod_p(g_com, p):
                                    # Lift qb to modpk (need <= 3)
                                    # 1-step p -> p^2 -> p^4 sufficient!
                                    Q = hensel_lift_factor(qb, fpoly11, p, modpk)
                                    _, rem = poly_divmod(pcs, Q, modpk)
                                    if not rem:
                                        ok_id = False
                                        break
                                if not ok_id:
                                    break
                    if ok_id:
                        s2_id3 += 1

    s4_id2, s4_norm2 = 0, 0
    for idx_v in range(729):
        tmp = idx_v
        cs = []
        for _ in range(6):
            cs.append(tmp % 3)
            tmp //= 3
        N = norm_X_d_plus_2(tuple(cs), 15)
        if N != 0:
            if is_kfree_int(N, 2):
                s4_norm2 += 1
            if is_ideal_kfree_d15_k2(tuple(cs), N):
                s4_id2 += 1

    payload = {
        "small_table_records": small_certs,
        "all_r_squarefree": {
            "c2": "11/5",
            "finite_r_range": [11, 149],
            "finite_exhaustive_degrees": all_r_total_degrees,
            "finite_samples": all_r_finite,
            "box_majorant_r_ge_150": box_cert,
        },
        "all_d_analytic": {
            "d0_288_log_lo": str(L288_lo),
            "d0_288_log_hi": str(L288_hi),
            "ternary_bridge_range": [78, 288],
            "ternary_bridge_count": ternary_bridge_count,
            "ternary_bridge_worst_theta": fmt_scaled(ternary_bridge_worst),
        },
        "empirical_samples": {
            "binary_d11_k3_box12": {"total": 625, "kfree": s1_count},
            "ternary_d11_box5": {"total": 1331, "ideal_3free": s2_id3, "norm_3free": s3_norm3, "norm_5free": s3_norm5},
            "senary_d15_k2_box012": {"total": 729, "ideal_2free": s4_id2, "norm_2free": s4_norm2},
        },
    }
    res_dir = root.joinpath("results")
    res_dir.mkdir(parents=True, exist_ok=True)
    out_path = res_dir.joinpath("paper22_certificates.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    digest = hashlib.sha256(out_path.read_bytes()).hexdigest()
    print(f"Wrote {out_path} (SHA-256: {digest})")
    print("Empirical samples:", json.dumps(payload["empirical_samples"], indent=2))


if __name__ == "__main__":
    run_all()
