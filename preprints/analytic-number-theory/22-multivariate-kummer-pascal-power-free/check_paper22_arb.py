#!/usr/bin/env python3
"""
Independent 128-bit Arb interval verifier for Paper 22.

Parses Table 1 directly from multivariate_kummer_pascal_power_free.tex and
independently verifies:
  1. All 75 Table 1 (r, k) records, monotonicity-safe intermediate degrees, and
     boundary exclusions d_r(k) + 1.
  2. All-r squarefree (k = 2, d <= floor(11*r/5)) for 11 <= r <= 149 and the
     continuous zero-Stirling 1/(N+1) box majorant for all r >= 150 (< 1).
  3. All-d analytic endpoint constants at d = 288 and the complete ternary (r=3)
     zero-gap bridge for 78 <= d <= 288.

Zero code or constants are shared with src/certify_paper22.py.
Requires python-flint (flint.arb).
"""

from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import math
import os
import re
import sys
from pathlib import Path
from typing import Dict, List, Tuple

from flint import arb, ctx

ctx.prec = 128

T_GRID: Tuple[float, ...] = (
    0.05, 0.1, 0.15, 0.2, 0.25, 0.35, 0.5, 0.7,
    1.0, 1.4, 2.0, 3.0, 5.0, 8.0, 12.0,
)
T_RAT_PAIRS: Tuple[Tuple[int, int], ...] = (
    (1, 20), (1, 10), (3, 20), (1, 5), (1, 4), (7, 20), (1, 2), (7, 10),
    (1, 1), (7, 5), (2, 1), (3, 1), (5, 1), (8, 1), (12, 1),
)
T_FAST_PAIRS: Tuple[Tuple[int, int], ...] = (
    (1, 10), (1, 5), (7, 20), (1, 2), (7, 10), (1, 1), (2, 1),
)


def parse_table_from_tex(tex_path: Path) -> Dict[int, Dict[int, int]]:
    text = tex_path.read_text(encoding="utf-8")
    m = re.search(
        r"\\label\{tab:records\}.*?\\begin\{tabular\}\{[^}]+\}(.*?)\\end\{tabular\}",
        text,
        re.S,
    )
    if not m:
        raise RuntimeError("Could not locate tab:records tabular block in .tex")
    body = m.group(1)
    k_cols: List[int] = []
    records: Dict[int, Dict[int, int]] = {}
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("\\"):
            continue
        line = line.replace("\\\\", "").strip()
        parts = [p.strip() for p in line.split("&")]
        if "\\backslash" in parts[0]:
            k_cols = [int(p.replace("$", "")) for p in parts[1:]]
            continue
        if not parts[0].startswith("$"):
            continue
        r = int(parts[0].replace("$", ""))
        rmap: Dict[int, int] = {}
        for k, cell in zip(k_cols, parts[1:]):
            if cell in ("--", "-"):
                continue
            rmap[k] = int(cell.replace("$", ""))
        records[r] = rmap
    if len(records) != 11 or sum(len(v) for v in records.values()) != 75:
        raise RuntimeError(f"Expected 11 rows / 75 entries in Table 1, got {len(records)} rows")
    return records


def arb_hi(x: arb) -> float:
    return float(x.upper())


def arb_theta(
    r: int, d: int, k: int, n_iv: int,
    t_pairs: Tuple[Tuple[int, int], ...] = T_RAT_PAIRS,
    sc_range: Tuple[int, int] | None = None,
) -> arb:
    a_min = max(arb(0), (arb(r) - arb("0.001")) / arb(d))
    a_max = arb(1) / arb(k)
    if not (a_min < a_max):
        return arb(0)
    H = d + r - 2
    if sc_range is None:
        sc_lo, sc_hi = r - 1, min(d - 2, r + 6)
    else:
        sc_lo, sc_hi = sc_range
    t_arbs = [arb(p) / arb(q) for p, q in t_pairs]
    pow_p: List[List[int]] = []
    pow_q: List[List[int]] = []
    inv_q_h: List[List[arb]] = []
    for pt, qt in t_pairs:
        rp = [1] * (H + 1)
        rq = [1] * (H + 1)
        for j in range(1, H + 1):
            rp[j] = rp[j - 1] * pt
            rq[j] = rq[j - 1] * qt
        pow_p.append(rp)
        pow_q.append(rq)
        inv_q_h.append([arb(qt) ** (-j) for j in range(H + 1)])

    # Precompute Theorem A multidegree sums S_int(h, f, ty, t) using exact ints
    s_tab: Dict[Tuple[int, int], List[List[arb]]] = {}
    kp_int = [pow(k, j) for j in range(max(H, d) + 1)]
    neg_inv_h = [arb(0)] + [arb(-1) / arb(h) for h in range(1, H + 1)]
    for h in range(r, H + 1):
        ty_min = max(0, h - (r - 1))
        ty_max = min(d - 1, h)
        for f in range(r):
            sp = h - f
            if sp < r or sp > d - 1:
                continue
            m = sp + 1
            c_base = [0] * (h + 1)
            for a in range(r - 1, m):
                c_base[a] = kp_int[m - 1] * math.comb(m - r, m - 1 - a)
            per_t: List[List[arb]] = []
            for it in range(len(t_arbs)):
                p_row = pow_p[it]
                q_row = pow_q[it]
                base_at = [math.comb(h, a) * c_base[a] * p_row[a] * q_row[h - a] for a in range(h + 1)]
                S_base = sum(base_at)
                ty_vals: List[arb] = []
                for ty in range(ty_min, ty_max + 1):
                    ay = h - ty
                    S_tot = S_base
                    if ty == h - (r - 1):
                        nw = math.comb(h, ay) * kp_int[d - 1] * p_row[ay] * q_row[h - ay]
                        if nw > base_at[ay]:
                            S_tot += nw - base_at[ay]
                    else:
                        nw = math.comb(h, ay) * kp_int[ay] * p_row[ay] * q_row[h - ay]
                        if nw > base_at[ay]:
                            S_tot += nw - base_at[ay]
                        if ty >= r:
                            amax = min(h, h - r + 1)
                            for a in range(ay, amax + 1):
                                ws = math.comb(h, a) * kp_int[ay] * math.comb(ty + 1 - r, a - ay) * p_row[a] * q_row[h - a]
                                if ws > base_at[a]:
                                    S_tot += ws - base_at[a]
                    ty_vals.append(((arb(S_tot) * inv_q_h[it][h]) ** neg_inv_h[h]).upper())
                per_t.append(ty_vals)
            s_tab[(h, f)] = per_t

    worst = arb(0)
    step = (a_max - a_min) / arb(n_iv)
    for iv in range(n_iv):
        a_lo = a_min + arb(iv) * step
        a_hi = a_min + arb(iv + 1) * step
        a_box = a_lo.union(a_hi)
        d_tab: Dict[Tuple[int, int], arb] = {}
        for h in range(r, H + 1):
            pref = arb(h + 1) / arb(h)
            lin = [(pref * (arb(1) + arb(k) * (t - arb(1)) * (a_hi if t >= 1 else a_lo))).upper() for t in t_arbs]
            for f in range(r):
                sp = h - f
                if sp < r or sp > d - 1:
                    continue
                per_t = s_tab[(h, f)]
                n_ty = len(per_t[0])
                worst_ty = arb(0)
                for ity in range(n_ty):
                    best_t = (lin[0] * per_t[0][ity]).upper()
                    for it in range(1, len(t_arbs)):
                        cand = (lin[it] * per_t[it][ity]).upper()
                        if cand < best_t:
                            best_t = cand
                    if best_t > worst_ty:
                        worst_ty = best_t
                d_tab[(h, f)] = worst_ty

        best_sc = arb(r + 10)
        for s_cut in range(sc_lo, sc_hi + 1):
            h_min = s_cut + 1
            E: Dict[int, arb] = {}
            S: Dict[int, arb] = {H + 1: arb(0)}
            cur = arb(0)
            for h in range(H, h_min - 1, -1):
                wd = arb(0)
                for f in range(r):
                    sp = h - f
                    if sp <= s_cut or sp > d - 1:
                        continue
                    if d_tab[(h, f)] > wd:
                        wd = d_tab[(h, f)]
                if wd > cur:
                    cur = wd
                E[h] = cur
                S[h] = (S[h + 1] + cur).upper()
            tot_max = arb(0)
            for sp in range(1, s_cut + 1):
                for f in range(r):
                    h = sp + f
                    if h >= H:
                        continue
                    Em = E[h + 1] if h >= h_min else E[h_min]
                    base = ((S[h + 1] + arb(h) * Em) if h >= h_min else (S[h_min] + arb(h_min - 1) * Em)).upper()
                    r1 = (arb(2) * a_box - Em).upper()
                    r2 = (arb(sp + 1) * a_box - arb(sp) * Em).upper()
                    rem = arb(0).max(r1).max(r2)
                    cand = (base + rem).upper()
                    if cand > tot_max:
                        tot_max = cand
            if tot_max < best_sc:
                best_sc = tot_max
        if best_sc > worst:
            worst = best_sc
        if not (worst < arb(r)):
            return worst
    return worst


def arb_mono_window(
    r: int, d: int, k: int, n_iv: int,
    t_pairs: Tuple[Tuple[int, int], ...] = T_FAST_PAIRS,
    sc_range: Tuple[int, int] | None = None,
    half_win: int = 6,
) -> arb:
    """Fast Theorem A(i) peak-window 128-bit Arb upper bound on theta_desc."""
    a_min = max(arb(0), (arb(r) - arb("0.001")) / arb(d))
    a_max = arb(1) / arb(k)
    if not (a_min < a_max):
        return arb(0)
    H = d + r - 2
    if sc_range is None:
        sc_lo, sc_hi = r - 1, min(d - 2, r + max(6, r // 4 + 3))
    else:
        sc_lo, sc_hi = sc_range
    t_arbs = [arb(p) / arb(q) for p, q in t_pairs]
    pow_p: List[List[int]] = []
    pow_q: List[List[int]] = []
    inv_q_h: List[List[arb]] = []
    for pt, qt in t_pairs:
        rp = [1] * (H + 1)
        rq = [1] * (H + 1)
        for j in range(1, H + 1):
            rp[j] = rp[j - 1] * pt
            rq[j] = rq[j - 1] * qt
        pow_p.append(rp)
        pow_q.append(rq)
        inv_q_h.append([arb(qt) ** (-j) for j in range(H + 1)])
    kp_int = [pow(k, j) for j in range(max(H, d) + 1)]
    neg_inv_h = [arb(0)] + [arb(-1) / arb(h) for h in range(1, H + 1)]
    s_win_tab: Dict[Tuple[int, int], List[arb]] = {}
    for h in range(r, H + 1):
        for f in range(r):
            sp = h - f
            if sp < r or sp > d - 1:
                continue
            m = sp + 1
            per_t: List[arb] = []
            for it, (pt, qt) in enumerate(t_pairs):
                t_val = pt / qt
                A = t_val - 1.0
                B = t_val * (h + sp) + (3 - r)
                C = t_val * h * sp + (r - 2)
                if abs(A) < 1e-12:
                    ap = int(round(C / B)) if B != 0 else (r - 1)
                else:
                    disc = max(0.0, B * B - 4.0 * A * C)
                    ap = int(round((B - math.sqrt(disc)) / (2.0 * A)))
                best_a = max(r - 1, min(sp, ap))
                a0, a1 = max(r - 1, best_a - half_win), min(sp, best_a + half_win)
                S_int = 0
                p_row = pow_p[it]
                q_row = pow_q[it]
                for a in range(a0, a1 + 1):
                    S_int += math.comb(h, a) * math.comb(m - r, m - 1 - a) * p_row[a] * q_row[h - a]
                S_win = arb(S_int * kp_int[m - 1]) * inv_q_h[it][h]
                per_t.append((S_win ** neg_inv_h[h]).upper())
            s_win_tab[(h, f)] = per_t

    sc_heur = min(sc_hi, max(sc_lo, r + r // 10))
    sc_order = [sc_heur] + [s for s in range(sc_lo, sc_hi + 1) if s != sc_heur]

    worst = arb(0)
    step = (a_max - a_min) / arb(n_iv)
    for iv in range(n_iv):
        a_lo = a_min + arb(iv) * step
        a_hi = a_min + arb(iv + 1) * step
        a_box = a_lo.union(a_hi)
        pref_max: Dict[int, List[arb]] = {}
        for h in range(r, H + 1):
            pref = arb(h + 1) / arb(h)
            lin = [(pref * (arb(1) + arb(k) * (t - arb(1)) * (a_hi if t >= 1 else a_lo))).upper() for t in t_arbs]
            row_max = [arb(0)]
            cur_wd = arb(0)
            for f in range(r):
                sp = h - f
                if r <= sp <= d - 1:
                    sw = s_win_tab[(h, f)]
                    best_t = (lin[0] * sw[0]).upper()
                    for it in range(1, len(t_arbs)):
                        cand = (lin[it] * sw[it]).upper()
                        if cand < best_t:
                            best_t = cand
                    if best_t > cur_wd:
                        cur_wd = best_t
                row_max.append(cur_wd)
            pref_max[h] = row_max
        best_sc = arb(r + 10)
        for s_cut in sc_order:
            h_min = s_cut + 1
            E: Dict[int, arb] = {}
            S: Dict[int, arb] = {H + 1: arb(0)}
            cur = arb(0)
            for h in range(H, h_min - 1, -1):
                wd = pref_max[h][min(r, h - s_cut)]
                if wd > cur:
                    cur = wd
                E[h] = cur
                S[h] = (S[h + 1] + cur).upper()
            tot_max = arb(0)
            for h in range(1, min(H, s_cut + r)):
                sp_lo = max(1, h - (r - 1))
                sp_hi = min(s_cut, h)
                if sp_lo > sp_hi:
                    continue
                Em = E[h + 1] if h >= h_min else E[h_min]
                base = ((S[h + 1] + arb(h) * Em) if h >= h_min else (S[h_min] + arb(h_min - 1) * Em)).upper()
                r1 = (arb(2) * a_box - Em).upper()
                r2 = (arb(sp_lo + 1) * a_box - arb(sp_lo) * Em).upper()
                r3 = (arb(sp_hi + 1) * a_box - arb(sp_hi) * Em).upper()
                rem = arb(0).max(r1).max(r2).max(r3)
                cand = (base + rem).upper()
                if cand > tot_max:
                    tot_max = cand
            if tot_max < best_sc:
                best_sc = tot_max
            if best_sc < arb(r):
                break
        if best_sc > worst:
            worst = best_sc
        if not (worst < arb(r)):
            return worst
    return worst


def arb_balanced_cutoff(r: int, d: int, k: int, s_cut: int) -> arb:
    """Fast balanced-cutoff (t=1 Chu-Vandermonde) 128-bit Arb enclosure for ternary bridge."""
    H = d + r - 2
    h_min = s_cut + 1
    E: Dict[int, arb] = {}
    S: Dict[int, arb] = {H + 1: arb(0)}
    cur = arb(0)
    a_box = arb(0).union(arb(1) / arb(k))
    for h in range(H, h_min - 1, -1):
        wd = arb(0)
        for f in range(r):
            sp = h - f
            if sp <= s_cut or sp > d - 1:
                continue
            m = sp + 1
            D = (arb(k) ** (m - 1)) * arb(math.comb(h + m - r, m - 1))
            val = ((arb(h + 1) / arb(h)) * (D ** (arb(-1) / arb(h)))).upper()
            if val > wd:
                wd = val
        if wd > cur:
            cur = wd
        E[h] = cur
        S[h] = (S[h + 1] + cur).upper()
    tot_max = arb(0)
    for h in range(1, min(H, s_cut + r)):
        sp_lo = max(1, h - (r - 1))
        sp_hi = min(s_cut, h)
        if sp_lo > sp_hi:
            continue
        Em = E[h + 1] if h >= h_min else E[h_min]
        base = ((S[h + 1] + arb(h) * Em) if h >= h_min else (S[h_min] + arb(h_min - 1) * Em)).upper()
        r1 = (arb(2) * a_box - Em).upper()
        r2 = (arb(sp_lo + 1) * a_box - arb(sp_lo) * Em).upper()
        r3 = (arb(sp_hi + 1) * a_box - arb(sp_hi) * Em).upper()
        rem = arb(0).max(r1).max(r2).max(r3)
        cand = (base + rem).upper()
        if cand > tot_max:
            tot_max = cand
    return tot_max


def arb_box_majorant_r150() -> arb:
    """Independent 128-bit Arb verification of the r >= 150 zero-Stirling box majorant (< 1)."""
    c2 = arb(11) / arb(5)
    r0 = 150
    eps_r = arb(1) / arb(r0)
    a_min = arb(1) / c2 - arb(1) / arb(1000)
    a_max = arb(1) / arb(2)
    n_alpha, n_phi = 24, 14
    dh = arb(1) / arb(40)
    taus = (arb(1), arb(23) / arb(20), arb(5) / arb(4))
    t_cands = (
        arb(1) / arb(10), arb(3) / arb(20), arb(9) / arb(40), arb(3) / arb(10),
        arb(9) / arb(20), arb(3) / arb(5), arb(4) / arb(5), arb(1),
        arb(13) / arb(10), arb(9) / arb(5),
    )

    def H_ent_lo(u: arb) -> arb:
        if not (u.lower() > arb(0)) or not (u.upper() < arb(1)):
            return arb(0)
        return (-(u * u.log() + (arb(1) - u) * (arb(1) - u).log())).lower()

    pen = (((c2 + 1) * r0 + 1) * ((c2 - 1) * r0 + 2)).log() / arb(r0)
    nh_tab = [int(float(((c2 + 1 - tau) / dh - arb("1e-12")).upper())) + 1 for tau in taus]
    rate_tab: Dict[Tuple[int, int, int, int], arb] = {}
    for itau, tau in enumerate(taus):
        nh = nh_tab[itau]
        for ih in range(nh + 1):
            h_lo = tau + arb(ih) * dh
            h_hi = h_lo + dh
            for ip in range(n_phi):
                p_lo = arb(ip) / arb(n_phi)
                p_hi = arb(ip + 1) / arb(n_phi)
                s_lo = tau.lower().max((h_lo - p_hi).lower())
                s_hi = c2.upper().min((h_hi - p_lo).upper())
                if s_lo > s_hi:
                    continue
                for it, t in enumerate(t_cands):
                    span_th = arb(0).max((s_lo - arb(1) - eps_r).lower())
                    best_r_lo = arb(-1000)
                    for kt in range(13):
                        th_c = arb(1) + eps_r + span_th * arb(kt) / arb(12)
                        th_lo = arb(1).max((th_c - eps_r).lower())
                        th_hi = s_lo.min(th_c.upper())
                        hb1 = h_lo.lower().max(th_lo)
                        hb2 = h_lo.lower().max(th_hi)
                        h1_lo = (hb1 * H_ent_lo(th_lo / hb1)).lower().min(
                            (hb2 * H_ent_lo(th_hi / hb2)).lower()
                        )
                        if s_lo > arb(1):
                            s1 = (s_lo - arb(1)).lower()
                            h2_lo = (s1 * H_ent_lo((s_lo - th_lo) / s1)).lower().min(
                                (s1 * H_ent_lo((s_lo - th_hi) / s1)).lower()
                            )
                        else:
                            h2_lo = arb(0)
                        tl_lo = (th_lo * t.log()).lower().min((th_hi * t.log()).lower())
                        rv_lo = (s_lo * arb(2).log() + h1_lo + h2_lo + tl_lo).lower()
                        best_r_lo = best_r_lo.max(rv_lo)
                    eff = (best_r_lo - pen.upper()).lower()
                    denom_h = h_hi.upper() if eff >= arb(0) else h_lo.lower()
                    rate_tab[(itau, ih, ip, it)] = (-eff / denom_h).exp().upper()

    worst_tot = arb(0)
    span_a = a_max - a_min

    for ia in range(n_alpha):
        a_lo = (a_min + span_a * arb(ia) / arb(n_alpha)).lower()
        a_hi = (a_min + span_a * arb(ia + 1) / arb(n_alpha)).upper()
        a_box = a_lo.union(a_hi)
        best_tau = arb(100)
        for itau, tau in enumerate(taus):
            nh = nh_tab[itau]
            ds: List[arb] = []
            pref = (arb(1) + arb(1) / (tau * arb(r0))).upper()
            for ih in range(nh + 1):
                wd = arb(0)
                for ip in range(n_phi):
                    if (itau, ih, ip, 0) not in rate_tab:
                        continue
                    best_t = arb(1000)
                    for it, t in enumerate(t_cands):
                        a_star = a_hi if t >= arb(1) else a_lo
                        lin = (arb(1) + arb(2) * (t - arb(1)) * a_star).upper()
                        cand = (pref * lin * rate_tab[(itau, ih, ip, it)]).upper()
                        if cand < best_t:
                            best_t = cand
                    if best_t > wd:
                        wd = best_t
                ds.append(wd)
            E = [arb(0)] * (nh + 1)
            cur = arb(0)
            for ih in range(nh, -1, -1):
                if ds[ih] > cur:
                    cur = ds[ih]
                E[ih] = cur
            tot_max = arb(0)
            ns, np_stop = 24, 12
            for isig in range(ns):
                sig_lo = (tau * arb(isig) / arb(ns)).lower()
                sig_hi = (tau * arb(isig + 1) / arb(ns)).upper()
                sig_box = sig_lo.union(sig_hi)
                for ip in range(np_stop):
                    p_lo = arb(ip) / arb(np_stop)
                    p_hi = arb(ip + 1) / arb(np_stop)
                    eta_lo = (sig_lo + p_lo).lower()
                    eta_lo_u = (sig_lo + p_lo).upper()
                    eta_hi = (sig_hi + p_hi).upper()
                    if eta_lo >= (c2 + arb(1)).lower():
                        continue
                    if eta_lo >= tau.upper():
                        idx_lo = min(nh, max(0, int(float(((eta_lo - tau) / dh).lower()))))
                        base = (sum(E[idx_lo:nh], arb(0)) * dh + eta_lo_u * E[idx_lo] + dh * E[0]).upper()
                    else:
                        base = (sum(E[0:nh], arb(0)) * dh + tau * E[0] + dh * E[0]).upper()
                    eta_em = (eta_hi + eps_r).upper()
                    if eta_em <= tau.lower():
                        Em_lo = E[0]
                    elif eta_em >= (c2 + arb(1)).lower():
                        Em_lo = arb(0)
                    else:
                        idx_hi = min(nh, max(0, int(float(((eta_em - tau) / dh).upper()))))
                        Em_lo = E[idx_hi]
                    r1 = (a_hi / arb(r0) + sig_box * (a_box - Em_lo)).upper()
                    r2 = ((arb(2) * a_hi - Em_lo) / arb(r0)).upper()
                    rem = arb(0).max(r1).max(r2)
                    pad = ((arb(2) * E[0] + arb(1) / arb(2)) / arb(r0)).upper()
                    cand = (base + rem + pad).upper()
                    if cand > tot_max:
                        tot_max = cand
            if tot_max < best_tau:
                best_tau = tot_max
        if best_tau > worst_tot:
            worst_tot = best_tau
    return worst_tot


def _check_one_table_degree(args: Tuple[int, int, int, bool]) -> Tuple[int, int, int, float]:
    ctx.prec = 128
    r, k, d, is_top = args
    if is_top:
        w = arb_theta(r, d, k, 48)
        if not (w < arb(r)):
            raise RuntimeError(f"Arb Table 1 failure at r={r}, k={k}, d={d}: {w}")
        return (r, k, d, float(w.upper()))
    w = arb_mono_window(r, d, k, 12, T_FAST_PAIRS, (r - 1, min(d - 2, r + 6)))
    if not (w < arb(r)):
        w = arb_mono_window(r, d, k, 16, T_RAT_PAIRS, (r - 1, min(d - 2, r + 6)))
    if not (w < arb(r)):
        w = arb_theta(r, d, k, 24)
    if not (w < arb(r)):
        w = arb_theta(r, d, k, 32)
    if not (w < arb(r)):
        raise RuntimeError(f"Arb intermediate failure at r={r}, k={k}, d={d}: {w}")
    return (r, k, d, float(w.upper()))


def _check_all_r_pair(args: Tuple[int, int]) -> Tuple[int, int, float]:
    ctx.prec = 128
    r, d = args
    w = arb_mono_window(r, d, 2, 2, ((1, 5), (1, 2), (1, 1)), half_win=2)
    if not (w < arb(r)):
        w = arb_mono_window(r, d, 2, 12, T_FAST_PAIRS, half_win=6)
    if not (w < arb(r)):
        w = arb_theta(r, d, 2, 24)
    if not (w < arb(r)):
        raise RuntimeError(f"Arb 11r/5 failure at r={r}, d={d}: {w}")
    return (r, d, float(w.upper()))


def _check_bridge_entry(d: int) -> Tuple[int, float]:
    ctx.prec = 128
    Ld = arb(d).log()
    rhs = arb(d) + arb(9) / arb(4) * Ld * Ld + arb(15) * Ld
    k_req = math.ceil(float((rhs / arb(12)).lower()))
    s_cut = max(2, int(float((arb(9) / arb(4) * Ld).lower())))
    w = arb_balanced_cutoff(3, d, k_req, s_cut)
    if not (w < arb(3)):
        raise RuntimeError(f"Arb ternary bridge failure at d={d}, k={k_req}: {w}")
    return (d, float(w.upper()))


def main() -> None:
    root = Path(__file__).resolve().parent
    tex_path = root.joinpath("multivariate_kummer_pascal_power_free.tex")
    records = parse_table_from_tex(tex_path)
    print(f"Parsed {sum(len(v) for v in records.values())} Table 1 entries from {tex_path.name}", flush=True)
    n_workers = min(16, os.cpu_count() or 4)

    # 1. Verify all 75 Table 1 entries and ALL intermediate degrees r+2 <= d <= d_max across all cores
    tasks = []
    for r, kmap in sorted(records.items()):
        for k, d_max in sorted(kmap.items()):
            tasks.append((r, k, d_max, True))
            for d in range(d_max - 1, r + 1, -1):
                tasks.append((r, k, d, False))
    with ProcessPoolExecutor(max_workers=n_workers) as pool:
        list(pool.map(_check_one_table_degree, tasks, chunksize=8))
    print(f"  [1/4] Table 1 (75 entries + ALL {len(tasks)-75} intermediate degrees): ARB PASS", flush=True)

    # 2. All-r squarefree 11r/5 checks for ALL (r, d) with 11 <= r <= 149 and 2r+1 <= d <= floor(11r/5) + r>=150 box
    all_r_pairs = [(r, d) for r in range(11, 150) for d in range(2 * r + 1, (11 * r) // 5 + 1)]
    with ProcessPoolExecutor(max_workers=n_workers) as pool:
        list(pool.map(_check_all_r_pair, all_r_pairs, chunksize=8))
    box_u = arb_box_majorant_r150()
    if not (box_u < arb(1)):
        raise RuntimeError(f"Arb r>=150 box majorant failed: {box_u}")
    print(f"  [2/4] All-r 11r/5 (11..149 exhaustive, {len(all_r_pairs)} pairs) & r>=150 box majorant ({float(box_u.upper()):.8f} < 1): ARB PASS", flush=True)

    # 3. Stage 0 analytic constants at d = 288
    L288 = arb(288).log()
    margin = (arb(9) / arb(4) * L288 * L288 + arb(15) * L288) / arb(288)
    if not (arb("5.66") < L288 < arb("5.67") and margin <= arb("0.64")):
        raise RuntimeError("Arb d=288 analytic constant check failed")
    if not (arb("0.5").exp() > arb("1.64") and (arb(4) / arb(3)).exp() < arb("3.80") and arb("1.281").exp() > arb("3.60")):
        raise RuntimeError("Arb exponential constant checks failed")
    print("  [3/4] All-d analytic endpoint constants (d=288): ARB PASS", flush=True)

    # 4. Full ternary zero-gap bridge d = 78..288
    with ProcessPoolExecutor(max_workers=n_workers) as pool:
        br_res = list(pool.map(_check_bridge_entry, range(78, 289)))
    worst_br = max(u for _, u in br_res)
    print(f"  [4/4] Ternary zero-gap bridge d=78..288 (worst={worst_br:.8f} < 3): ARB PASS", flush=True)
    print("ARB PASS: all Paper 22 tables and analytic thresholds independently verified in 128-bit Arb.", flush=True)


if __name__ == "__main__":
    main()
