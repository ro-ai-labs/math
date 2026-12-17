#!/usr/bin/env python3
"""
EXACT P_3-EQUIVARIANT RYSHKOV MORSE 4-CELL DENOMINATOR REDUCTION FOR tau_3!!

Eliminates ALL 1/9 (v_3 = 2) poles from the 16 bad (oidx, r0) orbits of sl4_tau3_G0dbl_p3.pkl
so that max_v3(tau_0, tau_1, tau_2, tau_3) = (1, 1, 1, 1) EVERYWHERE!

Theorem:
  For every bad orbit (oidx, r0) with max_v3(F_0) = 2:
    1. H_{r0} has v_3(|H_{r0}|) = 1, and its order-3 generator sigma satisfies sc(sigma) = +1
       and acts FREELY on supp(C_m3), where C_m3 = (9 * F_0) mod 3 in C_3(W_4, F_3).
    2. Because both W_4 and W_4^{P_3} are contractible, the free F_3[P_3]-complex
       Q_* = C_*(W_4, F_3) / C_*(W_4^{P_3}, F_3) is acyclic, hence H_3((1+sigma+sigma^2) Q_*) = 0.
    3. A sigma-invariant positive-definite Morse functional M_sigma = M + sigma M sigma^T + sigma^2 M (sigma^2)^T
       constructs an integer 4-chain X with partial_4((1+sigma+sigma^2) X) == C_m3 (mod 3).
    4. Setting B_tilde = (3 / |H_{r0}|) * sum_{(h, sc) in H_{r0}} sc * (h * X) gives an exact
       H_{r0}-equivariant 4-chain with prime-to-3 denominator and partial_4(B_tilde) == 9 * F_0 (mod 3).
    5. Replacing F_new = F_0 - (1/9) * partial_4(B_tilde) preserves partial_3(F_new) == partial_3(F_0)
       and H_{r0}-equivariance IDENTICALLY over Q, while reducing max_v3 from 2 to 1!
"""
import heapq
import os
import pickle
import sys
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np

CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import sl4_w4_engine as w4
import sl4_ryshkov_morse as rm
from sl4_build_tau3_p3 import hecke_action_U3dbl_tilde, v3_of_frac, v3_int, R

CACHE_MORSE_K3 = os.path.join(CACHE_DIR, "w4_morse_k3.pkl")
CACHE_TAU3_OLD = os.path.join(CACHE_DIR, "sl4_tau3_G0dbl_p3.pkl")
CACHE_TAU3_V1  = os.path.join(CACHE_DIR, "sl4_tau3_G0dbl_p3_v1.pkl")

I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
NEG_I4 = ((-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1))


def build_or_load_morse_k3():
    if os.path.exists(CACHE_MORSE_K3):
        with open(CACHE_MORSE_K3, "rb") as f:
            return pickle.load(f)
    t0 = time.time()
    print("Precomputing exact W_4 4-cell Morse star tables for A_4 and D_4...", flush=True)

    # Sanity check partial_3 o partial_4 == 0 on all 4-cell orbit reps!
    for oi4 in range(len(w4.ORBITS[4])):
        rep4 = w4.ORBITS[4][oi4]['key']
        b4 = w4.partial_W(4, {rep4: Fraction(1)})
        b34 = w4.partial_W(3, b4)
        assert b34 == {}, f"partial_3 o partial_4 != 0 on oi4={oi4}!"
    print("  Verified partial_3 o partial_4 == 0 on all 4-cell orbit reps!", flush=True)

    stars_k3 = {}
    for j0 in (0, 1):
        auts0 = w4.ORBITS[0][j0]['sl_auts']
        # Build exact incident_bdys[(j0, 4)] using Stab(j0) propagation!
        seen = {}
        for ck in w4.INCIDENT_CELLS[(j0, 4)]:
            if ck in seen:
                continue
            oi, g, sgn = w4.canon_rep(4, ck)
            bdy0 = []
            for _, _, _, img_sub, c_sub in w4.BDY[(4, oi)]:
                sk, s_sub = w4.act_cell(3, g, img_sub)
                bdy0.append((sk, sgn * c_sub * s_sub))
            for s in auts0:
                img_c, sc = w4.act_cell(4, s, ck)
                if img_c not in seen:
                    b_s = []
                    for sk, c_s in bdy0:
                        sk2, ss2 = w4.act_cell(3, s, sk)
                        b_s.append((sk2, sc * c_s * ss2))
                    seen[img_c] = b_s

        v_list = []
        v_idx = {}
        def reg_v(vr):
            if vr not in v_idx:
                voi, vg, _ = w4.canon_rep(0, vr)
                vgi = np.array(w4.mat_inv_sl4(vg), dtype=np.int64)
                Qv = vgi.T @ rm.Q_REPS[voi] @ vgi
                v_idx[vr] = len(v_list)
                v_list.append((vr, voi, vg, Qv))
            return v_idx[vr]

        self_idx = reg_v(w4.ORBITS[0][j0]['key'])
        cells = []
        verts3_local = {}
        for c_rep in w4.INCIDENT_CELLS[(j0, 4)]:
            bdy_rep = seen[c_rep]
            other_ids = set()
            b_v = []
            for sk_rep, c_sub in bdy_rep:
                vs = verts3_local.get(sk_rep)
                if vs is None:
                    vs = tuple(w4.verts_of_cell(3, sk_rep))
                    verts3_local[sk_rep] = vs
                v_ids = tuple(reg_v(vr) for vr in vs)
                for vid in v_ids:
                    if vid != self_idx:
                        other_ids.add(vid)
                b_v.append((sk_rep, c_sub, v_ids))
            cells.append((c_rep, tuple(sorted(other_ids)), b_v))

        Q_flat = np.array([Qv.ravel() for (_, _, _, Qv) in v_list], dtype=np.float64)
        Q_int = [Qv for (_, _, _, Qv) in v_list]
        stars_k3[j0] = {
            'self_idx': self_idx,
            'v_list': [(vr, voi, vg) for (vr, voi, vg, _) in v_list],
            'Q_flat': Q_flat,
            'Q_int': Q_int,
            'cells': cells,
        }
        print(f"  0-cell j0={j0}: {len(cells)} incident 4-cells, {len(v_list)} star vertices", flush=True)

    os.makedirs(os.path.dirname(CACHE_MORSE_K3), exist_ok=True)
    tmp_mk3 = CACHE_MORSE_K3 + ".tmp"
    with open(tmp_mk3, "wb") as f:
        pickle.dump(stars_k3, f)
    os.replace(tmp_mk3, CACHE_MORSE_K3)
    print(f"Saved {CACHE_MORSE_K3} in {time.time()-t0:.2f}s!", flush=True)
    return stars_k3


def solve_sparse_f3(cols_list, rhs_dict):
    """Exact sparse solver over F_3 (with exact degree-1 leaf peeling!).
    cols_list: list of [(row_key, val_mod3), ...]
    rhs_dict:  dict {row_key: val_mod3 in {1, 2}}
    Returns dict {col_idx: coeff in {1, 2}} or None if unsolvable.
    """
    rhs_keys = {rk for rk, v in rhs_dict.items() if (v % 3) != 0}
    if not rhs_keys:
        return {}
    row_to_cols = defaultdict(set)
    clean_cols = []
    for j, col in enumerate(cols_list):
        c_dict = {}
        for rk, val in col:
            vm = val % 3
            if vm:
                c_dict[rk] = (c_dict.get(rk, 0) + vm) % 3
        c_items = [(rk, v) for rk, v in c_dict.items() if v]
        clean_cols.append(c_items)
        for rk, _ in c_items:
            row_to_cols[rk].add(j)

    dead_cols = set()
    q = sorted(rk for rk, cs in row_to_cols.items() if len(cs) == 1 and rk not in rhs_keys)
    while q:
        rk = q.pop()
        cs = row_to_cols[rk]
        if len(cs) != 1 or rk in rhs_keys:
            continue
        j = min(cs)
        if j in dead_cols:
            continue
        dead_cols.add(j)
        for rk2, _ in clean_cols[j]:
            row_to_cols[rk2].discard(j)
            if len(row_to_cols[rk2]) == 1 and rk2 not in rhs_keys:
                q.append(rk2)

    for rk in rhs_keys:
        if not row_to_cols.get(rk):
            return None

    active_idx = [j for j in range(len(clean_cols)) if j not in dead_cols]
    # Incremental Gaussian elimination over F_3 tracking exact column combinations!
    # basis[piv_row] = (vec_dict {row: val in 1,2}, combo_dict {col_j: coeff in 1,2})
    basis = {}
    b_rem = {rk: v % 3 for rk, v in rhs_dict.items() if (v % 3) != 0}
    b_combo = {}

    for j in active_idx:
        if not b_rem:
            break
        v = {rk: val for rk, val in clean_cols[j]}
        c = {j: 1}
        while v:
            hit = None
            for rk in sorted(v.keys()):
                if rk in basis:
                    hit = rk
                    break
            if hit is None:
                break
            fac = v.pop(hit)
            bv, bc = basis[hit]
            for r2, val2 in bv.items():
                if r2 == hit:
                    continue
                nv = (v.get(r2, 0) - fac * val2) % 3
                if nv:
                    v[r2] = nv
                elif r2 in v:
                    del v[r2]
            for cj, cval in bc.items():
                nc = (c.get(cj, 0) - fac * cval) % 3
                if nc:
                    c[cj] = nc
                elif cj in c:
                    del c[cj]
        if not v:
            continue
        piv = min(v.keys())
        inv = v[piv]  # in F_3, inv(1)=1, inv(2)=2!
        if inv == 2:
            v = {r: (2 * val) % 3 for r, val in v.items()}
            c = {cj: (2 * val) % 3 for cj, val in c.items()}
        basis[piv] = (v, c)
        if piv in b_rem:
            fac = b_rem.pop(piv)
            for r2, val2 in v.items():
                if r2 == piv:
                    continue
                nv = (b_rem.get(r2, 0) - fac * val2) % 3
                if nv:
                    b_rem[r2] = nv
                elif r2 in b_rem:
                    del b_rem[r2]
            for cj, cval in c.items():
                nc = (b_combo.get(cj, 0) + fac * cval) % 3
                if nc:
                    b_combo[cj] = nc
                elif cj in b_combo:
                    del b_combo[cj]

    if b_rem:
        return None
    return {cj: val for cj, val in b_combo.items() if val}


def partial_mod3(k, chain_f3):
    out = defaultdict(int)
    for ck, coef in chain_f3.items():
        if not coef:
            continue
        for sk, sc in w4.cell_bdy(k, ck):
            out[sk] = (out[sk] + coef * sc) % 3
    return {kk: vv for kk, vv in out.items() if vv != 0}


def act_chain_f3(k, g, chain_f3):
    out = defaultdict(int)
    for ck, coef in chain_f3.items():
        if not coef:
            continue
        ik, s = w4.act_cell(k, g, ck)
        out[ik] = (out[ik] + coef * s) % 3
    return {kk: vv for kk, vv in out.items() if vv != 0}


def fill_3_cycle_P3_mod3(C_m3, sigma, stars_k3, M_raw_override=None, verbose=True, max_steps=15000, depth=0):
    """Sigma-equivariant Ryshkov convex Morse contraction over F_3!!
    Finds an F_3 4-chain X such that partial_4((1 + sigma + sigma^2) X) == C_m3 (mod 3)!
    """
    sigma2 = w4.mat_mul(sigma, sigma)
    assert w4.mat_mul(sigma2, sigma) == I4, "sigma^3 must equal +I_4!"

    cur = {ck: v % 3 for ck, v in C_m3.items() if (v % 3) != 0}
    if not cur:
        return {}, 0
    if depth == 0:
        assert partial_mod3(3, cur) == {}, "C_m3 is not an F_3 3-cycle!"
        assert act_chain_f3(3, sigma, cur) == cur, "C_m3 is not sigma-invariant!"

    # Build exact sigma-invariant positive-definite symmetric integer matrix M_int:
    # M_int = M_raw + sigma @ M_raw @ sigma^T + sigma^2 @ M_raw @ (sigma^2)^T
    sig_np = np.array(sigma, dtype=np.int64)
    sig2_np = np.array(sigma2, dtype=np.int64)

    init_verts = set()
    for ck in cur:
        init_verts.update(rm.fast_verts(3, ck))

    if M_raw_override is None:
        M_f = np.zeros((4, 4), dtype=np.float64)
        for vk in init_verts:
            oi_v, g_v, _ = w4.canon_rep(0, vk)
            gv = np.array(g_v, dtype=np.float64)
            Qinv = gv @ rm.Q_REPS_INV_NORM[oi_v] @ gv.T
            M_f += Qinv / (np.max(np.abs(Qinv)) + 1e-30)
        M_f /= max(1, len(init_verts))
        pert = np.array([
            [1.0,    0.0013, 0.0029, 0.0053],
            [0.0013, 1.0007, 0.0017, 0.0031],
            [0.0029, 0.0017, 1.0019, 0.0041],
            [0.0053, 0.0031, 0.0041, 1.0023],
        ], dtype=np.float64)
        M_f = M_f + 1e-3 * np.trace(M_f) * pert
    else:
        M_f = M_raw_override.astype(np.float64)

    scale = 1e6 / np.max(np.abs(M_f))
    M_r = np.rint(M_f * scale).astype(np.int64)
    M_r = (M_r + M_r.T)  # exact symmetric int
    M_int_np = M_r + sig_np @ M_r @ sig_np.T + sig2_np @ M_r @ sig2_np.T
    assert np.array_equal(sig_np @ M_int_np @ sig_np.T, M_int_np), "M_int not sigma-invariant!"
    M_fl = M_int_np.astype(np.float64)
    assert np.all(np.linalg.eigvalsh(M_fl) > 0), "M_int not positive definite!"
    M_int = [[int(M_int_np[i, j]) for j in range(4)] for i in range(4)]

    # Orbit caches for vertices!
    v_orb_cache = {}
    def get_v_orb(vk):
        hit = v_orb_cache.get(vk)
        if hit is not None:
            return hit
        v1, _ = w4.act_cell(0, sigma, vk)
        if v1 == vk:
            res = (vk, (vk,))
            v_orb_cache[vk] = res
            return res
        v2, _ = w4.act_cell(0, sigma2, vk)
        okey = min(vk, v1, v2)
        orb = (vk, v1, v2)
        res = (okey, orb)
        v_orb_cache[vk] = res
        v_orb_cache[v1] = res
        v_orb_cache[v2] = res
        return res

    h_cache = {}
    def h_exact(vk):
        hv = h_cache.get(vk)
        if hv is not None:
            return hv
        okey, orb = get_v_orb(vk)
        if okey in h_cache:
            hv = h_cache[okey]
            for u in orb:
                h_cache[u] = hv
            return hv
        Qv = rm.get_Qv(okey)
        hv = sum(int(Qv[i, j]) * M_int[i][j] for i in range(4) for j in range(4))
        for u in orb:
            h_cache[u] = hv
        return hv

    # Verify exact sigma-invariance of h_exact on a sample vertex!
    if init_verts:
        sv0 = min(init_verts)
        sv1, _ = w4.act_cell(0, sigma, sv0)
        Q0 = rm.get_Qv(sv0)
        Q1 = rm.get_Qv(sv1)
        h0 = sum(int(Q0[i, j]) * M_int[i][j] for i in range(4) for j in range(4))
        h1 = sum(int(Q1[i, j]) * M_int[i][j] for i in range(4) for j in range(4))
        assert h0 == h1, f"Height not sigma-invariant: {h0} vs {h1}!"

    X_fill = defaultdict(int)
    v_to_cells = defaultdict(set)  # indexed by canon orbit key `okey`!
    pq = []
    for ck in cur:
        seen_o = set()
        for vk in rm.fast_verts(3, ck):
            okey, _ = get_v_orb(vk)
            if okey not in seen_o:
                seen_o.add(okey)
                if not v_to_cells[okey]:
                    heapq.heappush(pq, (-h_exact(okey), okey))
                v_to_cells[okey].add(ck)

    steps = 0
    while cur:
        okey_max = None
        while pq:
            neg_h, ok = heapq.heappop(pq)
            if v_to_cells[ok]:
                okey_max = ok
                h_max_int = -neg_h
                break
        if okey_max is None:
            break
        steps += 1
        if steps > max_steps:
            raise RuntimeError(f"fill_3_cycle_P3_mod3 exceeded {max_steps} steps (|cur|={len(cur)})")
        if verbose and (steps % 200 == 0 or steps == 1):
            print(f"      P3-morse step {steps:4d}: |cur|={len(cur):5d}, |X|={len(X_fill):5d}, h_max={h_max_int}", flush=True)

        h_max = (h_max_int, okey_max)
        _, orb_max = get_v_orb(okey_max)
        v_max = okey_max  # canonical representative of O_max
        is_fixed_v = (len(orb_max) == 1)

        # Target = ALL 3-cells in cur touching v_max!
        # Wait: check that matching cells touching v_max ALSO matches cells touching orb_max!
        # Because both cur and B(c_4) = (1+sigma+sigma^2) partial_4(c_4) are sigma-invariant,
        # for any 3-cell ck touching orb_max, at least one of {ck, sigma(ck), sigma^2(ck)} touches v_max,
        # and its coefficient in cur (resp. B(c_4)) is IDENTICAL (up to orientation sign s)!
        # So solving on ALL 3-cells touching O_max is equivalent to solving on ALL 3-cells touching v_max!
        # Wait: let's match on ALL 3-cells touching v_max (smaller system, 100% equivalent!).
        target_all_orb = v_to_cells[okey_max]
        target = {}
        for ck in target_all_orb:
            if v_max in rm.fast_verts(3, ck):
                target[ck] = cur[ck]
        assert target, "No 3-cell in cur touches v_max despite okey_max in v_to_cells!"

        oi, g, _ = w4.canon_rep(0, v_max)
        star = stars_k3[oi]
        gi_tup = w4.mat_inv_sl4(g)
        gi_fl = np.array(gi_tup, dtype=np.float64)
        Mg_flat = (gi_fl @ M_fl @ gi_fl.T).ravel()
        h_all_fl = star['Q_flat'] @ Mg_flat
        h_self_fl = h_all_fl[star['self_idx']]
        tol = 1e-6 * max(1.0, abs(h_self_fl))

        n_v = len(star['v_list'])
        v_ok = [False] * n_v
        v_ok[star['self_idx']] = True
        Mg_int = None
        v_img_cache = {star['self_idx']: v_max}

        def get_v_img(vid):
            vi = v_img_cache.get(vid)
            if vi is None:
                vr, voi, vg = star['v_list'][vid]
                vi, _ = w4.act_cell(0, g, vr)
                v_img_cache[vid] = vi
                if (0, vi) not in w4._CANON_CACHE:
                    w4.cache_canon_rep(0, vi, voi, w4.mat_mul(g, vg), 1)
            return vi

        for vid in range(n_v):
            if vid == star['self_idx']:
                continue
            hf = h_all_fl[vid]
            if hf < h_self_fl - tol:
                v_ok[vid] = True
            elif hf <= h_self_fl + tol:
                if Mg_int is None:
                    T_m = [[sum(gi_tup[i][a] * M_int[a][j] for a in range(4)) for j in range(4)] for i in range(4)]
                    Mg_int = [[sum(T_m[i][a] * gi_tup[j][a] for a in range(4)) for j in range(4)] for i in range(4)]
                Qv = star['Q_int'][vid]
                hv = sum(int(Qv[i, j]) * Mg_int[i][j] for i in range(4) for j in range(4))
                vi = get_v_img(vid)
                ok_i, orb_i = get_v_orb(vi)
                for u in orb_i:
                    h_cache[u] = hv
                # Min-heap pops (-h, ok) smallest first => (-hv, ok_i) >= (-h_max_int, okey_max) means LOWER-OR-EQUAL!
                v_ok[vid] = (hv < h_max_int) or (hv == h_max_int and ok_i >= okey_max)

        # Enumerate all lower-star 4-cells at v_max, deduplicated by P_3-orbit!
        seen_c4_orbs = set()
        cands = []
        cols = []
        cand_scores = []

        for c_rep, other_ids, b_v in star['cells']:
            if not all(v_ok[vid] for vid in other_ids):
                continue
            c4, sc4 = w4.act_cell(4, g, c_rep)
            c4_1, _ = w4.act_cell(4, sigma, c4)
            if c4_1 == c4:
                continue  # sigma-fixed 4-cell has (1+sigma+sigma^2) partial_4 == 0 (mod 3)!
            c4_2, _ = w4.act_cell(4, sigma2, c4)
            c4_okey = min(c4, c4_1, c4_2)
            if c4_okey in seen_c4_orbs:
                continue
            seen_c4_orbs.add(c4_okey)

            # Build exact bdy(c4) AND symmetrized B(c4) = (1 + sigma + sigma^2) bdy(c4) mod 3!
            b_sym = defaultdict(int)
            for sk_rep, c_sub, v_ids in b_v:
                sk, s_sub = w4.act_cell(3, g, sk_rep)
                v_imgs = tuple(sorted(get_v_img(vid) for vid in v_ids))
                rm._VERTS_CACHE[(3, sk)] = v_imgs
                sv = (sc4 * c_sub * s_sub) % 3
                if not sv:
                    continue
                b_sym[sk] = (b_sym[sk] + sv) % 3
                sk1, s1 = w4.act_cell(3, sigma, sk)
                b_sym[sk1] = (b_sym[sk1] + sv * s1) % 3
                sk2, s2 = w4.act_cell(3, sigma2, sk)
                b_sym[sk2] = (b_sym[sk2] + sv * s2) % 3
                if (3, sk1) not in rm._VERTS_CACHE:
                    rm._VERTS_CACHE[(3, sk1)] = tuple(sorted(w4.act_cell(0, sigma, u)[0] for u in v_imgs))
                if (3, sk2) not in rm._VERTS_CACHE:
                    rm._VERTS_CACHE[(3, sk2)] = tuple(sorted(w4.act_cell(0, sigma2, u)[0] for u in v_imgs))

            b_sym_list = [(sk, val) for sk, val in b_sym.items() if val != 0]
            if not b_sym_list:
                continue

            proj = []
            new_cells = 0
            touches_tgt = 0
            for sk, val in b_sym_list:
                vs_sk = rm.fast_verts(3, sk)
                if v_max in vs_sk:
                    proj.append((sk, val))
                    if sk in target:
                        touches_tgt += 1
                elif sk not in cur:
                    new_cells += 1
            if proj:
                avg_h = sum(h_all_fl[vid] for vid in other_ids) / max(1, len(other_ids))
                cands.append((c4, b_sym_list))
                cols.append(proj)
                cand_scores.append((new_cells - 4 * touches_tgt, len(b_sym_list), avg_h))

        order_c = sorted(range(len(cands)), key=lambda idx: cand_scores[idx])
        cands = [cands[idx] for idx in order_c]
        cols = [cols[idx] for idx in order_c]

        sol = solve_sparse_f3(cols, target)
        if sol is None:
            # Rare quad-corner saddle -> deterministically rotate M and recurse on remaining cur!
            if depth >= 8:
                raise RuntimeError(f"Exceeded max rotation depth at |cur|={len(cur)}, is_fixed_v={is_fixed_v}!")
            rng_seed = (steps * 1000003 + len(cur) * 97 + depth * 131 + 17) % (2**31 - 1)
            rng = np.random.default_rng(rng_seed)
            R_mat = rng.standard_normal((4, 4))
            P_rot = R_mat @ R_mat.T
            P_rot /= np.trace(P_rot)
            M_rot = M_f / np.trace(M_f) + (0.20 + 0.15 * depth) * P_rot
            if verbose:
                print(f"      P3-morse step {steps}: quad-corner unlock (|cur|={len(cur)}, fixed_v={is_fixed_v}) -> rotating M (depth={depth+1})!", flush=True)
            X_rest, st_rest = fill_3_cycle_P3_mod3(cur, sigma, stars_k3, M_raw_override=M_rot,
                                                   verbose=verbose, max_steps=max_steps - steps, depth=depth + 1)
            for c4, val in X_rest.items():
                X_fill[c4] = (X_fill[c4] + val) % 3
            steps += st_rest
            cur = {}
            break

        for j, val in sol.items():
            c4, b_sym_list = cands[j]
            X_fill[c4] = (X_fill[c4] + val) % 3
            for sk, sv in b_sym_list:
                old = cur.get(sk, 0)
                nv = (old - val * sv) % 3
                if old == 0 and nv != 0:
                    cur[sk] = nv
                    seen_o = set()
                    for vk in rm.fast_verts(3, sk):
                        ok, _ = get_v_orb(vk)
                        if ok not in seen_o:
                            seen_o.add(ok)
                            if not v_to_cells[ok]:
                                heapq.heappush(pq, (-h_exact(ok), ok))
                            v_to_cells[ok].add(sk)
                elif nv == 0 and old != 0:
                    del cur[sk]
                    seen_o = set()
                    for vk in rm.fast_verts(3, sk):
                        ok, _ = get_v_orb(vk)
                        if ok not in seen_o:
                            seen_o.add(ok)
                            v_to_cells[ok].discard(sk)
                elif nv != 0:
                    cur[sk] = nv

        # Sanity: ALL cells touching okey_max MUST now be gone!
        assert not v_to_cells[okey_max], f"Failed to clear okey_max! rem={len(v_to_cells[okey_max])}"

    X_out = {c4: v for c4, v in X_fill.items() if v != 0}
    if depth == 0:
        # Exact final verification: partial_4((1 + sigma + sigma^2) X_out) == C_m3 (mod 3)!
        X_sym = defaultdict(int)
        for c4, v in X_out.items():
            X_sym[c4] = (X_sym[c4] + v) % 3
            c4_1, s1 = w4.act_cell(4, sigma, c4)
            X_sym[c4_1] = (X_sym[c4_1] + v * s1) % 3
            c4_2, s2 = w4.act_cell(4, sigma2, c4)
            X_sym[c4_2] = (X_sym[c4_2] + v * s2) % 3
        X_sym = {k: v for k, v in X_sym.items() if v != 0}
        b_chk = partial_mod3(4, X_sym)
        assert b_chk == {ck: v % 3 for ck, v in C_m3.items() if (v % 3) != 0}, "FINAL VERIFICATION FAILED!"
    return X_out, steps


def frac_mod3(fr):
    """Exact reduction of a 3-adically integral Fraction mod 3."""
    assert fr.denominator % 3 != 0, f"Not 3-integral: {fr}"
    inv_d = fr.denominator % 3  # 1->1, 2->2 in F_3
    return (fr.numerator * inv_d) % 3


def main():
    t0 = time.time()
    test_only = ("--test" in sys.argv)
    stars_k3 = build_or_load_morse_k3()

    print(f"Loading {CACHE_TAU3_OLD}...", flush=True)
    with open(CACHE_TAU3_OLD, "rb") as f:
        pack = pickle.load(f)

    orbits_3 = pack['orbits_3']
    tau_3 = pack['tau_3']
    tau_3_new = [[dict(d) for d in o] for o in tau_3]

    # Collect all bad (oidx, r0) orbits where max_v3 == 2!
    bad_jobs = []
    for oidx in range(len(tau_3)):
        _, _, _, stab_G = orbits_3[3][oidx]
        rem = set(range(R))
        while rem:
            r0 = min(rem)
            orb_r = set()
            H_r0 = []
            for s, sc in stab_G:
                rp, sr = hecke_action_U3dbl_tilde(s, r0)
                orb_r.add(rp)
                if rp == r0:
                    H_r0.append((sr, sc))
            rem -= orb_r
            mv3 = max((v3_of_frac(c) for c in tau_3[oidx][r0].values()), default=0)
            if mv3 >= 2:
                assert mv3 == 2, f"Unexpected mv3={mv3} at oidx={oidx}, r0={r0}"
                # Compute C_m3 = (9 * F_0) mod 3
                C_m3 = {}
                for ck, fr in tau_3[oidx][r0].items():
                    m = frac_mod3(fr * 9)
                    if m:
                        C_m3[ck] = m
                bad_jobs.append((len(C_m3), oidx, r0, sorted(orb_r), H_r0, C_m3))

    bad_jobs.sort()  # Smallest first!
    print(f"\nFound {len(bad_jobs)} bad (oidx, r0) orbits with max_v3 = 2:", flush=True)
    for n_supp, oidx, r0, orb_r, H_r0, _ in bad_jobs:
        print(f"  oidx={oidx:2d}, r0={r0:2d}, |orb_r|={len(orb_r):2d}, |H_r0|={len(H_r0):3d} (/+-I={len(H_r0)//2:2d}), |C_m3|={n_supp:4d}", flush=True)

    if test_only:
        bad_jobs = bad_jobs[:3]
        print(f"\n[--test mode] Testing smallest {len(bad_jobs)} bad orbits...", flush=True)

    bad_slots_witnesses = []
    for idx_j, (n_supp, oidx, r0, orb_r, H_r0, C_m3) in enumerate(bad_jobs):
        tj = time.time()
        print(f"\n[{idx_j+1}/{len(bad_jobs)}] Fixing oidx={oidx}, r0={r0} (|C_m3|={n_supp}, |H_r0/+-I|={len(H_r0)//2})...", flush=True)

        # Find an element sigma in H_r0 with sigma^3 == +I_4 and sigma != I_4!
        sigma = None
        for h, sc in H_r0:
            if h == I4 or h == NEG_I4:
                continue
            h2 = w4.mat_mul(h, h)
            h3 = w4.mat_mul(h2, h)
            if h3 == I4:
                assert sc == 1, f"Order-3 element has sc={sc}!"
                sigma = h
                break
            elif h3 == NEG_I4:
                assert sc == 1, f"Order-6 (-sigma) element has sc={sc}!"
                sigma = tuple(tuple(-x for x in row) for row in h)
                assert w4.mat_mul(w4.mat_mul(sigma, sigma), sigma) == I4
                break
        assert sigma is not None, f"No order-3 element found in H_r0!"
        assert v3_int(len(H_r0)) == 1, f"Expected v_3(|H_r0|) == 1, got {len(H_r0)}"
        m_prime = len(H_r0) // 3  # prime to 3!

        # Verify P_3 acts freely on supp(C_m3)
        for ck in C_m3:
            c1, _ = w4.act_cell(3, sigma, ck)
            assert c1 != ck, "Fixed 3-cell in C_m3!"

        # Run sigma-equivariant Ryshkov Morse contraction over F_3!
        X_f3, n_steps = fill_3_cycle_P3_mod3(C_m3, sigma, stars_k3, verbose=True)
        print(f"    SOLVED P3-morse in {n_steps} steps ({time.time()-tj:.2f}s): |X_f3|={len(X_f3)}!", flush=True)

        # Lift X_f3 to {-1, +1} integer 4-chain, symmetrize over ALL H_r0, divide by m_prime = |H_r0|/3!
        X_int = {c4: (1 if v == 1 else -1) for c4, v in X_f3.items()}
        B_tilde = defaultdict(Fraction)
        for h, sc in H_r0:
            for c4, cv in X_int.items():
                i4, s4 = w4.act_cell(4, h, c4)
                B_tilde[i4] += Fraction(sc * cv * s4, m_prime)
        B_tilde = {k: v for k, v in B_tilde.items() if v != 0}

        # Verify exact H_r0-equivariance of B_tilde across ALL elements of H_r0 (not just a slice)!
        for h, sc in H_r0:
            chk = defaultdict(Fraction)
            for c4, v in B_tilde.items():
                i4, s4 = w4.act_cell(4, h, c4)
                chk[i4] += v * s4
            chk = {k: v for k, v in chk.items() if v != 0}
            assert chk == {k: sc * v for k, v in B_tilde.items()}, "B_tilde not H_r0-equivariant!"

        # Compute F_new = F_0 - (1/9) * partial_4(B_tilde)!
        d4B = w4.partial_W(4, B_tilde)
        F_old = tau_3[oidx][r0]
        F_new = defaultdict(Fraction, F_old)
        for ck, val in d4B.items():
            F_new[ck] -= val / 9
        F_new = {k: v for k, v in F_new.items() if v != 0}

        mv3_new = max((v3_of_frac(c) for c in F_new.values()), default=0)
        assert mv3_new <= 1, f"FAILED to reduce v3! Got mv3_new={mv3_new}"

        # Verify exact boundary preservation over Q!
        b_old = w4.partial_W(3, F_old)
        b_new = w4.partial_W(3, F_new)
        assert b_new == b_old, "EXACT Q-BOUNDARY MISMATCH!"

        print(f"    VERIFIED EXACT: |F_old|={len(F_old)} -> |F_new|={len(F_new)}, max_v3: 2 -> {mv3_new}, "
              f"partial_3 EXACT! ({time.time()-tj:.2f}s)", flush=True)

        # Record complete sparse witness for independent reconstruction (R5 / M4)!
        X_decomp = []
        for c4 in sorted(X_int.keys()):
            oi4, g4, s4 = w4.canon_rep(4, c4)
            X_decomp.append((oi4, g4, int(X_int[c4] * s4)))
        bad_slots_witnesses.append({
            'oidx': int(oidx),
            'r0': int(r0),
            'orb_r': sorted(int(x) for x in orb_r),
            'H_r0': [(h, int(sc)) for h, sc in H_r0],
            'sigma': sigma,
            'm_prime': int(m_prime),
            'X_int_len': int(len(X_int)),
            'X_int_decomp': X_decomp,
            'F_old_len': int(len(F_old)),
            'F_new_len': int(len(F_new)),
        })

        # Propagate F_new to ALL rp in orb_r using stab_G!
        _, _, _, stab_G = orbits_3[3][oidx]
        done_rp = set()
        for s, sc in stab_G:
            rp, sr = hecke_action_U3dbl_tilde(s, r0)
            if rp in done_rp:
                continue
            done_rp.add(rp)
            Fp = defaultdict(Fraction)
            for ck, val in F_new.items():
                ik, si = w4.act_cell(3, sr, ck)
                Fp[ik] += Fraction(sc) * val * si
            Fp = {k: v for k, v in Fp.items() if v != 0}
            # Verify exact boundary matches old tau_3[oidx][rp]!
            assert w4.partial_W(3, Fp) == w4.partial_W(3, tau_3[oidx][rp]), f"Boundary mismatch on propagated rp={rp}!"
            tau_3_new[oidx][rp] = Fp
        assert done_rp == set(orb_r)

    if test_only:
        print("\n[--test mode] ALL tested orbits PASSED 100%!", flush=True)
        return

    # Global exact verification across ALL 46 orbits x 27 cosets!
    print("\nRunning global verification across all 46 x 27 cosets...", flush=True)
    max_v3_new = max(v3_of_frac(c) for o in tau_3_new for d in o for c in d.values())
    tot_old = sum(len(d) for o in tau_3 for d in o)
    tot_new = sum(len(d) for o in tau_3_new for d in o)
    print(f"  max_v3(tau_3_new) = {max_v3_new} (was 2!!)", flush=True)
    print(f"  total terms: {tot_old} -> {tot_new}", flush=True)
    assert max_v3_new == 1, f"Expected max_v3 == 1, got {max_v3_new}!"

    # Verify full Gamma_0''(3) stabilizer equivariance across ALL 46 orbits x 27 branches!
    mod_oids = sorted({oidx for _, oidx, _, _, _, _ in bad_jobs})
    for oidx in range(len(orbits_3[3])):
        _, _, _, stab_G = orbits_3[3][oidx]
        for r in range(R):
            Fr = tau_3_new[oidx][r]
            for s, sc in stab_G:
                rp, sr = hecke_action_U3dbl_tilde(s, r)
                lhs = defaultdict(Fraction)
                for ck, val in Fr.items():
                    ik, si = w4.act_cell(3, sr, ck)
                    lhs[ik] += val * si
                lhs = {k: v for k, v in lhs.items() if v != 0}
                rhs = {k: Fraction(sc) * v for k, v in tau_3_new[oidx][rp].items()}
                assert lhs == rhs, f"Equivariance mismatch oidx={oidx}, r={r}->{rp}!"
    print(f"  Verified 100% EXACT stabilizer equivariance on ALL {len(orbits_3[3])} orbits x {R} branches!", flush=True)

    # Re-decompose modified orbits into SL_4(Z) canon_rep (sorted deterministically)!
    td0 = time.time()
    tau_3_decomp_new = list(pack['tau_3_decomp'])
    for oidx in mod_oids:
        per_r = []
        for r in range(R):
            items = []
            for ck in sorted(tau_3_new[oidx][r].keys()):
                coeff = tau_3_new[oidx][r][ck]
                oi_t, g_t, s_t = w4.canon_rep(3, ck)
                items.append((oi_t, g_t, coeff * s_t))
            per_r.append(items)
        tau_3_decomp_new[oidx] = per_r
    print(f"  Pre-decomposed modified orbits in {time.time()-td0:.2f}s!", flush=True)

    pack_v1 = {
        'p3_reps': pack['p3_reps'],
        'orbits_3': pack['orbits_3'],
        'cell_to_orb3': pack['cell_to_orb3'],
        'tau_0': pack['tau_0'],
        'tau_1': pack['tau_1'],
        'tau_2': pack['tau_2'],
        'tau_3': tau_3_new,
        'tau_3_decomp': tau_3_decomp_new,
        'max_v3': (pack['max_v3'][0], pack['max_v3'][1], pack['max_v3'][2], max_v3_new),
        'n_bad_branch_orbits': len(bad_jobs),
        'n_bad_individual_slots': sum(len(orb_r) for _, _, _, orb_r, _, _ in bad_jobs),
        'bad_slots_meta': [(oidx, r0, sorted(orb_r), len(H_r0)) for _, oidx, r0, orb_r, H_r0, _ in bad_jobs],
        'bad_slots_witnesses': bad_slots_witnesses,
    }
    os.makedirs(os.path.dirname(CACHE_TAU3_V1), exist_ok=True)
    tmp_v1 = CACHE_TAU3_V1 + ".tmp"
    with open(tmp_v1, "wb") as f:
        pickle.dump(pack_v1, f)
    os.replace(tmp_v1, CACHE_TAU3_V1)
    print(f"\n>>> SAVED {CACHE_TAU3_V1} with max_v3 = {pack_v1['max_v3']} in {time.time()-t0:.2f}s!! <<<", flush=True)


if __name__ == "__main__":
    main()
