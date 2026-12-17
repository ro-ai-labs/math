#!/usr/bin/env python3
"""
16-CORE PARALLEL BUILDER for the UNIVERSAL Gamma_0''(3) equivariant chain transfer
(tau_0, tau_1, tau_2, tau_3) on the 6-dimensional well-rounded retract W_4 of SL_4(Z)
(index 40, R = 27 balanced mod-2-trivial Hecke cosets k_tilde_{a,b,c} == I_4 mod 2!),
using EXACT Saddle-Free Ryshkov Convex Morse Contraction + H-orbit path filling for tau_1
so that max_v3(tau_0, tau_1, tau_2, tau_3) <= (1, 1, 1, 2)!!
"""
import multiprocessing as mp
import os
import pickle
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np

import sl4_w4_engine as w4
import sl4_ryshkov_morse as rm

CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache"))
CACHE_TAU2_P3 = os.path.join(CACHE_DIR, "sl4_tau2_G0dbl_p3.pkl")
CACHE_TAU3_P3 = os.path.join(CACHE_DIR, "sl4_tau3_G0dbl_p3.pkl")

VALS3 = (0, 1, -1)  # index 0->0, 1->+1, 2->-1 (exact mod-3 residue == index!)
MATS_K3_TILDE = [
    ((1, 0, 0, 0), (6 * a, 3, 0, 0), (6 * b, 0, 3, 0), (6 * c, 0, 0, 3))
    for a in VALS3 for b in VALS3 for c in VALS3
]
R = 27
assert len(MATS_K3_TILDE) == R


def coset_G0dbl3(h):
    hi = w4.mat_inv_sl4(h)
    v = [hi[0][0] % 3, hi[1][0] % 3, hi[2][0] % 3, hi[3][0] % 3]
    for x in v:
        if x != 0:
            if x == 2:
                v = [(2 * y) % 3 for y in v]
            return tuple(v)
    raise ValueError("zero")


def hecke_action_U3dbl_tilde(g, r):
    """Exact decomposition g * k_tilde_r = k_tilde_rp * gr with gr in Gamma_0''(3) and gr == g (mod 2)!"""
    P = w4.mat_mul(g, MATS_K3_TILDE[r])
    p00 = P[0][0] % 3
    assert p00 in (1, 2)
    assert P[1][0] % 3 == 0 and P[2][0] % 3 == 0 and P[3][0] % 3 == 0
    inv2p00 = (2 * p00) % 3
    ia = ((P[1][0] // 3) * inv2p00) % 3
    ib = ((P[2][0] // 3) * inv2p00) % 3
    ic = ((P[3][0] // 3) * inv2p00) % 3
    ap, bp, cp = VALS3[ia], VALS3[ib], VALS3[ic]
    rp = ia * 9 + ib * 3 + ic
    gr = (
        P[0],
        tuple((P[1][j] - 6 * ap * P[0][j]) // 3 for j in range(4)),
        tuple((P[2][j] - 6 * bp * P[0][j]) // 3 for j in range(4)),
        tuple((P[3][j] - 6 * cp * P[0][j]) // 3 for j in range(4)),
    )
    assert gr[1][0] % 3 == 0 and gr[2][0] % 3 == 0 and gr[3][0] % 3 == 0
    return rp, gr


def v3_of_frac(fr):
    d = fr.denominator
    v = 0
    while d % 3 == 0:
        v += 1
        d //= 3
    return v


def v3_int(n):
    if n == 0: return 999
    v = 0
    while n % 3 == 0:
        v += 1; n //= 3
    return v


# Module-level state for Linux fork multiprocessing workers
_G_ORBITS_3 = None
_G_CELL_TO_ORB3 = None
_G_PREV_TAU = None
_G_DIM_K = None


def decomp3(k, cell, orbits_3, cell_to_orb3):
    oi, g, _ = w4.canon_rep(k, cell)
    oidx, s_stab = cell_to_orb3[k][(oi, coset_G0dbl3(g))]
    _, h_orb, cell_orb, _ = orbits_3[k][oidx]
    gamma = w4.mat_mul(g, w4.mat_inv_sl4(w4.mat_mul(h_orb, s_stab)))
    img, sgn = w4.act_cell(k, gamma, cell_orb)
    assert img == cell and gamma[1][0] % 3 == 0 and gamma[2][0] % 3 == 0 and gamma[3][0] % 3 == 0
    return oidx, gamma, sgn


def eval_tau(k, chain, tau_k, orbits_3, cell_to_orb3):
    out = [defaultdict(Fraction) for _ in range(R)]
    for c, coef in chain.items():
        if not coef:
            continue
        oidx, gamma, sgn = decomp3(k, c, orbits_3, cell_to_orb3)
        for r in range(R):
            rp, gr = hecke_action_U3dbl_tilde(gamma, r)
            for tv, tc in tau_k[oidx][r].items():
                if not tc:
                    continue
                iv, si = w4.act_cell(k, gr, tv)
                out[rp][iv] += coef * sgn * tc * si
    return [{kk: vv for kk, vv in d.items() if vv != 0} for d in out]


def fill_0_cycle_H_equiv(z0, H_list):
    """Fill an H-invariant 0-cycle z0 (sum of coeffs == 0) WITHOUT dividing by 3 whenever possible!
    H_list: list of (h_mat, sc) where h_mat * z0 == sc * z0.
    Wait: for k=1, if any element in H_list has sc == -1, or just check:
      If z0 is H-invariant (sc == +1 on all h, or h * z0 == sc * z0):
      We partition supp(z0) into H-orbits. Pick anchor v_base as the vertex (in supp or nearby) with
      minimal v_3(|H_vbase|)? No: for anchor v_base, we want sum_{h in H} sc(h) * (h * v_base) to cancel!
      Actually if sum_{v} c_v = 0 and H preserves z0 with signs sc(h):
      Let M_H = sum_{h in H} (h * h^T) -> anchor v_base = nearest vertex to M_H (small H-orbit!).
      For each H-orbit O_v in supp(z0) with representative v and stabilizer H_v = {h in H : h*v == v}:
        Build ONE Ryshkov path P_v from v to v_base (partial P_v = v - v_base).
        Add (c_v / |H_v|) * sum_{h in H} sc(h) * (h * P_v)!
      Check boundary of this sum:
        For each orbit O_v, sum_{h in H} sc(h) * (c_v / |H_v|) * (h * v) = sum_{w in O_v} c_w * w (EXACT!)
        And the v_base terms sum to:
          (sum_{orbits O_v} (c_v / |H_v|)) * (sum_{h in H} sc(h) * h * v_base)
          = (1/|H|) * (sum_{orbits O_v} c_v * |O_v|) * (sum_{h in H} sc(h) * h * v_base)
          = (1/|H|) * (sum_{w in supp(z0)} c_w) * (...) = 0  (IF all sc == +1!!)
      Wait: if some sc == -1, then sum_{h} sc(h) * h * v_base is ALREADY 0 if v_base is fixed by a sc=-1 element,
      OR even simpler: fall back to standard orbit_average_fill when any sc == -1 or when v_3(|H|) == 0!
    """
    if not z0:
        return {}
    if all(sc == 1 for _, sc in H_list):
        # Pick v_base from supp(z0) or V0_KEY with smallest H-orbit (minimal v_3(|H_v|), wait: we don't divide by |H_vbase| at all!!
        # Only divide by |H_v| for v in supp(z0)!!).
        # Check max v_3(c_v / |H_v|) across orbits of supp(z0):
        # First verify z0 is truly H-invariant!
        H_mats = [h for h, _ in H_list]
        # Partition supp(z0) into H-orbits!
        rem = set(z0.keys())
        orbits_v = []
        while rem:
            v0 = min(rem)
            orb_set = set()
            stab_sz = 0
            for h in H_mats:
                hv, _ = w4.act_cell(0, h, v0)
                orb_set.add(hv)
                if hv == v0:
                    stab_sz += 1
            rem -= orb_set
            orbits_v.append((v0, stab_sz, z0[v0]))
        # Check if ALL (z0[v0] / stab_sz) have v_3 <= 1 (i.e. denom v_3 <= 1)!
        # Note: stab_sz includes +/-I, wait: H_list already has both +h and -h, so sum over H_mats counts +h and -h twice,
        # dividing by stab_sz (which also counts +h and -h twice) cancels the factor of 2!
        v_base = orbits_v[0][0]
        chain = defaultdict(Fraction)
        for v0, stab_sz, cv in orbits_v:
            if v0 == v_base:
                continue
            pv = rm.ryshkov_path(v0, v_base)
            fac = cv / stab_sz
            for h in H_mats:
                for ek, ev in pv.items():
                    ie, se = w4.act_cell(1, h, ek)
                    chain[ie] += fac * ev * se
        out = {k: v for k, v in chain.items() if v != 0}
        if w4.partial_W(1, out) == z0:
            return out
    return None


def orbit_average_fill(k, stab_G, bdy_chains, fill_fn):
    rem = set(range(R))
    out = [None] * R
    while rem:
        r0 = min(rem, key=lambda r: (len(bdy_chains[r]), r))
        # Check if k == 1 and v_3(|H_{r0}/+-I|) >= 1 -> try zero-v3-increase H-equivariant fill first!
        raw_r0 = None
        if k == 1:
            H_r0 = []
            for s, sc in stab_G:
                rp, sr = hecke_action_U3dbl_tilde(s, r0)
                if rp == r0:
                    H_r0.append((sr, sc))
            if v3_int(len(H_r0) // 2) >= 1:
                raw_r0 = fill_0_cycle_H_equiv(bdy_chains[r0], H_r0)
        if raw_r0 is None:
            raw_r0 = fill_fn(bdy_chains[r0])
        avg_orb = defaultdict(lambda: defaultdict(Fraction))
        cnt_orb = defaultdict(int)
        for s, sc in stab_G:
            rp, sr = hecke_action_U3dbl_tilde(s, r0)
            cnt_orb[rp] += 1
            for ck, cv in raw_r0.items():
                ci, si = w4.act_cell(k, sr, ck)
                avg_orb[rp][ci] += Fraction(sc) * cv * si
        for rp, cnt in cnt_orb.items():
            rem.discard(rp)
            out[rp] = {ck: val / cnt for ck, val in avg_orb[rp].items() if val != 0}
    return out


def _mp_worker_tau_k(oidx):
    ts = time.time()
    k = _G_DIM_K
    orbits_3 = _G_ORBITS_3
    cell_to_orb3 = _G_CELL_TO_ORB3
    prev_tau = _G_PREV_TAU
    _, _, cell_orb, stab_G = orbits_3[k][oidx]
    bdy = eval_tau(k - 1, w4.partial_W(k, {cell_orb: Fraction(1)}), prev_tau, orbits_3, cell_to_orb3)
    if k == 1:
        def fill_0(z0):
            if not z0: return {}
            anchor = min(z0.keys())
            ch = defaultdict(Fraction)
            for v in sorted(z0.keys()):
                c = z0[v]
                if v == anchor or not c: continue
                for ek, ev in rm.ryshkov_path(v, anchor).items():
                    ch[ek] += c * ev
            return {kk: vv for kk, vv in ch.items() if vv != 0}
        tk = orbit_average_fill(1, stab_G, bdy, fill_0)
    else:
        tk = orbit_average_fill(k, stab_G, bdy, lambda z: rm.ryshkov_morse_fill(k - 1, z, max_steps=60000)[0])
    for r in range(R):
        assert w4.partial_W(k, tk[r]) == bdy[r], f"Boundary mismatch tau_{k} orb {oidx} r={r}!"
    mv3 = max((v3_of_frac(c) for d in tk for c in d.values()), default=0)
    tot_t = sum(len(d) for d in tk)
    print(f"    [MP] tau_{k} orb {oidx+1:2d}/{len(orbits_3[k])}: |stab/+-I|={len(stab_G)//2:2d}, "
          f"tot_terms={tot_t:5d}, max_v3={mv3} ({time.time()-ts:.2f}s)", flush=True)
    return oidx, tk


def build_or_load_tau3_p3():
    if os.path.exists(CACHE_TAU3_P3):
        with open(CACHE_TAU3_P3, "rb") as f:
            return pickle.load(f)

    t0 = time.time()
    ctx = mp.get_context("fork")

    # Exact unimodular sanity check of hecke_action_U3dbl_tilde on det-1 Gamma_0''(3) transvection products!
    I4 = ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
    def _tr(i, j, c):
        M = [list(r) for r in I4]; M[i][j] = c
        return tuple(tuple(r) for r in M)
    test_mats = [
        w4.mat_mul(w4.mat_mul(_tr(1, 0, 3), _tr(0, 1, 1)), w4.mat_mul(_tr(2, 0, -3), _tr(3, 1, 2))),
        w4.mat_mul(w4.mat_mul(_tr(3, 0, 6), _tr(0, 2, -1)), w4.mat_mul(_tr(1, 2, 1), _tr(2, 3, -2))),
    ]
    for test_g in test_mats:
        assert w4.det4_rows(test_g) == 1
        assert test_g[1][0] % 3 == 0 and test_g[2][0] % 3 == 0 and test_g[3][0] % 3 == 0
        for r in range(R):
            rp, gr = hecke_action_U3dbl_tilde(test_g, r)
            assert w4.det4_rows(gr) == 1
            assert gr[1][0] % 3 == 0 and gr[2][0] % 3 == 0 and gr[3][0] % 3 == 0
            assert w4.mat_mul(test_g, MATS_K3_TILDE[r]) == w4.mat_mul(MATS_K3_TILDE[rp], gr)
            for i in range(4):
                for j in range(4):
                    assert (gr[i][j] - test_g[i][j]) % 2 == 0

    if os.path.exists(CACHE_TAU2_P3):
        with open(CACHE_TAU2_P3, "rb") as f:
            ck2 = pickle.load(f)
        p3_reps = ck2['p3_reps']
        orbits_3 = ck2['orbits_3']
        cell_to_orb3 = ck2['cell_to_orb3']
        tau_0, tau_1, tau_2 = ck2['tau_0'], ck2['tau_1'], ck2['tau_2']
        max_v3_0, max_v3_1, max_v3_2 = ck2['max_v3_012']
        print(f"Loaded tau_0..tau_2 checkpoint (max_v3={max_v3_0},{max_v3_1},{max_v3_2})!", flush=True)
    else:
        print("Building UNIVERSAL Gamma_0''(3) transfer tau_0..tau_3 on W_4 (16-core Ryshkov Morse)...", flush=True)
        gens = []
        for i in range(4):
            for j in range(4):
                if i != j:
                    M = [list(r) for r in I4]; M[i][j] = 1
                    gens.append(tuple(tuple(r) for r in M))
                    S = [list(r) for r in I4]; S[i][i] = 0; S[j][j] = 0; S[i][j] = 1; S[j][i] = -1
                    gens.append(tuple(tuple(r) for r in S))
        p3_reps = {coset_G0dbl3(I4): I4}
        frontier = [I4]
        while len(p3_reps) < 40:
            nxt = []
            for g in frontier:
                for s in gens:
                    pm = w4.mat_mul(g, s)
                    c = coset_G0dbl3(pm)
                    nrm = sum(x*x for row in pm for x in row)
                    if c not in p3_reps or nrm < sum(x*x for row in p3_reps[c] for x in row):
                        p3_reps[c] = pm
                        nxt.append(pm)
            frontier = nxt
        assert len(p3_reps) == 40
        cps_sorted = sorted(p3_reps.keys(), key=lambda c: (sum(x*x for r in p3_reps[c] for x in r), c != (1,0,0,0), c))

        orbits_3 = {}
        cell_to_orb3 = {}
        for k in (0, 1, 2, 3):
            orbits_3[k] = []
            rmap = {}
            for oi, orb in enumerate(w4.ORBITS[k]):
                rep = orb['key']; stab = orb['sl_auts']
                vis = set()
                for cp in cps_sorted:
                    if cp in vis: continue
                    h_c = p3_reps[cp]; h_inv = w4.mat_inv_sl4(h_c)
                    orb_c = {}
                    for s in stab:
                        c2 = coset_G0dbl3(w4.mat_mul(h_c, s))
                        if c2 not in orb_c: orb_c[c2] = s
                    vis.update(orb_c.keys())
                    cell_rep, _ = w4.act_cell(k, h_c, rep)
                    stab_G = []
                    for s in stab:
                        hs = w4.mat_mul(h_c, s)
                        if coset_G0dbl3(hs) == cp:
                            sg = w4.mat_mul(hs, h_inv)
                            img_c, sc = w4.act_cell(k, sg, cell_rep)
                            assert img_c == cell_rep
                            stab_G.append((sg, sc))
                    oidx = len(orbits_3[k])
                    orbits_3[k].append((oi, h_c, cell_rep, stab_G))
                    for c2, st in orb_c.items():
                        rmap[(oi, c2)] = (oidx, st)
            cell_to_orb3[k] = rmap
        print(f"  Gamma_0''(3) orbit counts (k=0..3): {[len(orbits_3[k]) for k in range(4)]}", flush=True)

        def find_nearest_verts_candidates(Q):
            Qinv = np.linalg.inv(Q)
            def score(vk):
                V = np.array(vk, dtype=float)
                return float(np.mean(np.einsum('ij,jk,ik->i', V, Qinv, V)))
            cur = w4.V0_KEY; cur_s = score(cur)
            for _ in range(50):
                oi, g, _ = w4.canon_rep(0, cur)
                best_s = cur_s; best_n = None
                for _, _, nj, nG, nk_rep in w4.WALL_STEPS[oi]:
                    nk, _ = w4.act_cell(0, g, nk_rep)
                    if (0, nk) not in w4._CANON_CACHE:
                        w4.cache_canon_rep(0, nk, nj, w4.mat_mul(g, nG), 1)
                    sc = score(nk)
                    if sc < best_s - 1e-9:
                        best_s = sc; best_n = nk
                if best_n is None: break
                cur, cur_s = best_n, best_s
            oi, g, _ = w4.canon_rep(0, cur)
            cands = [cur]
            for _, _, nj, nG, nk_rep in w4.WALL_STEPS[oi]:
                nk, _ = w4.act_cell(0, g, nk_rep)
                if (0, nk) not in w4._CANON_CACHE:
                    w4.cache_canon_rep(0, nk, nj, w4.mat_mul(g, nG), 1)
                cands.append(nk)
            return cands

        # 1. tau_0 (prefer minimal v_3(|H_r0-orbit|) first, then minimal orbit size!)
        tau_0 = []
        for oidx, (_, _, cell_orb, stab_G) in enumerate(orbits_3[0]):
            Q_cell = w4.barycenter_mat(cell_orb)
            rem = set(range(R))
            tau0_r = [None] * R
            while rem:
                r0 = min(rem)
                orb_r = set(); H_r0 = []
                for s, _ in stab_G:
                    rp, sr = hecke_action_U3dbl_tilde(s, r0)
                    orb_r.add(rp)
                    if rp == r0: H_r0.append(sr)
                rem -= orb_r
                kr0 = np.array(MATS_K3_TILDE[r0], dtype=float); kr0_inv = np.linalg.inv(kr0)
                Qr0 = kr0_inv @ Q_cell @ kr0_inv.T
                cands = sorted(set(find_nearest_verts_candidates(Qr0)))
                best_v0 = None; best_key = (999, 10**9, ())
                for v in cands:
                    oset = {w4.act_cell(0, h, v)[0] for h in H_r0}
                    key = (v3_int(len(oset)), len(oset), v)
                    if key < best_key:
                        best_key = key; best_v0 = v
                        if key[:2] == (0, 1): break
                avg_orb = defaultdict(lambda: defaultdict(Fraction))
                cnt_orb = defaultdict(int)
                for s, _ in stab_G:
                    rp, sr = hecke_action_U3dbl_tilde(s, r0)
                    cnt_orb[rp] += 1
                    vi, _ = w4.act_cell(0, sr, best_v0)
                    avg_orb[rp][vi] += 1
                for rp, cnt in cnt_orb.items():
                    tau0_r[rp] = {v: val / cnt for v, val in avg_orb[rp].items()}
            tau_0.append(tau0_r)
        max_v3_0 = max(v3_of_frac(c) for o in tau_0 for d in o for c in d.values())
        print(f"  tau_0 built (7 orbs x 27): max_v3={max_v3_0} ({time.time()-t0:.2f}s)!", flush=True)

        # 2. tau_1 (16-core parallel!)
        global _G_ORBITS_3, _G_CELL_TO_ORB3, _G_PREV_TAU, _G_DIM_K
        _G_ORBITS_3 = orbits_3; _G_CELL_TO_ORB3 = cell_to_orb3
        _G_PREV_TAU = tau_0; _G_DIM_K = 1
        t1 = time.time()
        with ctx.Pool(processes=min(16, len(orbits_3[1]))) as pool:
            res1 = pool.map(_mp_worker_tau_k, list(range(len(orbits_3[1]))))
        tau_1 = [None] * len(orbits_3[1])
        for oidx, tk in res1: tau_1[oidx] = tk
        max_v3_1 = max(v3_of_frac(c) for o in tau_1 for d in o for c in d.values())
        print(f"  tau_1 built (18 orbs x 27): max_v3={max_v3_1} ({time.time()-t1:.2f}s)!", flush=True)

        # 3. tau_2 (16-core parallel!)
        _G_PREV_TAU = tau_1; _G_DIM_K = 2
        t2 = time.time()
        with ctx.Pool(processes=min(16, len(orbits_3[2]))) as pool:
            res2 = pool.map(_mp_worker_tau_k, list(range(len(orbits_3[2]))))
        tau_2 = [None] * len(orbits_3[2])
        for oidx, tk in res2: tau_2[oidx] = tk
        max_v3_2 = max(v3_of_frac(c) for o in tau_2 for d in o for c in d.values())
        print(f"  tau_2 built (32 orbs x 27): max_v3={max_v3_2} ({time.time()-t2:.2f}s)!", flush=True)

        os.makedirs(os.path.dirname(CACHE_TAU2_P3), exist_ok=True)
        tmp_t2 = CACHE_TAU2_P3 + ".tmp"
        with open(tmp_t2, "wb") as f:
            pickle.dump({
                'p3_reps': p3_reps, 'orbits_3': orbits_3, 'cell_to_orb3': cell_to_orb3,
                'tau_0': tau_0, 'tau_1': tau_1, 'tau_2': tau_2,
                'max_v3_012': (max_v3_0, max_v3_1, max_v3_2),
            }, f)
        os.replace(tmp_t2, CACHE_TAU2_P3)
        print(f"  Saved tau_0..tau_2 checkpoint to {CACHE_TAU2_P3}!", flush=True)

    # 4. tau_3 (16-core parallel across 46 orbits!)
    _G_ORBITS_3 = orbits_3; _G_CELL_TO_ORB3 = cell_to_orb3
    _G_PREV_TAU = tau_2; _G_DIM_K = 3
    t3 = time.time()
    print(f"  Launching 16-core parallel tau_3 (46 orbs x 27)...", flush=True)
    with ctx.Pool(processes=16) as pool:
        res3 = pool.map(_mp_worker_tau_k, list(range(len(orbits_3[3]))))
    tau_3 = [None] * len(orbits_3[3])
    for oidx, tk in res3: tau_3[oidx] = tk
    max_v3_3 = max(v3_of_frac(c) for o in tau_3 for d in o for c in d.values())
    tot_terms = sum(len(d) for o in tau_3 for d in o)
    print(f"\n>>> UNIVERSAL Gamma_0''(3) TRANSFER tau_0..tau_3 COMPLETE in {time.time()-t0:.2f}s! <<<", flush=True)
    print(f">>> max_v3 = ({max_v3_0}, {max_v3_1}, {max_v3_2}, {max_v3_3}), total tau_3 terms = {tot_terms}!! <<<", flush=True)

    # Pre-decompose tau_3 into SL_4(Z) canon_rep so downstream spectrum & lift are instant!
    td0 = time.time()
    tau_3_decomp = []
    for oidx in range(len(tau_3)):
        per_r = []
        for r in range(R):
            items = []
            for ck in sorted(tau_3[oidx][r].keys()):
                coeff = tau_3[oidx][r][ck]
                oi_t, g_t, s_t = w4.canon_rep(3, ck)
                items.append((oi_t, g_t, coeff * s_t))
            per_r.append(items)
        tau_3_decomp.append(per_r)
    print(f"  Pre-decomposed all {tot_terms} tau_3 terms into SL_4(Z) canon_rep in {time.time()-td0:.2f}s!", flush=True)

    pack = {
        'p3_reps': p3_reps, 'orbits_3': orbits_3, 'cell_to_orb3': cell_to_orb3,
        'tau_0': tau_0, 'tau_1': tau_1, 'tau_2': tau_2, 'tau_3': tau_3,
        'tau_3_decomp': tau_3_decomp,
        'max_v3': (max_v3_0, max_v3_1, max_v3_2, max_v3_3),
    }
    os.makedirs(os.path.dirname(CACHE_TAU3_P3), exist_ok=True)
    tmp_t3 = CACHE_TAU3_P3 + ".tmp"
    with open(tmp_t3, "wb") as f:
        pickle.dump(pack, f)
    os.replace(tmp_t3, CACHE_TAU3_P3)
    print(f"  Saved FULL transfer to {CACHE_TAU3_P3}!", flush=True)
    return pack


if __name__ == "__main__":
    build_or_load_tau3_p3()
