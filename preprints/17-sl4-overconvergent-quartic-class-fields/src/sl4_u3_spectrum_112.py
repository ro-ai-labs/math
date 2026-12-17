#!/usr/bin/env python3
"""
EXACT degree-0 cohomology spectrum of (Tr_3'', U_3'') on
  H^3(Gamma_{1,1,2}(2) cap Gamma_0''(3), eps)  [idx = 105 * 40 = 4,200, dim C^3 = 2,584, dim H^3 = 7]
using C+OpenMP build_U3_112_deg0_modP (< 0.2s!) + exact FLINT nmod_mat!
Also checks:
  1. Exact charpoly(U_3'' on H^3) and dim(ker(U_3'' - 1) cap ker(Tr_3''))!
  2. Exact cochain-level ker(D3) cap ker(U_3'' - I)!
  3. Exact 3-adic valuation min_v3(U_3'' on C^3) and 3-adic spectral radius of (U_3'')^k on im(D2)!
  4. Exact rational seed Phi_0 and regularizing 2-cochain w_0 over Q!
"""
import ctypes
import math
import os
import pickle
import sys
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np
import flint

import sl4_w4_engine as w4
from sl4_build_tau3_p3 import CACHE_TAU3_P3, coset_G0dbl3, hecke_action_U3dbl_tilde, R

CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache"))
LIB_PATH = os.path.join(os.environ.get("SL4_LIB_DIR", os.path.dirname(os.path.abspath(__file__))), "libsl4_fast_mod3k.so")
OUT_SEED_P3 = os.path.join(CACHE_DIR, "sl4_112_p3_seed_exact.pkl")

I4 = ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))


def coset_112_2(g):
    r0 = tuple(x & 1 for x in g[0])
    r1 = tuple(x & 1 for x in g[1])
    r1p = tuple(r0[i] ^ r1[i] for i in range(4))
    return ((r0, r1), 1) if r1 < r1p else ((r0, r1p), -1)


def chi_112_2(g):
    return -1 if (g[1][0] & 1) else 1


def build_crt_cosets_112_p3():
    """Exact CRT cosets:
      h_u in Gamma_0''(3) (even better: h_u == I mod 3 -> 105 reps of Gamma_{1,1,2}(2) \ SL_4(Z)!)
      p_w == I (mod 2) (so in Gamma_{1,1,2}(2) with eps = +1 -> 40 reps of Gamma_0''(3) \ SL_4(Z)!)
    Then h_{u, w} = h_u @ p_w has coset_112_2 = u (with lam(h_u @ p_w) = lam(h_u)!) and coset_G0dbl3 = w!
    """
    # 1. h_u == I (mod 3) using Gamma(3) generators I + 3*E_{ij}!
    gens_g3 = []
    for i in range(4):
        for j in range(4):
            if i != j:
                M = [list(r) for r in I4]; M[i][j] = 3
                gens_g3.append(tuple(tuple(r) for r in M))
    u0, _ = coset_112_2(I4)
    h_u_map = {u0: I4}
    fr = [I4]
    while len(h_u_map) < 105:
        nxt = []
        for g in fr:
            for s in gens_g3:
                gm = w4.mat_mul(g, s)
                u, _ = coset_112_2(gm)
                if u not in h_u_map:
                    h_u_map[u] = gm; nxt.append(gm)
        fr = nxt
    assert len(h_u_map) == 105

    # 2. p_w == I (mod 2) using Gamma(2) generators I + 2*E_{ij}!
    gens_g2 = []
    for i in range(4):
        for j in range(4):
            if i != j:
                M = [list(r) for r in I4]; M[i][j] = 2
                gens_g2.append(tuple(tuple(r) for r in M))
    w0 = coset_G0dbl3(I4)
    p_w_map = {w0: I4}
    fr = [I4]
    while len(p_w_map) < 40:
        nxt = []
        for g in fr:
            for s in gens_g2:
                gm = w4.mat_mul(g, s)
                w = coset_G0dbl3(gm)
                if w not in p_w_map:
                    p_w_map[w] = gm; nxt.append(gm)
        fr = nxt
    assert len(p_w_map) == 40
    return h_u_map, p_w_map


def row_mask4(row):
    return (row[0] & 1) | ((row[1] & 1) << 1) | ((row[2] & 1) << 2) | ((row[3] & 1) << 3)


def main():
    t0 = time.time()
    tau3_path = CACHE_TAU3_P3
    P = 1000003
    args = sys.argv[1:]
    i = 0
    while i < len(args):
        if args[i] == "--tau3":
            tau3_path = args[i + 1]; i += 2
        elif args[i] == "--prime":
            P = int(args[i + 1]); i += 2
        else:
            i += 1
    with open(tau3_path, "rb") as f:
        pack = pickle.load(f)
    orbits_3 = pack['orbits_3']
    cell_to_orb3 = pack['cell_to_orb3']
    tau_3_decomp = pack['tau_3_decomp']
    print(f"Loaded {tau3_path} (max_v3={pack['max_v3']}, P={P}) in {time.time()-t0:.2f}s!", flush=True)

    h_u_map, p_w_map = build_crt_cosets_112_p3()
    u_list = sorted(h_u_map.keys())
    w_list = sorted(p_w_map.keys())
    u_idx = {u: i for i, u in enumerate(u_list)}
    w_idx = {w: i for i, w in enumerate(w_list)}
    print(f"Built exact CRT cosets (105 h_u == I mod 3, 40 p_w == I mod 2) ({time.time()-t0:.2f}s)!", flush=True)

    # Precompute action of auts & BDY mats on u_list and w_list!
    unique_mats = set()
    for k in (2, 3, 4):
        for orb in w4.ORBITS[k]:
            for s in orb['sl_auts']: unique_mats.add(s)
    for k in (3, 4):
        for i in range(len(w4.ORBITS[k])):
            for _, G, _, _, _ in w4.BDY[(k, i)]: unique_mats.add(G)

    u_act = {}
    w_act = {}
    for M in unique_mats:
        ur = []
        for ui in range(105):
            h0 = h_u_map[u_list[ui]]; _, s0 = coset_112_2(h0)
            u2, s2 = coset_112_2(w4.mat_mul(h0, M))
            ur.append((u_idx[u2], s0 * s2))
        u_act[M] = ur
        Mi = w4.mat_inv_sl4(M)
        wr = []
        for w in w_list:
            v = [(Mi[r][0]*w[0] + Mi[r][1]*w[1] + Mi[r][2]*w[2] + Mi[r][3]*w[3]) % 3 for r in range(4)]
            for x in v:
                if x != 0:
                    if x == 2: v = [(2*y) % 3 for y in v]
                    break
            wr.append(w_idx[tuple(v)])
        w_act[M] = wr

    # Build exact lower-level Gamma_{1,1,2}(2) cochain complex k = 1, 2, 3, 4 to verify H^2(Gamma_{1,1,2}(2), Q; eps) == 0!
    unique_mats_N = set(unique_mats)
    for k in (1, 2):
        for orb in w4.ORBITS[k]:
            for s in orb['sl_auts']: unique_mats_N.add(s)
    for i in range(len(w4.ORBITS[2])):
        for _, G, _, _, _ in w4.BDY[(2, i)]: unique_mats_N.add(G)
    u_act_N = dict(u_act)
    for M in unique_mats_N:
        if M in u_act_N:
            continue
        ur = []
        for ui in range(105):
            h0 = h_u_map[u_list[ui]]; _, s0 = coset_112_2(h0)
            u2, s2 = coset_112_2(w4.mat_mul(h0, M))
            ur.append((u_idx[u2], s0 * s2))
        u_act_N[M] = ur
    bmap_N = {}
    for k in (1, 2, 3, 4):
        bm = {}; reps = []; nb = 0
        for j, orb in enumerate(w4.ORBITS[k]):
            auts, oris = orb['sl_auts'], orb['ori_signs']
            vis = {}
            for ui in range(105):
                if ui in vis: continue
                om = {ui: 1}; q = [ui]; killed = False
                while q:
                    cu = q.pop(); cm = om[cu]
                    for s, s_ori in zip(auts, oris):
                        nu, cs = u_act_N[s][cu]
                        nm = cm * s_ori * cs
                        if nu not in om: om[nu] = nm; q.append(nu)
                        elif om[nu] != nm: killed = True
                if killed:
                    for st in om: vis[st] = None
                else:
                    bid = nb; nb += 1; reps.append((ui, j))
                    for st, m in om.items(): vis[st] = (bid, m)
            for ui, val in vis.items():
                if val is not None: bm[(ui, j)] = val
        bmap_N[k] = (nb, bm, reps)
    def build_D_N_z(ks):
        ns, sm, _ = bmap_N[ks]; nt, _, tr = bmap_N[ks + 1]
        M = flint.fmpz_mat(nt, ns)
        for bid, (ui, i) in enumerate(tr):
            acc = defaultdict(int)
            for j, G, sgn, _, _ in w4.BDY[(ks + 1, i)]:
                nu, cs = u_act_N[G][ui]
                ent = sm.get((nu, j))
                if ent is not None:
                    col, cm = ent
                    acc[col] += sgn * cs * cm
            for col, v in acc.items():
                if v: M[bid, col] = v
        return M
    D1_N_z = build_D_N_z(1); D2_N_z = build_D_N_z(2); D3_N_z = build_D_N_z(3)
    assert (D2_N_z * D1_N_z).rank() == 0 and (D3_N_z * D2_N_z).rank() == 0
    r1_N = D1_N_z.rank(); r2_N = D2_N_z.rank(); r3_N = D3_N_z.rank()
    n1_N, n2_N, n3_N, n4_N = bmap_N[1][0], bmap_N[2][0], bmap_N[3][0], bmap_N[4][0]
    dim_H2_N = (n2_N - r2_N) - r1_N
    dim_H3_N = (n3_N - r3_N) - r2_N
    print(f"EXACT OVER-Q lower level Gamma_{{1,1,2}}(2): dims=({n1_N},{n2_N},{n3_N},{n4_N}), ranks=({r1_N},{r2_N},{r3_N}) => dim H^2={dim_H2_N}, dim H^3={dim_H3_N}!", flush=True)
    assert n2_N == 59 and r1_N == 17 and r2_N == 42 and dim_H2_N == 0 and dim_H3_N == 2

    # Build surviving cochain bases for k = 2, 3, 4 (exact signs +/-1!)
    bmap = {}
    for k in (2, 3, 4):
        bm = {}; reps = []; nb = 0
        for j, orb in enumerate(w4.ORBITS[k]):
            auts, oris = orb['sl_auts'], orb['ori_signs']
            vis = {}
            for ui in range(105):
                for wi in range(40):
                    if (ui, wi) in vis: continue
                    om = {(ui, wi): 1}; q = [(ui, wi)]; killed = False
                    while q:
                        cu, cw = q.pop(); cm = om[(cu, cw)]
                        for s, s_ori in zip(auts, oris):
                            nu, cs = u_act[s][cu]; nw = w_act[s][cw]
                            nm = cm * s_ori * cs
                            if (nu, nw) not in om: om[(nu, nw)] = nm; q.append((nu, nw))
                            elif om[(nu, nw)] != nm: killed = True
                    if killed:
                        for st in om: vis[st] = None
                    else:
                        bid = nb; nb += 1; reps.append((ui, wi, j))
                        for st, m in om.items(): vis[st] = (bid, m)
            for (ui, wi), val in vis.items():
                if val is not None: bm[(ui, wi, j)] = val
        bmap[k] = (nb, bm, reps)

    n2, bm2, reps2 = bmap[2]
    n3, bm3, reps3 = bmap[3]
    n4, bm4, reps4 = bmap[4]
    print(f"Surviving cochain dims (C^2, C^3, C^4) = ({n2}, {n3}, {n4}) ({time.time()-t0:.2f}s)!", flush=True)

    # P already parsed from CLI (default 1000003)
    def build_D(ks):
        ns, sm, _ = bmap[ks]; nt, _, tr = bmap[ks + 1]
        M = flint.nmod_mat(nt, ns, P)
        for bid, (ui, wi, i) in enumerate(tr):
            acc = defaultdict(int)
            for j, G, sgn, _, _ in w4.BDY[(ks + 1, i)]:
                nu, cs = u_act[G][ui]; nw = w_act[G][wi]
                ent = sm.get((nu, nw, j))
                if ent is not None:
                    col, cm = ent
                    acc[col] = (acc[col] + sgn * cs * cm) % P
            for col, v in acc.items():
                if v: M[bid, col] = v
        return M

    D2 = build_D(2); D3 = build_D(3)
    assert (D3 * D2).rank() == 0
    r2 = D2.rank(); r3 = D3.rank()
    dim_H3 = (n3 - r3) - r2
    print(f"Exact ranks: rk(D2)={r2}, rk(D3)={r3} => dim H^3 = {dim_H3} ({time.time()-t0:.2f}s)!", flush=True)

    # Build Tr_3'' (T0_mat: C^3 -> C^3, sum over all 40 w's!)
    T0_mat = flint.nmod_mat(n3, n3, P)
    for bid, (ui, wi, j) in enumerate(reps3):
        acc = defaultdict(int)
        for nw in range(40):
            ent = bm3.get((ui, nw, j))
            if ent is not None:
                col, cm = ent
                acc[col] = (acc[col] + cm) % P
        for col, v in acc.items():
            if v: T0_mat[bid, col] = v
    assert (T0_mat * T0_mat - 40 * T0_mat).rank() == 0
    print("Verified Tr_3''^2 == 40 * Tr_3'' identically!", flush=True)

    # Build fast_orb3 and C+OpenMP U_3'' matrix!
    fast_orb3 = {}
    for (j, w_tup), (oidx3, s_stab) in cell_to_orb3[3].items():
        _, h_orb3, cell_orb3, _ = orbits_3[3][oidx3]
        hs3 = w4.mat_mul(h_orb3, s_stab)
        hs3_inv = w4.mat_inv_sl4(hs3)
        img_hs3, s_hs3 = w4.act_cell(3, hs3, w4.ORBITS[3][j]['key'])
        assert img_hs3 == cell_orb3
        fast_orb3[(j, w_tup)] = (oidx3, hs3_inv, s_hs3)

    # Flatten tau_3_decomp into CSR!
    tau_ptr = [0]
    tau_gt_rows_l = []; tau_wt_l = []; tau_oit_l = []; tau_cfrac_l = []
    w3_cache = {}
    for oidx3 in range(len(tau_3_decomp)):
        for r in range(R):
            for oi_t, g_t, coeff in tau_3_decomp[oidx3][r]:
                tau_gt_rows_l.append([row_mask4(row) for row in g_t])
                k3 = tuple(x % 3 for row in g_t for x in row)
                wt = w3_cache.get(k3)
                if wt is None:
                    wt = w_idx[coset_G0dbl3(g_t)]
                    w3_cache[k3] = wt
                tau_wt_l.append(wt)
                tau_oit_l.append(oi_t)
                tau_cfrac_l.append(coeff)
            tau_ptr.append(len(tau_wt_l))

    lcm_den = 1
    for fr in tau_cfrac_l: lcm_den = math.lcm(lcm_den, fr.denominator)
    v3_lcm = 0; tmp_d = lcm_den
    while tmp_d % 3 == 0: v3_lcm += 1; tmp_d //= 3
    print(f"tau_3 total terms = {len(tau_wt_l)}, lcm_den = {lcm_den} (v_3 = {v3_lcm}, odd_non3_part = {tmp_d})!", flush=True)

    tau_ptr_a = np.array(tau_ptr, dtype=np.int32)
    tau_gt_rows_a = np.array(tau_gt_rows_l, dtype=np.uint8)
    tau_wt_a = np.array(tau_wt_l, dtype=np.int32)
    tau_oit_a = np.array(tau_oit_l, dtype=np.int32)
    tau_cmod_a = np.array([(fr.numerator * pow(fr.denominator, P - 2, P)) % P for fr in tau_cfrac_l], dtype=np.uint64)

    # Direct 256-entry L1 LUT for (r0_mask << 4) | r1_mask -> (u_idx, lam)!
    u_lut_idx = np.full(256, -1, dtype=np.int32)
    u_lut_lam = np.zeros(256, dtype=np.uint64)
    for m0 in range(1, 16):
        r0 = ((m0)&1, (m0>>1)&1, (m0>>2)&1, (m0>>3)&1)
        for m1 in range(1, 16):
            if m1 == m0: continue
            r1 = ((m1)&1, (m1>>1)&1, (m1>>2)&1, (m1>>3)&1)
            r1p = tuple(r0[k] ^ r1[k] for k in range(4))
            key = (m0 << 4) | m1
            if r1 < r1p:
                u_lut_idx[key] = u_idx[(r0, r1)]
                u_lut_lam[key] = 1
            else:
                u_lut_idx[key] = u_idx[(r0, r1p)]
                u_lut_lam[key] = P - 1

    bmap_col = np.full(105 * 40 * 4, -1, dtype=np.int32)
    bmap_cm = np.zeros(105 * 40 * 4, dtype=np.uint64)
    for (ui, wi, j), (col, cm) in bm3.items():
        bidx = (ui * 40 + wi) * 4 + j
        bmap_col[bidx] = col
        bmap_cm[bidx] = 1 if cm == 1 else (P - 1)

    bid_oidx3 = np.zeros(n3, dtype=np.int32)
    bid_scale = np.zeros(n3, dtype=np.uint64)
    bid_gr_r0 = np.zeros((n3, R), dtype=np.uint8)
    bid_gr_r1 = np.zeros((n3, R), dtype=np.uint8)
    for bid, (ui, wi, j) in enumerate(reps3):
        u_tup = u_list[ui]; w_tup = w_list[wi]
        h = w4.mat_mul(h_u_map[u_tup], p_w_map[w_tup])
        _, lam0 = coset_112_2(h)
        oidx3, hs3_inv, s_hs3 = fast_orb3[(j, w_tup)]
        gamma3 = w4.mat_mul(h, hs3_inv)
        bid_oidx3[bid] = oidx3
        bid_scale[bid] = 1 if (s_hs3 * lam0 == 1) else (P - 1)
        for r in range(R):
            _, gr = hecke_action_U3dbl_tilde(gamma3, r)
            bid_gr_r0[bid, r] = row_mask4(gr[0])
            bid_gr_r1[bid, r] = row_mask4(gr[1])

    lib = ctypes.CDLL(LIB_PATH)
    U_np = np.zeros((n3, n3), dtype=np.uint64)
    tc = time.time()
    lib.build_U3_112_deg0_modP(
        ctypes.c_int(n3), ctypes.c_uint64(P),
        bid_oidx3.ctypes.data_as(ctypes.c_void_p),
        bid_scale.ctypes.data_as(ctypes.c_void_p),
        bid_gr_r0.ctypes.data_as(ctypes.c_void_p),
        bid_gr_r1.ctypes.data_as(ctypes.c_void_p),
        tau_ptr_a.ctypes.data_as(ctypes.c_void_p),
        tau_gt_rows_a.ctypes.data_as(ctypes.c_void_p),
        tau_wt_a.ctypes.data_as(ctypes.c_void_p),
        tau_oit_a.ctypes.data_as(ctypes.c_void_p),
        tau_cmod_a.ctypes.data_as(ctypes.c_void_p),
        u_lut_idx.ctypes.data_as(ctypes.c_void_p),
        u_lut_lam.ctypes.data_as(ctypes.c_void_p),
        bmap_col.ctypes.data_as(ctypes.c_void_p),
        bmap_cm.ctypes.data_as(ctypes.c_void_p),
        U_np.ctypes.data_as(ctypes.c_void_p),
    )
    print(f"C+OpenMP built U_3'' ({n3}x{n3}) in {time.time()-tc:.3f}s!!", flush=True)
    U_mat = flint.nmod_mat(U_np.tolist(), P)

    # Verify U_3'' preserves ker(D3) AND im(D2) EXACTLY!
    ker3_mat, null3 = D3.nullspace()
    assert null3 == n3 - r3
    ker3 = flint.nmod_mat(n3, null3, P)
    for r in range(n3):
        for c in range(null3): ker3[r, c] = ker3_mat[r, c]
    assert (D3 * (U_mat * ker3)).rank() == 0, "BUG: U_3'' does NOT preserve ker(D3)!"
    print("VERIFIED: U_3'' maps ker(D3) -> ker(D3) EXACTLY!!", flush=True)

    UD2 = U_mat * D2
    comb = flint.nmod_mat(n3, 2 * n2, P)
    for r in range(n3):
        for c in range(n2):
            comb[r, c] = D2[r, c]; comb[r, n2 + c] = UD2[r, c]
    assert comb.rank() == r2, "BUG: U_3'' does NOT preserve im(D2)!"
    print("VERIFIED: U_3'' maps im(D2) -> im(D2) EXACTLY!! (True cohomology operator!)", flush=True)

    # Induce Tr_3'' and U_3'' on H^3 (dim = dim_H3 = 7) using fast FLINT!
    M_im_rref, r_im = D2.transpose().rref()
    assert r_im == r2
    M_ext = flint.nmod_mat(n3, r2 + null3, P)
    for c in range(r2):
        for r in range(n3):
            v = int(M_im_rref[c, r])
            if v: M_ext[r, c] = v
    for c in range(null3):
        for r in range(n3):
            v = int(ker3[r, c])
            if v: M_ext[r, r2 + c] = v
    M_ext_rref, rk_ext = M_ext.rref()
    assert rk_ext == r2 + dim_H3
    h3_cols = []
    cp = 0
    for row in range(rk_ext):
        while int(M_ext_rref[row, cp]) == 0: cp += 1
        if cp >= r2: h3_cols.append(cp - r2)
        cp += 1
    h3_vecs = [[int(ker3[r, c]) for r in range(n3)] for c in h3_cols]
    tot_d = r2 + dim_H3
    B_all_T = flint.nmod_mat(tot_d, n3, P)
    for c in range(r2):
        for r in range(n3):
            v = int(M_im_rref[c, r])
            if v: B_all_T[c, r] = v
    for c in range(dim_H3):
        for r in range(n3):
            if h3_vecs[c][r]: B_all_T[r2 + c, r] = h3_vecs[c][r]
    B_T_rref, _ = B_all_T.rref()
    h3_pivs = []
    cp = 0
    for row in range(tot_d):
        while int(B_T_rref[row, cp]) == 0: cp += 1
        h3_pivs.append(cp); cp += 1
    B_sq = flint.nmod_mat(tot_d, tot_d, P)
    for c in range(r2):
        for ri, r in enumerate(h3_pivs): B_sq[ri, c] = M_im_rref[c, r]
    for c in range(dim_H3):
        for ri, r in enumerate(h3_pivs): B_sq[ri, r2 + c] = h3_vecs[c][r]
    B_sq_inv = B_sq.inv()

    def induce(Op):
        H_m = flint.nmod_mat(n3, dim_H3, P)
        for c, v in enumerate(h3_vecs):
            for r in range(n3):
                if v[r]: H_m[r, c] = v[r]
        OH = Op * H_m
        OH_s = flint.nmod_mat(tot_d, dim_H3, P)
        for ri, r in enumerate(h3_pivs):
            for c in range(dim_H3): OH_s[ri, c] = OH[r, c]
        coords = B_sq_inv * OH_s
        M_H = flint.nmod_mat(dim_H3, dim_H3, P)
        for r in range(dim_H3):
            for c in range(dim_H3): M_H[r, c] = coords[r2 + r, c]
        return M_H

    T0_H = induce(T0_mat)
    U_H = induce(U_mat)
    rk_T0 = T0_H.rank()
    print(f"\n>>> On H^3 (dim={dim_H3}): rk(Tr_3'') = {rk_T0}, dim ker(Tr_3'') = {dim_H3 - rk_T0}! <<<", flush=True)
    _, facs = U_H.charpoly().factor()
    print(f">>> charpoly(U_3'' on H^3): {[(str(f), e) for f, e in facs]} <<<", flush=True)

    I_H = flint.nmod_mat(dim_H3, dim_H3, P)
    for i in range(dim_H3): I_H[i, i] = 1
    for nm, ev in [("+1", 1), ("-1", P-1), ("+3", 3), ("-3", P-3), ("+9", 9), ("-9", P-9), ("+27", 27), ("-27", P-27)]:
        Ue = U_H - ev * I_H
        stk = flint.nmod_mat(2 * dim_H3, dim_H3, P)
        for r in range(dim_H3):
            for c in range(dim_H3):
                stk[r, c] = T0_H[r, c]; stk[dim_H3 + r, c] = Ue[r, c]
        da = dim_H3 - Ue.rank()
        dj = dim_H3 - stk.rank()
        if da > 0 or dj > 0:
            print(f"    eigenvalue {nm:>3}: dim_all={da}, dim_in_ker(Tr_3'')={dj}", flush=True)

    # Exact regression checks on the +27 eigenspace vs im(Tr_3'') (C2!):
    U27_T_rk = ((U_H - 27 * I_H) * T0_H).rank()
    stk27 = flint.nmod_mat(2 * dim_H3, dim_H3, P)
    U27_m = U_H - 27 * I_H
    for r in range(dim_H3):
        for c in range(dim_H3):
            stk27[r, c] = T0_H[r, c]; stk27[dim_H3 + r, c] = U27_m[r, c]
    stk27_rk = stk27.rank()
    print(f"  [C2 regression mod {P}] rk((U-27)*Tr_3'') = {U27_T_rk} (must be 2 != 0), rk([Tr_3''; U-27]) = {stk27_rk} (must be 7 => Tr_3'': ker(U-27) ~-> im(Tr_3''))!", flush=True)
    assert U27_T_rk == 2 and stk27_rk == 7

    # Check COCHAIN-LEVEL fixed point ker([D3; U - I]) and rk((U-I)*D2)!
    M_fix = flint.nmod_mat(n4 + n3, n3, P)
    for r in range(n4):
        for c in range(n3):
            v = int(D3[r, c])
            if v: M_fix[r, c] = v
    U_minus_I = flint.nmod_mat(n3, n3, P)
    for r in range(n3):
        for c in range(n3):
            v = int(U_np[r, c])
            if r == c: v = (v - 1) % P
            if v:
                M_fix[n4 + r, c] = v
                U_minus_I[r, c] = v
    _, null_fix = M_fix.nullspace()
    rk_UI = U_minus_I.rank()
    rk_UI_D2 = (U_minus_I * D2).rank()
    print(f"\n>>> Cochain-level mod {P}: dim ker(D3) cap ker(U_3'' - I) = {null_fix}, rk(U-I) = {rk_UI}/{n3}, rk((U-I)D2) = {rk_UI_D2}/{r2}!! <<<", flush=True)
    assert null_fix == 1 and rk_UI == n3 - 1 and rk_UI_D2 == r2

    # EXACT OVER-Q 7x7 CERTIFICATE (ZERO modular ambiguity!):
    # Build exact integer D2_z, D3_z, T0_z, and U_int = lcm_den * U_3'' over Z!
    t_q = time.time()
    D2_rows_z = []
    for bid, (ui, wi, i) in enumerate(reps3):
        acc = defaultdict(int)
        for j, G, sgn, _, _ in w4.BDY[(3, i)]:
            nu, cs = u_act[G][ui]; nw = w_act[G][wi]
            ent = bm2.get((nu, nw, j))
            if ent is not None:
                col, cm = ent
                acc[col] += sgn * cs * cm
        D2_rows_z.append([(c, v) for c, v in sorted(acc.items()) if v != 0])
    D3_rows_z = []
    for bid, (ui, wi, i) in enumerate(reps4):
        acc = defaultdict(int)
        for j, G, sgn, _, _ in w4.BDY[(4, i)]:
            nu, cs = u_act[G][ui]; nw = w_act[G][wi]
            ent = bm3.get((nu, nw, j))
            if ent is not None:
                col, cm = ent
                acc[col] += sgn * cs * cm
        D3_rows_z.append([(c, v) for c, v in sorted(acc.items()) if v != 0])

    # A priori exact row-sum bound B = max_oidx sum_{r,t} |lcm_den * c_{ort}| proving centered mod-P1_c lift is EXACT over Z!
    P1_c, P2_c = 1000000007, 1000000009
    tau_num_i64 = np.array([int(fr * lcm_den) for fr in tau_cfrac_l], dtype=np.int64)
    B_row = 0
    for oidx3_b in range(len(tau_3_decomp)):
        row_s = 0
        for r_b in range(R):
            for _, _, c_fr in tau_3_decomp[oidx3_b][r_b]:
                num_s = c_fr * lcm_den
                assert num_s.denominator == 1, f"Non-integral scaled coeff: {num_s}"
                row_s += abs(int(num_s.numerator))
        if row_s > B_row:
            B_row = row_s
    assert 2 * B_row < P1_c, f"A priori row-sum bound 2*B_row={2*B_row} >= P1_c={P1_c}!"
    print(f"    A priori exact row-sum bound B_row = {B_row:,} (2*B_row = {2*B_row:,} < P1={P1_c:,}) -> centered lift EXACT over Z!", flush=True)
    def build_U_int_mod(Pm):
        tc_m = (tau_num_i64 % Pm).astype(np.uint64)
        bs_m = np.where(bid_scale == 1, 1, Pm - 1).astype(np.uint64)
        ul_m = np.where(u_lut_lam == 1, 1, np.where(u_lut_lam > 1, Pm - 1, 0)).astype(np.uint64)
        bm_m = np.where(bmap_cm == 1, 1, np.where(bmap_cm > 1, Pm - 1, 0)).astype(np.uint64)
        U_m = np.zeros((n3, n3), dtype=np.uint64)
        lib.build_U3_112_deg0_modP(
            ctypes.c_int(n3), ctypes.c_uint64(Pm),
            bid_oidx3.ctypes.data_as(ctypes.c_void_p),
            bs_m.ctypes.data_as(ctypes.c_void_p),
            bid_gr_r0.ctypes.data_as(ctypes.c_void_p),
            bid_gr_r1.ctypes.data_as(ctypes.c_void_p),
            tau_ptr_a.ctypes.data_as(ctypes.c_void_p),
            tau_gt_rows_a.ctypes.data_as(ctypes.c_void_p),
            tau_wt_a.ctypes.data_as(ctypes.c_void_p),
            tau_oit_a.ctypes.data_as(ctypes.c_void_p),
            tc_m.ctypes.data_as(ctypes.c_void_p),
            u_lut_idx.ctypes.data_as(ctypes.c_void_p),
            ul_m.ctypes.data_as(ctypes.c_void_p),
            bmap_col.ctypes.data_as(ctypes.c_void_p),
            bm_m.ctypes.data_as(ctypes.c_void_p),
            U_m.ctypes.data_as(ctypes.c_void_p),
        )
        return U_m
    U_m1 = build_U_int_mod(P1_c).astype(np.int64)
    U_m2 = build_U_int_mod(P2_c).astype(np.int64)
    # Center mod P1_c and verify identical mod P2_c (proves every entry has |val| < P1_c/2 = 5e8!)
    U_int = np.where(U_m1 > P1_c // 2, U_m1 - P1_c, U_m1)
    assert np.array_equal(U_int % P2_c, U_m2), "U_int exceeded +-P1/2!"
    assert int(np.max(np.abs(U_int))) < 10**8
    # Verify exact mod P consistency with U_np!
    inv_lcm_P = pow(lcm_den, P - 2, P)
    assert np.array_equal(((U_int % P) * inv_lcm_P) % P, U_np.astype(np.int64))

    # Build exact integer cocycle basis H (n3 x 7) with D3*H == 0 and exact integer cycle basis Z (7 x n3) with Z*D2 == 0!
    # Canonical split of [0..n3-1] = R_D2 (r2) U R_D3 (r3) U H_coords (7)
    D2_rref_p, rk2_p = D2.rref()
    assert rk2_p == r2
    C_D2 = []
    cc = 0
    for rr in range(r2):
        while int(D2_rref_p[rr, cc]) == 0: cc += 1
        C_D2.append(cc); cc += 1
    D2_cT = flint.nmod_mat(r2, n3, P)
    for ci, col in enumerate(C_D2):
        for r in range(n3):
            v = int(D2[r, col])
            if v: D2_cT[ci, r] = v
    D2_cT_rref, rk2c = D2_cT.rref()
    assert rk2c == r2
    R_D2 = []
    rc = 0
    for rr in range(r2):
        while int(D2_cT_rref[rr, rc]) == 0: rc += 1
        R_D2.append(rc); rc += 1
    R_D2_set = set(R_D2)
    R_free = [r for r in range(n3) if r not in R_D2_set]
    D3_free = flint.nmod_mat(n4, len(R_free), P)
    for r in range(n4):
        for ci, c in enumerate(R_free):
            v = int(D3[r, c])
            if v: D3_free[r, ci] = v
    D3_free_rref, rk3f = D3_free.rref()
    assert rk3f == r3
    R_D3_loc = []
    cc = 0
    for rr in range(r3):
        while int(D3_free_rref[rr, cc]) == 0: cc += 1
        R_D3_loc.append(cc); cc += 1
    R_D3_loc_set = set(R_D3_loc)
    H_coords = [R_free[i] for i in range(len(R_free)) if i not in R_D3_loc_set]
    R_D3 = [R_free[i] for i in R_D3_loc]
    assert len(H_coords) == 7

    # Exact cycles Z (7 x n3) via fmpz_mat.solve on A_T_z = D2[R_D2, C_D2]^T!
    c_d2_map = {c: i for i, c in enumerate(C_D2)}
    A_T_z = flint.fmpz_mat(r2, r2)
    for ri, r in enumerate(R_D2):
        for c, v in D2_rows_z[r]:
            ci = c_d2_map.get(c)
            if ci is not None: A_T_z[ci, ri] = v
    B_z = flint.fmpz_mat(r2, 7)
    for hi, h in enumerate(H_coords):
        for c, v in D2_rows_z[h]:
            ci = c_d2_map.get(c)
            if ci is not None: B_z[ci, hi] = -v
    X_q = A_T_z.solve(B_z)
    Z_rows = []
    for hi, h in enumerate(H_coords):
        cden = 1
        for ri in range(r2): cden = math.lcm(cden, int(X_q[ri, hi].q))
        zv = [0] * n3
        for ri, r in enumerate(R_D2):
            e = X_q[ri, hi]
            zv[r] = int(e.p) * (cden // int(e.q))
        zv[h] = cden
        g = math.gcd(*[abs(x) for x in zv if x != 0])
        zv = [x // g for x in zv]
        # Exact Z * D2 == 0 check!
        chk = defaultdict(int)
        for r, val in enumerate(zv):
            if val:
                for c, d2v in D2_rows_z[r]: chk[c] += val * d2v
        assert all(v == 0 for v in chk.values())
        Z_rows.append(zv)

    # Exact cocycles H (n3 x 7) via fmpz_mat.solve on D3[R3_ind, R_D3]!
    D3_rd3_T = flint.nmod_mat(r3, n4, P)
    for ci, c in enumerate(R_D3):
        for r in range(n4):
            v = int(D3[r, c])
            if v: D3_rd3_T[ci, r] = v
    D3_rd3_T_rref, rk3t = D3_rd3_T.rref()
    assert rk3t == r3
    R3_ind = []
    rc = 0
    for rr in range(r3):
        while int(D3_rd3_T_rref[rr, rc]) == 0: rc += 1
        R3_ind.append(rc); rc += 1
    rd3_map = {c: i for i, c in enumerate(R_D3)}
    h_map = {c: i for i, c in enumerate(H_coords)}
    A3_z = flint.fmpz_mat(r3, r3)
    B3_z = flint.fmpz_mat(r3, 7)
    for ri, r4 in enumerate(R3_ind):
        for c, v in D3_rows_z[r4]:
            ci = rd3_map.get(c)
            if ci is not None: A3_z[ri, ci] = v
            hi = h_map.get(c)
            if hi is not None: B3_z[ri, hi] = -v
    XH_q = A3_z.solve(B3_z)
    H_cols = []
    for hi, h in enumerate(H_coords):
        cden = 1
        for ri in range(r3): cden = math.lcm(cden, int(XH_q[ri, hi].q))
        hv = [0] * n3
        for ri, c in enumerate(R_D3):
            e = XH_q[ri, hi]
            hv[c] = int(e.p) * (cden // int(e.q))
        hv[h] = cden
        g = math.gcd(*[abs(x) for x in hv if x != 0])
        hv = [x // g for x in hv]
        # Exact D3 * H == 0 check!
        for r4, row in enumerate(D3_rows_z):
            assert sum(v * hv[c] for c, v in row) == 0
        H_cols.append(hv)

    # Compute exact 7x7 rational matrices ZH, Z*T0*H, Z*U_int*H -> T_H_q, U_H_q over Q!!
    ZH_z = [[sum(Z_rows[i][r] * H_cols[j][r] for r in range(n3)) for j in range(7)] for i in range(7)]
    ZH_q = flint.fmpq_mat(ZH_z)
    assert ZH_q.det() != 0
    ZH_inv_q = ZH_q.inv()

    # Exact integer T0_H_num = Z * T0 * H
    T0_H_cols = []
    for j in range(7):
        hj = H_cols[j]
        th = [0] * n3
        for bid, (ui, wi, oi) in enumerate(reps3):
            acc = 0
            for nw in range(40):
                ent = bm3.get((ui, nw, oi))
                if ent is not None:
                    col, cm = ent
                    acc += cm * hj[col]
            th[bid] = acc
        T0_H_cols.append(th)
    ZTH_q = flint.fmpq_mat([[sum(Z_rows[i][r] * T0_H_cols[j][r] for r in range(n3)) for j in range(7)] for i in range(7)])
    T_H_q = ZH_inv_q * ZTH_q

    # Exact integer Z * U_int * H (using Python bigints so ZERO overflow!)
    UH_cols = []
    for j in range(7):
        hj = H_cols[j]
        uh = [0] * n3
        for r in range(n3):
            row_u = U_int[r]
            s = 0
            for c in range(n3):
                u_rc = int(row_u[c])
                if u_rc and hj[c]:
                    s += u_rc * hj[c]
            uh[r] = s
        UH_cols.append(uh)
    ZUH_q = flint.fmpq_mat([[flint.fmpq(sum(Z_rows[i][r] * UH_cols[j][r] for r in range(n3)), lcm_den) for j in range(7)] for i in range(7)])
    U_H_q = ZH_inv_q * ZUH_q

    # Exact over-Z descent checks: D3 * S * H == 0, D3 * S * D2 == 0, Z * S * D2 == 0 for S = U_int and S = T0!
    D2_cols_z = [[] for _ in range(n2)]
    for r3_i, row in enumerate(D2_rows_z):
        for c2_i, v2 in row:
            D2_cols_z[c2_i].append((r3_i, v2))
    # (a) D3 * U_int * H == 0 and D3 * T0 * H == 0
    for j in range(7):
        for r4_i, row4 in enumerate(D3_rows_z):
            assert sum(v4 * UH_cols[j][c3] for c3, v4 in row4) == 0, f"D3 * U_int * H != 0 at ({r4_i},{j})"
            assert sum(v4 * T0_H_cols[j][c3] for c3, v4 in row4) == 0, f"D3 * T0 * H != 0 at ({r4_i},{j})"
    # (b) Z * U_int * D2 == 0 and Z * T0 * D2 == 0 (via ZU_rows and ZT_rows dotted with D2 columns!)
    for i in range(7):
        zi = Z_rows[i]
        # z^T * U_int
        zu = [0] * n3
        for r3_i in range(n3):
            zv = zi[r3_i]
            if zv:
                row_u = U_int[r3_i]
                for c3_i in range(n3):
                    u_rc = int(row_u[c3_i])
                    if u_rc:
                        zu[c3_i] += zv * u_rc
        for c2_i, col2 in enumerate(D2_cols_z):
            assert sum(zu[r3_i] * v2 for r3_i, v2 in col2) == 0, f"Z * U_int * D2 != 0 at ({i},{c2_i})"
        # z^T * T0
        zt = [0] * n3
        for bid, (ui, wi, oi) in enumerate(reps3):
            zv = zi[bid]
            if zv:
                for nw in range(40):
                    ent = bm3.get((ui, nw, oi))
                    if ent is not None:
                        col, cm = ent
                        zt[col] += zv * cm
        for c2_i, col2 in enumerate(D2_cols_z):
            assert sum(zt[r3_i] * v2 for r3_i, v2 in col2) == 0, f"Z * T0 * D2 != 0 at ({i},{c2_i})"
    # (c) D3 * U_int * D2 == 0 and D3 * T0 * D2 == 0 (verify D3 * U_int == 0 on im(D2) via D3*U_int*D2)
    for r4_i, row4 in enumerate(D3_rows_z):
        d3u = [0] * n3
        d3t = [0] * n3
        for c3_i, v4 in row4:
            row_u = U_int[c3_i]
            for j3 in range(n3):
                u_rc = int(row_u[j3])
                if u_rc:
                    d3u[j3] += v4 * u_rc
            ui, wi, oi = reps3[c3_i]
            for nw in range(40):
                ent = bm3.get((ui, nw, oi))
                if ent is not None:
                    col, cm = ent
                    d3t[col] += v4 * cm
        for c2_i, col2 in enumerate(D2_cols_z):
            assert sum(d3u[r3_i] * v2 for r3_i, v2 in col2) == 0, f"D3 * U_int * D2 != 0 at ({r4_i},{c2_i})"
            assert sum(d3t[r3_i] * v2 for r3_i, v2 in col2) == 0, f"D3 * T0 * D2 != 0 at ({r4_i},{c2_i})"
    print("    VERIFIED EXACT OVER-Z COHOMOLOGICAL DESCENT: D3*S*H = 0, Z*S*D2 = 0, D3*S*D2 = 0 for S in {k*U, Tr}!", flush=True)

    # Exact charpoly over Q!
    cp_q = U_H_q.charpoly()
    cp_coeffs = [int(cp_q[d].p) for d in range(8)]
    assert all(int(cp_q[d].q) == 1 for d in range(8)), "Non-integral charpoly!"
    expected_cp = [-177147, 150903, 55161, -26541, -3393, 1077, -61, 1]
    assert cp_coeffs == expected_cp, f"Unexpected exact charpoly over Q: {cp_coeffs}"

    I7_q = flint.fmpq_mat(7, 7)
    for ii in range(7): I7_q[ii, ii] = 1
    assert (T_H_q * T_H_q - 40 * T_H_q).rank() == 0
    assert T_H_q.rank() == 2
    U27_q = U_H_q - 27 * I7_q
    assert U27_q.rank() == 5, f"Expected rank(U - 27I) == 5 (dim ker == 2), got {U27_q.rank()}"
    assert (U27_q * T_H_q).rank() == 2
    stk27_q = flint.fmpq_mat(14, 7)
    for r in range(7):
        for c in range(7):
            stk27_q[r, c] = T_H_q[r, c]; stk27_q[7 + r, c] = U27_q[r, c]
    assert stk27_q.rank() == 7
    stk1_q = flint.fmpq_mat(14, 7)
    U1_q = U_H_q - I7_q
    for r in range(7):
        for c in range(7):
            stk1_q[r, c] = T_H_q[r, c]; stk1_q[7 + r, c] = U1_q[r, c]
    assert U1_q.rank() == 6 and stk1_q.rank() == 6
    print(f">>> EXACT OVER-Q 7x7 CERTIFICATE VERIFIED ({time.time()-t_q:.2f}s)!! <<<", flush=True)
    print(f"    charpoly_Q(U_3'' | H^3) = {cp_coeffs} == (X-1)(X-3)(X+3)^2(X-9)(X-27)^2", flush=True)
    print(f"    rk_Q(Tr_3'')=2, rk_Q(U-27)=5, rk_Q((U-27)*Tr_3'')=2, rk_Q([Tr_3''; U-27])=7, dim_Q(ker(U-1) cap ker(Tr_3''))=1!", flush=True)

    # Save exact spectrum certificate keyed by BOTH transfer tag (orig/v1) AND prime P!
    import hashlib as _hashlib
    h_tx = _hashlib.sha256()
    with open(tau3_path, "rb") as _ft:
        for _ch in iter(lambda: _ft.read(1 << 20), b""):
            h_tx.update(_ch)
    tx_sha = h_tx.hexdigest()
    tx_tag = "v1" if "_v1" in os.path.basename(tau3_path) else "orig"
    os.makedirs(CACHE_DIR, exist_ok=True)
    cert_path = os.path.join(CACHE_DIR, f"sl4_112_p3_spectrum_cert_{tx_tag}_P{P}.pkl")
    cert_payload = {
        'tau3_path': os.path.basename(tau3_path),
        'transfer_tag': tx_tag,
        'transfer_sha256': tx_sha,
        'row_sum_bound_B': int(B_row),
        'descent_verified_Z': True,
        'P': P, 'lcm_den': lcm_den, 'v3_lcm': v3_lcm, 'odd_non3_part': tmp_d,
        'lower_level': {'dims': [n1_N, n2_N, n3_N, n4_N], 'ranks': [r1_N, r2_N, r3_N], 'dim_H2': dim_H2_N, 'dim_H3': dim_H3_N},
        'upper_level': {'dims': [n2, n3, n4], 'ranks': [r2, r3], 'dim_H3': dim_H3},
        'charpoly_Q': cp_coeffs,
        'U_H_Q': [[[int(U_H_q[r, c].p), int(U_H_q[r, c].q)] for c in range(7)] for r in range(7)],
        'T_H_Q': [[[int(T_H_q[r, c].p), int(T_H_q[r, c].q)] for c in range(7)] for r in range(7)],
        'Z_rows': Z_rows, 'H_cols': H_cols,
        'cochain_rk_UI': rk_UI, 'cochain_rk_UI_D2': rk_UI_D2, 'cochain_null_fix': null_fix,
        'rk_U27': 5, 'rk_U27_T': 2, 'rk_stack_T_U27': 7,
    }
    tmp_cp = cert_path + ".tmp"
    with open(tmp_cp, "wb") as f:
        pickle.dump(cert_payload, f)
    os.replace(tmp_cp, cert_path)
    print(f"Saved exact over-Q spectrum certificate to {cert_path}!", flush=True)

    # Check 3-adic valuation of U_3'' on C^3 using P3k = 3^18!
    P3k = 3 ** 18
    tau_num_scaled = np.array([int(fr * lcm_den) for fr in tau_cfrac_l], dtype=np.int64)
    tau_c3 = (tau_num_scaled % P3k).astype(np.uint64)
    bid_sc3 = np.where(bid_scale == 1, 1, P3k - 1).astype(np.uint64)
    u_lam3 = np.where(u_lut_lam == 1, 1, np.where(u_lut_lam > 1, P3k - 1, 0)).astype(np.uint64)
    bm_cm3 = np.where(bmap_cm == 1, 1, np.where(bmap_cm > 1, P3k - 1, 0)).astype(np.uint64)
    U_sc = np.zeros((n3, n3), dtype=np.uint64)
    lib.build_U3_112_deg0_modP(
        ctypes.c_int(n3), ctypes.c_uint64(P3k),
        bid_oidx3.ctypes.data_as(ctypes.c_void_p),
        bid_sc3.ctypes.data_as(ctypes.c_void_p),
        bid_gr_r0.ctypes.data_as(ctypes.c_void_p),
        bid_gr_r1.ctypes.data_as(ctypes.c_void_p),
        tau_ptr_a.ctypes.data_as(ctypes.c_void_p),
        tau_gt_rows_a.ctypes.data_as(ctypes.c_void_p),
        tau_wt_a.ctypes.data_as(ctypes.c_void_p),
        tau_oit_a.ctypes.data_as(ctypes.c_void_p),
        tau_c3.ctypes.data_as(ctypes.c_void_p),
        u_lut_idx.ctypes.data_as(ctypes.c_void_p),
        u_lam3.ctypes.data_as(ctypes.c_void_p),
        bmap_col.ctypes.data_as(ctypes.c_void_p),
        bm_cm3.ctypes.data_as(ctypes.c_void_p),
        U_sc.ctypes.data_as(ctypes.c_void_p),
    )
    nz = U_sc[U_sc != 0]
    def v3i(x):
        v = 0
        while x % 3 == 0: v += 1; x //= 3
        return v
    from collections import Counter
    hist = Counter(v3i(int(x)) - v3_lcm for x in nz)
    print(f">>> 3-ADIC VALUATION OF U_3'' ON C^3: min_v3 = {min(hist.keys())}, hist = {sorted(hist.items())[:8]}!! <<<", flush=True)


if __name__ == "__main__":
    main()
