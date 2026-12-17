#!/usr/bin/env python3
"""
Exact Over-Q Fixed-Seed Certificate for Paper 17 (Section 4.4 of Round 3 Audit):
Solves the pinned 2,584-variable exact rational fixed-point system
    (U_3'' - I) v = 0,   v[0] = 1
directly over Q via python-flint (fmpz_mat.solve) on the surviving degree-3
cochain space C^3(W_4 / Gamma, Q; eps), clears the common denominator den_Q
(prime to 3), and certifies over Z:
  1. D_3 * num_Q == 0  (exact cocycle over Z),
  2. U_{sc, v1} * num_Q == lcm_v1 * num_Q  AND  U_{sc, orig} * num_Q == lcm_orig * num_Q,
  3. Z * Tr_3'' * num_Q == 0  (zero trace class in H^3(Gamma_{1,1,2}(2), Q; eps)),
  4. gcd(den_Q, 3) == 1  and exact mod-3^24 reduction equals the cold seed Phi_0^*
     on all 2,584 surviving coordinates (and all 2,726 orbits of Phi0_full),
  5. Pairing the exact rational seed against the 1,153 saturated integral 3-cycles
     recovers the exact rational period Omega_Q whose mod-3^24 reduction agrees
     with Omega_true = 3^1 * u_Omega (mod 3^23 -> mod 3^22).
"""
import ctypes
import hashlib
import math
import os
import pickle
import sys
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np

if os.environ.get("PAPER17_USE_REPO_PYLIBS") == "1":
    cur = os.path.dirname(os.path.abspath(__file__))
    for _ in range(8):
        cand = os.path.join(cur, ".pylibs")
        if os.path.isdir(cand):
            if cand not in sys.path:
                sys.path.insert(0, cand)
            break
        nxt = os.path.dirname(cur)
        if nxt == cur:
            break
        cur = nxt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import flint
import sl4_w4_engine as w4
from sl4_build_tau3_p3 import coset_G0dbl3, hecke_action_U3dbl_tilde, R
from sl4_u3_spectrum_112 import build_crt_cosets_112_p3, coset_112_2, chi_112_2, row_mask4

CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache"))
LIB_PATH = os.path.join(os.environ.get("SL4_LIB_DIR", os.path.dirname(os.path.abspath(__file__))), "libsl4_fast_mod3k.so")
OUT_RAT_SEED = os.path.join(CACHE_DIR, "sl4_p3_112_exact_rational_seed.pkl")
MOD = 3 ** 24


def build_exact_cochain_operators(cache_dir=None, lib_path=None):
    """Independently build exact integer D2, D3, Tr_3'', U_{sc, orig}, and U_{sc, v1} on surviving C^3 (n3=2,584)."""
    cdir = cache_dir or CACHE_DIR
    lpath = lib_path or LIB_PATH
    with open(os.path.join(cdir, "sl4_tau3_G0dbl_p3.pkl"), "rb") as f:
        pack_orig = pickle.load(f)
    with open(os.path.join(cdir, "sl4_tau3_G0dbl_p3_v1.pkl"), "rb") as f:
        pack_v1 = pickle.load(f)

    h_u_map, p_w_map = build_crt_cosets_112_p3()
    u_list = sorted(h_u_map.keys())
    w_list = sorted(p_w_map.keys())
    u_idx = {u: i for i, u in enumerate(u_list)}
    w_idx = {w: i for i, w in enumerate(w_list)}

    unique_mats = set()
    for k in (2, 3, 4):
        for orb in w4.ORBITS[k]:
            for s in orb["sl_auts"]:
                unique_mats.add(s)
    for k in (3, 4):
        for i in range(len(w4.ORBITS[k])):
            for _, G, _, _, _ in w4.BDY[(k, i)]:
                unique_mats.add(G)

    u_act = {}
    w_act = {}
    for M in unique_mats:
        ur = []
        for ui in range(105):
            h0 = h_u_map[u_list[ui]]
            _, s0 = coset_112_2(h0)
            u2, s2 = coset_112_2(w4.mat_mul(h0, M))
            ur.append((u_idx[u2], s0 * s2))
        u_act[M] = ur
        Mi = w4.mat_inv_sl4(M)
        wr = []
        for w in w_list:
            v = [(Mi[r][0]*w[0] + Mi[r][1]*w[1] + Mi[r][2]*w[2] + Mi[r][3]*w[3]) % 3 for r in range(4)]
            for x in v:
                if x != 0:
                    if x == 2:
                        v = [(2 * y) % 3 for y in v]
                    break
            wr.append(w_idx[tuple(v)])
        w_act[M] = wr

    def build_surviving(k):
        bm = {}
        reps = []
        nb = 0
        for j, orb in enumerate(w4.ORBITS[k]):
            auts, oris = orb["sl_auts"], orb["ori_signs"]
            vis = {}
            for ui in range(105):
                for wi in range(40):
                    if (ui, wi) in vis:
                        continue
                    om = {(ui, wi): 1}
                    q = [(ui, wi)]
                    killed = False
                    while q:
                        cu, cw = q.pop()
                        cm = om[(cu, cw)]
                        for s, s_ori in zip(auts, oris):
                            nu, cs = u_act[s][cu]
                            nw = w_act[s][cw]
                            nm = cm * s_ori * cs
                            if (nu, nw) not in om:
                                om[(nu, nw)] = nm
                                q.append((nu, nw))
                            elif om[(nu, nw)] != nm:
                                killed = True
                    if killed:
                        for st in om:
                            vis[st] = None
                    else:
                        bid = nb
                        nb += 1
                        reps.append((ui, wi, j))
                        for st, m in om.items():
                            vis[st] = (bid, m)
            for (ui, wi), val in vis.items():
                if val is not None:
                    bm[(ui, wi, j)] = val
        return reps, bm

    reps2, bm2 = build_surviving(2)
    reps3, bm3 = build_surviving(3)
    reps4, bm4 = build_surviving(4)
    n2, n3, n4 = len(reps2), len(reps3), len(reps4)
    assert (n2, n3, n4) == (2152, 2584, 1503)

    D2_rows_z = []
    for ui, wi, i in reps3:
        acc = defaultdict(int)
        for j, G, sgn, _, _ in w4.BDY[(3, i)]:
            nu, cs = u_act[G][ui]
            nw = w_act[G][wi]
            ent = bm2.get((nu, nw, j))
            if ent is not None:
                col, cm = ent
                acc[col] += sgn * cs * cm
        D2_rows_z.append([(c, v) for c, v in sorted(acc.items()) if v != 0])

    D3_rows_z = []
    for ui, wi, i in reps4:
        acc = defaultdict(int)
        for j, G, sgn, _, _ in w4.BDY[(4, i)]:
            nu, cs = u_act[G][ui]
            nw = w_act[G][wi]
            ent = bm3.get((nu, nw, j))
            if ent is not None:
                col, cm = ent
                acc[col] += sgn * cs * cm
        D3_rows_z.append([(c, v) for c, v in sorted(acc.items()) if v != 0])

    # Exact integer trace operator Tr_3'' on surviving C^3 (each row sums over 40 p_w cosets)
    Tr_rows_z = []
    for bid, (ui, wi, i) in enumerate(reps3):
        acc = defaultdict(int)
        for nw in range(40):
            ent = bm3.get((ui, nw, i))
            if ent is not None:
                col, cm = ent
                acc[col] += cm
        Tr_rows_z.append([(c, v) for c, v in sorted(acc.items()) if v != 0])

    # Precompute C LUTs once
    u_lut_idx = np.full(256, -1, dtype=np.int32)
    u_lut_lam_sgn = np.zeros(256, dtype=np.int32)
    for r0m in range(16):
        r0 = ((r0m >> 0) & 1, (r0m >> 1) & 1, (r0m >> 2) & 1, (r0m >> 3) & 1)
        if not any(r0):
            continue
        for r1m in range(16):
            r1 = ((r1m >> 0) & 1, (r1m >> 1) & 1, (r1m >> 2) & 1, (r1m >> 3) & 1)
            if not any(r1) or r1 == r0:
                continue
            r1p = tuple(r0[j] ^ r1[j] for j in range(4))
            u_key, lam = ((r0, r1), 1) if r1 < r1p else ((r0, r1p), -1)
            if u_key in u_idx:
                key = (r0m << 4) | r1m
                u_lut_idx[key] = u_idx[u_key]
                u_lut_lam_sgn[key] = lam

    bmap_col = np.full(105 * 40 * 4, -1, dtype=np.int32)
    bmap_cm_sgn = np.zeros(105 * 40 * 4, dtype=np.int32)
    for (ui, wi, i), (col, cm) in bm3.items():
        idx_b = (ui * 40 + wi) * 4 + i
        bmap_col[idx_b] = col
        bmap_cm_sgn[idx_b] = cm

    lib = ctypes.CDLL(lpath)

    def build_U_int(pack_t):
        orbits_3 = pack_t["orbits_3"]
        cell_to_orb3 = pack_t["cell_to_orb3"]
        tau_3_decomp = pack_t["tau_3_decomp"]
        lcm_den = 1
        for oidx in range(len(tau_3_decomp)):
            for r in range(R):
                for _, _, c_fr in tau_3_decomp[oidx][r]:
                    lcm_den = math.lcm(lcm_den, c_fr.denominator)

        B_row = 0
        for oidx in range(len(tau_3_decomp)):
            row_s = 0
            for r in range(R):
                for _, _, c_fr in tau_3_decomp[oidx][r]:
                    num_s = c_fr * lcm_den
                    assert num_s.denominator == 1
                    row_s += abs(int(num_s.numerator))
            if row_s > B_row:
                B_row = row_s
        P1_c, P2_c = 1000000007, 1000000009
        assert 2 * B_row < P1_c

        fast_orb3 = {}
        for (j, w_tup), (oidx3, s_stab) in cell_to_orb3[3].items():
            _, h_orb3, cell_orb3, _ = orbits_3[3][oidx3]
            hs3 = w4.mat_mul(h_orb3, s_stab)
            hs3_inv = w4.mat_inv_sl4(hs3)
            img_hs3, s_hs3 = w4.act_cell(3, hs3, w4.ORBITS[3][j]["key"])
            assert img_hs3 == cell_orb3
            fast_orb3[(j, w_tup)] = (oidx3, hs3_inv, s_hs3)

        bid_oidx3 = np.zeros(n3, dtype=np.int32)
        bid_scale_sgn = np.zeros(n3, dtype=np.int32)
        bid_gr_r0 = np.zeros((n3, R), dtype=np.uint8)
        bid_gr_r1 = np.zeros((n3, R), dtype=np.uint8)
        for bid, (ui, wi, j) in enumerate(reps3):
            u_tup = u_list[ui]
            w_tup = w_list[wi]
            h = w4.mat_mul(h_u_map[u_tup], p_w_map[w_tup])
            _, lam0 = coset_112_2(h)
            oidx3, hs3_inv, s_hs3 = fast_orb3[(j, w_tup)]
            gamma3 = w4.mat_mul(h, hs3_inv)
            bid_oidx3[bid] = oidx3
            bid_scale_sgn[bid] = s_hs3 * lam0
            for r in range(R):
                _, gr = hecke_action_U3dbl_tilde(gamma3, r)
                bid_gr_r0[bid, r] = row_mask4(gr[0])
                bid_gr_r1[bid, r] = row_mask4(gr[1])

        tau_ptr = [0]
        tau_gt_rows = []
        tau_wt = []
        tau_oit = []
        tau_num = []
        w3_cache = {}
        for oidx in range(len(tau_3_decomp)):
            for r in range(R):
                for oi_t, g_t, c_fr in tau_3_decomp[oidx][r]:
                    tau_gt_rows.extend([row_mask4(g_t[row_i]) for row_i in range(4)])
                    k3 = tuple(x % 3 for row in g_t for x in row)
                    wt = w3_cache.get(k3)
                    if wt is None:
                        wt = w_idx[coset_G0dbl3(g_t)]
                        w3_cache[k3] = wt
                    tau_wt.append(wt)
                    tau_oit.append(oi_t)
                    tau_num.append(int(c_fr * lcm_den))
                tau_ptr.append(len(tau_oit))
        tau_ptr_a = np.array(tau_ptr, dtype=np.int32)
        tau_gt_rows_a = np.array(tau_gt_rows, dtype=np.uint8)
        tau_wt_a = np.array(tau_wt, dtype=np.int32)
        tau_oit_a = np.array(tau_oit, dtype=np.int32)
        tau_num_a = np.array(tau_num, dtype=np.int64)

        def call_mod(Pm):
            tc_m = (tau_num_a % Pm).astype(np.uint64)
            bs_m = np.where(bid_scale_sgn == 1, 1, Pm - 1).astype(np.uint64)
            ul_m = np.where(u_lut_lam_sgn == 1, 1, np.where(u_lut_lam_sgn == -1, Pm - 1, 0)).astype(np.uint64)
            bm_m = np.where(bmap_cm_sgn == 1, 1, np.where(bmap_cm_sgn == -1, Pm - 1, 0)).astype(np.uint64)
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

        U_m1 = call_mod(P1_c).astype(np.int64)
        U_m2 = call_mod(P2_c).astype(np.int64)
        U_int = np.where(U_m1 > P1_c // 2, U_m1 - P1_c, U_m1)
        assert np.array_equal(U_int % P2_c, U_m2)
        return U_int, lcm_den, B_row

    lam_h_u = [coset_112_2(h_u_map[u])[1] for u in u_list]

    def D2_prep_rows_fn(alive3_list, orbs_G3_list):
        u_act_p = {}
        for M in unique_mats:
            ur_p = []
            for ui in range(105):
                u2, s2 = coset_112_2(w4.mat_mul(h_u_map[u_list[ui]], M))
                ui2 = u_idx[u2]
                ur_p.append((ui2, s2 * lam_h_u[ui2]))
            u_act_p[M] = ur_p
        bm2_p = {}
        n2_p = 0
        for j, orb in enumerate(w4.ORBITS[2]):
            auts, oris = orb["sl_auts"], orb["ori_signs"]
            vis = {}
            for ui in range(105):
                for wi in range(40):
                    if (ui, wi) in vis:
                        continue
                    om = {(ui, wi): 1}
                    q = [(ui, wi)]
                    killed = False
                    while q:
                        cu, cw = q.pop()
                        cm = om[(cu, cw)]
                        for s, s_ori in zip(auts, oris):
                            nu, cs = u_act_p[s][cu]
                            nw = w_act[s][cw]
                            nm = cm * s_ori * cs
                            if (nu, nw) not in om:
                                om[(nu, nw)] = nm
                                q.append((nu, nw))
                            elif om[(nu, nw)] != nm:
                                killed = True
                    if killed:
                        for st_ in om:
                            vis[st_] = None
                    else:
                        bid = n2_p
                        n2_p += 1
                        for st_, m in om.items():
                            vis[st_] = (bid, m)
            for (ui, wi), val in vis.items():
                if val is not None:
                    bm2_p[(ui, wi, j)] = val
        assert n2_p == n2
        rows = []
        for oid in alive3_list:
            ui, wi, j = orbs_G3_list[oid][:3]
            acc = defaultdict(int)
            for j2, G, sgn, _, _ in w4.BDY[(3, j)]:
                nu, cs = u_act_p[G][ui]
                nw = w_act[G][wi]
                ent = bm2_p.get((nu, nw, j2))
                if ent is not None:
                    col, cm = ent
                    acc[col] += sgn * cs * cm
            rows.append([(c, v) for c, v in sorted(acc.items()) if v != 0])
        return rows

    U_orig, lcm_orig, B_orig = build_U_int(pack_orig)
    U_v1, lcm_v1, B_v1 = build_U_int(pack_v1)
    return {
        "n2": n2, "n3": n3, "n4": n4,
        "reps3": reps3, "bm3": bm3, "lam_h_u": lam_h_u, "D2_prep_rows_fn": D2_prep_rows_fn,
        "D2_rows_z": D2_rows_z, "D3_rows_z": D3_rows_z, "Tr_rows_z": Tr_rows_z,
        "U_orig": U_orig, "lcm_orig": lcm_orig, "B_orig": B_orig,
        "U_v1": U_v1, "lcm_v1": lcm_v1, "B_v1": B_v1,
    }


def main():
    t0 = time.time()
    print("=== Building Exact Over-Q Pinned Fixed-Seed Certificate ===", flush=True)
    ops = build_exact_cochain_operators()
    n3 = ops["n3"]
    U_v1, k_v1 = ops["U_v1"], ops["lcm_v1"]
    U_orig, k_orig = ops["U_orig"], ops["lcm_orig"]
    D3_rows_z = ops["D3_rows_z"]
    D2_rows_z = ops["D2_rows_z"]
    Tr_rows_z = ops["Tr_rows_z"]
    print(f"  Built exact integer U_v1 (k={k_v1}, B={ops['B_v1']:,}) & U_orig (k={k_orig}, B={ops['B_orig']:,}) in {time.time()-t0:.2f}s!", flush=True)

    # Form A = U_v1 - k_v1 * I (2584 x 2584, rank = 2583). Find a non-pivot row modulo P = 1000003!
    A_int = U_v1.copy()
    for i in range(n3):
        A_int[i, i] -= k_v1
    P_piv = 1000003
    # Transpose A[:, 1:] to find 2583 linearly independent rows!
    A_sub_T = flint.nmod_mat(n3 - 1, n3, P_piv)
    for r in range(n3):
        row = A_int[r]
        for c in range(1, n3):
            v = int(row[c]) % P_piv
            if v:
                A_sub_T[c - 1, r] = v
    rref_T, rk_T = A_sub_T.rref()
    assert rk_T == n3 - 1, f"Expected rank {n3 - 1} for A[:, 1:], got {rk_T}!"
    keep_rows = []
    cc = 0
    for rr in range(n3 - 1):
        while int(rref_T[rr, cc]) == 0:
            cc += 1
        keep_rows.append(cc)
        cc += 1
    assert len(keep_rows) == n3 - 1
    drop_row = next(r for r in range(n3) if r not in set(keep_rows))
    print(f"  Found nonsingular 2583x2583 submatrix (dropped row {drop_row}) in {time.time()-t0:.2f}s; solving over Q via FLINT...", flush=True)

    t_sol = time.time()
    M_z = flint.fmpz_mat(n3 - 1, n3 - 1)
    b_z = flint.fmpz_mat(n3 - 1, 1)
    for ri, r in enumerate(keep_rows):
        row = A_int[r]
        b_z[ri, 0] = -int(row[0])
        for c in range(1, n3):
            v = int(row[c])
            if v:
                M_z[ri, c - 1] = v
    # Use FLINT's exact rational solver M_z.solve(b_z) -> fmpq_mat (Dixon p-adic lifting under the hood)!
    y_q = M_z.solve(b_z)
    den_Q = 1
    for i in range(n3 - 1):
        den_Q = math.lcm(den_Q, int(y_q[i, 0].q))
    num_Q = [den_Q] + [int(y_q[i, 0].p) * (den_Q // int(y_q[i, 0].q)) for i in range(n3 - 1)]
    g_all = math.gcd(*[abs(x) for x in num_Q if x != 0])
    num_Q = [x // g_all for x in num_Q]
    den_Q //= g_all
    assert num_Q[0] == den_Q and den_Q > 0 and (den_Q % 3) != 0
    print(f"  SOLVED EXACTLY OVER Q in {time.time()-t_sol:.2f}s! den_Q bit_length = {den_Q.bit_length()}, gcd(den_Q, 3) = {math.gcd(den_Q, 3)}!", flush=True)

    # 1. Verify exact D_3 * num_Q == 0 over Z!
    for r, row in enumerate(D3_rows_z):
        s = sum(v * num_Q[c] for c, v in row)
        assert s == 0, f"D3 * num_Q != 0 at row {r}!"
    # 2. Verify exact U_v1 * num_Q == k_v1 * num_Q AND U_orig * num_Q == k_orig * num_Q over Z!
    for label, U_m, k_m in (("v1", U_v1, k_v1), ("orig", U_orig, k_orig)):
        for r in range(n3):
            row = U_m[r]
            nz = np.nonzero(row)[0]
            s = sum(int(row[c]) * num_Q[c] for c in nz)
            assert s == k_m * num_Q[r], f"U_{label} * num_Q != {k_m} * num_Q at row {r}!"
    print("  Verified EXACT over Z: D_3 * num_Q == 0, U_v1 * num_Q == k_v1 * num_Q, U_orig * num_Q == k_orig * num_Q!", flush=True)

    # 3. Align exact rational fixed seed from spectrum basis (reps3) to prep_v1 basis (alive3) and check mod 3^24!
    with open(os.path.join(CACHE_DIR, "sl4_p3_112_prep_v1.pkl"), "rb") as f:
        P_v1 = pickle.load(f)
    alive3 = [int(x) for x in P_v1["alive3"]]
    orbs_G3 = P_v1["orbs_G3"]
    Phi0_full = [int(x) for x in P_v1["Phi0_full"]]
    Phi0_alive = [Phi0_full[o] for o in alive3]

    # Exact basis-sign transformation from spectrum convention (basis scaled by lam0) to prep_v1 convention:
    bm3 = ops["bm3"]
    lam_h_u = ops["lam_h_u"]
    reps3 = ops["reps3"]
    # For spectrum rep bid = (u_r, w_r, j_r), prep basis element e_{(u,w,j)} relates to spec basis element via:
    #   e_spec(bid) = lam(h_{u_r}) * (u_r, w_r, j_r);  (u, w, j) = c_eff * (lam(h_{u_r})/lam(h_u)) * (u_r, w_r, j_r)
    #   => coordinate on prep orb oid=(u, w, j) equals c_eff * lam(h_u) * v_spec[bid] (up to one global scalar).
    num_Q_alive = [0] * n3
    for idx_al, oid in enumerate(alive3):
        ui_o, wi_o, j_o = orbs_G3[oid][:3]
        bid, c_eff = bm3[(ui_o, wi_o, j_o)]
        num_Q_alive[idx_al] = c_eff * lam_h_u[ui_o] * num_Q[bid]
    # Verify exact D_3 * num_Q_alive == 0 in prep_v1's bdy4_terms!
    al3_idx = {oid: idx for idx, oid in enumerate(alive3)}
    for oid4 in P_v1["alive4"]:
        s4 = sum(coef * num_Q_alive[al3_idx[oid3]] for coef, _, oid3 in P_v1["bdy4_terms"][oid4] if oid3 in al3_idx)
        assert s4 == 0, f"D3_prep * num_Q_alive != 0 at oid4={oid4}!"

    # Match normalization at pivot index 0 (alive3[0] == 0):
    assert num_Q_alive[0] % 3 != 0 and den_Q % 3 != 0
    seed_piv = Phi0_alive[0]
    scale_mod = (seed_piv * pow(num_Q_alive[0] % MOD, -1, MOD)) % MOD
    rebuilt_alive = [((x % MOD) * scale_mod) % MOD for x in num_Q_alive]
    assert rebuilt_alive == Phi0_alive, "Exact rational fixed seed mod 3^24 != cold seed Phi0_alive!"
    # Also verify all dead orbits in Phi0_full are 0!
    alive3_set = set(alive3)
    assert all(Phi0_full[o] == 0 for o in range(len(Phi0_full)) if o not in alive3_set)
    print(f"  EXACT 2,584/2,584 (and 2,726/2,726) coordinate match between rational fixed seed mod 3^24 and cold seed Phi_0^* (pivot={seed_piv})!", flush=True)

    # 4. Pair against saturated unimodular FLINT row-HNF cycles (in prep_v1 alive3 basis!) to recover exact rational period Omega_Q!
    with open(os.path.join(CACHE_DIR, "sl4_p3_112_primitive_period.pkl"), "rb") as f:
        pr = pickle.load(f)
    with open(os.path.join(CACHE_DIR, "sl4_112_p3_spectrum_cert_v1_P1000003.pkl"), "rb") as f:
        sc_v1 = pickle.load(f)
    # Verify exact Z * Tr_3'' * num_Q == 0 over Z!
    Tr_num = [sum(v * num_Q[c] for c, v in row) for row in Tr_rows_z]
    for zrow in sc_v1["Z_rows"]:
        assert sum(int(zrow[c]) * Tr_num[c] for c in range(n3)) == 0, "Z * Tr_3'' * num_Q != 0!"

    # Build D2 in prep_v1 alive3 basis (matching Psi_prim), pre-reduce +-1 pivots, then FLINT unimodular row-HNF!
    D2_prep_rows = ops["D2_prep_rows_fn"](alive3, orbs_G3)
    n2 = ops["n2"]
    row_d = []
    col_d = [defaultdict(int) for _ in range(n2)]
    for r, row in enumerate(D2_prep_rows):
        rd = {c: v for c, v in row if v != 0}
        row_d.append(rd)
        for c, v in rd.items():
            col_d[c][r] = v
    Psi_prim = [int(x) for x in pr["Psi_prim"]]
    g_content = int(pr["snf_global_content"])
    assert g_content == 576
    psi_vec = list(Psi_prim)
    num_vec = list(num_Q_alive)
    alive_r, alive_c = set(range(n3)), set(range(n2))
    unit_pivs = 0
    while True:
        best = None
        for r in alive_r:
            rd = row_d[r]
            if not rd or len(rd) > 6:
                continue
            for c, v in rd.items():
                if v == 1 or v == -1:
                    sc_val = (len(rd) - 1) * (len(col_d[c]) - 1)
                    if best is None or sc_val < best[0]:
                        best = (sc_val, r, c, v)
                        if sc_val == 0:
                            break
            if best is not None and best[0] == 0:
                break
        if best is None:
            for r in alive_r:
                rd = row_d[r]
                for c, v in rd.items():
                    if v == 1 or v == -1:
                        sc_val = (len(rd) - 1) * (len(col_d[c]) - 1)
                        if best is None or sc_val < best[0]:
                            best = (sc_val, r, c, v)
            if best is None:
                break
        _, pr_i, pc_i, pv = best
        alive_r.remove(pr_i)
        alive_c.remove(pc_i)
        unit_pivs += 1
        prow = dict(row_d[pr_i]); del prow[pc_i]
        pcol = dict(col_d[pc_i]); del pcol[pr_i]
        for c in prow:
            del col_d[c][pr_i]
        for r in pcol:
            del row_d[r][pc_i]
        p_psi = psi_vec[pr_i]
        p_num = num_vec[pr_i]
        for r, rv in pcol.items():
            fac = rv * pv
            psi_vec[r] -= fac * p_psi
            num_vec[r] -= fac * p_num
            rd = row_d[r]
            for c, cv in prow.items():
                nv = rd.get(c, 0) - fac * cv
                if nv == 0:
                    if c in rd:
                        del rd[c]
                        del col_d[c][r]
                else:
                    rd[c] = nv
                    col_d[c][r] = nv

    rem_r = sorted(r for r in alive_r if row_d[r])
    zero_r = sorted(r for r in alive_r if not row_d[r])
    rem_c = sorted(c for c in alive_c if col_d[c])
    c_map = {c: j for j, c in enumerate(rem_c)}
    M_rem = flint.fmpz_mat(len(rem_r), len(rem_c))
    for i, r in enumerate(rem_r):
        for c, v in row_d[r].items():
            M_rem[i, c_map[c]] = v
    H_rem, U_rem = M_rem.hnf(transform=True)
    assert U_rem * M_rem == H_rem and abs(int(U_rem.det())) == 1
    rk_rem = int(M_rem.rank())
    rk_d2 = unit_pivs + rk_rem
    assert rk_d2 == 1431
    kern_rows = [[int(U_rem[r_i, c_j]) for c_j in range(U_rem.ncols())] for r_i in range(rk_rem, U_rem.nrows())]

    def sat_pairings(vec):
        return [int(vec[i]) for i in zero_r] + [
            sum(x * int(vec[i]) for x, i in zip(row, rem_r))
            for row in kern_rows
        ]

    sat_a = sat_pairings(psi_vec)
    sat_b = sat_pairings(num_vec)
    assert len(sat_a) == 1153
    omega_rat_vals = set()
    for a, b_num in zip(sat_a, sat_b):
        if a == 0:
            assert b_num == 0
        else:
            assert a % g_content == 0
            omega_rat_vals.add(Fraction(seed_piv * b_num * g_content, num_Q_alive[0] * a))
    assert len(omega_rat_vals) == 1, f"Non-constant rational period across saturated cycles: {len(omega_rat_vals)}"
    omega_Q = next(iter(omega_rat_vals))
    assert (omega_Q.denominator % 3) != 0
    omega_mod3_24 = ((omega_Q.numerator % MOD) * pow(omega_Q.denominator % MOD, -1, MOD)) % MOD
    v_om_q = 0
    tmp_o = omega_mod3_24
    while tmp_o % 3 == 0 and v_om_q < 24:
        v_om_q += 1
        tmp_o //= 3
    u_om_mod3_23 = tmp_o % (3 ** (24 - v_om_q))
    u_om_mod3_22 = u_om_mod3_23 % (3 ** int(pr["K_om"]))
    assert v_om_q == int(pr["v_omega_true"]) and u_om_mod3_22 == int(pr["omega_u_true"])
    print(f"  EXACT RATIONAL PERIOD VERIFIED ACROSS ALL {n3 - rk_d2} SATURATED CYCLES!", flush=True)
    print(f"    Omega_Q mod 3^24 = {omega_mod3_24} (v_3 = {v_om_q}, u_Omega mod 3^23 = {u_om_mod3_23}, mod 3^22 = {u_om_mod3_22})!", flush=True)

    cert = {
        "n3": n3,
        "drop_row": int(drop_row),
        "den_Q": int(den_Q),
        "den_Q_bit_length": int(den_Q.bit_length()),
        "num_Q": [int(x) for x in num_Q],
        "num_Q_alive": [int(x) for x in num_Q_alive],
        "seed_pivot": int(seed_piv),
        "omega_Q_num": int(omega_Q.numerator),
        "omega_Q_den": int(omega_Q.denominator),
        "omega_mod3_24": int(omega_mod3_24),
        "v_omega_Q": int(v_om_q),
        "u_omega_mod3_23": int(u_om_mod3_23),
        "u_omega_mod3_22": int(u_om_mod3_22),
        "lcm_v1": int(k_v1),
        "lcm_orig": int(k_orig),
    }
    os.makedirs(os.path.dirname(OUT_RAT_SEED), exist_ok=True)
    tmp_p = OUT_RAT_SEED + ".tmp"
    with open(tmp_p, "wb") as f:
        pickle.dump(cert, f)
    os.replace(tmp_p, OUT_RAT_SEED)
    print(f"  Saved exact rational seed certificate to {OUT_RAT_SEED} ({os.path.getsize(OUT_RAT_SEED):,} bytes, total {time.time()-t0:.2f}s)!", flush=True)


if __name__ == "__main__":
    main()
