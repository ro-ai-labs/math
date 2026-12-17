#!/usr/bin/env python3
"""
EXACT v1 PREPARATION for the finite-precision SL_4(Z) weighted-filtration 3-adic distribution lift
using our 1/9-FREE transfer `sl4_tau3_G0dbl_p3_v1.pkl` (max_v3(den) = (1, 1, 1, 1), scale_den = 3).

Consequence of scale_den = 3:
  - 3 * U_3'' is 3-adically integral across all 2,726 Gamma-orbits.
  - v_3(U_{d,j}) >= j - 1 >= +1 for every input moment degree j >= 2.
"""
import ctypes
import hashlib
import math
import os
import pickle
import sys
import time
from collections import defaultdict
import numpy as np

CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import sl4_w4_engine as w4
from sl4_build_tau3_p3 import (
    coset_G0dbl3, hecke_action_U3dbl_tilde, MATS_K3_TILDE, R,
)

CACHE_TAU3_V1 = os.path.join(CACHE_DIR, "sl4_tau3_G0dbl_p3_v1.pkl")
OUT_PREP_OLD  = os.path.join(CACHE_DIR, "sl4_p3_112_prep.pkl")
OUT_PREP_V1   = os.path.join(CACHE_DIR, "sl4_p3_112_prep_v1.pkl")
LIB_PATH      = os.path.join(os.environ.get("SL4_LIB_DIR", os.path.dirname(os.path.abspath(__file__))), "libsl4_fast_mod3k.so")

MOD = 3 ** 24
POW3 = [3 ** k for k in range(25)]
I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))


def row_mask4(row):
    return (row[0] & 1) | ((row[1] & 1) << 1) | ((row[2] & 1) << 2) | ((row[3] & 1) << 3)


def conj_D3_mod3k(g):
    assert g[1][0] % 3 == 0 and g[2][0] % 3 == 0 and g[3][0] % 3 == 0
    assert g[0][0] % 3 != 0
    return [
        g[0][0] % MOD, (3 * g[0][1]) % MOD, (3 * g[0][2]) % MOD, (3 * g[0][3]) % MOD,
        (g[1][0] // 3) % MOD, g[1][1] % MOD, g[1][2] % MOD, g[1][3] % MOD,
        (g[2][0] // 3) % MOD, g[2][1] % MOD, g[2][2] % MOD, g[2][3] % MOD,
        (g[3][0] // 3) % MOD, g[3][1] % MOD, g[3][2] % MOD, g[3][3] % MOD,
    ]


def v3_int(x, cap=24):
    x %= MOD
    if x == 0:
        return cap
    v = 0
    while x % 3 == 0 and v < cap:
        v += 1
        x //= 3
    return v


def compute_prep_v1_fp(P_dict) -> str:
    """Recomputable canonical SHA-256 fingerprint covering all preparation arrays, LUTs, scalings, and seed."""
    h_fp = hashlib.sha256()
    h_fp.update(f"paper17.prep_v1.v2|MOD={int(P_dict['MOD'])}|sd={int(P_dict['scale_den'])}|lcm={int(P_dict['den_prime3_lcm'])}|n3={int(P_dict['n_orb3'])}|n4={int(P_dict['n_orb4'])}|ns={int(P_dict['n_slots'])}".encode("ascii"))
    for key in (
        'slot_oid_ptr', 'slot_oids', 'slot_outer_m16', 'slot_gr_r0', 'slot_gr_r1',
        'slot_orb_scale', 'tau_ptr', 'tau_delta_m16', 'tau_gt_rows', 'tau_wt',
        'tau_oit', 'tau_cmod', 'u_lut_idx', 'u_lut_lam',
        'st_col_oid', 'st_sgn', 'st_mats16', 'Phi0_full', 'w0_star', 'alive3', 'alive4',
    ):
        arr = np.ascontiguousarray(P_dict[key])
        h_fp.update(key.encode("ascii") + b":" + str(arr.dtype).encode("ascii") + b":" + str(arr.shape).encode("ascii"))
        h_fp.update(arr.tobytes())
    return h_fp.hexdigest()


def main():
    t0 = time.time()
    with open(CACHE_TAU3_V1, "rb") as f:
        pack = pickle.load(f)
    orbits_3 = pack['orbits_3']
    cell_to_orb3 = pack['cell_to_orb3']
    tau_3_decomp = pack['tau_3_decomp']
    assert pack['max_v3'] == (1, 1, 1, 1), f"Expected max_v3=(1,1,1,1), got {pack['max_v3']}"
    print(f"Loaded {CACHE_TAU3_V1} (max_v3={pack['max_v3']}) ({time.time()-t0:.2f}s)!", flush=True)

    # Load geometric orbit/coset/bdy4 data directly from sl4_p3_112_prep.pkl (identical Gamma-orbits!)
    with open(OUT_PREP_OLD, "rb") as f:
        P_old = pickle.load(f)

    n_orb2, n_orb3, n_orb4 = P_old['n_orb2'], P_old['n_orb3'], P_old['n_orb4']
    alive3, alive4 = P_old['alive3'], P_old['alive4']
    u_list, u_idx = P_old['u_list'], P_old['u_idx']
    w_list, w_idx = P_old['w_list'], P_old['w_idx']
    h_u_map, p_w_map = P_old['h_u_map'], P_old['p_w_map']
    h_u_inv, p_w_inv = P_old['h_u_inv'], P_old['p_w_inv']
    orbs_G3 = P_old['orbs_G3']
    map_G3 = P_old['map_G3']
    bdy4_terms = P_old['bdy4_terms']
    bN = P_old['bN']
    st_col_oid = P_old['st_col_oid']
    st_sgn = P_old['st_sgn']
    st_mats16 = P_old['st_mats16']
    slot_oid_ptr_a = P_old['slot_oid_ptr']
    slot_oids_a = P_old['slot_oids']
    slot_outer_m16_a = P_old['slot_outer_m16']
    slot_gr_r0_a = P_old['slot_gr_r0']
    slot_gr_r1_a = P_old['slot_gr_r1']
    slot_orb_scale_a = P_old['slot_orb_scale']
    u_lut_idx = P_old['u_lut_idx']
    u_lut_lam = P_old['u_lut_lam']
    n_slots = P_old['n_slots']
    n_states = len(st_col_oid)

    # Flatten tau_3_decomp with scale_den = 3 (EXACTLY 3-adically integral EVERYWHERE!!)!
    scale_den = 3
    tau_ptr = [0]
    tau_delta_l = []; tau_gt_rows_l = []; tau_wt_l = []; tau_oit_l = []; tau_cmod_l = []
    w3_cache = {}
    den_prime3_lcm = 1
    for oidx3 in range(len(tau_3_decomp)):
        for r in range(R):
            for oi_t, g_t, coeff in tau_3_decomp[oidx3][r]:
                k3 = tuple(x % 3 for row in g_t for x in row)
                wt = w3_cache.get(k3)
                if wt is None:
                    wt = w_idx[coset_G0dbl3(g_t)]
                    w3_cache[k3] = wt
                delta_t = w4.mat_mul(g_t, p_w_inv[w_list[wt]])
                tau_delta_l.append(conj_D3_mod3k(delta_t))
                tau_gt_rows_l.append([row_mask4(row) for row in g_t])
                tau_wt_l.append(wt)
                tau_oit_l.append(oi_t)
                cs = coeff * scale_den
                assert cs.denominator % 3 != 0, f"Still div by 3 after *3: {cs}"
                den_prime3_lcm = math.lcm(den_prime3_lcm, cs.denominator)
                cm = (cs.numerator * pow(cs.denominator, -1, MOD)) % MOD
                tau_cmod_l.append(cm)
            tau_ptr.append(len(tau_wt_l))

    tau_ptr_a = np.array(tau_ptr, dtype=np.int32)
    tau_delta_m16_a = np.array(tau_delta_l, dtype=np.uint64)
    tau_gt_rows_a = np.array(tau_gt_rows_l, dtype=np.uint8)
    tau_wt_a = np.array(tau_wt_l, dtype=np.int32)
    tau_oit_a = np.array(tau_oit_l, dtype=np.int32)
    tau_cmod_a = np.array(tau_cmod_l, dtype=np.uint64)
    print(f"Packed v1 streamed arrays: {len(tau_wt_l)} tau terms (scale_den={scale_den}, lcm_den_prime3={den_prime3_lcm}) in {time.time()-t0:.2f}s!", flush=True)

    # Build exact deg-0 (3*I - 3*U_3'') mod 3^24 and verify bit-for-bit against apply_streamed_U3_mod3k!
    lib = ctypes.CDLL(LIB_PATH)
    cp = lambda a: a.ctypes.data_as(ctypes.c_void_p)
    pi1 = np.array([0], dtype=np.int32)
    pj1 = np.array([0], dtype=np.int32)
    pk1 = np.array([0], dtype=np.int32)
    pg1 = np.array([0], dtype=np.int32)
    L0 = np.array([0], dtype=np.int32)
    st_A1 = np.where(st_sgn == 1, 1, MOD - 1).astype(np.uint64)
    M_deg0 = np.zeros((n_orb3, n_orb3), dtype=np.uint64)
    tb = time.time()
    lib.build_subblock_U3_mod3k(
        n_orb3, n_slots, 1, 1, 1, cp(L0), ctypes.c_uint64(scale_den),
        cp(pi1), cp(pj1), cp(pk1), cp(pg1),
        cp(slot_oid_ptr_a), cp(slot_oids_a), cp(slot_outer_m16_a),
        cp(slot_gr_r0_a), cp(slot_gr_r1_a), cp(slot_orb_scale_a),
        cp(tau_ptr_a), cp(tau_delta_m16_a), cp(tau_gt_rows_a),
        cp(tau_wt_a), cp(tau_oit_a), cp(tau_cmod_a),
        cp(u_lut_idx), cp(u_lut_lam),
        cp(st_col_oid), cp(st_A1), cp(M_deg0),
    )
    print(f"Built FULL deg-0 (3*I - 3*U_3'') ({n_orb3}x{n_orb3}) in {time.time()-tb:.3f}s!", flush=True)

    # Verify apply_streamed_U3_mod3k matches M_deg0 bit-for-bit!
    rng = np.random.default_rng(42)
    v_test = rng.integers(0, MOD, size=(n_orb3, 1), dtype=np.uint64)
    W_test = np.zeros((n_states, 1), dtype=np.uint64)
    for st in range(n_states):
        v = v_test[st_col_oid[st], 0]
        W_test[st, 0] = v if st_sgn[st] == 1 else (MOD - v if v else 0)
    V_out = np.zeros((n_orb3, 1), dtype=np.uint64)
    lib.apply_streamed_U3_mod3k(
        n_orb3, n_slots, 1, 1, cp(pi1), cp(pj1), cp(pk1), cp(pg1),
        cp(slot_oid_ptr_a), cp(slot_oids_a), cp(slot_outer_m16_a),
        cp(slot_gr_r0_a), cp(slot_gr_r1_a), cp(slot_orb_scale_a),
        cp(tau_ptr_a), cp(tau_delta_m16_a), cp(tau_gt_rows_a),
        cp(tau_wt_a), cp(tau_oit_a), cp(tau_cmod_a),
        cp(u_lut_idx), cp(u_lut_lam), cp(W_test), cp(V_out),
    )
    lhs = ((3 * v_test[:, 0].astype(object) - V_out[:, 0].astype(object)) % MOD).astype(np.uint64)
    rhs = np.array([sum(int(M_deg0[r, c]) * int(v_test[c, 0]) for c in range(n_orb3)) % MOD for r in range(n_orb3)], dtype=np.uint64)
    assert np.array_equal(lhs, rhs), "MISMATCH between build_subblock_U3 and apply_streamed_U3!"
    print("BIT-FOR-BIT VERIFIED: apply_streamed_U3_mod3k == build_subblock_U3_mod3k (diff=0)!!", flush=True)

    # Check if old Phi0_full ALREADY satisfies M_deg0 @ Phi0_full == 0 (since tau_3_new - tau_3_old is a 4-boundary!)
    Phi0_old = P_old['Phi0_full']
    res_old = np.array([sum(int(M_deg0[r, c]) * int(Phi0_old[c]) for c in range(n_orb3)) % MOD for r in range(n_orb3)], dtype=np.uint64)
    min_v3_old = min(v3_int(int(x)) for x in res_old)
    print(f"CHECK: old Phi_0^* under NEW v1 (3*I - 3*U_3''): min v_3 = {min_v3_old} / 24!!", flush=True)
    # Note: since tau_3_new - tau_3_old = partial_4(B) and delta^3(Phi_0^*) == 0,
    # Phi_0^*(partial_4(B)) == (delta^3 Phi_0^*)(B) == 0 IDENTICALLY!!
    # So Phi_0^* AND w_0^* MUST BE BIT-FOR-BIT IDENTICAL TO OLD Phi_0^* AND w_0^*!!
    assert min_v3_old == 24, f"Expected exact 24/24 invariance of Phi_0^* under 4-boundary change, got {min_v3_old}!"
    print(">>> THEOREM VERIFIED BIT-FOR-BIT: Phi_0^* IS 24/24 INVARIANT UNDER THE 4-BOUNDARY CHANGE (delta^3 Phi_0^* == 0)!! <<<", flush=True)

    M_al_u64 = np.ascontiguousarray(M_deg0[np.ix_(alive3, alive3)])
    M_int = (M_al_u64.astype(object) * den_prime3_lcm) % MOD
    M_int = np.where(M_int > MOD // 2, M_int - MOD, M_int)
    print(f"Exact Z-matrix {3*den_prime3_lcm}*(I - U_3''): max|entry| = {int(np.max(np.abs(M_int)))}", flush=True)

    P_v1 = dict(P_old)
    P_v1['scale_den'] = scale_den
    P_v1['den_prime3_lcm'] = den_prime3_lcm
    P_v1['tau_ptr'] = tau_ptr_a
    P_v1['tau_delta_m16'] = tau_delta_m16_a
    P_v1['tau_gt_rows'] = tau_gt_rows_a
    P_v1['tau_wt'] = tau_wt_a
    P_v1['tau_oit'] = tau_oit_a
    P_v1['tau_cmod'] = tau_cmod_a
    prep_v1_fp = compute_prep_v1_fp(P_v1)
    P_v1['prep_v1_fp'] = prep_v1_fp

    os.makedirs(CACHE_DIR, exist_ok=True)
    tmp_v1 = OUT_PREP_V1 + ".tmp"
    with open(tmp_v1, "wb") as f:
        pickle.dump(P_v1, f)
    os.replace(tmp_v1, OUT_PREP_V1)
    print(f"\n>>> SAVED COMPLETE v1 PREP PACKAGE TO {OUT_PREP_V1} (fp={prep_v1_fp[:16]}...) in {time.time()-t0:.2f}s!! <<<", flush=True)


if __name__ == "__main__":
    main()
