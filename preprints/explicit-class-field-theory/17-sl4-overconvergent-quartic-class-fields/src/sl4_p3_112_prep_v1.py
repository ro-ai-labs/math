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


def compute_prep_v1_complete_fp(P_dict) -> str:
    """Complete SHA-256 fingerprint covering compute_prep_v1_fp PLUS ALL remaining structural/inverse/lookup keys."""
    h_fp = hashlib.sha256()
    h_fp.update(("base:" + compute_prep_v1_fp(P_dict)).encode("ascii"))
    h_fp.update(f"|n2={int(P_dict['n_orb2'])}|K_seed={int(P_dict['K_seed'])}|min_v3_wdef={int(P_dict['min_v3_wdef'])}".encode("ascii"))
    for key in ('u_list', 'w_list', 'orbs_G3', 'orbs_G3_stabs', 'bdy4_terms', 'M0_N'):
        h_fp.update(key.encode("ascii") + b":" + repr(P_dict[key]).encode("utf-8"))
    for dkey in ('u_idx', 'w_idx', 'map_G3', 'h_u_map', 'p_w_map', 'h_u_inv', 'p_w_inv', 'bN'):
        d = P_dict[dkey]
        h_fp.update(dkey.encode("ascii") + b":")
        for k in sorted(d.keys()):
            h_fp.update(repr((k, d[k])).encode("utf-8"))
    return h_fp.hexdigest()


REQ_LU_META_KEYS = frozenset({
    "piv_row", "piv_v", "inv_diag", "row_v3", "max_pv",
    "d_L", "NL", "nL", "scale_den", "MOD", "prep_v1_fp",
})


def _vfail(msg: str):
    raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def _exact_int_scalar(arr, name: str) -> int:
    if not (
        isinstance(arr, np.ndarray)
        and arr.shape == ()
        and arr.dtype.kind in ("i", "u")
    ):
        _vfail(f"LU metadata scalar {name} invalid shape/dtype: {getattr(arr, 'shape', None)}/{getattr(arr, 'dtype', type(arr).__name__)}")
    return int(arr.item())


def _exact_str_scalar(arr, name: str) -> str:
    if not (isinstance(arr, np.ndarray) and arr.shape == () and arr.dtype.kind in ("U", "S")):
        _vfail(f"LU metadata string {name} invalid shape/dtype: {getattr(arr, 'shape', None)}/{getattr(arr, 'dtype', type(arr).__name__)}")
    val = arr.item()
    return val.decode("utf-8") if isinstance(val, bytes) else str(val)


def validate_lu_metadata(meta_p: str, expected_dL: int, expected_prep_v1_fp: str, expected_n_orb: int = 2726, expected_mod: int = MOD) -> dict:
    """Shared strict 11-key LU metadata validator (scalar/vector dtypes, shapes, contiguity, bounds, histograms)."""
    if expected_dL not in (1, 2):
        _vfail(f"Unsupported LU expected_dL={expected_dL}")
    if not os.path.exists(meta_p):
        _vfail(f"Missing required LU metadata: {meta_p}")
    expected_nL = 3 if expected_dL == 1 else 9
    expected_NL = expected_n_orb * expected_nL
    with np.load(meta_p, allow_pickle=False) as meta:
        if set(meta.files) != REQ_LU_META_KEYS:
            _vfail(f"LU dL={expected_dL} metadata key set mismatch: {sorted(meta.files)}")
        fp_str = _exact_str_scalar(meta["prep_v1_fp"], "prep_v1_fp")
        if fp_str != expected_prep_v1_fp:
            _vfail(f"LU dL={expected_dL} prep_v1_fp mismatch: {fp_str} != {expected_prep_v1_fp}")
        d_L_val = _exact_int_scalar(meta["d_L"], "d_L")
        nl_val = _exact_int_scalar(meta["nL"], "nL")
        NL_val = _exact_int_scalar(meta["NL"], "NL")
        sd_val = _exact_int_scalar(meta["scale_den"], "scale_den")
        mod_val = _exact_int_scalar(meta["MOD"], "MOD")
        max_pv = _exact_int_scalar(meta["max_pv"], "max_pv")
        if (d_L_val, nl_val, NL_val, sd_val, mod_val) != (expected_dL, expected_nL, expected_NL, 3, expected_mod):
            _vfail(f"LU dL={expected_dL} scalar header mismatch: {(d_L_val, nl_val, NL_val, sd_val, mod_val)}")

        piv_row = meta["piv_row"]
        piv_v = meta["piv_v"]
        row_v3 = meta["row_v3"]
        inv_diag = meta["inv_diag"]
        for name, arr, exp_dt in (
            ("piv_row", piv_row, np.int32),
            ("piv_v", piv_v, np.int32),
            ("row_v3", row_v3, np.int32),
            ("inv_diag", inv_diag, np.uint64),
        ):
            if not (isinstance(arr, np.ndarray) and arr.dtype == exp_dt and arr.shape == (expected_NL,) and arr.flags.c_contiguous):
                _vfail(f"LU dL={expected_dL} bad {name} dtype/shape/contig: {getattr(arr, 'dtype', None)}/{getattr(arr, 'shape', None)}")

        idx_ar = np.arange(expected_NL, dtype=np.int32)
        if not bool(np.all((piv_row >= idx_ar) & (piv_row < expected_NL))):
            _vfail(f"LU dL={expected_dL} piv_row out of [i, NL)")
        if not bool(np.all((piv_v >= 0) & (piv_v < 24))):
            _vfail(f"LU dL={expected_dL} piv_v out of [0, 24)")
        if not bool(np.all((row_v3 >= 0) & (row_v3 <= 24))):
            _vfail(f"LU dL={expected_dL} row_v3 out of [0, 24]")
        if not bool(np.all((inv_diag < np.uint64(expected_mod)) & ((inv_diag % np.uint64(3)) != 0))):
            _vfail(f"LU dL={expected_dL} inv_diag not unit mod 3^24")
        if not (0 <= max_pv < 24 and int(np.max(piv_v)) == max_pv):
            _vfail(f"LU dL={expected_dL} max_pv mismatch: {max_pv} vs {int(np.max(piv_v))}")

        pv_u, pv_c = np.unique(piv_v, return_counts=True)
        rv_u, rv_c = np.unique(row_v3, return_counts=True)
        piv_v_hist = {str(int(k)): int(v) for k, v in zip(pv_u, pv_c)}
        row_v3_hist = {str(int(k)): int(v) for k, v in zip(rv_u, rv_c)}
        return {
            "d_L": d_L_val,
            "NL": NL_val,
            "nL": nl_val,
            "scale_den": sd_val,
            "MOD": mod_val,
            "prep_v1_fp": fp_str,
            "piv_row": piv_row,
            "piv_v": piv_v,
            "row_v3": row_v3,
            "inv_diag": inv_diag,
            "max_pv": max_pv,
            "sum_pv": int(np.sum(piv_v)),
            "piv_v_hist": piv_v_hist,
            "row_v3_hist": row_v3_hist,
        }


def validate_hecke_csr_arrays(P: dict, expected_n_states: int = 16800, expected_mod: int = MOD) -> dict:
    """Validate all Hecke CSR / LUT / state array shapes, dtypes, C-contiguity, endpoints, and element bounds."""
    n_orb = int(P.get("n_orb3", -1))
    n_slots = int(P.get("n_slots", -1))
    if n_orb <= 0 or n_slots <= 0:
        _vfail(f"Invalid prep dimensions n_orb3={n_orb}, n_slots={n_slots}")

    def _chk(key: str, exp_dt, exp_shape, min_v=None, max_excl=None):
        if key not in P:
            _vfail(f"Missing prep CSR array {key}")
        arr = P[key]
        dts = exp_dt if isinstance(exp_dt, tuple) else (exp_dt,)
        if not (isinstance(arr, np.ndarray) and arr.dtype in dts and arr.shape == exp_shape and arr.flags.c_contiguous):
            _vfail(f"Bad {key} dtype/shape/contig: {getattr(arr, 'dtype', None)}/{getattr(arr, 'shape', None)} vs {exp_shape}")
        if min_v is not None and arr.size > 0 and int(np.min(arr)) < min_v:
            _vfail(f"{key} value below {min_v}: min={int(np.min(arr))}")
        if max_excl is not None and arr.size > 0 and int(np.max(arr)) >= max_excl:
            _vfail(f"{key} value >= {max_excl}: max={int(np.max(arr))}")
        return arr

    slot_oid_ptr = _chk("slot_oid_ptr", np.int32, (n_slots + 1,), min_v=0)
    if int(slot_oid_ptr[0]) != 0 or not bool(np.all(slot_oid_ptr[1:] >= slot_oid_ptr[:-1])):
        _vfail("slot_oid_ptr not monotonic starting at 0")
    n_br = int(slot_oid_ptr[-1])
    if n_br != 27 * n_orb:
        _vfail(f"slot_oid_ptr[-1]={n_br} != 27*n_orb={27*n_orb}")

    tau_ptr = _chk("tau_ptr", np.int32, (n_slots + 1,), min_v=0)
    if int(tau_ptr[0]) != 0 or not bool(np.all(tau_ptr[1:] >= tau_ptr[:-1])):
        _vfail("tau_ptr not monotonic starting at 0")
    n_tau = int(tau_ptr[-1])

    st_sgn = _chk("st_sgn", np.int32, (expected_n_states,))
    if not bool(np.all((st_sgn == 1) | (st_sgn == -1))):
        _vfail("st_sgn must contain only +-1")

    csr = {
        "n_orb": n_orb,
        "n_slots": n_slots,
        "n_br": n_br,
        "n_tau": n_tau,
        "n_states": expected_n_states,
        "slot_oid_ptr": slot_oid_ptr,
        "slot_oids": _chk("slot_oids", np.int32, (n_br,), min_v=0, max_excl=n_orb),
        "slot_outer_m16": _chk("slot_outer_m16", np.uint64, (n_br, 16), max_excl=expected_mod),
        "slot_gr_r0": _chk("slot_gr_r0", np.uint8, (n_br,), max_excl=16),
        "slot_gr_r1": _chk("slot_gr_r1", np.uint8, (n_br,), max_excl=16),
        "slot_orb_scale": _chk("slot_orb_scale", np.uint64, (n_br,), max_excl=expected_mod),
        "tau_ptr": tau_ptr,
        "tau_delta_m16": _chk("tau_delta_m16", np.uint64, (n_tau, 16), max_excl=expected_mod),
        "tau_gt_rows": _chk("tau_gt_rows", np.uint8, (n_tau, 4), max_excl=16),
        "tau_wt": _chk("tau_wt", np.int32, (n_tau,), min_v=0, max_excl=40),
        "tau_oit": _chk("tau_oit", np.int32, (n_tau,), min_v=0, max_excl=4),
        "tau_cmod": _chk("tau_cmod", np.uint64, (n_tau,), max_excl=expected_mod),
        "u_lut_idx": _chk("u_lut_idx", np.int32, (256,), min_v=-1, max_excl=105),
        "u_lut_lam": _chk("u_lut_lam", np.uint64, (256,), max_excl=expected_mod),
        "st_col_oid": _chk("st_col_oid", np.int32, (expected_n_states,), min_v=0, max_excl=n_orb),
        "st_sgn": st_sgn,
        "st_mats16": _chk("st_mats16", np.uint64, (expected_n_states, 16), max_excl=expected_mod),
    }
    # The GPU packs exactly 27 positions per orbit. A correct total alone is insufficient.
    counts = np.bincount(csr["slot_oids"], minlength=n_orb)
    if not np.all(counts == 27):
        _vfail("Expected exactly 27 branches per orbit")

    # A -1 sentinel is valid only for unused lookup keys. Compute the two row
    # masks exactly as in the kernels, in bounded batches of transfer terms.
    for s in range(n_slots):
        a, b = map(int, slot_oid_ptr[s:s + 2])
        lo, hi = map(int, tau_ptr[s:s + 2])
        if a == b or lo == hi:
            continue
        masks = np.unique(16 * csr["slot_gr_r0"][a:b] + csr["slot_gr_r1"][a:b])
        for start in range(lo, hi, 2048):
            rows = csr["tau_gt_rows"][start:min(start + 2048, hi)]
            xor = np.zeros((16, len(rows)), dtype=np.uint8)
            for m in range(1, 16):
                xor[m] = xor[m & (m - 1)] ^ rows[:, (m & -m).bit_length() - 1]
            keys = 16 * xor[masks >> 4] + xor[masks & 15]
            if np.any(csr["u_lut_idx"][keys] < 0):
                _vfail(f"Missing active u_lut_idx in slot {s}")
    return csr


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
    validate_hecke_csr_arrays(P_old)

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
    lib.build_subblock_U3_mod3k.restype = ctypes.c_int
    lib.apply_streamed_U3_mod3k.restype = ctypes.c_int
    cp = lambda a: a.ctypes.data_as(ctypes.c_void_p)
    pi1 = np.array([0], dtype=np.int32)
    pj1 = np.array([0], dtype=np.int32)
    pk1 = np.array([0], dtype=np.int32)
    pg1 = np.array([0], dtype=np.int32)
    L0 = np.array([0], dtype=np.int32)
    st_A1 = np.where(st_sgn == 1, 1, MOD - 1).astype(np.uint64)
    M_deg0 = np.zeros((n_orb3, n_orb3), dtype=np.uint64)
    tb = time.time()
    rc_b = lib.build_subblock_U3_mod3k(
        n_orb3, n_slots, 1, 1, 1, cp(L0), ctypes.c_uint64(scale_den),
        cp(pi1), cp(pj1), cp(pk1), cp(pg1),
        cp(slot_oid_ptr_a), cp(slot_oids_a), cp(slot_outer_m16_a),
        cp(slot_gr_r0_a), cp(slot_gr_r1_a), cp(slot_orb_scale_a),
        cp(tau_ptr_a), cp(tau_delta_m16_a), cp(tau_gt_rows_a),
        cp(tau_wt_a), cp(tau_oit_a), cp(tau_cmod_a),
        cp(u_lut_idx), cp(u_lut_lam),
        cp(st_col_oid), cp(st_A1), cp(M_deg0),
    )
    assert rc_b == 0, f"build_subblock_U3_mod3k failed with rc={rc_b}"
    print(f"Built FULL deg-0 (3*I - 3*U_3'') ({n_orb3}x{n_orb3}) in {time.time()-tb:.3f}s!", flush=True)

    # Verify apply_streamed_U3_mod3k matches M_deg0 bit-for-bit!
    rng = np.random.default_rng(42)
    v_test = rng.integers(0, MOD, size=(n_orb3, 1), dtype=np.uint64)
    W_test = np.zeros((n_states, 1), dtype=np.uint64)
    for st in range(n_states):
        v = v_test[st_col_oid[st], 0]
        W_test[st, 0] = v if st_sgn[st] == 1 else (MOD - v if v else 0)
    V_out = np.zeros((n_orb3, 1), dtype=np.uint64)
    rc_s = lib.apply_streamed_U3_mod3k(
        n_orb3, n_slots, 1, 1, cp(pi1), cp(pj1), cp(pk1), cp(pg1),
        cp(slot_oid_ptr_a), cp(slot_oids_a), cp(slot_outer_m16_a),
        cp(slot_gr_r0_a), cp(slot_gr_r1_a), cp(slot_orb_scale_a),
        cp(tau_ptr_a), cp(tau_delta_m16_a), cp(tau_gt_rows_a),
        cp(tau_wt_a), cp(tau_oit_a), cp(tau_cmod_a),
        cp(u_lut_idx), cp(u_lut_lam), cp(W_test), cp(V_out),
    )
    assert rc_s == 0, f"apply_streamed_U3_mod3k failed with rc={rc_s}"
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
