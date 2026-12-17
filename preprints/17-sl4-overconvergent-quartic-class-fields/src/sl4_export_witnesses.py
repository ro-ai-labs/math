#!/usr/bin/env python3
"""
Export compact, independently CPU-verifiable Paper 17 witness artifacts from a cold-built cache:
  1. results/Phi_M12_cert.npz (~5-6 MB compressed): full M=12 (2726 x 364) moment array + metadata,
     allowing any CPU-only referee to independently recompute 3*Phi - 3*U_3''(Phi), all 1,719
     delta^3(Phi) boundary defects, all 4,338 non-identity stabilizer defects, and live torus integrations.
  2. results/paper17_exact_witnesses.json.gz (STRICTLY ZERO FLOATS, NO WALL-CLOCK TIMINGS):
     - Cold-build SHA-256 manifest of all intermediate artifacts (including sl4_tau2_G0dbl_p3.pkl),
     - Exact over-Q 7x7 Hecke U_H_Q and trace T_H_Q matrices + charpoly_Q + rank(U-27)=5 +
       a priori row-sum bounds B_row + exact over-Z descent flags across all 4 certs ({orig,v1} x {P1,P2}),
     - Pole-reduction branch-orbit, individual-slot, and sparse witness metadata,
     - Over-Z SNF rank, torsion invariant factors, global content, and canonical period (no fallbacks),
     - Exact keyed GPU LU pivot profiles, M=8, 9, 10, 12 lift defect arrays, measured filtered depths,
       and pairwise inter-cutoff retained-moment difference valuations,
     - 8-torus evaluation vectors (4 fields + 3 genuinely independent homology fillings det in {+2,+1,-1}
       + 1 exact sign-negation control) across M=8, 9, 10, 12 at rigorously bounded precision K_out,
     - Frozen blind synthesis summary.
"""
import ctypes
import gzip
import hashlib
import json
import math
import os
import pickle
import sys
import numpy as np

if os.environ.get("PAPER17_USE_REPO_PYLIBS") == "1":
    sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", ".pylibs")))

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.abspath(os.path.join(SRC_DIR, ".."))
CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(ROOT_DIR, ".cache"))
RESULTS_DIR = os.path.join(ROOT_DIR, "results")
sys.path.insert(0, SRC_DIR)

import sl4_p3_112_eval as ev
import sl4_q81_blind_synth as q81
from sl4_p3_112_prep_v1 import compute_prep_v1_fp


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def assert_strict_json_types(obj, path="root"):
    if obj is None or isinstance(obj, (bool, int, str)):
        return
    if isinstance(obj, float):
        raise TypeError(f"Float forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise TypeError(f"Non-str key at {path}: {k!r}")
            assert_strict_json_types(v, f"{path}.{k}")
        return
    if isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_strict_json_types(v, f"{path}[{i}]")
        return
    raise TypeError(f"Unsupported JSON type {type(obj).__name__} at {path}")


def v3_of_frac(fr) -> int:
    d = fr.denominator
    v = 0
    while d % 3 == 0:
        v += 1
        d //= 3
    return v


def min_v3_u64(arr, cap=24) -> int:
    a = arr.reshape(-1)
    nz = a[a != 0]
    if nz.size == 0:
        return cap
    cur = nz
    for k in range(cap):
        if np.any((cur % 3) != 0):
            return k
        cur = cur // 3
    return cap


def main():
    os.makedirs(RESULTS_DIR, exist_ok=True)
    print(f"=== Exporting Paper 17 Witnesses from {CACHE_DIR} -> {RESULTS_DIR} ===", flush=True)

    # 1. Load core cold-built caches
    tau3_orig_p = os.path.join(CACHE_DIR, "sl4_tau3_G0dbl_p3.pkl")
    tau3_v1_p = os.path.join(CACHE_DIR, "sl4_tau3_G0dbl_p3_v1.pkl")
    with open(tau3_orig_p, "rb") as f:
        t3_orig = pickle.load(f)
    with open(tau3_v1_p, "rb") as f:
        t3_v1 = pickle.load(f)
    with open(os.path.join(CACHE_DIR, "sl4_p3_112_prep.pkl"), "rb") as f:
        P_orig = pickle.load(f)
    with open(os.path.join(CACHE_DIR, "sl4_p3_112_prep_v1.pkl"), "rb") as f:
        P_v1 = pickle.load(f)
    with open(os.path.join(CACHE_DIR, "sl4_p3_112_primitive_period.pkl"), "rb") as f:
        pr = pickle.load(f)

    # Recompute and assert canonical prep_v1_fp (never trust stored string blindly!)
    prep_v1_fp = compute_prep_v1_fp(P_v1)
    assert prep_v1_fp == str(P_v1.get("prep_v1_fp", "")), "Recomputed prep_v1_fp mismatch!"
    tau3_orig_sha = sha256_file(tau3_orig_p)
    tau3_v1_sha = sha256_file(tau3_v1_p)

    # Load ALL FOUR exact over-Q spectrum certificates ({orig, v1} x {1000003, 1000033})!
    specs = {}
    for tx_tag, exp_sha in (("orig", tau3_orig_sha), ("v1", tau3_v1_sha)):
        for prime in (1000003, 1000033):
            cp_file = os.path.join(CACHE_DIR, f"sl4_112_p3_spectrum_cert_{tx_tag}_P{prime}.pkl")
            assert os.path.exists(cp_file), f"Missing required spectrum cert: {cp_file}"
            with open(cp_file, "rb") as f:
                sc = pickle.load(f)
            assert sc["P"] == prime and sc["transfer_tag"] == tx_tag
            assert sc["transfer_sha256"] == exp_sha, f"Transfer SHA mismatch in {cp_file}"
            assert sc["descent_verified_Z"] is True and sc["rk_U27"] == 5
            specs[(tx_tag, prime)] = sc

    spec_ref = specs[("v1", 1000003)]
    for k_sc, sc in specs.items():
        assert sc["charpoly_Q"] == spec_ref["charpoly_Q"], f"charpoly mismatch on {k_sc}"
        assert sc["U_H_Q"] == spec_ref["U_H_Q"], f"U_H_Q mismatch on {k_sc}"
        assert sc["T_H_Q"] == spec_ref["T_H_Q"], f"T_H_Q mismatch on {k_sc}"
        assert sc["lower_level"] == spec_ref["lower_level"], f"lower_level mismatch on {k_sc}"
        assert sc["upper_level"] == spec_ref["upper_level"], f"upper_level mismatch on {k_sc}"

    # Load M = 8, 9, 10, 12 lifts and verify prep_v1_fp binding!
    M_list = [8, 9, 10, 12]
    lifts = {}
    for M in M_list:
        p_m = os.path.join(CACHE_DIR, f"Phi_sl4_112_p3_v1_M{M}.pkl")
        with open(p_m, "rb") as f:
            L = pickle.load(f)
        assert str(L.get("prep_v1_fp", "")) == prep_v1_fp, f"Phi M={M} prep_v1_fp mismatch!"
        lifts[M] = L

    # 2. Write compact compressed M=12 lift witness results/Phi_M12_cert.npz atomically!
    Phi12 = lifts[12]
    npz_path = os.path.join(RESULTS_DIR, "Phi_M12_cert.npz")
    tmp_npz = npz_path + ".tmp.npz"
    np.savez_compressed(
        tmp_npz,
        Phi=np.asarray(Phi12["Phi"], dtype=np.uint64),
        M_deg=np.array(int(Phi12["M_deg"]), dtype=np.int64),
        D=np.array(int(Phi12["D"]), dtype=np.int64),
        sh_tot=np.array(int(Phi12["sh_tot"]), dtype=np.int64),
        scale_den=np.array(int(Phi12["scale_den"]), dtype=np.int64),
        min_res_scaled=np.array(int(Phi12["min_res_scaled"]), dtype=np.int64),
        K_eff=np.array(int(Phi12["K_eff"]), dtype=np.int64),
        K_unscaled=np.array(int(Phi12["K_unscaled"]), dtype=np.int64),
        min_phi_unscaled_by_deg=np.array([int(x) for x in Phi12["min_phi_unscaled_by_deg"]], dtype=np.int64),
        min_b4_unscaled=np.array([int(x) for x in Phi12["min_b4_unscaled"]], dtype=np.int64),
        min_stab_unscaled=np.array([int(x) for x in Phi12["min_stab_unscaled"]], dtype=np.int64),
        n_stab_checked=np.array(int(Phi12["n_stab_checked"]), dtype=np.int64),
        v_omega_true=np.array(int(pr["v_omega_true"]), dtype=np.int64),
        omega_u_true=np.array(int(pr["omega_u_true"]), dtype=np.uint64),
        prep_v1_fp=np.array(prep_v1_fp),
        tau3_v1_sha256=np.array(tau3_v1_sha),
    )
    os.replace(tmp_npz, npz_path)
    print(f"  Wrote {npz_path} ({os.path.getsize(npz_path):,} bytes)", flush=True)

    # 3. Compute exact transfer & pole-reduction stats (including exact v_3 == -2 count on C^3 via CPU C lib)
    lib_dir = os.environ.get("SL4_LIB_DIR", SRC_DIR)
    cpu = ctypes.CDLL(os.path.join(lib_dir, "libsl4_fast_mod3k.so"))
    cp = lambda a: a.ctypes.data_as(ctypes.c_void_p)
    MOD = 3 ** 24

    def transfer_stats(t3_pack, P_pack):
        decomp = t3_pack["tau_3_decomp"]
        n_terms = sum(len(decomp[o][r]) for o in range(len(decomp)) for r in range(27))
        lcm_den = 1
        max_v3_d = 0
        for o in range(len(decomp)):
            for r in range(27):
                for _, _, c in decomp[o][r]:
                    lcm_den = math.lcm(lcm_den, c.denominator)
                    v = v3_of_frac(c)
                    if v > max_v3_d:
                        max_v3_d = v
        sd = int(P_pack["scale_den"])
        if sd == 9:
            n_orb3 = int(P_pack["n_orb3"])
            n_slots = int(P_pack["n_slots"])
            pi1 = np.array([0], dtype=np.int32)
            pj1 = np.array([0], dtype=np.int32)
            pk1 = np.array([0], dtype=np.int32)
            pg1 = np.array([0], dtype=np.int32)
            L0 = np.array([0], dtype=np.int32)
            st_A1 = np.where(P_pack["st_sgn"] == 1, 1, MOD - 1).astype(np.uint64)
            M_deg0 = np.zeros((n_orb3, n_orb3), dtype=np.uint64)
            cpu.build_subblock_U3_mod3k(
                n_orb3, n_slots, 1, 1, 1, cp(L0), ctypes.c_uint64(sd),
                cp(pi1), cp(pj1), cp(pk1), cp(pg1),
                cp(P_pack["slot_oid_ptr"]), cp(P_pack["slot_oids"]), cp(P_pack["slot_outer_m16"]),
                cp(P_pack["slot_gr_r0"]), cp(P_pack["slot_gr_r1"]), cp(P_pack["slot_orb_scale"]),
                cp(P_pack["tau_ptr"]), cp(P_pack["tau_delta_m16"]), cp(P_pack["tau_gt_rows"]),
                cp(P_pack["tau_wt"]), cp(P_pack["tau_oit"]), cp(P_pack["tau_cmod"]),
                cp(P_pack["u_lut_idx"]), cp(P_pack["u_lut_lam"]),
                cp(P_pack["st_col_oid"]), cp(st_A1), cp(M_deg0),
            )
            al3 = np.array(P_pack["alive3"], dtype=np.int32)
            A_al = M_deg0[np.ix_(al3, al3)]
            diag_idx = np.arange(len(al3))
            U9 = (np.uint64(MOD) - A_al) % np.uint64(MOD)
            U9[diag_idx, diag_idx] = (U9[diag_idx, diag_idx] + np.uint64(9)) % np.uint64(MOD)
            n_vm2 = int(np.sum((U9 % np.uint64(3)) != 0))
        else:
            n_vm2 = 0
        return {
            "max_v3": [int(x) for x in t3_pack["max_v3"]],
            "recomputed_max_v3_tau3": int(max_v3_d),
            "terms": int(n_terms),
            "lcm_den": int(lcm_den),
            "scale_den": int(sd),
            "U3_C3_entries_v3_minus2": int(n_vm2),
        }

    orig_stats = transfer_stats(t3_orig, P_orig)
    v1_stats = transfer_stats(t3_v1, P_v1)

    # Stabilizer order distribution across all 2726 orbits
    stab_hist = {}
    n_noncentral_pairs = 0
    unique_noncentral_mats = set()
    I4_t = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    mI4_t = ((-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1))
    for stab_g in P_v1["orbs_G3_stabs"]:
        k = str(len(stab_g))
        stab_hist[k] = stab_hist.get(k, 0) + 1
        for g, _, _ in stab_g:
            if g != I4_t and g != mI4_t:
                n_noncentral_pairs += 1
                unique_noncentral_mats.add(g)

    # 4. Pairwise inter-cutoff retained-moment difference valuations (R4!)
    pairwise_diff_v3 = {}
    for i_m, M1 in enumerate(M_list):
        for M2 in M_list[i_m + 1:]:
            L1, L2 = lifts[M1], lifts[M2]
            assert int(L1["sh_tot"]) == int(L2["sh_tot"])
            sh = int(L1["sh_tot"])
            D_common = int(L1["D"])
            A1 = np.asarray(L1["Phi"], dtype=np.uint64)[:, :D_common]
            A2 = np.asarray(L2["Phi"], dtype=np.uint64)[:, :D_common]
            diff = (A1 + np.uint64(MOD) - A2) % np.uint64(MOD)
            degs1 = np.array([i + j + k for (i, j, k) in L1["triples"]], dtype=np.int32)
            by_d = [int(min_v3_u64(diff[:, degs1 == d], 24) - sh) for d in range(M1)]
            pairwise_diff_v3[f"M{M1}_M{M2}"] = {
                "deg0_v3_unscaled": by_d[0],
                "min_pos_deg_v3_unscaled": int(min(by_d[1:])),
                "by_deg_unscaled": by_d,
            }

    # 5. Evaluate all 8 tori across M = 8, 9, 10, 12 at rigorously bounded precision K_out (R6!)
    v_om = int(pr["v_omega_true"])
    om_u = int(pr["omega_u_true"])
    K_om = int(pr["K_om"])

    field_tags = ["D16448", "D99584", "D80672", "D50432"]
    hom_specs = [
        ("D16448_G1sq", 2, False),
        ("D16448_shear12", 1, False),
        ("D16448_swapshear12", -1, False),
        ("D16448_swap12", -1, True),  # Exact sign-negation control (T' = -T)
    ]
    torus_data = {}
    for tag in field_tags + [h[0] for h in hom_specs]:
        tp = os.path.join(CACHE_DIR, f"torus_p3_{tag}.pkl")
        assert os.path.exists(tp), f"Missing required torus cache: {tp}"
        with open(tp, "rb") as f:
            torus_data[tag] = pickle.load(f)

    eval_fields = {}
    base_regs = {}
    K_out_M12 = None
    for tag in field_tags:
        td = torus_data[tag]
        poly = [int(x) for x in td["poly"]]
        entry = {
            "poly": poly,
            "n_3cells": int(len(td["T"])),
            "F_counts": [int(len(td["Fs"][(0, 1)])), int(len(td["Fs"][(0, 2)])), int(len(td["Fs"][(1, 2)]))],
            "P_counts": [int(len(td["Ps"][0])), int(len(td["Ps"][1])), int(len(td["Ps"][2]))],
            "by_M": {},
        }
        for M in M_list:
            res = ev.integrate_torus(P_v1, lifts[M], td, check_doubling=(tag == "D16448"))
            if tag == "D16448":
                base_regs[M] = res
            I_unsc = [int(x) for x in res["I_unsc"]]
            K_vec = int(res["K_vec"])
            sh_eff = int(res["sh_eff"])
            K_out = min(12, K_vec - sh_eff - v_om, K_om)
            assert K_out >= 10, f"Insufficient normalized precision K_out={K_out} on {tag} M={M}"
            if M == 12:
                K_out_M12 = K_out if K_out_M12 is None else min(K_out_M12, K_out)
            M_out = 3 ** K_out
            inv_om = pow(om_u, -1, M_out)
            assert all(x % (3 ** v_om) == 0 for x in I_unsc), f"I_unsc not div by 3^{v_om} on {tag} M={M}"
            I_prim = [((x // (3 ** v_om)) * inv_om) % M_out for x in I_unsc]
            F_out = q81.Q81Field(poly, K_out)
            L_GS = tuple(int(x) % M_out for x in res["L_GS_true"])
            v_L = int(F_out.v3_elem(L_GS))
            best_sgn, best_mv, best_vs = None, -1, None
            for sgn_t in (+1, -1):
                diff = F_out.sub(tuple(I_prim), F_out.scale((8 * sgn_t) % M_out, L_GS))
                vs = [ev.v3_int(d, K_out) for d in diff]
                if min(vs) > best_mv:
                    best_mv = min(vs)
                    best_sgn = sgn_t
                    best_vs = vs
            m_rec = {
                "K_out": int(K_out),
                "I_unsc": I_unsc,
                "I_prim": I_prim,
                "v_L": v_L,
                "sign": int(best_sgn),
                "match_v3": [int(v) for v in best_vs],
                "min_match_v3": int(best_mv),
                "sig_digits": int(best_mv - v_L),
            }
            if tag == "D16448" and res.get("dbl_raw") is not None:
                m_rec["concat_doubling_v3_raw_at_least"] = int(res["dbl_raw"])
                m_rec["concat_doubling_v3_unscaled_at_least"] = int(res["dbl_unsc"])
                m_rec["concat_summands"] = int(res["dbl_n_summands"])
                m_rec["concat_support_3cells"] = int(res["dbl_n_support"])
            entry["by_M"][f"M{M}"] = m_rec
        eval_fields[tag] = entry

    base_T_map = torus_data["D16448"]["T"]
    neg_base_T_map = {k: -v for k, v in base_T_map.items()}
    eval_homology = {}
    for htag, det_expected, is_sign_ctrl in hom_specs:
        td = torus_data[htag]
        t_map = td["T"]
        eq_base = (t_map == base_T_map)
        eq_neg_base = (t_map == neg_base_T_map)
        support_differs = not (eq_base or eq_neg_base)
        if is_sign_ctrl:
            assert eq_neg_base, f"Expected {htag} to be exact sign control T' == -T!"
        else:
            assert support_differs, f"Expected {htag} to have genuinely different support from +-T!"
        entry = {
            "expected_det": int(det_expected),
            "is_exact_sign_control": bool(is_sign_ctrl),
            "support_differs_from_base_pm": bool(support_differs),
            "n_3cells": int(len(t_map)),
            "F_counts": [int(len(td["Fs"][(0, 1)])), int(len(td["Fs"][(0, 2)])), int(len(td["Fs"][(1, 2)]))],
            "P_counts": [int(len(td["Ps"][0])), int(len(td["Ps"][1])), int(len(td["Ps"][2]))],
            "by_M": {},
        }
        for M in M_list:
            res_h = ev.integrate_torus(P_v1, lifts[M], td, check_doubling=False)
            res_b = base_regs[M]
            K_raw = int(res_h["K_vec"])
            M_raw = 3 ** K_raw
            raw_diff_v3 = [
                ev.v3_int((int(res_h["I_reg_raw"][k]) - det_expected * int(res_b["I_reg_raw"][k])) % M_raw, K_raw)
                for k in range(4)
            ]
            I_unsc_h = [int(x) for x in res_h["I_unsc"]]
            I_unsc_b = [int(x) for x in res_b["I_unsc"]]
            K_unsc = int(res_h["K_vec"] - res_h["sh_eff"])
            M_unsc = 3 ** K_unsc
            unsc_diff_v3 = [
                ev.v3_int((I_unsc_h[k] - det_expected * I_unsc_b[k]) % M_unsc, K_unsc)
                for k in range(4)
            ]
            assert all(x % (3 ** v_om) == 0 for x in I_unsc_h), f"I_unsc not div by 3^{v_om} on {htag} M={M}"
            assert all(x % (3 ** v_om) == 0 for x in I_unsc_b), f"Base I_unsc not div by 3^{v_om} M={M}"
            K_out = min(12, K_unsc - v_om, K_om)
            M_out = 3 ** K_out
            inv_om = pow(om_u, -1, M_out)
            I_prim_h = [((x // (3 ** v_om)) * inv_om) % M_out for x in I_unsc_h]
            I_prim_b = [((x // (3 ** v_om)) * inv_om) % M_out for x in I_unsc_b]
            prim_diff_v3 = [
                ev.v3_int((I_prim_h[k] - det_expected * I_prim_b[k]) % M_out, K_out)
                for k in range(4)
            ]
            entry["by_M"][f"M{M}"] = {
                "K_out": int(K_out),
                "raw_diff_v3": [int(v) for v in raw_diff_v3],
                "min_raw_diff_v3": int(min(raw_diff_v3)),
                "unsc_diff_v3": [int(v) for v in unsc_diff_v3],
                "min_unsc_diff_v3": int(min(unsc_diff_v3)),
                "prim_diff_v3": [int(v) for v in prim_diff_v3],
                "min_prim_diff_v3": int(min(prim_diff_v3)),
                "I_prim": I_prim_h,
            }
        eval_homology[htag] = entry

    # 6. Collect COMPLETE SHA-256 manifest of cold-built artifacts (including sl4_tau2_G0dbl_p3.pkl & all 4 spectrum certs!)
    manifest_files = [
        "w4_complex.pkl",
        "w4_engine_data_v2.pkl",
        "w4_ryshkov_morse.pkl",
        "sl4_tau2_G0dbl_p3.pkl",
        "sl4_tau3_G0dbl_p3.pkl",
        "sl4_tau3_G0dbl_p3_v1.pkl",
        "sl4_p3_112_prep.pkl",
        "sl4_p3_112_prep_v1.pkl",
        "sl4_112_p3_spectrum_cert_orig_P1000003.pkl",
        "sl4_112_p3_spectrum_cert_orig_P1000033.pkl",
        "sl4_112_p3_spectrum_cert_v1_P1000003.pkl",
        "sl4_112_p3_spectrum_cert_v1_P1000033.pkl",
        "sl4_p3_112_primitive_period.pkl",
        "Phi_sl4_112_p3_v1_M8.pkl",
        "Phi_sl4_112_p3_v1_M9.pkl",
        "Phi_sl4_112_p3_v1_M10.pkl",
        "Phi_sl4_112_p3_v1_M12.pkl",
    ]
    sha_manifest = {}
    for fn in manifest_files:
        fp = os.path.join(CACHE_DIR, fn)
        assert os.path.exists(fp), f"Missing required manifest artifact: {fp}"
        sha_manifest[fn] = sha256_file(fp)
    sha_manifest["results/Phi_M12_cert.npz"] = sha256_file(npz_path)

    # 7. Exact recognition precision & blind synthesis (use observed min match across 4 fields at M=12!)
    B3_release = min(int(eval_fields[t]["by_M"]["M12"]["min_match_v3"]) for t in field_tags)
    import sl4_zero_cal_blind_synth as zbs
    b_fields = []
    for tag in field_tags:
        td = torus_data[tag]
        poly = [int(x) for x in td["poly"]]
        bm12 = eval_fields[tag]["by_M"]["M12"]
        K_out_f = int(bm12["K_out"])
        M_out_f = 3 ** K_out_f
        I_prim_t = tuple(int(x) for x in bm12["I_prim"])
        F_out = q81.Q81Field(poly, K_out_f)
        log_u_inv = F_out.inv_1_minus_frob(F_out.scale(pow(8, -1, M_out_f), I_prim_t))
        hits = zbs.blind_synth_trace_free_q81(poly, tuple(x % (3 ** B3_release) for x in log_u_inv), B3_release, e_range=(1, 2, 3))
        true_p8 = zbs.true_minpoly_of_zeta_u(poly, td["A_u"], td["B_u"], mult_i=False)
        true_p8_i = zbs.true_minpoly_of_zeta_u(poly, td["A_u"], td["B_u"], mult_i=True)
        same_s = lambda p, q: p == q or p == tuple(c * ((-1) ** k) for k, c in enumerate(q))
        found_u = any(same_s(h[0], true_p8) for h in hits)
        found_iu = any(same_s(h[0], true_p8_i) for h in hits)
        spurious = [h for h in hits if not (same_s(h[0], true_p8) or same_s(h[0], true_p8_i))]
        assert found_u and found_iu and len(spurious) == 0, f"Blind synthesis B3={B3_release} failed on {tag}: {hits}"
        b_fields.append({
            "tag": tag, "poly": poly, "sign": int(bm12["sign"]),
            "v_L": int(bm12["v_L"]), "zero_cal_diff_v3": bm12["match_v3"],
            "zero_cal_min_v3": int(bm12["min_match_v3"]), "sig_digits": int(bm12["sig_digits"]),
            "B3_used": int(B3_release), "n_blind_hits": len(hits),
            "found_u_GS": bool(found_u), "found_iu_GS": bool(found_iu), "n_spurious": len(spurious),
            "true_p8": list(true_p8), "true_p8_i": list(true_p8_i),
            "hits": [{"p8": list(h[0]), "c": list(h[1]), "e": int(h[2])} for h in hits],
        })
    blind_m12 = {"M_deg": 12, "B3_frozen": int(B3_release), "v_omega_true": v_om, "omega_u_true": str(om_u), "fields": b_fields}
    blind_m12_p = os.path.join(CACHE_DIR, "sl4_p3_112_blind_results_M12.json")
    tmp_bm = blind_m12_p + ".tmp"
    with open(tmp_bm, "w", encoding="utf-8") as f:
        json.dump(blind_m12, f, indent=2)
    os.replace(tmp_bm, blind_m12_p)

    # 8. Assemble lift benchmark metadata + EXACT measured filtered depths (R4!) — NO wall-clock timings!
    m_runs = {}
    for M in M_list:
        L = lifts[M]
        mv_d = [int(x) for x in L["min_phi_unscaled_by_deg"]]
        scale_int_exp = max(0, -min(mv_d))  # smallest s >= 0 making 3^s * Phi integral (s = 1 if min = -1)
        b4_u = [int(x) for x in L["min_b4_unscaled"]]
        st_u = [int(x) for x in L["min_stab_unscaled"]]
        b4_depth = min(M, min(scale_int_exp + d + b4_u[d] for d in range(M)))
        st_depth = min(M, min(scale_int_exp + d + st_u[d] for d in range(M)))
        m_runs[f"M{M}"] = {
            "M_deg": int(L["M_deg"]),
            "D": int(L["D"]),
            "sh_tot": int(L["sh_tot"]),
            "scale_den": int(L["scale_den"]),
            "integral_scale_exp": int(scale_int_exp),
            "min_res_scaled": int(L["min_res_scaled"]),
            "K_eff": int(L["K_eff"]),
            "K_unscaled": int(L["K_unscaled"]),
            "min_phi_unscaled_by_deg": mv_d,
            "min_b4_unscaled": b4_u,
            "min_stab_unscaled": st_u,
            "b4_filtered_depth_integral_rescaling": int(b4_depth),
            "stab_filtered_depth_integral_rescaling": int(st_depth),
            "n_stab_checked": int(L["n_stab_checked"]),
        }

    # 9. Load EXACT keyed dL=1 and dL=2 LU pivot metadata (NO globbing!)
    fp_tag = prep_v1_fp[:16]
    lu_summary = {}
    for dL in (1, 2):
        meta_p = os.path.join(CACHE_DIR, f"lu_sl4_112_p3_v1_dL{dL}_{fp_tag}_meta.npz")
        assert os.path.exists(meta_p), f"Missing required keyed LU metadata: {meta_p}"
        m = np.load(meta_p)
        if "prep_v1_fp" in m.files:
            assert str(m["prep_v1_fp"]) == prep_v1_fp, f"LU metadata prep_v1_fp mismatch on dL={dL}"
        pv = m["piv_v"]
        rv = m["row_v3"]
        pv_u, pv_c = np.unique(pv, return_counts=True)
        rv_u, rv_c = np.unique(rv, return_counts=True)
        lu_summary[f"dL{dL}"] = {
            "dim": int(len(pv)),
            "max_pv": int(m["max_pv"]),
            "sum_pv": int(np.sum(pv)),
            "row_v3_hist": {str(int(k)): int(v) for k, v in zip(rv_u, rv_c)},
            "piv_v_hist": {str(int(k)): int(v) for k, v in zip(pv_u, pv_c)},
        }

    # Verify required saturation fields exist directly (NO hardcoded fallbacks!)
    assert "snf_d2_rank" in pr and "snf_d2_nontriv" in pr and "snf_global_content" in pr, \
        "Run src/sl4_exact_saturation.py before exporting witnesses!"

    # Sparse pole-reduction witness summary
    witness_meta_list = []
    for bw in t3_v1.get("bad_slots_witnesses", []):
        witness_meta_list.append({
            "orbit": int(bw["oidx"]),
            "rep_branch": int(bw["r0"]),
            "branch_orbit": [int(x) for x in bw["orb_r"]],
            "stab_order": int(len(bw["H_r0"])),
            "m_prime": int(bw["m_prime"]),
            "X_int_len": int(bw["X_int_len"]),
            "F_old_len": int(bw["F_old_len"]),
            "F_new_len": int(bw["F_new_len"]),
        })

    witness = {
        "schema_version": "paper17.witnesses.v3",
        "cold_build_sha256": sha_manifest,
        "prep_v1_fp": prep_v1_fp,
        "w4_and_gamma_geometry": {
            "W4_sl4_orbit_counts_k0_to_k6": [2, 2, 2, 4, 4, 3, 1],
            "level_Gamma_total_orbits_C2_C3_C4": [int(P_v1["n_orb2"]), int(P_v1["n_orb3"]), int(P_v1["n_orb4"])],
            "level_Gamma_surviving_dims_C2_C3_C4": [int(spec_ref["upper_level"]["dims"][0]), int(len(P_v1["alive3"])), int(len(P_v1["alive4"]))],
            "level_Gamma_stabilizer_dist_2726_orbits": stab_hist,
            "level_Gamma_central_minusI_checks": int(P_v1["n_orb3"]),
            "level_Gamma_noncentral_stabilizer_pairs": int(n_noncentral_pairs),
            "level_Gamma_noncentral_stabilizer_unique_mats": int(len(unique_noncentral_mats)),
            "level_Gamma_total_nonidentity_stabilizer_checks": int(P_v1["n_orb3"]) + int(n_noncentral_pairs),
            "deg0_regularization_min_v3_wdef": int(P_v1["min_v3_wdef"]),
        },
        "spectrum_exact_Q": {
            "lower_level": spec_ref["lower_level"],
            "upper_level": spec_ref["upper_level"],
            "charpoly_Q": [int(c) for c in spec_ref["charpoly_Q"]],
            "U_H_Q": spec_ref["U_H_Q"],
            "T_H_Q": spec_ref["T_H_Q"],
            "rk_U27": int(spec_ref["rk_U27"]),
            "rk_U27_T": int(spec_ref["rk_U27_T"]),
            "rk_stack_T_U27": int(spec_ref["rk_stack_T_U27"]),
            "cochain_rk_UI": int(spec_ref["cochain_rk_UI"]),
            "cochain_rk_UI_D2": int(spec_ref["cochain_rk_UI_D2"]),
            "cochain_null_fix": int(spec_ref["cochain_null_fix"]),
            "row_sum_bound_B_orig": int(specs[("orig", 1000003)]["row_sum_bound_B"]),
            "row_sum_bound_B_v1": int(specs[("v1", 1000003)]["row_sum_bound_B"]),
            "descent_verified_Z": True,
            "primes_verified_identical": [1000003, 1000033],
            "both_transfers_U_H_Q_identical": True,
        },
        "pole_reduction": {
            "tau3_initial": orig_stats,
            "tau3_v1": v1_stats,
            "n_bad_branch_orbits": int(t3_v1["n_bad_branch_orbits"]),
            "n_bad_individual_slots": int(t3_v1["n_bad_individual_slots"]),
            "bad_slots_witness_summary": witness_meta_list,
        },
        "saturation_and_period": {
            "over_Z_D2_rank": int(pr["snf_d2_rank"]),
            "over_Z_H3_cell_torsion_invariant_factors": [int(x) for x in pr["snf_d2_nontriv"]],
            "over_Z_Psi_prim_gcd": int(math.gcd(*[abs(int(x)) for x in pr["Psi_prim"] if int(x) != 0])),
            "over_Z_Psi_prim_global_content": int(pr["snf_global_content"]),
            "canonical_primitive_period_v3": v_om,
            "canonical_primitive_period_unit_prec_K": K_om,
            "canonical_primitive_period_unit_mod3_K": str(om_u),
        },
        "gpu_lifts": {
            "lu_summary": lu_summary,
            "M_runs": m_runs,
            "pairwise_inter_cutoff_diff_v3": pairwise_diff_v3,
        },
        "torus_evaluations": {
            "K_out_M12": int(K_out_M12),
            "benchmark_fields": eval_fields,
            "homology_variants": eval_homology,
        },
        "blind_synthesis_M12_release": blind_m12,
    }

    assert_strict_json_types(witness)
    gz_path = os.path.join(RESULTS_DIR, "paper17_exact_witnesses.json.gz")
    tmp_gz = gz_path + ".tmp.gz"
    raw_bytes = (json.dumps(witness, indent=2, sort_keys=True) + "\n").encode("utf-8")
    with gzip.GzipFile(tmp_gz, mode="wb", mtime=0) as gz:
        gz.write(raw_bytes)
    os.replace(tmp_gz, gz_path)
    print(f"  Wrote {gz_path} ({os.path.getsize(gz_path):,} bytes gzipped, {len(raw_bytes):,} bytes JSON)", flush=True)
    print("EXPORT COMPLETE!", flush=True)


if __name__ == "__main__":
    main()
