#!/usr/bin/env python3
"""
Paper 18 — Standalone Reproducible Verifier.

Modes:
  python3 verify_paper18.py [--cpu-only]
      Pure-repository internal consistency & SHA-256 certificate check (<2s):
      authenticates the original JSON and NPZ, the four quartic_*.npz files,
      and Paper 17 Phi_M12_cert.npz, checks FLINT H-rank == 3, mod-3 determinants,
      small-cutoff and M=12 diagnostics, logarithmic tail bound, and (unless
      --cpu-only is passed) the archived 10x10 Schur SNF & mod-729 identity.

  python3 verify_paper18.py --check-witness --cache-dir /path/to/p17_cold_cache
      Partial witness verification against authenticated prep_v1.pkl and
      libsl4_fast_mod3k.so (H @ Y == 0 mod 3, xs_M5 residuals mod 81, Zs column
      matrix, and J_mod9). Does NOT prove rank(B) == 8175 (use --check-cpu).

  python3 verify_paper18.py [--cpu-only] --check-cpu --small --full --cache-dir /path/to/p17_cold_cache
      Full scratch recomputation of F_3 bitplane elimination (asserting array
      equality to saved H), M=5 lift (asserting array equality to saved xs_M5),
      J boundary matrix, small-cutoff obstruction lifting M in {2,3,4}, M=12
      residuals/boundaries, level-105 regularization SNF + exact trace rank +
      omega_Q mod 3^24 + w_0^* defect, and authenticated inter-cutoff diffs.
      Full byte-for-byte release file regeneration uses src/sl4_certify_paper18.py.
"""
import argparse
import json
import os
import pickle
import sys

import flint
import numpy as np

P18_ROOT = os.path.dirname(os.path.abspath(__file__))
SRC_DIR = os.path.join(P18_ROOT, "src")
sys.path.insert(0, SRC_DIR)

from sl4_certify_paper18 import (
    CPUOperatorContext,
    EXPECTED_PHI_M12_SHA256,
    EXPECTED_PREP_FP,
    EXPECTED_PREP_SHA256,
    compute_bdy_J_from_vectors,
    compute_inter_cutoff_diffs,
    compute_level105_regularization_snf,
    eliminate_f3_bitplanes,
    require,
    resolve_cache_paths,
    sha256_file,
    small_cutoff_smith_table,
    v3_arr,
    v3_int,
    verify_m12_certificate,
)

EXPECTED_CERT_JSON_SHA256 = "25b69bcffd605514e55a66ef93c9bc646f92b1b0086012d6d42ec1dec41a99ce"
EXPECTED_WITNESS_NPZ_SHA256 = "10063a107f5414f49bde6ad9c3271303994b981400b6199ec703187ccc47b839"
EXPECTED_SCHUR_NPZ_SHA256 = "d142a2099f8c63fd85facf397ae087c7e9cedd074494063ef6550c7ae93b1d97"


QUARTIC_DIGESTS = {
    "quartic_primitive.npz": "ca733d709ef9268302c6212641f0dff50e7a72958ecdb3f20a4586a03bb35d13",
    "quartic_dual.npz": "4dc29c8fd418e0d7c19461ec9aea54d6ed7362278cd49aa8286bcc7cd7948fdc",
    "quartic_periods.npz": "cea0198ea157f2e79b233cd68f06bca838f479037ab438bcf9bd7efd71a6a7c1",
    "quartic_prospective.npz": "e897ead8946220aa5e24b843e7640283c18d05297bfdb1519f70f721ba142d9d",
}


def verify_pure_repo(p17_dir, cpu_only=False):
    # See src/quartic_precision.py and src/quartic_prospective.py for the arithmetic.
    for name, digest in QUARTIC_DIGESTS.items():
        path = os.path.join(P18_ROOT, "results", name)
        require(sha256_file(path) == digest, f"{name} SHA-256 mismatch")
    json_path = os.path.join(P18_ROOT, "results", "paper18_certificates.json")
    npz_path = os.path.join(P18_ROOT, "results", "paper18_cpu_witness.npz")
    phi12_path = os.path.join(p17_dir, "results", "Phi_M12_cert.npz")

    require(os.path.exists(json_path), f"Missing {json_path}")
    require(os.path.exists(npz_path), f"Missing {npz_path}")
    require(os.path.exists(phi12_path), f"Missing {phi12_path}")
    require(
        sha256_file(json_path) == EXPECTED_CERT_JSON_SHA256,
        "paper18_certificates.json SHA-256 mismatch",
    )
    require(
        sha256_file(npz_path) == EXPECTED_WITNESS_NPZ_SHA256,
        "paper18_cpu_witness.npz SHA-256 mismatch",
    )
    require(
        sha256_file(phi12_path) == EXPECTED_PHI_M12_SHA256,
        "Phi_M12_cert.npz SHA-256 mismatch",
    )

    with open(json_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    wit = np.load(npz_path)

    # 1. Verify input manifest constants
    require(
        cert["inputs"] == {
            "prep_v1_sha256": EXPECTED_PREP_SHA256,
            "prep_v1_fp": EXPECTED_PREP_FP,
            "phi_M12_cert_sha256": EXPECTED_PHI_M12_SHA256,
        },
        "JSON inputs manifest mismatch vs expected Paper 17 SHA-256/fingerprint constants",
    )

    # 2. Verify CPU degree-1 & H-cokernel dimensions, entries, and rank
    deg1 = cert["cpu_deg1_mod3"]
    require(deg1["dimension"] == 8178, f"Unexpected cpu_deg1 dimension: {deg1['dimension']}")
    require(deg1["rank_F3"] == 8175, f"Unexpected cpu_deg1 rank_F3: {deg1['rank_F3']}")
    require(
        deg1["free_columns"] == [8161, 8176, 8177],
        f"Unexpected free_columns: {deg1['free_columns']}",
    )
    free_cols = wit["free_cols"].astype(int).tolist()
    require(free_cols == deg1["free_columns"], "NPZ free_cols mismatch vs JSON")

    H = wit["H"].astype(np.int64)
    require(H.shape == (3, 8178), f"Unexpected H shape: {H.shape}")
    require(np.all((H >= 0) & (H < 3)), "H contains entries outside {0, 1, 2}")
    require(int(flint.nmod_mat(H.tolist(), 3).rank()) == 3, "H does not have full F3 rank 3")

    # 3. Verify M=5 witness shape, degree-0 mass zero, free coordinates, and Zs column matrix
    coords = wit["coords"].astype(np.int64)
    Zs = wit["Zs"].astype(np.int64)
    J_mod9 = wit["J_mod9"].astype(np.int64)
    require(coords.tolist() == cert["cpu_M5_lift"]["coords"], "NPZ coords mismatch vs JSON")
    require(
        Zs.tolist() == cert["cpu_M5_lift"]["obstruction_Zs_mod3"],
        "NPZ Zs mismatch vs JSON",
    )
    require(
        Zs.tolist() == [[0, 0, 2], [0, 1, 0], [1, 0, 0]],
        f"Unexpected obstruction Zs column matrix: {Zs.tolist()}",
    )
    require(
        J_mod9.tolist() == cert["boundary_J_certificate"]["J_mod9"],
        "NPZ J_mod9 mismatch vs JSON",
    )
    require(int(flint.nmod_mat(coords.tolist(), 3).det()) != 0, "coords singular mod 3")
    det_zs = int(flint.nmod_mat(Zs.tolist(), 3).det())
    require(
        det_zs == cert["cpu_M5_lift"]["obstruction_det_mod3"] and det_zs == 1,
        f"Unexpected det(Zs) mod 3: {det_zs}",
    )
    require(
        cert["cpu_M5_lift"]["residual_valuations"] == [1, 2, 3],
        "Unexpected residual_valuations in JSON",
    )

    xs_M5 = wit["xs_M5"].astype(np.int64)
    require(xs_M5.shape == (3, 2726, 35), f"Unexpected xs_M5 shape: {xs_M5.shape}")
    require(not np.any(xs_M5[:, :, 0]), "xs_M5 has nonzero degree-0 mass coordinate")
    deg1_flat = xs_M5[:, :, 1:4].reshape(3, 8178)
    for j in range(3):
        got_free = (deg1_flat[j, free_cols] % 3).tolist()
        exp_free = (coords[:, j] % 3).tolist()
        require(got_free == exp_free, f"xs_M5[{j}] free-column mismatch vs coords[:, {j}]")

    # 4. Verify boundary J_mod9 & reduced mod-3 determinant
    require(not (J_mod9[:, 1] % 3).any(), "Middle column of J_mod9 not divisible by 3")
    J_red = J_mod9.copy()
    J_red[:, 1] //= 3
    J_red %= 3
    require(
        J_red.tolist() == cert["boundary_J_certificate"]["J_reduced_mod3"],
        "Recomputed J_reduced_mod3 mismatch vs JSON",
    )
    det_j = int(flint.nmod_mat(J_red.tolist(), 3).det())
    require(
        det_j == cert["boundary_J_certificate"]["J_reduced_det_mod3"] and det_j == 2,
        f"Unexpected det(J_reduced_mod3): {det_j}",
    )

    # 5. Verify archived 10x10 Schur SNF & unimodular Schur identity mod 729 across JSON & NPZ
    if not cpu_only:
        schur = cert["gpu_schur_certificate"]
        require(
            schur["schur_npz_sha256"] == EXPECTED_SCHUR_NPZ_SHA256,
            "Unexpected schur_npz_sha256",
        )
        for key in ("S_full_mod729", "U_tr_mod729", "V_tr_mod729", "U_tr_inv_mod3", "V_tr_inv_mod3"):
            require(key in wit, f"Missing {key} in NPZ")
            require(wit[key].astype(int).tolist() == schur[key], f"NPZ/JSON mismatch for {key}")

        S_full = wit["S_full_mod729"].astype(np.int64)
        U_tr = wit["U_tr_mod729"].astype(np.int64)
        V_tr = wit["V_tr_mod729"].astype(np.int64)
        M_z = flint.fmpz_mat(S_full.tolist())
        snf_diag = [int(M_z.snf()[i, i]) for i in range(10)]
        snf_v3 = [v3_int(x) for x in snf_diag]
        require(snf_v3 == [0] * 7 + [1, 2, 3], f"Unexpected Schur SNF_v3: {snf_v3}")
        require(schur["S_full_mod729_snf_v3"] == snf_v3, "JSON S_full_mod729_snf_v3 mismatch")
        diag_exp = np.diag([1] * 7 + [3, 9, 27]).astype(np.int64)
        require(
            np.array_equal((U_tr @ S_full @ V_tr) % 729, diag_exp),
            "U_tr * S_full * V_tr != diag(1^7,3,9,27) mod 729",
        )
        det_u = int(flint.nmod_mat((U_tr % 3).tolist(), 3).det())
        det_v = int(flint.nmod_mat((V_tr % 3).tolist(), 3).det())
        require(det_u != 0 and det_u == schur["U_tr_det_mod3"], "U_tr det_mod3 mismatch")
        require(det_v != 0 and det_v == schur["V_tr_det_mod3"], "V_tr det_mod3 mismatch")
        U_inv = wit["U_tr_inv_mod3"].astype(np.int64)
        V_inv = wit["V_tr_inv_mod3"].astype(np.int64)
        require(np.array_equal(((U_tr % 3) @ U_inv) % 3, np.eye(10, dtype=np.int64)), "U_tr inverse fail")
        require(np.array_equal(((V_tr % 3) @ V_inv) % 3, np.eye(10, dtype=np.int64)), "V_tr inverse fail")
        require(
            schur["snf_mod_3_12"] == {
                "U22": {"snf_v3": [0] * 7 + [1, 2, 2], "unit10_mod27": 7},
                "S_deg3": {"snf_v3": [0] * 7 + [1, 2, 3], "unit10_mod27": 11},
                "S_no_cross": {"snf_v3": [0] * 7 + [1, 2, 3], "unit10_mod27": 23},
                "S_full": {"snf_v3": [0] * 7 + [1, 2, 3], "unit10_mod27": 19},
            },
            "Unexpected snf_mod_3_12 progression in JSON",
        )

    # 6. Verify small cutoffs, level-105 regularization, M=12 diagnostics & log-tail bounds
    require(
        cert["small_cutoff_smith_exponents"] == {
            "M2_composed": [1, 1, 1],
            "M2_streamed": [1, 1, 2],
            "M3_composed": [1, 2, 2],
            "M3_streamed": [1, 2, 3],
            "M4_composed": [1, 2, 3],
            "M4_streamed": [1, 2, 3],
        },
        "Unexpected small_cutoff_smith_exponents in JSON",
    )
    reg = cert["level105_regularization"]
    require(reg["shape"] == [79, 59], "Unexpected level105 shape")
    require(reg["snf_rank"] == 42 and reg["snf_gt1"] == [4, 48], "Unexpected level105 SNF")
    require(
        reg["min_v3_wdef_direct"] == 23
        and reg["min_v3_wdef_stored"] == 23
        and reg["augmented_exact_trace_rank"] == 42
        and reg["seed_den_coprime_to_3"] is True
        and reg["omega_mod3_24"] == 269510577936
        and v3_int(reg["omega_mod3_24"]) == 1,
        "Unexpected level105 regularization/seed diagnostics",
    )
    require(min(d - v3_int(d) for d in range(12, 500)) == 11, "Log-tail check failed")
    m12 = cert["M12_certificate"]
    require(m12["moment_v3_scaled"] == [4] + [3] * 11, "Unexpected moment_v3_scaled")
    require(m12["streamed_res_v3_scaled"] == [24] + [22] * 11, "Unexpected streamed_res_v3_scaled")
    require(
        m12["orbit1379_composed_res_v3_scaled"] == [24] + [15] * 11,
        "Unexpected orbit1379_composed_res_v3_scaled",
    )
    require(
        m12["bdy4_v3_scaled"] == [24, 14, 13, 12, 12, 11, 10, 9, 8, 7, 5, 4],
        "Unexpected bdy4_v3_scaled",
    )
    require(
        m12["bdy4_v3_unscaled"] == [20, 10, 9, 8, 8, 7, 6, 5, 4, 3, 1, 0],
        "Unexpected bdy4_v3_unscaled",
    )
    require(m12["J_selected_bdy_v3_unscaled"] == [10, 10, 10], "Unexpected J_selected_bdy_v3_unscaled")
    require(m12["J_selected_bdy_v3_scaled"] == [14, 14, 14], "Unexpected J_selected_bdy_v3_scaled")
    diffs = cert["inter_cutoff_unscaled_diffs"]
    require(diffs["M8_to_M9_unscaled"] == [20] + [4] * 7, "Unexpected M8->M9 diffs")
    require(diffs["M9_to_M10_unscaled"] == [20] + [4] * 8, "Unexpected M9->M10 diffs")
    require(diffs["M10_to_M12_unscaled"] == [20] + [6] * 9, "Unexpected M10->M12 diffs")

    print("[PASS] Pure-repo internal consistency & archived certificate verification passed (<2s).")
    return cert, wit


def verify_witness_mode(prep, lib_path, cert, wit):
    ctx = CPUOperatorContext(prep, lib_path)
    Y = ctx.build_deg1_mod3()
    H = wit["H"].astype(np.int32)
    require(H.shape == (3, 8178), f"Unexpected H shape: {H.shape}")
    require(int(flint.nmod_mat(H.tolist(), 3).rank()) == 3, "H rank != 3")
    require(not ((H @ Y) % 3).any(), "H @ Y != 0 mod 3")

    ctx.setup(5)
    xs_M5 = wit["xs_M5"].astype(np.int64)
    coords = np.array(cert["cpu_M5_lift"]["coords"], dtype=np.int64)
    free_cols = cert["cpu_deg1_mod3"]["free_columns"]
    require(xs_M5.shape == (3, 2726, 35), f"Unexpected xs_M5 shape: {xs_M5.shape}")
    deg1_flat = xs_M5[:, :, 1:4].reshape(3, 8178)
    z_cols = []
    for j in range(3):
        require(
            (deg1_flat[j, free_cols] % 3).tolist() == (coords[:, j] % 3).tolist(),
            f"xs_M5[{j}] free-column coordinates mismatch coords",
        )
        r = ctx.apply_A_div3(xs_M5[j], 81)
        require(v3_arr(r) == j + 1, f"Witness x_{j+1} has wrong residual valuation")
        z = (H @ (r[:, 1:4].reshape(-1) // (3 ** (j + 1)))) % 3
        z_cols.append([int(t) for t in z])
    Zs_check = np.array(z_cols, dtype=np.int32).T.tolist()
    require(
        Zs_check == cert["cpu_M5_lift"]["obstruction_Zs_mod3"],
        f"Witness Zs mismatch: {Zs_check} != {cert['cpu_M5_lift']['obstruction_Zs_mod3']}",
    )

    J_mod9, J_red = compute_bdy_J_from_vectors(prep["bdy4_terms"], [xs_M5[0], xs_M5[1], xs_M5[2]])
    require(np.array_equal(J_mod9, wit["J_mod9"]), "Recomputed J_mod9 mismatch vs NPZ")
    require(
        J_red.tolist() == cert["boundary_J_certificate"]["J_reduced_mod3"],
        "Recomputed J_red mismatch vs JSON",
    )
    print("[PASS] Witness verification (H @ Y == 0 mod 3, A5(xs_M5) lifts, Zs, J_mod9) passed.")


def verify_cpu_scratch(prep, lib_path, p17_dir, cache_sub, cert, wit, do_small=False, do_full=False):
    ctx = CPUOperatorContext(prep, lib_path)
    Y = ctx.build_deg1_mod3()
    free_cols, H, solve = eliminate_f3_bitplanes(Y)
    require(free_cols == cert["cpu_deg1_mod3"]["free_columns"], "free_cols mismatch vs JSON")
    require(np.array_equal(H.astype(np.uint8), wit["H"]), "Rebuilt H differs from saved NPZ")

    ctx.setup(5)
    coords = np.array(cert["cpu_M5_lift"]["coords"], dtype=np.int32)
    z_cols = []
    xs_M5 = []
    for j in range(3):
        x = np.zeros((ctx.n, ctx.D), dtype=np.int64)
        r = x.copy()
        for k in range(j + 1):
            y = solve(
                (-(r[:, 1:4] // (3 ** k)).reshape(-1) % 3).astype(np.int32),
                coords[:, j] // (3 ** k) % 3,
            )
            x[:, 1:4] = (x[:, 1:4] + (3 ** k) * y.reshape(ctx.n, 3)) % 81
            r = ctx.apply_A_div3(x, 81)
            x[:, 4:] = (x[:, 4:] - r[:, 4:]) % 81
            r = ctx.apply_A_div3(x, 81)
            require(not (r % (3 ** (k + 1))).any(), "Step divisibility check failed")
        require(v3_arr(r) == j + 1, f"Unexpected residual valuation for x_{j+1}")
        z = (H @ (r[:, 1:4].reshape(-1) // (3 ** (j + 1)))) % 3
        z_cols.append([int(t) for t in z])
        xs_M5.append(x % 81)
    Zs = np.array(z_cols, dtype=np.int32).T.tolist()
    require(Zs == cert["cpu_M5_lift"]["obstruction_Zs_mod3"], "Rebuilt Zs mismatch vs JSON")
    require(
        np.array_equal(np.stack(xs_M5, axis=0).astype(np.uint8), wit["xs_M5"]),
        "Rebuilt xs_M5 differs from saved NPZ",
    )

    J_mod9, J_red = compute_bdy_J_from_vectors(prep["bdy4_terms"], xs_M5)
    require(J_mod9.tolist() == cert["boundary_J_certificate"]["J_mod9"], "J_mod9 mismatch vs JSON")
    require(J_red.tolist() == cert["boundary_J_certificate"]["J_reduced_mod3"], "J_red mismatch vs JSON")
    print("[PASS] Full scratch F_3 elimination + M=5 lift + J boundary verification passed.")

    if do_small:
        small_cutoffs = small_cutoff_smith_table(ctx, H, solve)
        require(
            small_cutoffs == cert["small_cutoff_smith_exponents"],
            "Small-cutoff Smith table mismatch vs JSON",
        )
        print("[PASS] Small-cutoff exact Smith table (M=2,3,4 composed & streamed) passed.")

    if do_full:
        phi12_path = os.path.join(p17_dir, "results", "Phi_M12_cert.npz")
        P_m12 = np.load(phi12_path)["Phi"]
        m12_cert = verify_m12_certificate(ctx, P_m12)
        require(m12_cert == cert["M12_certificate"], "M=12 certificate mismatch vs JSON")
        reg_snf = compute_level105_regularization_snf(
            prep, os.path.join(p17_dir, "src"), cache_sub
        )
        require(reg_snf == cert["level105_regularization"], "Level-105 SNF/trace mismatch vs JSON")
        inter_diffs = compute_inter_cutoff_diffs(cache_sub, P_m12=P_m12)
        require(inter_diffs == cert["inter_cutoff_unscaled_diffs"], "Inter-cutoff diffs mismatch vs JSON")
        print("[PASS] Full M=12 certificate + level-105 SNF/trace + inter-cutoff diffs passed.")


def main():
    default_p17 = os.path.join(
        os.path.dirname(P18_ROOT), "17-sl4-overconvergent-quartic-class-fields"
    )
    ap = argparse.ArgumentParser()
    ap.add_argument("--cache-dir", default="/tmp/p17_cold_v3")
    ap.add_argument("--lib-path", default=None)
    ap.add_argument("--p17-dir", default=default_p17)
    ap.add_argument("--cpu-only", action="store_true")
    ap.add_argument("--check-witness", action="store_true")
    ap.add_argument("--check-cpu", action="store_true")
    ap.add_argument("--small", action="store_true")
    ap.add_argument("--full", action="store_true")
    args = ap.parse_args()

    cert, wit = verify_pure_repo(args.p17_dir, cpu_only=args.cpu_only)

    if args.check_witness or args.check_cpu or args.small or args.full:
        cache_sub, prep_path, lib_path = resolve_cache_paths(
            args.cache_dir, args.p17_dir, args.lib_path
        )
        require(sha256_file(prep_path) == EXPECTED_PREP_SHA256, "prep_v1 SHA-256 mismatch")
        with open(prep_path, "rb") as f:
            prep = pickle.load(f)
        require(prep["prep_v1_fp"] == EXPECTED_PREP_FP, "prep_v1_fp mismatch")

        if args.check_witness:
            verify_witness_mode(prep, lib_path, cert, wit)
        if args.check_cpu or args.small or args.full:
            verify_cpu_scratch(
                prep, lib_path, args.p17_dir, cache_sub, cert, wit,
                do_small=args.small, do_full=args.full,
            )


if __name__ == "__main__":
    main()
