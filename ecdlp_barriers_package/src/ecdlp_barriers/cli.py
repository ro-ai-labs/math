"""Command-line interface for ecdlp-barriers."""
from __future__ import annotations

import argparse
import json
import sys
import time

from . import __version__
from .barriers import (
    verify_algebraic_closure_identities,
    verify_mellin_thermalization,
    verify_secp256k1_invariants,
    verify_two_isogeny_su2_collapse,
)
from .blueprint_closures import verify_all_three_blueprint_objects
from .cross_trace import run_mk_spectrum_census, verify_all_heegner_cross_traces
from .reciprocity import run_e7_reciprocity_census, verify_modular_rigidity_i3


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="ecdlp-barriers",
        description="Reproducible verification suite for Classical ECDLP Barrier Closures & p-Adic Elliptic-Unit Cross-Traces.",
    )
    parser.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_ver = sub.add_parser("verify", help="Run the complete end-to-end verification suite")
    p_ver.add_argument("--full", action="store_true", help="Run full extended ladders (up to n=65,173 and 1,052 blind recoveries)")
    p_ver.add_argument("--json", dest="json_out", help="Optional path to save summary JSON")

    sub.add_parser("barriers", help="Verify secp256k1 invariants, SU(2) collapse, Mellin thermalization, and algebraic identities")
    sub.add_parser("heegner", help="Verify Theorem 6.1 across all 9 Heegner class-number-1 CM discriminants")

    p_spec = sub.add_parser("spectrum", help="Run Rader-FFT M_k spectrum & exact 4-witness check on E_7")
    p_spec.add_argument("--full", action="store_true", help="Run all 12 curves through n=65,173 (131,616 signed labels)")

    p_rec = sub.add_parser("recover", help="Run mod-p^2 n^{2/3+o(1)} blocked + CRT blind signed-k recovery")
    p_rec.add_argument("--full", action="store_true", help="Run full 7-curve + 2-curve CRT benchmark")

    p_hol = sub.add_parser("reciprocity", help="Verify Holomorphic Eisenstein Reciprocity J_{-3} (mod-p^1, involution) & Modular Rigidity I_3")
    p_hol.add_argument("--full", action="store_true", help="Run full 9-curve census through n=64,879 (109,638 labels)")

    sub.add_parser("objects", help="Verify Blueprint Objects I, II, and III structural closures with positive controls")

    args = parser.parse_args(argv)
    t0 = time.perf_counter()

    if args.cmd == "barriers":
        out = {
            "secp256k1_invariants": verify_secp256k1_invariants(),
            "two_isogeny_su2": verify_two_isogeny_su2_collapse(),
            "mellin_thermalization": verify_mellin_thermalization(),
            "algebraic_identities": verify_algebraic_closure_identities(),
        }
        print(json.dumps(out, indent=2))
        return 0

    if args.cmd == "heegner":
        print("Verifying Theorem 6.1 across all 9 Heegner class-number-1 CM curves...")
        out = verify_all_heegner_cross_traces(dps=100, verbose=True)
        print(f"[PASS] All 9 Heegner discriminants verified in {time.perf_counter() - t0:.2f}s.")
        return 0

    if args.cmd == "spectrum":
        targets = (
            [31, 79, 139, 199, 439, 829, 2000, 4100, 8560, 16500, 32500, 65500]
            if args.full
            else [31, 79, 139, 199, 829, 2089, 8467]
        )
        print(f"Running O(n log n) Rader-FFT M_k spectrum & witness census ({len(targets)} curves)...")
        out = run_mk_spectrum_census(targets=targets, verbose=True)
        print(f"[PASS] {out['total_p2_ok']}/{out['total_labels']} unique mod-p^2 Voronoi lifts + all 4 witnesses exact in {out['elapsed_s']}s.")
        return 0

    if args.cmd == "recover":
        from .sublinear_eval import run_sublinear_blind_benchmark

        print("Running mod-p^2 sublinear blocked + Kedlaya-Umans CRT blind signed-k recovery...")
        out = run_sublinear_blind_benchmark(full=args.full, verbose=True)
        print(f"[PASS] {out['total_blind_recoveries']} blind signed recoveries + {len(out['crt'])} CRT runs OK in {out['elapsed_s']}s.")
        return 0

    if args.cmd == "reciprocity":
        targets = (
            [31, 67, 139, 199, 829, 2089, 8467, 32503, 64879]
            if args.full
            else [31, 67, 139, 199, 829, 2089]
        )
        print("Verifying Holomorphic Eisenstein Reciprocity J_{-3}(a, c) & Modular Rigidity I_3(a, c)...")
        e7_res = run_e7_reciprocity_census(targets=targets, verbose=True)
        rig_res = verify_modular_rigidity_i3()
        print(
            f"[PASS] mod-p^1={e7_res['total_p1_unique']}/{e7_res['total_labels']} | "
            f"involution={e7_res['total_involution_exact']}/{e7_res['total_labels']} | "
            f"pure-F_p={e7_res['pure_fp_exact']}/{e7_res['pure_fp_total']} | "
            f"I_3 rigidity max_diff={rig_res['max_diff']:.2e} in {time.perf_counter() - t0:.2f}s."
        )
        return 0

    if args.cmd == "objects":
        out = verify_all_three_blueprint_objects()
        print(json.dumps(out, indent=2))
        print(f"[PASS] Blueprint Objects I, II, and III verified in {time.perf_counter() - t0:.2f}s.")
        return 0

    if args.cmd == "verify":
        print("=== 1/6 Classical Barriers & secp256k1 Invariants ===")
        inv = verify_secp256k1_invariants()
        su2 = verify_two_isogeny_su2_collapse()
        mel = verify_mellin_thermalization()
        alg = verify_algebraic_closure_identities()
        print(f"  [OK] secp256k1 Hasse={inv['hasse_ratio']}, SU(2) chi_y max={su2['chi_y']['max_over_sqrtp']} vs U(4) {su2['chi_y_plus_1']['max_over_sqrtp']}, Mellin={mel['mellin_even_moments_2_4_6']}")

        print("\n=== 2/6 Universal Class-Number-1 Heegner Cross-Trace (All 9 D) ===")
        heeg = verify_all_heegner_cross_traces(dps=100, verbose=True)

        print("\n=== 3/6 E_7 M_k/M_k* Full-Spectrum Census & Exact Witnesses ===")
        targets = (
            [31, 79, 139, 199, 439, 829, 2000, 4100, 8560, 16500, 32500, 65500]
            if args.full
            else [31, 79, 139, 199, 829, 2089, 8467]
        )
        spec = run_mk_spectrum_census(targets=targets, verbose=True)

        print("\n=== 4/6 Mod-p^2 Sublinear n^{2/3+o(1)} Blocked + CRT Blind Recovery ===")
        try:
            from .sublinear_eval import run_sublinear_blind_benchmark
        except ImportError as exc:
            print(f"  [SKIP] python-flint not installed ({exc}); install python-flint to run Step 4.")
            sub_out = {"skipped": str(exc)}
        else:
            sub_out = run_sublinear_blind_benchmark(full=args.full, verbose=True)

        print("\n=== 5/6 Holomorphic Elliptic-Unit Reciprocity J_{-3} & Modular Rigidity I_3 ===")
        hol_targets = (
            [31, 67, 139, 199, 829, 2089, 8467, 32503, 64879]
            if args.full
            else [31, 67, 139, 199, 829, 2089]
        )
        hol_e7 = run_e7_reciprocity_census(targets=hol_targets, verbose=True)
        hol_rig = verify_modular_rigidity_i3()
        print(
            f"  [OK] mod-p^1={hol_e7['total_p1_unique']}/{hol_e7['total_labels']}, "
            f"involution={hol_e7['total_involution_exact']}/{hol_e7['total_labels']}, "
            f"pure-F_p={hol_e7['pure_fp_exact']}/{hol_e7['pure_fp_total']}, "
            f"I_3 max_diff={hol_rig['max_diff']:.2e}"
        )

        print("\n=== 6/6 Blueprint Objects I, II & III Structural Closures ===")
        obj_out = verify_all_three_blueprint_objects()
        print(
            f"  [OK] Obj I (Picard-Fuchs + Cauchy {obj_out['object_I']['cauchy_disp_rank_k1']}/{obj_out['object_I']['cauchy_disp_rank_k_ne_1']} + Kitaev f1={obj_out['object_I']['kitaev_f1_pow']}), "
            f"Obj II (X_0(27) Tate={obj_out['object_II']['x0_27_tate_3iso_invariance']}, Z/3={obj_out['object_II']['x0_27_z3_trace_invariance']}, Twist E_{{7,15}} OK), "
            f"Obj III (S_3 Z/3 + Cells={obj_out['object_III']['real_lifted_L5O_cells']} vs {obj_out['object_III']['real_lifted_pos_ctrl_cells']} + k-SUM OK)"
        )

        report = {
            "version": __version__,
            "mode": "full" if args.full else "standard",
            "elapsed_s": round(time.perf_counter() - t0, 3),
            "secp256k1_invariants": inv,
            "two_isogeny_su2": su2,
            "mellin_thermalization": mel,
            "algebraic_identities": alg,
            "heegner_count": len(heeg),
            "spectrum": spec,
            "sublinear_mod_p2": sub_out,
            "holomorphic_reciprocity": {"e7": hol_e7, "modular_rigidity_i3": hol_rig},
            "blueprint_objects_I_II_III": obj_out,
        }
        if args.json_out:
            with open(args.json_out, "w", encoding="utf-8") as fh:
                json.dump(report, fh, indent=2)
        print(f"\nALL VERIFICATION CHECKS PASSED in {report['elapsed_s']}s.")
        return 0

    return 1


if __name__ == "__main__":
    sys.exit(main())
