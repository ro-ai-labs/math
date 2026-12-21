"""Reproduce the data for Paper 10, Recovering Gross–Stark Units from a Weight Derivative."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.weight_deformed_gross_stark import certify_paper10_full


def main() -> None:
    if not __debug__:
        raise RuntimeError("Refusing to run Paper 10 audit under python -O (assertions disabled)")

    parser = argparse.ArgumentParser(description="Run Paper 10 deterministic certification suite.")
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Compute and verify against stored JSON and SHA256SUMS without overwriting.",
    )
    parser.add_argument("--prec3", type=int, default=28, help="3-adic precision for Gamma_0(6).")
    parser.add_argument("--prec5", type=int, default=22, help="5-adic precision for Gamma_0(10).")
    parser.add_argument("--prec7", type=int, default=18, help="7-adic precision for Gamma_0(14).")
    args = parser.parse_args()

    t0 = time.perf_counter()
    report = certify_paper10_full(prec_3=args.prec3, prec_5=args.prec5, prec_7=args.prec7)
    elapsed = time.perf_counter() - t0

    act1 = report["act1_measure_comparison_and_spectral"]
    lifts = report["act2_weight_deformed_lifts"]
    tot = report["summary_totals"]
    d905c = report["act3_D905_complementary_D16_unit"]

    print(
        f"[Paper 10] Act I certified: Dual-chart Bruhat-Tits depths n=1,2,3 "
        f"({tot['bruhat_tits_balls_both_charts']} balls across both charts) + "
        f"exact U_p/W_p spectral equivalence ker(U_p - I) == ker(W_p + I) for p=3,5,7"
    )
    print(
        f"[Paper 10] Act II weight-(2+eps) lifts in D_{{2+eps}}(Z_p)/F^{{K,M}} (obs e_1*rho(b) == 0 mod p^M): "
        f"p=3 (prec={args.prec3}, K={lifts['Gamma0_6_p3']['work_M']}, M={lifts['Gamma0_6_p3']['M_filtration']}, iters={lifts['Gamma0_6_p3']['lift_iterations']}), "
        f"p=5 (prec={args.prec5}, work={lifts['Gamma0_10_p5']['prec']}, K={lifts['Gamma0_10_p5']['work_M']}, M={lifts['Gamma0_10_p5']['M_filtration']}, iters={lifts['Gamma0_10_p5']['lift_iterations']}), "
        f"p=7 (prec={args.prec7}, K={lifts['Gamma0_14_p7']['work_M']}, M={lifts['Gamma0_14_p7']['M_filtration']}, iters={lifts['Gamma0_14_p7']['lift_iterations']})"
    )
    expected = (5774, 8, 16, 13, 16, 96, 38, 96, 96, 96, 640, 70, 30, 32, 45, 48, 4)
    got = (
        tot["bruhat_tits_balls_both_charts"],
        tot["non_torsion_genus_units"],
        tot["entries_certified"],
        tot["distinct_real_quadratic_fields"],
        tot["full_odd_rational_rank_entries"],
        tot["oriented_classes_certified"],
        tot["half_integral_v0_classes"],
        tot["exact_projection_matches"],
        tot["artin_exact_closures"],
        tot["artin_fresh_frobenius_witnesses"],
        tot["artin_group_compositions"],
        tot["literal_farey_conjugation_checks"],
        tot["gamma0_2_literal_checks"],
        tot["gamma0_2_mod_teich_checks"],
        tot["sigma_infty_literal_pairs"],
        tot["sigma_infty_mod_teich_pairs"],
        d905c["matched_classes_count"],
    )
    if got != expected:
        raise ValueError(f"Unexpected Paper 10 totals: got {got}, expected {expected}")

    print(
        f"[Paper 10] Act III certified: {tot['non_torsion_genus_units']}/8 signed non-torsion genus p-units, "
        f"D=905 complementary D_16 unit ({d905c['matched_classes_count']}/{d905c['total_classes_in_field']} classes, lc=27), "
        f"{tot['oriented_classes_certified']}/96 denominator-compensated classes ({tot['half_integral_v0_classes']} with odd 2v_0), "
        f"Artin {tot['artin_exact_closures']}/96 closures + {tot['artin_fresh_frobenius_witnesses']}/96 fresh Frob + {tot['artin_group_compositions']}/640 comp, "
        f"original normalization {tot['literal_farey_conjugation_checks']}/70 literal Farey + "
        f"{tot['gamma0_2_literal_checks']}/32 literal ({tot['gamma0_2_mod_teich_checks']}/32 mod mu) Gamma_0(2) + "
        f"{tot['sigma_infty_literal_pairs']}/48 literal ({tot['sigma_infty_mod_teich_pairs']}/48 mod mu) sigma_infty pairs in {elapsed:.2f}s"
    )

    entries = report["act3_all_16_unprojected_entries"]
    if report["ranks"] != {"projected": 20, "norm": 28, "full": 48}:
        raise ValueError("Unexpected Frobenius ranks")
    if not all(e["saturation"]["normalized_products_verified"] == e["h_plus"] for e in entries):
        raise ValueError("Incomplete norm products")
    checks = [e["corrected_norm_checks"] for e in entries]
    counts = tuple(sum(c[key] for c in checks) for key in
                   ("seed_formula", "direct_residues", "change_of_representative", "inversion"))
    if counts != (96, 96, 32, 48):
        raise ValueError(f"Incomplete checks of corrected norms: {counts}")
    print("[Paper 10] Ranks 20 + 28 = 48. Verified 96 corrected products, "
          "32 changes of representative and 48 inverse pairs.")

    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    out_path = ROOT / "python" / "results" / "weight_deformed_gross_stark_audit.json"
    sha_manifest = ROOT / "python" / "results" / "SHA256SUMS"

    if (args.prec3, args.prec5, args.prec7) != (28, 22, 18):
        print(f"Custom precision run (sha256={digest}). The reference file is unchanged.")
        return
    if args.dry_run:
        if not out_path.exists():
            raise FileNotFoundError(f"Missing certified JSON at {out_path}")
        if out_path.read_bytes() != payload.encode("utf-8"):
            raise ValueError(f"Recomputed Paper 10 JSON (sha256={digest}) differs from stored JSON at {out_path}!")
        if not sha_manifest.exists():
            raise FileNotFoundError(f"Missing SHA256SUMS manifest at {sha_manifest}")
        expected_line = f"{digest}  {out_path.name}"
        manifest_lines = [ln.strip() for ln in sha_manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if expected_line not in manifest_lines:
            raise ValueError(f"Digest {expected_line} not found in {sha_manifest}!")
        print(f"[DRY RUN] Verified byte-identical JSON and SHA256SUMS manifest match (sha256={digest})")
    else:
        out_path.write_text(payload, encoding="utf-8")
        print(f"Wrote certified Paper 10 audit to {out_path} (sha256={digest})")


if __name__ == "__main__":
    main()
