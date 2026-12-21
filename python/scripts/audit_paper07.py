"""Generate SHA-256-certified JSON audit for Paper 07 (Gaussian Extremality & Modular-Curve Sczech Tower)."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.modular_tower import certify_paper07_all


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Paper 07 deterministic certification suite.")
    parser.add_argument("--dry-run", action="store_true", help="Compute and verify without overwriting JSON.")
    parser.add_argument("--dps", type=int, default=40, help="Target decimal digits for Birch-Stevens L-value verification (working precision = dps + 10).")
    parser.add_argument("--out", type=Path, default=ROOT / "python" / "results" / "modular_curve_reciprocity_tower_audit.json")
    args = parser.parse_args()

    report = certify_paper07_all(dps=args.dps)
    p1 = report["part1_gaussian_extremality"]
    p2s = report["part2_exact_symbolic_table_verification"]
    p2m = report["part2_modular_symbols_and_congruences"]


    print(
        f"[Part I]  Gaussian extremality certified: {p1['primary_moduli_certified']} primary moduli, "
        f"{p1['coprime_classes_certified']:,} coprime classes (N(c) <= {p1['norm_bound']}), "
        f"violations={p1['violations_half_sqrt_bound']}, unique-lift failures={p1['unique_lift_failures']}, "
        f"max |K_+|/sqrt(N(c))={p1['max_ratio_observed']:.6f}"
    )
    print(
        f"[Part II] Exact char-0 symbolic tables (zero interpolation): {p2s['total_symbolic_entries_verified']:,} entries "
        f"(X_1(5)={p2s['X1_5_exact_entries_verified']}, X_1(6)={p2s['X1_6_exact_entries_verified']}, "
        f"X_1(7)={p2s['X1_7_exact_entries_verified']}, X_1(11)={p2s['X1_11_exact_entries_verified']}), "
        f"Lean match={p2s['all_lean_tables_exact_match']}, "
        f"E_-4 Q(i) derivation={p2s['gaussian_e4_tables_and_27_init_states_derived_exact_Qi']}"
    )
    print(
        f"[Part II] Mod-p cusp congruences: X_1(5) mod-5={p2m['X1_5_mod5_congruence_all_rows']}, "
        f"X_1(7) mod-7={p2m['X1_7_mod7_congruence_all_rows']}"
    )
    census = report["gaussian_envelope"]["census"]
    print("Gaussian maximum checked below norm", census["norm_strictly_below"],
          "on", census["classes"], "classes")
    print("Maximizers outside S5 and the twelve classes", len(census["outside_s5"]),
          len(census["outside_short_families"]))
    print("Equalities in 5|K| = 4M+4 outside S5", census["relative_equalities_by_modulus"])
    print("Exact span deficits", {p: d["deficit"] for p, d in report["jet_ranks"].items()})
    print("Parabolic ranks", {p: d["parabolic_rank"] for p, d in report["winding_ranks"].items()})
    print("Twist enclosures", report["twist_enclosures"])
    data = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if not args.dry_run:
        args.out.write_text(data, encoding="utf-8")
    print("Audit SHA-256", sha256(data.encode()).hexdigest())


if __name__ == "__main__":
    main()
