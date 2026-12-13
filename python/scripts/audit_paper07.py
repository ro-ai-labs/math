"""Generate SHA-256-certified JSON audit for Paper 07 (Gaussian Extremality & Modular-Curve Sczech Tower)."""
from __future__ import annotations

import argparse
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
    args = parser.parse_args()

    report = certify_paper07_all(dps=args.dps)
    p1 = report["part1_gaussian_extremality"]
    p2s = report["part2_exact_symbolic_table_verification"]
    p2m = report["part2_modular_symbols_and_congruences"]
    p2b = report["part2_riemann_roch_and_bsd_selection"]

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
    for cname, data in p2m["modular_symbols"].items():
        print(
            f"[Part II] {cname} on Gamma_0({data['level']}): "
            f"P^1={data['p1_size']}, gens={data['schreier_generator_count']}, "
            f"cusps_zero={data['all_cusps_zero']}, AL={data['atkin_lehner']}, "
            f"BS_const={data['birch_stevens_constant']}, spread={data['max_pairwise_ratio_spread_str']}, "
            f"Deligne_upper(unscaled/scaled)={data['max_deligne_tail_bound_unscaled']}/{data['max_deligne_tail_bound_scaled']}"
        )
    print(
        f"[Part II] Riemann-Roch dims (p=5,7,11,13): "
        f"{ {k: v['observed_rank'] for k, v in p2b['riemann_roch_dimensions'].items()} }"
    )
    print(
        f"[Part II] BSD selection parabolic dims (N=7,11,13,29,37): "
        f"{ {k: v['parabolic_dim'] for k, v in p2b['bsd_selection_levels'].items()} }"
    )
    print(
        f"[Part II] Rank-1 exclusion checks: "
        f"N=29 {p2b['bsd_selection_levels']['29']['hecke_selection_checks']}, "
        f"N=37 {p2b['bsd_selection_levels']['37']['hecke_selection_checks']}"
    )

    out_path = ROOT / "python" / "results" / "modular_curve_reciprocity_tower_audit.json"
    if args.dry_run:
        print(f"[DRY RUN] Would write {out_path}")
    else:
        out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Wrote certified Paper 07 audit to {out_path}")


if __name__ == "__main__":
    main()
