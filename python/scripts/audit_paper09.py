"""Generate the Paper 09 audit for From Sczech Cocycles to Projected Gross–Stark Units."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.overconvergent_eisenstein_gs import certify_paper09_full


def main() -> None:
    if not __debug__:
        raise RuntimeError("Refusing to run Paper 09 audit under python -O (assertions disabled)")

    parser = argparse.ArgumentParser(description="Run Paper 09 deterministic certification suite.")
    parser.add_argument("--dry-run", action="store_true", help="Compute and verify against stored JSON and SHA256SUMS without overwriting.")
    parser.add_argument("--prec3", type=int, default=36, help="3-adic precision for Gamma_0(6).")
    parser.add_argument("--prec5", type=int, default=28, help="5-adic precision for Gamma_0(10).")
    parser.add_argument("--prec7", type=int, default=22, help="7-adic precision for Gamma_0(14).")
    args = parser.parse_args()

    t0 = time.perf_counter()
    report = certify_paper09_full(prec_3=args.prec3, prec_5=args.prec5, prec_7=args.prec7)
    elapsed = time.perf_counter() - t0

    lifts = report["act2_overconvergent_lifts"]
    print(
        f"[Paper 09] Act I descent certified: X_1(6)->Gamma_0(6), X_1(5)->Gamma_0(10) + chi_5(Gamma_0(5)), "
        f"X_1(7)->Gamma_0(14) simultaneous (u_14, phi_{{7,[2]}}^DD)"
    )
    print(
        f"[Paper 09] Act II lifts in D(Z_p)/Fil^(prec+5)D(Z_p): "
        f"p=3 (prec={args.prec3}, iters={lifts['Gamma0_6_p3']['lift_iterations']}), "
        f"p=5 (prec={args.prec5}, iters={lifts['Gamma0_10_p5']['lift_iterations']}), "
        f"p=7 (prec={args.prec7}, iters={lifts['Gamma0_14_p7']['lift_iterations']})"
    )
    units = report["act3_projected_gross_stark_units"]
    census = report["act3_narrow_class_inversion_census"]
    n_units = len(units)
    n_discs = report["act3_distinct_discriminants_count"]
    n_indexed_units = sum(1 for u in units if u["class_indexed_valuation_certificate"]["verified"])
    n_indexed_classes = sum(u["class_indexed_valuation_certificate"]["class_count"] for u in units)
    n_farey = sum(u["farey_generators_conjugation_count"] for u in units if u["farey_generators_conjugation_verified"])
    n_g02 = sum(u["gamma0_2_representative_checks"] for u in units)
    n_sigma_pairs = sum(
        c["sigma_infty_inverse_pairs"]
        for c in census.values()
        if c["all_sigma_infty_pair_products_equal_1_mod_prec"]
    )
    if (n_units, n_discs, n_indexed_units, n_indexed_classes, n_farey, n_g02, n_sigma_pairs) != (16, 13, 16, 96, 70, 32, 48):
        raise ValueError(
            f"Unexpected Paper 09 certification totals: "
            f"units={n_units}, discs={n_discs}, indexed={n_indexed_units}/{n_indexed_classes}, "
            f"farey={n_farey}, g02={n_g02}, sigma_pairs={n_sigma_pairs}"
        )
    print(
        f"[Paper 09] Act III certified projected Gross-Stark p-units: "
        f"{n_units}/16 across {n_discs} real quadratic fields "
        f"({n_indexed_units}/16 units, {n_indexed_classes}/96 class-indexed valuations, "
        f"{n_farey}/70 Farey + {n_g02}/32 Gamma_0(2) checks, {n_sigma_pairs}/48 oriented sigma_infty pairs) "
        f"in {elapsed:.2f}s"
    )

    orbits = [u["class_indexed_valuation_certificate"]["orbit"] for u in units]
    values = [c for o in orbits for c in o["classes"]]
    totals = (sum(o["rank"] for o in orbits), sum(o["projected_rank"] for o in orbits),
              len(values), sum(c["original_denominator"] == 7 for c in values),
              sum(c["torsion_order"] == 3 for c in values))
    if totals != (40, 20, 96, 6, 4):
        raise ValueError(f"Unexpected orbit totals {totals}")
    print(f"Orbit rank {totals[0]}, projected rank {totals[1]}, {totals[2]} corrected products, "
          f"{totals[3]} seventh-root cases and {totals[4]} cubic corrections")
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    out_path = ROOT / "python" / "results" / "overconvergent_eisenstein_gross_stark_audit.json"
    sha_manifest = ROOT / "python" / "results" / "SHA256SUMS"

    if args.dry_run:
        if not out_path.exists():
            raise FileNotFoundError(f"Missing certified JSON at {out_path}")
        if out_path.read_bytes() != payload.encode("utf-8"):
            raise ValueError(f"Recomputed Paper 09 JSON (sha256={digest}) differs from stored JSON at {out_path}!")
        if not sha_manifest.exists():
            raise FileNotFoundError(f"Missing SHA256SUMS manifest at {sha_manifest}")
        expected_line = f"{digest}  {out_path.name}"
        manifest_lines = [ln.strip() for ln in sha_manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if expected_line not in manifest_lines:
            raise ValueError(f"Digest {expected_line} not found in {sha_manifest}!")
        print(f"[DRY RUN] Verified byte-identical JSON and SHA256SUMS manifest match (sha256={digest})")
    elif (args.prec3, args.prec5, args.prec7) != (36, 28, 22):
        print(f"Custom precision run (sha256={digest}). The reference file is unchanged.")
    else:
        out_path.write_text(payload, encoding="utf-8")
        print(f"Wrote certified Paper 09 audit to {out_path} (sha256={digest})")


if __name__ == "__main__":
    main()
