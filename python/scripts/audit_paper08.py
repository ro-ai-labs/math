"""Audit Paper 08. Sczech Symbols, Cyclotomic Ranks and Local Stark–Heegner Points."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.overconvergent_sczech import certify_paper08_full


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Paper 08 deterministic certification suite.")
    parser.add_argument("--dry-run", action="store_true", help="Compute and verify against stored JSON without overwriting.")
    parser.add_argument("--prec14", type=int, default=18, help="7-adic precision for E_14a1.")
    parser.add_argument("--prec11", type=int, default=16, help="11-adic precision for E_11a1.")
    args = parser.parse_args()

    report = certify_paper08_full(prec_14=args.prec14, prec_11=args.prec11)
    lifts = report["overconvergent_lifts"]
    for name, lift in lifts.items():
        print(name, "precision", lift["prec"], "iterations", lift["iterations"])
    print("Fixed-point coordinates", sum(r["fixed_point_coordinates"] for r in report["measure_fixed_points"]))
    orders = [b["order"] for block in report["cyclotomic"].values()
              for twist in block["twists"].values() for b in twist["branches"]]
    print("Branches of order 0, 1, 2", [orders.count(n) for n in range(3)])
    print("Simple complex zeros", list(report["complex_zeros"]))
    print("Signed local comparisons", report["stark_heegner_points_count"])
    print("Six-class fields", len(report["inversion_orbit_census_Z6"]))
    for label in ("orbit_ranks", "ranks_with_lifts"):
        print(label, report["galois_modules"][label])

    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    out_path = ROOT / "python" / "results" / "overconvergent_sczech_stark_heegner_audit.json"
    sha_manifest = ROOT / "python" / "results" / "SHA256SUMS"
    if args.dry_run:
        assert out_path.exists(), f"Missing certified JSON at {out_path}"
        stored_bytes = out_path.read_bytes()
        assert stored_bytes == payload.encode("utf-8"), "Recomputed Paper 08 JSON differs from stored JSON!"
        assert sha_manifest.exists(), f"Missing SHA256SUMS manifest at {sha_manifest}"
        expected_line = f"{digest}  {out_path.name}"
        manifest_lines = [ln.strip() for ln in sha_manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
        assert expected_line in manifest_lines, f"Digest {expected_line} not found in {sha_manifest}!"
        print(f"[DRY RUN] Verified byte-identical JSON and SHA256SUMS manifest match (sha256={digest})")
    elif (args.prec14, args.prec11) != (18, 16):
        print(f"Custom precision run (sha256={digest}). The reference file is unchanged.")
    else:
        out_path.write_text(payload, encoding="utf-8")
        print(f"Wrote certified Paper 08 audit to {out_path} (sha256={digest})")


if __name__ == "__main__":
    main()
