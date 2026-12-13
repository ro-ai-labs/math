"""Generate SHA-256-certified JSON audit for Paper 08 (Overconvergent Sczech Cocycles & Stark-Heegner Points)."""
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
    print(
        f"[Paper 08] Overconvergent lifts certified in Fil^(prec+3): "
        f"E_14a1 (p=7^{lifts['E_14a1']['prec']}, M=21, iters={lifts['E_14a1']['iterations']}, min_v={lifts['E_14a1']['min_moment_val']}), "
        f"E_11a1 (p=11^{lifts['E_11a1']['prec']}, M=19, iters={lifts['E_11a1']['iterations']}, min_v={lifts['E_11a1']['min_moment_val']})"
    )
    print(f"[Paper 08] Harmonic P^1(Q_p) invariance spot checks: {all(report['harmonic_invariance'].values())} ({len(report['harmonic_invariance'])} checks)")
    print(
        f"[Paper 08] Exact MTT L-invariants: "
        f"E_14a1 twists={len(report['mtt_L_invariants']['E_14a1_p7_twists'])}/3 exact mod 7^{args.prec14}, "
        f"E_11a1 chi_4 mod 5 exact={report['mtt_L_invariants']['E_11a1_p11_chi4_mod5']['ratio_matches_L11']} mod 11^{args.prec11}, "
        f"double-zero rank-1 twists={len(report['mtt_L_invariants']['E_11a1_double_zero_rank1_twists'])}/3"
    )
    print(
        f"[Paper 08] Certified algebraic Darmon Stark-Heegner points: {report['stark_heegner_points_count']}/17 "
        f"(all fundamental Pell units, simple p-adic roots, mod-q irreducible, two-prime infinite order)"
    )
    print(
        f"[Paper 08] Inversion-orbit census across Cl^+(D) ~= Z/6Z: "
        f"{len(report['inversion_orbit_census_Z6'])}/4 fields (2 ambiguous + 2 actual inverse-class pairs each)"
    )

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
    else:
        out_path.write_text(payload, encoding="utf-8")
        print(f"Wrote certified Paper 08 audit to {out_path} (sha256={digest})")


if __name__ == "__main__":
    main()
