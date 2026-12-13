"""Generate SHA-256-certified JSON audit for Paper 06 (Higher-Rank SL_3(O_K) Sczech 2-Cocycles)."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.higher_rank_sczech import certify_paper06_cocycle_and_pairings


def main() -> None:
    report = certify_paper06_cocycle_and_pairings(dps=25)
    out_path = ROOT / "python" / "results" / "higher_rank_sczech_audit.json"
    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote certified Paper 06 audit to {out_path}")
    print("Cocycle checks:", json.dumps(report["cocycle_checks"], indent=2))
    print("Torus pairings:", json.dumps(report["torus_pairings"], indent=2))
    for k, v in report["shintani_telescoping"].items():
        print(f"Shintani {k:24s}: R=9 err={v[-1]['error']:.3e}, sing_hits={v[-1]['singular_hits']}")


if __name__ == "__main__":
    main()
