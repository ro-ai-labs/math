"""Reproduce the exact, interval and diagnostic computations in Paper 06."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

PYTHON = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(PYTHON / "src"), str(PYTHON / "scripts")]

from ecdlp_barriers.higher_rank_derivative import certify_e19_derivative
from ecdlp_barriers.higher_rank_fields import certify_characters, certify_fields, norm19_coefficients
from ecdlp_barriers.higher_rank_sczech import certify_paper06_cocycle_and_pairings
from verify_paper6_alternation import verify_alternation
from verify_paper6_values import verify_values
from verify_paper6_zero import (
    check_fourier_arguments, check_laurent_table, check_planes, check_torsion_sum,
)


def audit():
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    fields = certify_fields()
    values = verify_values()
    check_planes()
    check_laurent_table()
    check_fourier_arguments()
    rows = check_torsion_sum()
    coeffs = norm19_coefficients()
    derivative = certify_e19_derivative(coeffs)
    digest = sha256(json.dumps(coeffs, separators=(",", ":")).encode()).hexdigest()
    return {
        "fields": fields,
        "characters": certify_characters(fields),
        "alternation": verify_alternation(),
        "exact_periods": {
            name: {"P_over_Omega_h_cubed": [str(v.a), str(v.b)], "exponent": k,
                   "P_over_Omega_cubed_to_exponent": [str(p.a), str(p.b)]}
            for name, (v, k, p) in values.items()
        },
        "norm19": {
            "exact_central_value": 0,
            "tile_coefficients": rows,
            "coefficients_sha256": digest,
            **derivative,
        },
        "numerical_diagnostics": certify_paper06_cocycle_and_pairings(dps=25),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=PYTHON / "results" / "higher_rank_sczech_audit.json")
    parser.add_argument("--dry-run", action="store_true", help="Check all computations without writing")
    args = parser.parse_args()
    report = audit()
    data = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if not args.dry_run:
        args.out.write_text(data, encoding="utf-8")
    print("Verified four nonzero periods and the norm-19 zero.")
    print("Derivative modulus × 10^6", report["norm19"]["abs_derivative_numerators"])
    print("Audit SHA-256", sha256(data.encode()).hexdigest())


if __name__ == "__main__":
    main()
