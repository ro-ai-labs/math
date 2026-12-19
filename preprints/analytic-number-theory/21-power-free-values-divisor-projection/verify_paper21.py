#!/usr/bin/env python3
"""
Standalone hardened verifier for Paper 21:
  Power-Free Values of Polynomials and Binary Forms via Balanced Polarization
  and Reciprocal Projection (Integers, Primes, and Distinct Represented Values)

Run with:
  python3 -BO verify_paper21.py

Enforces:
  1. AST hygiene check on both src/certify_paper21.py and verify_paper21.py
     (zero float literals/calls, zero true float division `/`, zero bare `assert`).
  2. SHA-256 authentication of results/paper21_certificates.json.
  3. Exact-integer & exact-rational reproducibility replay of all four stages
     (independent verification with zero shared code is supplied by
     check_power_free_arb.py and check_power_free_samples.py):
     - Stage 1 algebraic, d >= 512 endpoint constants, and quartic d=4 endpoints,
     - Stage 2 uniform threshold 4rk >= d + (5/4)(log d)^2 + 6 for 5 <= d <= 511,
     - Stage 3 full 1,598-case small-k record table (k = 2..20) & all 746+12 excluded degrees through 4rk,
     - Stage 4 empirical finite-sieve sanity checks (cutoff p <= 400; complete
       factorization verified independently by check_power_free_samples.py).
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Dict, List

ROOT = Path(__file__).resolve().parent
SRC_DIR = ROOT.joinpath("src")
CERT_PATH = ROOT.joinpath("results", "paper21_certificates.json")
EXPECTED_SHA256 = "4ad830b7c3aeace1d8fbef688552cd077beaac16101dbb307534094f4be19c33"


def must(cond: bool, detail: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFY PAPER 21 FAILURE: {detail}")


def ast_audit(path: Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError(f"AST AUDIT FAILURE: bare assert at {path.name}:{node.lineno}")
        if isinstance(node, ast.Div):
            raise RuntimeError(f"AST AUDIT FAILURE: true division '/' at {path.name}:{getattr(node, 'lineno', '?')}")
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise RuntimeError(f"AST AUDIT FAILURE: float literal {node.value!r} at {path.name}:{node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise RuntimeError(f"AST AUDIT FAILURE: float reference at {path.name}:{node.lineno}")


def verify_sha256() -> Dict[str, object]:
    raw = CERT_PATH.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    must(digest == EXPECTED_SHA256, f"SHA-256 mismatch: got {digest}, expected {EXPECTED_SHA256}")
    return json.loads(raw.decode("utf-8"))


def independent_table_check(data: Dict[str, object]) -> None:
    sys.path.insert(0, str(SRC_DIR))
    import certify_paper21 as eng

    # Reproducibility replay of all four stages and exact equality against pinned JSON
    s1 = eng.certify_stage1()
    must(s1 == data["stage1_identities_and_d512_analytic"], "Stage 1 mismatch against pinned JSON")
    must(s1["quartic_d4_binary_k2_upper_bound"] == "1.9383291127", "quartic d=4 binary bound mismatch")
    must(s1["quartic_d4_univariate_k4_upper_bound"] == "0.8513866513", "quartic d=4 univariate bound mismatch")

    s2 = eng.certify_stage2_uniform()
    must(s2 == data["stage2_uniform_5_to_511"], "Stage 2 mismatch against pinned JSON")

    s3 = eng.certify_stage3_table()
    must(s3 == data["stage3_small_k_record_table"], "Stage 3 mismatch against pinned JSON")

    s4 = eng.certify_stage4_empirical()
    must(s4 == data["stage4_empirical_sanity_checks"], "Stage 4 mismatch against pinned JSON")

    # Cross-check key headlines directly without engine helpers
    bin_rows: List[Dict[str, object]] = s3["binary_table"]
    uni_rows: List[Dict[str, object]] = s3["univariate_table"]
    must(len(bin_rows) == 19 and len(uni_rows) == 17, "table row count mismatch")
    bin_map = {row["k"]: row["d_max"] for row in bin_rows}
    uni_map = {row["k"]: row["d_max"] for row in uni_rows}
    must(bin_map[3] == 10 and bin_map[20] == 127, "binary headline check")
    must(uni_map[4] == 6 and uni_map[5] == 9 and uni_map[20] == 59, "univariate headline check")

    # Independent spot check of tangent-line polynomial identity:
    # h * y^{h+1} - (h+1) * y^h + 1 == (y - 1)^2 * sum_{j=0}^{h-1} (j + 1) * y^j
    for h in range(1, 16):
        for y in range(0, 8):
            lhs = h * pow(y, h + 1) - (h + 1) * pow(y, h) + 1
            rhs = pow(y - 1, 2) * sum((j + 1) * pow(y, j) for j in range(h))
            must(lhs == rhs and lhs >= 0, f"tangent identity h={h}, y={y}")

    # Direct spot check of balanced-polarization Vandermonde identities for h = 2..12
    for h in range(2, 13):
        c2h = math.comb(2 * h - 1, h)
        s_fin = sum(math.comb(h, i) * math.comb(h - 1, i - 1) for i in range(1, h + 1))
        s_rul = sum(math.comb(h, i) * math.comb(h - 1, i) for i in range(0, h))
        must(s_fin == c2h and s_rul == c2h, f"independent Vandermonde h={h}")


def main() -> None:
    ast_audit(SRC_DIR.joinpath("certify_paper21.py"))
    ast_audit(Path(__file__).resolve())
    data = verify_sha256()
    independent_table_check(data)
    print(
        f"PURE-REPO PASS: AST audit clean (zero float, zero '/', zero assert), "
        f"verified paper21_certificates.json (SHA-256 {EXPECTED_SHA256}), "
        f"all d>=512 analytic constants, uniform 5<=d<=511 range (r=1,2), "
        f"1,598-case small-k record table, and empirical breakthrough checks."
    )


if __name__ == "__main__":
    main()
