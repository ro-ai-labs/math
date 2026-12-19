"""Master standalone verification runner for Paper 16.

Usage:
  python3 -B src/verify_paper16.py --fast [--use-repo-pylibs]
  python3 -B src/verify_paper16.py --full --check [--use-repo-pylibs]
  python3 -B src/verify_paper16.py --full --write-results [--use-repo-pylibs]
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import time
from typing import Any


ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
RESULTS_JSON = ROOT / "results" / "paper16_summary.json"
CERT_GZ = ROOT / "results" / "pair127.tsv.gz"


def _maybe_add_repo_pylibs(use_flag: bool) -> None:
    if use_flag or os.environ.get("PAPER16_USE_REPO_PYLIBS") == "1":
        for cand_parent in ROOT.parents:
            pylibs = cand_parent / ".pylibs"
            if pylibs.is_dir():
                if str(pylibs) not in sys.path:
                    sys.path.insert(0, str(pylibs))
                break


def _canonical_json_bytes(payload: dict[str, Any]) -> bytes:
    return (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")


def run_suite(full: bool, verbose: bool = True) -> dict[str, Any]:
    if str(SRC) not in sys.path:
        sys.path.insert(0, str(SRC))

    from modular_symbols_sl3 import certify_level, verify_direct_mixed_hecke
    from verify_eigenpair127 import EXPECTED_SHA256, verify_eigenpair
    from verify_galois_and_lift import verify_galois_and_lift
    from verify_sl3_towers_19_43 import verify_sl3_towers_19_43

    t0 = time.monotonic()

    # 1. Independent eigenpair certificate verification (pure NumPy for signed-perm, Manin,
    #    T_{2,1}, T_{2,2}, T_{3,1}, T_{5,1} on all 2,080,896 flags; FLINT LLL for det > 7 in T_{3,2}, T_{5,2}, omega)
    if verbose:
        print("=== [1/5] Independent Level-127 Eigenpair Verification ===", flush=True)
    eigenpair_res = verify_eigenpair(CERT_GZ, full_t5=full, verbose=verbose)

    # 2. Galois representation, residual irreducibility, Frobenius orders, p-adic lift, analytic splitting
    if verbose:
        print("\n=== [2/5] Galois Image, Lift Proof & Analytic Splitting Verification ===", flush=True)
    galois_res = verify_galois_and_lift(verbose=verbose)

    # 3. Full SL_3(Z_19) and SL_3(Z_43) one-prime Galois tower certifications over exact Z
    if verbose:
        print("\n=== [3/5] Full SL_3(Z_19) & SL_3(Z_43) One-Prime Tower Verification ===", flush=True)
    sl3_19_43_res = verify_sl3_towers_19_43(verbose=verbose)

    # 4. Untwisted Iwahori H^3 computations with exact rational joint-kernel assertions
    if verbose:
        print("\n=== [4/5] Untwisted Iwahori H^3 Modular-Symbol Verification ===", flush=True)
    untwisted: dict[str, Any] = {}
    r19 = certify_level(
        1,
        19,
        "I",
        aux_prime=1000003,
        joint_checks=[("nonreal_T2_to_T3", 2, [4, 1, 1], 3)],
        verbose=verbose,
    )
    assert r19["h3_dim"] == 10
    assert r19["joint_kernels"]["nonreal_T2_to_T3"] == {
        "dim": 2,
        "T3_restricted_factors": [{"coeffs": [19, 4, 1], "degree": 2, "multiplicity": 1}],
    }
    untwisted["ell_19_p1000003"] = r19

    r43 = certify_level(
        1,
        43,
        "I",
        aux_prime=1000003,
        joint_checks=[("nonreal_T2_to_T3", 2, [4, 3, 1], 3)],
        verbose=verbose,
    )
    assert r43["h3_dim"] == 24
    # Exact joint-kernel regression guard: T_3 acts as +1 (X - 1)^2, NOT (X + 1)^2!
    assert r43["joint_kernels"]["nonreal_T2_to_T3"] == {
        "dim": 2,
        "T3_restricted_factors": [{"coeffs": [-1, 1], "degree": 1, "multiplicity": 2}],
    }
    untwisted["ell_43_p1000003"] = r43

    cert_regen_sha256: str | None = None
    if full:
        with tempfile.TemporaryDirectory() as tmpdir:
            regen_path = Path(tmpdir) / "pair127_regen.tsv.gz"
            r1 = certify_level(
                1,
                127,
                "I",
                aux_prime=1000003,
                export_dest=regen_path,
                joint_checks=[("nonreal_T3_to_T2", 3, [4, -1, 1], 2)],
                verbose=verbose,
            )
            cert_regen_sha256 = hashlib.sha256(regen_path.read_bytes()).hexdigest()
            assert cert_regen_sha256 == EXPECTED_SHA256, "Regenerated certificate SHA-256 mismatch!"
            assert regen_path.read_bytes() == CERT_GZ.read_bytes(), "Regenerated certificate bytes differ!"
        r2 = certify_level(
            1,
            127,
            "I",
            aux_prime=1000033,
            joint_checks=[("nonreal_T3_to_T2", 3, [4, -1, 1], 2)],
            verbose=verbose,
        )
        assert r1["h3_dim"] == 73 and r2["h3_dim"] == 73
        assert r1["T2_factors"] == r2["T2_factors"]
        assert r1["T3_factors"] == r2["T3_factors"]
        assert r1["T2_plus_T3_factors"] == r2["T2_plus_T3_factors"]
        expected_joint_127 = {
            "dim": 2,
            "T2_restricted_factors": [{"coeffs": [-3, 1], "degree": 1, "multiplicity": 2}],
        }
        assert r1["joint_kernels"]["nonreal_T3_to_T2"] == expected_joint_127
        assert r2["joint_kernels"]["nonreal_T3_to_T2"] == expected_joint_127
        assert {"coeffs": [4, -1, 1], "degree": 2, "multiplicity": 1} in r1["T3_factors"]
        assert {"coeffs": [-3, 1], "degree": 1, "multiplicity": 2} in r1["T2_factors"]
        assert {"coeffs": [16, -7, 1], "degree": 2, "multiplicity": 1} in r1["T2_plus_T3_factors"]
        untwisted["ell_127_p1000003"] = r1
        untwisted["ell_127_p1000033"] = r2
        untwisted["certificate_regeneration_sha256"] = cert_regen_sha256

    # 5. Mixed-level benchmarks + direct Gamma-preserving twisted Hecke regression check
    if verbose:
        print("\n=== [5/5] Mixed-Level Steinberg Dual Benchmark Verification ===", flush=True)
    direct_mixed = verify_direct_mixed_hecke(11, 13, verbose=verbose)

    mixed_cases = (
        [(11, 13), (43, 7), (23, 5), (31, 7), (43, 5)]
        if full
        else [(11, 13), (23, 5), (31, 7)]
    )
    expected_steinberg = {
        (11, 13): (0, 0, 0, 5, 5),
        (43, 7): (1, 3, 3, 17, 11),
        (23, 5): (0, 0, 0, 5, 5),
        (31, 7): (0, 0, 0, 9, 9),
        (43, 5): (1, 3, 3, 17, 11),
    }
    mixed_joint_specs: dict[tuple[int, int], list[tuple[str, int, list[int], int]]] = {
        (23, 5): [("nonreal_T2_to_T3", 2, [8, 3, 1], 3)],
        (31, 7): [("nonreal_T3_to_T2", 3, [8, -3, 1], 2)],
        (43, 5): [("nonreal_quartic_T2_to_T3", 2, [3, 6, 1, -2, 1], 3)],
    }
    expected_mixed_joints = {
        (23, 5): {"nonreal_T2_to_T3": {"dim": 2, "T3_restricted_factors": [{"coeffs": [27, 4, 1], "degree": 2, "multiplicity": 1}]}},
        (31, 7): {"nonreal_T3_to_T2": {"dim": 2, "T2_restricted_factors": [{"coeffs": [0, 1], "degree": 1, "multiplicity": 2}]}},
        (43, 5): {"nonreal_quartic_T2_to_T3": {"dim": 4, "T3_restricted_factors": [{"coeffs": [97, 48, -2, 0, 1], "degree": 4, "multiplicity": 1}]}},
    }
    mixed_results: dict[str, Any] = {}
    for q, ell in mixed_cases:
        lvl_map = {}
        for lvl in ("K", "P", "Q", "I"):
            j_checks = mixed_joint_specs.get((q, ell)) if lvl == "I" else None
            lvl_map[lvl] = certify_level(q, ell, lvl, aux_prime=1000003, joint_checks=j_checks, verbose=verbose)
        if (q, ell) in expected_mixed_joints:
            assert lvl_map["I"]["joint_kernels"] == expected_mixed_joints[(q, ell)]
        hK = lvl_map["K"]["h3_dim"]
        hP = lvl_map["P"]["h3_dim"]
        hQ = lvl_map["Q"]["h3_dim"]
        hI = lvl_map["I"]["h3_dim"]
        assert hP == hQ
        m_st = hI - 3 * hP + 3 * hK
        assert (hK, hP, hQ, hI, m_st) == expected_steinberg[(q, ell)]
        mixed_results[f"q{q}_ell{ell}"] = {
            "q": q,
            "ell": ell,
            "eta_of_ell": 1 if pow(ell, (q - 1) // 2, q) == 1 else -1,
            "h3_K": hK,
            "h3_P": hP,
            "h3_Q": hQ,
            "h3_I": hI,
            "cuspidal_steinberg_dim": m_st,
            "levels": lvl_map,
        }

    elapsed = time.monotonic() - t0
    if verbose:
        print(f"\nVerification calculations completed ({'full' if full else 'fast'} mode) in {elapsed:.2f}s.", flush=True)

    return {
        "schema_version": "paper16.v3",
        "epistemic_note": (
            "All integer H^3 ranks, integral modular-symbol relations, exact Z-verified Hecke "
            "factorizations, rational joint-kernel restrictions, full-flag eigenpair checks "
            "at levels 19, 43, and 127, certificate regeneration bytes, finite-field Frobenius "
            "orders, exact rational unit-circle Ramanujan discriminants, exact Q[d] 8x8 "
            "determinant interpolation, and zero-denominator SL_3(Z) 8-conjugate determinant "
            "are exact certified computations with zero floating-point serialization; the 21-digit "
            "SL_3(Q_ell) analytic-splitting evaluations are finite-precision consistency diagnostics."
        ),
        "eigenpair127": eigenpair_res,
        "galois_and_lift": galois_res,
        "sl3_towers_19_43": sl3_19_43_res,
        "untwisted_iwahori": untwisted,
        "direct_mixed_hecke_check": direct_mixed,
        "mixed_levels": mixed_results,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone verification suite for Paper 16.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fast", action="store_true", help="Fast verification (~35s).")
    mode.add_argument("--full", action="store_true", help="Full verification (two-prime level-127, cert regeneration, full-flag T_5, all 5 mixed levels).")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true", help="Implies --full (incompatible with --fast); compare output byte-for-byte against results/paper16_summary.json.")
    action.add_argument("--write-results", action="store_true", help="Implies --full (incompatible with --fast); write canonical results/paper16_summary.json.")
    parser.add_argument("--use-repo-pylibs", action="store_true", help="Add parent workspace .pylibs to sys.path.")
    args = parser.parse_args()

    if (args.check or args.write_results) and args.fast:
        raise SystemExit("--check and --write-results cannot be combined with --fast; pass --full (or omit --fast).")
    full = args.full or args.check or args.write_results

    _maybe_add_repo_pylibs(args.use_repo_pylibs)
    payload = run_suite(full=full, verbose=True)
    serialized = _canonical_json_bytes(payload)

    if args.write_results:
        RESULTS_JSON.write_bytes(serialized)
        print(f"Wrote canonical summary ({len(serialized)} UTF-8 bytes) to {RESULTS_JSON}")
    elif args.check:
        expected = RESULTS_JSON.read_bytes()
        if serialized != expected:
            raise SystemExit(f"Canonical UTF-8 byte mismatch against {RESULTS_JSON}!")
        print(f"Canonical UTF-8 byte-equality check PASSED ({len(serialized)} bytes) against {RESULTS_JSON}.")
    print(f"ALL CHECKS PASSED ({'full' if full else 'fast'} mode).")


if __name__ == "__main__":
    main()
