"""Generate SHA-256-certified JSON audit for Paper 11:
All-Orders Weight-Deformed Overconvergent Sczech Hida Families: Unconditional Proof of the
Eisenstein Obstruction Vanishing, Greenberg-Stevens L-Invariants, Second-Order
Eisenstein-Cuspidal Coupling, and Exact Specialization to eta^8 eta(2tau)^8, Ramanujan's Delta,
and E_10 Delta.

Author: Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.weight_deformed_hida_families import certify_paper11_full


def main() -> None:
    if not __debug__:
        raise RuntimeError("Refusing to run Paper 11 audit under python -O (assertions disabled)")

    parser = argparse.ArgumentParser(description="Run Paper 11 deterministic certification suite.")
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Compute and verify against stored JSON and SHA256SUMS without overwriting.",
    )
    args = parser.parse_args()

    t0 = time.perf_counter()
    report = certify_paper11_full()
    elapsed = time.perf_counter() - t0

    tot = report["summary_totals"]
    act1 = report["act1_all_orders_eisenstein_and_coupling"]
    e14 = report["act23_E14a1_hida_family"]
    e11 = report["act23_E11a1_hida_family_and_delta_periods"]

    expected = (4, 4, 2, 4, 4, 4, 4, 2, True, True)
    got = (
        tot["congruence_subgroups_certified"],
        tot["eisenstein_hida_families_verified"],
        tot["cuspidal_hida_families_verified"],
        tot["parity_components_verified"],
        tot["classical_cuspidal_specializations_verified"],
        tot["classical_eisenstein_specializations_verified"],
        tot["greenberg_stevens_obstruction_L_invariants_verified"],
        tot["delta_period_polynomials_exact_verified"],
        tot["ramanujan_prime_691_verified"],
        tot["second_order_eisenstein_cuspidal_coupling_verified"],
    )
    if got != expected:
        raise ValueError(f"Unexpected Paper 11 summary totals: got {got}, expected {expected}")

    coup = act1["Gamma0_14_p7"]["second_order_eisenstein_cuspidal_coupling"]
    cl = report["classical_eigenforms"]
    print(
        f"[Paper 11] Act I certified: {tot['eisenstein_hida_families_verified']} Eisenstein Hida families "
        f"(Gamma_0(6,10,14) R={act1['Gamma0_14_p7']['R']}, Gamma_0(11) R={act1['Gamma0_11_p11']['R']}), "
        f"obs_1..obs_R == 0, exact U_2=2^{{1+eps}} / T_2=1+2^{{1+eps}}, T_3=1+3^{{1+eps}}, "
        f"and exact p=7 second-order coupling mod 7^{coup['mod_precision']}!"
    )
    print(
        f"[Paper 11] Act II-III (E_14a1, p=7, R={e14['R']}): both Phi^- & Phi^+ (exact deformed parity & A_7-integral) "
        f"match L_7(E_14a1) mod 7^{e14['CuspM']['greenberg_stevens_prec']}, specialize mod 7^{e14['spec_prec']} to "
        f"f_{{2,8}} (a_2={cl['f_2_8']['a2']}, a_3={cl['f_2_8']['a3']}, a_7={cl['f_2_8']['a7']}) & "
        f"f_{{2,14}}^- (a_2={cl['f_2_14_minus']['a2']}, a_3={cl['f_2_14_minus']['a3']}, a_7={cl['f_2_14_minus']['a7']})!"
    )
    print(
        f"[Paper 11] Act II-III (E_11a1, p=11, R={e11['R']}): both Phi^- & Phi^+ (exact deformed parity & A_11-integral) "
        f"match L_11(E_11a1) mod 11^{e11['CuspM']['greenberg_stevens_prec']}, specialize mod 11^{e11['spec_prec']} to "
        f"Delta (tau(2)={cl['Delta']['a2']}, tau(3)={cl['Delta']['a3']}, 11^11-residue={e11['CuspM']['weight_12_Delta']['diff_from_tau11_div_11p11']}) "
        f"& E_10*Delta (a_2={cl['f_1_22']['a2']}, a_3={cl['f_1_22']['a3']}), recovering BOTH exact Manin-Zagier period polynomials "
        f"(odd: {e11['CuspM']['delta_period_polynomial']['period_poly_coeffs_j1_3_5_7_9']}, "
        f"even: {e11['CuspP']['delta_period_polynomial']['period_poly_coeffs_j0_2_4_6_8_10']}) in {elapsed:.2f}s!"
    )

    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    out_path = ROOT / "python" / "results" / "all_orders_sczech_hida_audit.json"
    sha_manifest = ROOT / "python" / "results" / "SHA256SUMS"

    if args.dry_run:
        if not out_path.exists():
            raise FileNotFoundError(f"Missing certified JSON at {out_path}")
        if out_path.read_bytes() != payload.encode("utf-8"):
            raise ValueError(f"Recomputed Paper 11 JSON (sha256={digest}) differs from stored JSON at {out_path}!")
        if not sha_manifest.exists():
            raise FileNotFoundError(f"Missing SHA256SUMS manifest at {sha_manifest}")
        expected_line = f"{digest}  {out_path.name}"
        manifest_lines = [ln.strip() for ln in sha_manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if expected_line not in manifest_lines:
            raise ValueError(f"Digest {expected_line} not found in {sha_manifest}!")
        print(f"[DRY RUN] Verified byte-identical JSON and SHA256SUMS manifest match (sha256={digest})")
    else:
        out_path.write_text(payload, encoding="utf-8")
        print(f"Wrote certified Paper 11 audit to {out_path} (sha256={digest})")


if __name__ == "__main__":
    main()
