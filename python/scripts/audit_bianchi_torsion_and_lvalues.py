"""Deterministic Audit Script for Paper 5 (v3.3.0):
  1. Exact Three-Ring Representation Character Selection (A_5, S_4, S_3 x S_3)
  2. Exact Odd-Prime Lutz Formal-Group Mordell-Weil Rank >= 1 & Hit-Curve Torsion Certificates
  3. High-Precision K_1-Bessel Bianchi Central L-Values L(E/K, 1) & Root Numbers (12 curves)
  4. Cross-Field Torsion Bianchi Cohomology Generation by Pure-Integer Sczech Cup Products
  5. Exact Direct Bar-Resolution Mod-q 2-Cocycle Hecke Spectra & Two-Prime Absolute
     Irreducibility Certificates across D in {-3, -4, -7} (including acuspidal Z[i] 5+2i
     mod 3 and acuspidal Z[i] 6+i mod 5 with 5 nmid 37 +- 1).

Supports --dry-run (verifies everything without modifying results JSON).
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from ecdlp_barriers.bianchi_torsion_and_lvalues import (
    certify_all_bianchi_central_L_values,
    certify_mordell_weil_points,
    certify_three_rings_sym2_wedge2_tables,
    certify_torsion_cup_surjection,
    certify_two_prime_abs_irreducibility,
    extract_mod_q_bar_hecke_spectrum,
)


def run_audit() -> dict:
    t0 = time.perf_counter()

    print("[1/5] Certifying exact three-ring (A_5, S_4, S_3 x S_3) Sym^2 & Wedge^2 character tables...", flush=True)
    rep_tables = certify_three_rings_sym2_wedge2_tables()
    assert rep_tables["trivial_wedge2_zero_all_three_rings"]

    print("[2/5] Certifying exact odd-prime Lutz Mordell-Weil rank >= 1 & hit-curve torsion points...", flush=True)
    mw_certs = certify_mordell_weil_points()
    assert len(mw_certs["missed_curves_rank_ge_1"]) == 3
    assert all(c["rank_ge_1_certified"] for c in mw_certs["missed_curves_rank_ge_1"])

    print("[3/5] Certifying high-precision K_1-Bessel Bianchi L(E/K, 1) & root numbers (12 curves)...", flush=True)
    L_values = certify_all_bianchi_central_L_values(M=800)
    assert len(L_values) == 12
    # All 8 HIT curves have eps = +1 and L > 0.3; all 3 missed V3*sgn curves have eps = -1 and L = 0!
    hit_curves = [x for x in L_values if "HIT" in x["name"]]
    missed_v3 = [x for x in L_values if "V3*sgn" in x["name"] and "MISSED" in x["name"]]
    assert len(hit_curves) == 8 and all(x["root_number_eps"] == 1 and x["L_E_K_1"] > 0.3 for x in hit_curves)
    assert len(missed_v3) == 3 and all(x["root_number_eps"] == -1 and x["L_E_K_1"] == 0.0 for x in missed_v3)

    print("[4/5] Running cross-field mod-q torsion cohomology & Sczech cup surjection census...", flush=True)
    torsion_census = []
    census_specs = [
        ("Z[i] 3+2i (N=13, acuspidal)", "zi", (3, 2), [3]),
        ("Z[i] 4+i (N=17, b1_cusp=4)", "zi", (4, 1), [3]),
        ("Z[i] 5+2i (N=29, acuspidal)", "zi", (5, 2), [3, 5]),
        ("Z[i] 6+i (N=37, acuspidal)", "zi", (6, 1), [3, 5, 11]),
        ("O_{-7} 1+2*tau_7 (N=11, b1_cusp=6)", "o7", (1, 2), [5]),
        ("O_{-7} 3+2*tau_7 (N=23, b1_cusp=12)", "o7", (3, 2), [3, 5, 7, 11]),
        ("Z[omega] 5+2*omega (N=19, acuspidal)", "zw", (5, 2), [5]),
    ]
    for lbl, ring, lvl, qs in census_specs:
        res = certify_torsion_cup_surjection(ring, lvl, qs)
        res["label"] = lbl
        torsion_census.append(res)
        print(f"  {lbl}: b1_cusp={res['b1_cusp_Q']}, moduli={ {q: (res['moduli'][str(q)]['dim_H1_tors_Fq'], res['moduli'][str(q)]['sczech_cup_rank_Fq'], res['moduli'][str(q)]['dim_H2_Fq']) for q in qs} }", flush=True)

    print("[5/5] Extracting exact direct bar-resolution mod-q Hecke spectra on all 5 surjective manifolds...", flush=True)
    zi_primes = [("-1+2i", (-1, 2)), ("-1-2i", (-1, -2)), ("-3", (-3, 0)), ("3+2i", (3, 2)), ("3-2i", (3, -2))]
    o7_primes = [("1-2t", (1, -2)), ("3", (3, 0)), ("3-2t", (3, -2)), ("3+2t", (3, 2)), ("5-2t", (5, -2))]
    zw_primes = [("1-w", (1, -1)), ("3+w", (3, 1)), ("2-w", (2, -1)), ("4+w", (4, 1)), ("3-w", (3, -1))]

    hecke_mod_q = []
    for lbl, ring, lvl, q, plist in [
        ("O_{-7} 1+2*tau_7 mod 5 (Eisenstein torsion control)", "o7", (1, 2), 5, o7_primes),
        ("Z[omega] 5+2*omega mod 5 (acuspidal Eisenstein torsion control)", "zw", (5, 2), 5, zw_primes),
        ("Z[i] 4+i mod 3 (non-Eisenstein 1D torsion matching E_{4+i} mod 3)", "zi", (4, 1), 3, zi_primes),
        ("Z[i] 5+2i mod 3 (acuspidal 6D absolutely irreducible Scholze torsion)", "zi", (5, 2), 3, zi_primes),
        ("Z[i] 6+i mod 5 (acuspidal 5D absolutely irreducible Scholze torsion, 5 nmid 37+-1)", "zi", (6, 1), 5, zi_primes),
    ]:
        print(f"  Extracting {lbl}...", flush=True)
        spec = extract_mod_q_bar_hecke_spectrum(ring, lvl, q, plist)
        spec["label"] = lbl
        hecke_mod_q.append(spec)

    # Exact Two-Prime Absolute Irreducibility Certificates
    # 1) Z[i] 5+2i mod 3: g1 = -1-2i (tr=1, det=5=2 mod 3), g2 = -1+2i (tr=0, det=5=2 mod 3)
    s_52 = hecke_mod_q[3]["hecke_spectra"]
    assert s_52[0]["charpoly_roots_mod_q"] == {"0": 17}
    assert s_52[1]["charpoly_roots_mod_q"] == {"0": 11, "1": 6}
    assert s_52[3]["charpoly_roots_mod_q"] == {"1": 6, "2": 11}
    assert s_52[4]["charpoly_roots_mod_q"] == {"0": 6, "2": 11}
    irred_52 = certify_two_prime_abs_irreducibility(3, "-1-2i (N=5)", 1, 5, "-1+2i (N=5)", 0, 5)
    assert irred_52["absolutely_irreducible_over_Fq_bar"]

    # 2) Z[i] 6+i mod 5: g1 = 3+2i (tr=3, det=13=3 mod 5), g2 = 3-2i (tr=4, det=13=3 mod 5)
    s_61 = hecke_mod_q[4]["hecke_spectra"]
    assert s_61[0]["charpoly_roots_mod_q"] == {"1": 11, "3": 5}
    assert s_61[1]["charpoly_roots_mod_q"] == {"1": 11, "4": 5}
    assert s_61[2]["charpoly_roots_mod_q"] == {"0": 11, "4": 5}
    assert s_61[3]["charpoly_roots_mod_q"] == {"3": 5, "4": 11}
    assert s_61[4]["charpoly_roots_mod_q"] == {"4": 16}
    irred_61 = certify_two_prime_abs_irreducibility(5, "3+2i (N=13)", 3, 13, "3-2i (N=13)", 4, 13)
    assert irred_61["absolutely_irreducible_over_Fq_bar"]

    elapsed = round(time.perf_counter() - t0, 2)
    return {
        "schema_version": "3.3.0",
        "description": (
            "Paper 5 deterministic audit: pure-integer Sczech cup-product generation of "
            "non-Eisenstein Scholze torsion Bianchi cohomology (including acuspidal Z[i] 5+2i mod 3 "
            "and Z[i] 6+i mod 5 with proved absolute irreducibility), three-ring representation "
            "character tables, odd-prime Lutz Mordell-Weil rank >= 1 certificates, and K_1-Bessel "
            "Bianchi central L-values across 12 curves."
        ),
        "three_rings_character_tables": rep_tables,
        "mordell_weil_certificates": mw_certs,
        "bianchi_central_L_values": L_values,
        "torsion_cohomology_census": torsion_census,
        "mod_q_bar_hecke_spectra": hecke_mod_q,
        "abs_irreducibility_certificates": {
            "Z_i_5plus2i_mod3": irred_52,
            "Z_i_6plusi_mod5": irred_61,
        },
        "audit_elapsed_seconds_excluded_from_hash": elapsed,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true", help="Run full audit without overwriting JSON")
    args = ap.parse_args()
    data = run_audit()
    # Strip wall-clock runtime before deterministic serialization!
    data.pop("audit_elapsed_seconds_excluded_from_hash", None)
    out_path = ROOT / "results" / "bianchi_torsion_and_lvalues_audit.json"
    serialized = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if args.dry_run:
        print(f"[DRY-RUN] Audit PASSED ({len(serialized)} bytes deterministic JSON).")
        if out_path.exists():
            existing = out_path.read_text(encoding="utf-8")
            assert existing == serialized, "Dry-run mismatch against existing certified JSON!"
            print("[DRY-RUN] Byte-identical match with existing certified JSON!")
    else:
        out_path.write_text(serialized, encoding="utf-8")
        print(f"[OK] Wrote deterministic certified JSON to {out_path} ({len(serialized)} bytes).")


if __name__ == "__main__":
    main()
