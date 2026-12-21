"""Reproduce the integral cup, Hecke and central-value calculations in Paper 05."""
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
    certify_gaussian_image,
    certify_mordell_weil_points,
    certify_three_rings_sym2_wedge2_tables,
    certify_torsion_cup_surjection,
    certify_two_prime_abs_irreducibility,
    extract_mod_q_bar_hecke_spectrum,
    verify_gaussian_boundary_relation,
)


def check_gaussian_system(spec: dict, expected: list[int], dimension: int, witnesses: tuple[int, int]) -> dict:
    """Verify the scalar operators and use only primes away from q as witnesses."""
    q = spec["modulus_q"]
    spectra = spec["hecke_spectra"]
    assert spec["boundary_rank"] == 11
    assert spec["interior_dimension"] == spec["joint_eigenspace_dimension"] == dimension
    assert spec["interior_deck_sign_dimensions"] == {"++": dimension - 3, "+-": 1, "-+": 1, "--": 1}
    assert all(x["boundary_action_is_eisenstein"] for x in spectra)
    assert [x["interior_scalar_mod_q"] for x in spectra] == expected

    def witness(index):
        x = spectra[index]
        assert x["norm"] % q != 0
        return f'{x["prime_label"]} (N={x["norm"]})', x["interior_scalar_mod_q"], x["norm"]

    result = certify_two_prime_abs_irreducibility(q, *witness(witnesses[0]), *witness(witnesses[1]))
    assert result["two_prime_criterion_satisfied"]
    return result


def run_audit() -> dict:
    if not __debug__:
        raise RuntimeError("The audit requires assertions. Run without -O.")
    t0 = time.perf_counter()

    print("[1/5] Certifying exact three-ring (A_5, S_4, S_3 x S_3) Sym^2 & Wedge^2 character tables...", flush=True)
    rep_tables = certify_three_rings_sym2_wedge2_tables()
    assert rep_tables["trivial_wedge2_zero_all_three_rings"]

    print("[2/5] Certifying exact odd-prime Lutz Mordell-Weil rank >= 1 & hit-curve torsion points...", flush=True)
    mw_certs = certify_mordell_weil_points()
    assert len(mw_certs["missed_curves_rank_ge_1"]) == 3
    assert all(c["rank_ge_1_certified"] for c in mw_certs["missed_curves_rank_ge_1"])

    print("[3/5] Evaluating numerical Bessel diagnostics (12 curves)...", flush=True)
    L_values = certify_all_bianchi_central_L_values(M=800)
    assert len(L_values) == 12
    # Keep the older numerical diagnostics separate from the rigorous intervals.
    hit_curves = [x for x in L_values if "HIT" in x["name"]]
    missed_v3 = [x for x in L_values if "V3*sgn" in x["name"] and "MISSED" in x["name"]]
    assert len(hit_curves) == 8 and all(x["root_number_eps"] == 1 and x["L_E_K_1"] > 0.3 for x in hit_curves)
    assert len(missed_v3) == 3 and all(x["root_number_eps"] == -1 and x["L_E_K_1"] == 0.0 for x in missed_v3)

    print("[4/5] Running cross-field mod-q torsion cohomology & Sczech cup surjection census...", flush=True)
    verify_gaussian_boundary_relation()
    torsion_census = []
    census_specs = [
        ("zi", (3, 2), [2, 3]),
        ("zi", (4, 1), [2, 3]),
        ("zi", (5, 2), [2, 3, 5, 7, 13]),
        ("zi", (6, 1), [2, 3, 5, 11]),
        ("o7", (1, 2), [2, 3, 5]),
        ("o7", (3, 2), [2, 3, 5, 7, 11]),
        ("zw", (5, 2), [3, 5]),
    ]
    for ring, lvl, qs in census_specs:
        lbl = f"{ring} {lvl}"
        res = certify_torsion_cup_surjection(ring, lvl, qs)
        res["label"] = lbl
        torsion_census.append(res)
        print(f"  {lbl}: b1_cusp={res['b1_cusp_Q']}, moduli={ {q: (res['moduli'][str(q)]['dim_H1_tors_Fq'], res['moduli'][str(q)]['sczech_cup_rank_Fq'], res['moduli'][str(q)]['dim_H2_Fq']) for q in qs} }", flush=True)

    assert [r["integral"]["combination_order"] for r in torsion_census[:4]] == [3, 3, 3, 15]

    print("[5/5] Checking the five odd torsion cases with surjective cups...", flush=True)
    zi_primes = [("-1+2i", (-1, 2)), ("-1-2i", (-1, -2)), ("-3", (-3, 0)), ("3+2i", (3, 2)), ("3-2i", (3, -2))]
    o7_primes = [("1-2t", (1, -2)), ("3", (3, 0)), ("3-2t", (3, -2)), ("3+2t", (3, 2)), ("5-2t", (5, -2))]
    zw_primes = [("1-w", (1, -1)), ("3+w", (3, 1)), ("2-w", (2, -1)), ("4+w", (4, 1)), ("3-w", (3, -1))]

    extra = [("1+4i", (1, 4)), ("-1+6i", (-1, 6)), ("-1-6i", (-1, -6))]
    hecke_mod_q = []
    for lbl, ring, lvl, q, plist in [
        ("O_{-7} 1+2*tau_7 mod 5 (Eisenstein torsion control)", "o7", (1, 2), 5, o7_primes),
        ("Z[omega] 5+2*omega mod 5 (acuspidal Eisenstein torsion control)", "zw", (5, 2), 5, zw_primes),
        ("Z[i] 4+i mod 3 (non-Eisenstein 1D torsion matching E_{4+i} mod 3)", "zi", (4, 1), 3, zi_primes),
        ("Z[i] 5+2i mod 3 (six-dimensional torsion)", "zi", (5, 2), 3, zi_primes + extra),
        ("Z[i] 6+i mod 5 (five-dimensional torsion)", "zi", (6, 1), 5, zi_primes),
    ]:
        print(f"  Extracting {lbl}...", flush=True)
        spec = extract_mod_q_bar_hecke_spectrum(ring, lvl, q, plist)
        spec["label"] = lbl
        hecke_mod_q.append(spec)

    # At the two other levels with scalar interior action, the tested
    # eigenvalues can coincide with the boundary character.
    for spec, dimension, scalars in [
        (hecke_mod_q[1], 3, [4, 3, 3, 4, 4]),
        (hecke_mod_q[2], 5, [1, 2, 2, 0, 2]),
    ]:
        assert spec["interior_dimension"] == dimension
        assert [x["interior_scalar_mod_q"] for x in spec["hecke_spectra"]] == scalars

    # Discriminant tests conditional on global F_q-valued trace and determinant.
    # 1) Z[i] 5+2i mod 3: g1 = -1-2i (tr=1, det=5=2 mod 3), g2 = -1+2i (tr=0, det=5=2 mod 3)
    s_52 = hecke_mod_q[3]["hecke_spectra"]
    assert s_52[0]["charpoly_roots_mod_q"] == {"0": 17}
    assert s_52[1]["charpoly_roots_mod_q"] == {"0": 11, "1": 6}
    assert s_52[2]["charpoly_roots_mod_q"] == {"1": 17}
    assert s_52[3]["charpoly_roots_mod_q"] == {"1": 6, "2": 11}
    assert s_52[4]["charpoly_roots_mod_q"] == {"0": 6, "2": 11}
    irred_52 = check_gaussian_system(hecke_mod_q[3], [0, 1, 1, 1, 0, 2, 1, 1], 6, (1, 0))

    # 2) Z[i] 6+i mod 5: g1 = 3+2i (tr=3, det=13=3 mod 5), g2 = 3-2i (tr=4, det=13=3 mod 5)
    s_61 = hecke_mod_q[4]["hecke_spectra"]
    assert s_61[0]["charpoly_roots_mod_q"] == {"1": 11, "3": 5}
    assert s_61[1]["charpoly_roots_mod_q"] == {"1": 11, "4": 5}
    assert s_61[2]["charpoly_roots_mod_q"] == {"0": 11, "4": 5}
    assert s_61[3]["charpoly_roots_mod_q"] == {"3": 5, "4": 11}
    assert s_61[4]["charpoly_roots_mod_q"] == {"4": 16}
    irred_61 = check_gaussian_system(hecke_mod_q[4], [3, 4, 4, 3, 4], 5, (3, 4))

    for h, deck, algebra in zip(hecke_mod_q[2:], [2, 3, 2], [21, 36, 25], strict=True):
        aux = h["auxiliary"]
        assert aux["commutant_dimension"] == aux["unit_fixed_dimension"] == 1
        assert aux["deck_commutant_dimension"] == deck
        assert aux["generated_algebra_dimension"] == algebra
    images = [certify_gaussian_image(h) for h in hecke_mod_q[3:]]
    print("Checking the reduction of the Paper 04 Jordan block...", flush=True)
    jordan = extract_mod_q_bar_hecke_spectrum("o7", (1, 2), 3, o7_primes[:1])
    assert jordan["interior_dimension"] == 6
    assert jordan["hecke_spectra"][0]["interior_ranks_after_degree_shift"] == [1, 0]

    from ecdlp_barriers.bianchi_central_bounds import certify_bianchi_central_bounds
    print("Enclosing central values and derivatives with Arb...", flush=True)
    enclosures = certify_bianchi_central_bounds()
    assert [b["conditional_analytic_rank"] for b in enclosures] == [0]*5 + [1]*3 + [0]*4
    for rec, interval in zip(L_values, enclosures, strict=True):
        assert rec["name"] == interval["name"]
        assert rec["root_number_eps"] == interval["conditional_sign"]

    elapsed = round(time.perf_counter() - t0, 2)
    return {
        "schema_version": "4.0.0",
        "title": "Integral Cup Products and Full Galois Images in Torsion Bianchi Cohomology",
        "gaussian_image_certificates": images,
        "norm_eleven_mod_three": jordan,
        "conditional_central_bounds": enclosures,
        "three_rings_character_tables": rep_tables,
        "mordell_weil_certificates": mw_certs,
        "bianchi_central_L_values": L_values,
        "torsion_cohomology_census": torsion_census,
        "mod_q_bar_hecke_spectra": hecke_mod_q,
        "two_prime_tests": {
            "Z_i_5plus2i_mod3": irred_52,
            "Z_i_6plusi_mod5": irred_61,
        },
        "audit_elapsed_seconds_excluded_from_hash": elapsed,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true", help="Run full audit without overwriting JSON")
    ap.add_argument("--out", type=pathlib.Path, help="Override the saved JSON path")
    args = ap.parse_args()
    data = run_audit()
    # Strip wall-clock runtime before deterministic serialization!
    data.pop("audit_elapsed_seconds_excluded_from_hash", None)
    out_path = args.out or ROOT / "results" / "bianchi_torsion_and_lvalues_audit.json"
    serialized = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if args.dry_run:
        print(f"[DRY-RUN] Audit PASSED ({len(serialized)} bytes deterministic JSON).")
        if not out_path.is_file():
            raise FileNotFoundError(out_path)
        else:
            existing = out_path.read_text(encoding="utf-8")
            assert existing == serialized, "Dry-run mismatch against existing certified JSON!"
            print("[DRY-RUN] Byte-identical match with existing certified JSON!")
    else:
        out_path.write_text(serialized, encoding="utf-8")
        print(f"[OK] Wrote deterministic certified JSON to {out_path} ({len(serialized)} bytes).")


if __name__ == "__main__":
    main()
