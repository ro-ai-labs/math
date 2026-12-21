"""Exact integral cup lattices, Hecke actions and Massey products for Paper 04.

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

from ecdlp_barriers.bianchi_cup_boundary import certify_boundary_formula
from ecdlp_barriers.arithmetic import eisenstein_norm
from ecdlp_barriers.bianchi_cup_products import (
    build_o7_bianchi_complex,
    build_zi_bianchi_complex,
    build_zw_bianchi_complex,
    build_o7_branch_orbit_sczech_basis,
    build_zi_orbit_averaged_sczech_basis,
    build_zw_j3_transfer_basis,
    certify_base_cup_tables,
    certify_joint_hecke_eigenspaces,
    certify_borromean_triple_massey_exact_q,
    certify_g2_character_v6_zi,
    certify_zi_central_involution_parity,
    count_ec_trace_o7_general,
    count_ec_trace_zi,
    direct_h2_hecke_o7,
    direct_h2_hecke_zi,
    evaluate_cup_ranks_and_exact_cycles,
)
from ecdlp_barriers.bianchi_knots import gauss_norm
from ecdlp_barriers.universal_sczech import o7_norm


def run_audit() -> dict:
    if not __debug__:
        raise RuntimeError("Run the audit without Python optimization")
    t0 = time.perf_counter()
    base_tables = certify_base_cup_tables()
    old_boundary = certify_boundary_formula(base_tables)

    # 1. Exact G_2 character on V_6 = H^1(Gamma(2)) over Z[i]
    print("[1/5] Certifying G_2 = SL_2(Z[i]/(2)) character on V_6 = H^1(Gamma(2))...")
    g2_char = certify_g2_character_v6_zi()
    assert g2_char["L_acts_as_minus_identity"] and g2_char["inner_product_V6_V6"] == 2

    # 2. Exact Q Borromean Rings (6_2^3) triple Massey product certification
    print("[2/5] Certifying exact Q Borromean Rings (6_2^3) Dwyer UT_4 triple Massey products...")
    br_massey = certify_borromean_triple_massey_exact_q()
    assert br_massey["pairwise_cup_rank_exact_Q"] == 0
    assert br_massey["triple_massey_rank_exact_Q"] == 2
    assert abs(br_massey["exact_2x2_minor_det"]) == 1

    # 3. Z[i] (D = -4) 5-manifold census + central-involution L parity + direct H^2 Hecke
    print("[3/5] Running Z[i] (D = -4) 5-manifold exact Z-cycle + L-parity + direct H^2 Hecke audit...")
    zi_specs = [
        (
            "3",
            (3, 0),
            "inert",
            [("-1+2i", (-1, 2)), ("-1-2i", (-1, -2)), ("3+2i", (3, 2)), ("3-2i", (3, -2))],
        ),
        (
            "4+i",
            (4, 1),
            "split",
            [
                ("-1+2i", (-1, 2)),
                ("-1-2i", (-1, -2)),
                ("-3", (-3, 0)),
                ("3+2i", (3, 2)),
                ("3-2i", (3, -2)),
                ("-1-4i", (-1, -4)),
            ],
        ),
        ("5+4i", (5, 4), "split", []),
        ("7", (7, 0), "inert", []),
        ("7+2i", (7, 2), "split", []),
    ]
    zi_results = []
    for label, level_n, ptype, hecke_primes in zi_specs:
        cx = build_zi_bianchi_complex(level_n)
        all_vecs, eval_12, orb_sizes = build_zi_orbit_averaged_sczech_basis(cx)
        cup = evaluate_cup_ranks_and_exact_cycles(
            len(cx["gens"]), cx["rels"], all_vecs, cx["tori"], extract_z_cycles=True
        )
        parity = certify_zi_central_involution_parity(cx)
        b1_cusp = cup["b1"] - cx["cusps"]
        expected_bdry = cx["cusps"] - 2 if ptype == "inert" else cx["cusps"] - 1
        assert cup["rk_bdry"] == expected_bdry
        assert parity["b1"] == cup["b1"]
        assert cup["cusp_hit"] <= parity["h1_cusp_L_plus"]

        matrices = []
        hecke_out = []
        for pname, pi in hecke_primes:
            hres = direct_h2_hecke_zi(cx, pi, eval_12, cup, matrices=matrices)
            assert hres["rem_deg"] == 0 and hres["eisenstein_mult"] == cup["rk_bdry"]
            hres["label"] = pname
            if label == "4+i":
                # Match non-base-change E_{4+i}: y^2 = x^3 + (-1+2i)x^2 - x
                tr_ec = count_ec_trace_zi((-1, 2), (-1, 0), pi)
                assert hres["cuspidal_eigs"] == {str(tr_ec): 4}, f"Mismatch at {pname}: {hres} vs {tr_ec}"
                hres["ec_trace_E_4pi"] = tr_ec
            elif label == "3":
                # Match 24a1 over Q(i): y^2 = x^3 - x^2 - 4x + 4 == isomorphic to y^2 = x^3 + 2x^2 - 3x (2-torsion shifted)
                tr_ec = count_ec_trace_zi((2, 0), (-3, 0), pi)
                assert hres["cuspidal_eigs"] == {str(tr_ec): 3}, f"Mismatch at {pname}: {hres} vs {tr_ec}"
                hres["ec_trace_24a1"] = tr_ec
            hecke_out.append(hres)

        rec = {
            "ring": "Z[i]",
            "D": -4,
            "level_label": label,
            "level": list(level_n),
            "norm": gauss_norm(level_n),
            "prime_type": ptype,
            "index": cx["index"],
            "cusps": cx["cusps"],
            "b1": cup["b1"],
            "b1_cusp": b1_cusp,
            "b2": cup["b1"] - 1,
            "orbit_sizes": orb_sizes,
            "lattices": cup["lattices"],
            "rk_bdry": cup["rk_bdry"],
            "max_bdry": cx["cusps"] - 1,
            "rk_total": cup["rk_total"],
            "cusp_hit": cup["cusp_hit"],
            "exact_det_nonzero": (cup["exact_det"] != 0),
            "exact_det_bitlen": cup["exact_det_bitlen"],
            "h1_cusp_L_plus": parity["h1_cusp_L_plus"],
            "h1_cusp_L_minus": parity["h1_cusp_L_minus"],
            "direct_h2_hecke": hecke_out,
            "joint_eigenspaces": certify_joint_hecke_eigenspaces(matrices, hecke_out, cup) if hecke_out else None,
        }
        zi_results.append(rec)
        print(
            f"  Z[i] {label:>4} (N={rec['norm']:2d}, {ptype:>5}): bdry={rec['rk_bdry']}/{rec['max_bdry']}, "
            f"cusp_hit={rec['cusp_hit']}/{rec['b1_cusp']} (L=+1:{rec['h1_cusp_L_plus']}), "
            f"det_bits={rec['exact_det_bitlen']}, hecke={len(hecke_out)} primes OK"
        )

    # 4. O_{-7} (D = -7) 4-manifold census + direct H^2 Hecke + explicit non-base-change curves
    print("[4/5] Running O_{-7} (D = -7) 4-manifold exact Z-cycle + direct H^2 Hecke audit...")
    ec_14a1 = ((1, 0), (0, 0), (1, 0), (4, 0), (-6, 0))
    ec_o7_f1 = ((1, 0), (1, -1), (0, 0), (1, 0), (1, 0))
    ec_o7_f2 = ((0, 1), (0, 0), (0, 1), (0, -1), (1, -1))
    o7_specs = [
        (
            "1-2*tau_7",
            (1, -2),
            "ramified",
            [
                ("3", (3, 0)),
                ("1+2t", (1, 2)),
                ("3-2t", (3, -2)),
                ("3+2t", (3, 2)),
                ("5-2t", (5, -2)),
            ],
        ),
        (
            "3",
            (3, 0),
            "inert",
            [("1-2t", (1, -2)), ("1+2t", (1, 2)), ("3-2t", (3, -2))],
        ),
        (
            "1+2*tau_7",
            (1, 2),
            "split",
            [
                ("1-2t", (1, -2)),
                ("3", (3, 0)),
                ("3-2t", (3, -2)),
                ("3+2t", (3, 2)),
                ("5-2t", (5, -2)),
                ("3-4t", (3, -4)),
                ("-1+4t", (-1, 4)),
                ("1+4t", (1, 4)),
                ("5-4t", (5, -4)),
            ],
        ),
        ("3-2*tau_7", (3, -2), "split", []),
    ]
    o7_results = []
    for label, level_n, ptype, hecke_primes in o7_specs:
        cx = build_o7_bianchi_complex(level_n)
        all_vecs, eval_18, orb_sizes = build_o7_branch_orbit_sczech_basis(cx)
        cup = evaluate_cup_ranks_and_exact_cycles(
            len(cx["gens"]), cx["rels"], all_vecs, cx["tori"], extract_z_cycles=True
        )
        b1_cusp = cup["b1"] - cx["cusps"]
        expected_bdry = cx["cusps"] - 2 if ptype == "inert" else cx["cusps"] - 1
        assert cup["rk_bdry"] == expected_bdry

        matrices = []
        hecke_out = []
        for pname, pi in hecke_primes:
            hres = direct_h2_hecke_o7(cx, pi, eval_18, cup, matrices=matrices)
            assert hres["rem_deg"] == 0 and hres["eisenstein_mult"] == cup["rk_bdry"]
            hres["label"] = pname
            if label == "1-2*tau_7":
                tr_ec = count_ec_trace_o7_general(*ec_14a1, pi)
                assert hres["cuspidal_eigs"] == {str(tr_ec): 4}, f"Mismatch at {pname}: {hres} vs {tr_ec}"
                hres["ec_trace_14a1"] = tr_ec
            elif label == "3":
                assert hres["cuspidal_eigs"] == {}
            elif label == "1+2*tau_7":
                tr1 = count_ec_trace_o7_general(*ec_o7_f1, pi)
                tr2 = count_ec_trace_o7_general(*ec_o7_f2, pi)
                expected: dict[str, int] = {}
                expected[str(tr1)] = expected.get(str(tr1), 0) + 4
                expected[str(tr2)] = expected.get(str(tr2), 0) + 2
                assert hres["cuspidal_eigs"] == expected, f"Mismatch at {pname}: {hres} vs {expected}"
                hres["ec_trace_f1_dim4"] = tr1
                hres["ec_trace_f2_dim2"] = tr2
            hecke_out.append(hres)

        rec = {
            "ring": "O_{-7}",
            "D": -7,
            "level_label": label,
            "level": list(level_n),
            "norm": o7_norm(level_n),
            "prime_type": ptype,
            "index": cx["index"],
            "cusps": cx["cusps"],
            "b1": cup["b1"],
            "b1_cusp": b1_cusp,
            "b2": cup["b1"] - 1,
            "branch_orbit_sizes": orb_sizes,
            "lattices": cup["lattices"],
            "rk_bdry": cup["rk_bdry"],
            "max_bdry": cx["cusps"] - 1,
            "rk_total": cup["rk_total"],
            "cusp_hit": cup["cusp_hit"],
            "exact_det_nonzero": (cup["exact_det"] != 0),
            "exact_det_bitlen": cup["exact_det_bitlen"],
            "direct_h2_hecke": hecke_out,
            "joint_eigenspaces": certify_joint_hecke_eigenspaces(matrices, hecke_out, cup) if hecke_out else None,
        }
        o7_results.append(rec)
        print(
            f"  O_-7 {label:>9} (N={rec['norm']:2d}, {ptype:>8}): bdry={rec['rk_bdry']}/{rec['max_bdry']}, "
            f"cusp_hit={rec['cusp_hit']}/{rec['b1_cusp']}, det_bits={rec['exact_det_bitlen']}, "
            f"hecke={len(hecke_out)} primes OK"
        )

    # 5. Z[omega] (D = -3) 2-manifold exact Z-cycle audit (5 and 6+omega)
    print("[5/5] Running Z[omega] (D = -3) 2-manifold exact Z-cycle audit (levels 5 and 6+omega)...")
    zw_results = []
    for label, level_n, ptype in (("5", (5, 0), "inert"), ("6+omega", (6, 1), "split")):
        cx = build_zw_bianchi_complex(level_n)
        all_vecs = build_zw_j3_transfer_basis(cx)
        cup = evaluate_cup_ranks_and_exact_cycles(
            len(cx["gens"]), cx["rels"], all_vecs, cx["tori"], extract_z_cycles=True
        )
        b1_cusp = cup["b1"] - cx["cusps"]
        expected_bdry = cx["cusps"] - 2 if ptype == "inert" else cx["cusps"] - 1
        assert cup["rk_bdry"] == expected_bdry
        rec = {
            "ring": "Z[omega]",
            "D": -3,
            "level_label": label,
            "level": list(level_n),
            "norm": eisenstein_norm(level_n),
            "prime_type": ptype,
            "index": cx["index"],
            "cusps": cx["cusps"],
            "b1": cup["b1"],
            "b1_cusp": b1_cusp,
            "b2": cup["b1"] - 1,
            "lattices": cup["lattices"],
            "rk_bdry": cup["rk_bdry"],
            "max_bdry": cx["cusps"] - 1,
            "rk_total": cup["rk_total"],
            "cusp_hit": cup["cusp_hit"],
            "exact_det_nonzero": (cup["exact_det"] != 0),
            "exact_det_bitlen": cup["exact_det_bitlen"],
        }
        zw_results.append(rec)
        print(
            f"  Z[w] {label:>7} (N={rec['norm']:2d}, {ptype:>5}): bdry={rec['rk_bdry']}/{rec['max_bdry']}, "
            f"cusp_hit={rec['cusp_hit']}/{rec['b1_cusp']}, det_bits={rec['exact_det_bitlen']}"
        )

    all_11 = zi_results + zw_results + o7_results
    for key, levels in (("zi", zi_results), ("zw", zw_results), ("o7", o7_results)):
        for rec, expected in zip(levels, old_boundary[key]["primes"], strict=True):
            assert rec["level"] == expected["level"] and rec["rk_bdry"] == expected["rank"]
    total_hecke = sum(len(r.get("direct_h2_hecke", [])) for r in all_11)
    full_surj = [f"{r['ring']}:{r['level_label']}" for r in all_11 if r["cusp_hit"] == r["b1_cusp"] and r["b1_cusp"] > 0]

    payload = {
        "schema_version": "4.0.0",
        "base_tables": base_tables,
        "integral_old_boundary": old_boundary,
        "title": "Integral Sczech Cup Products and Cuspidal Cohomology of Bianchi Manifolds",
        "zero_floating_point": True,
        "summary": {
            "rings_covered": ["Z[omega] (D=-3)", "Z[i] (D=-4)", "O_{-7} (D=-7)"],
            "total_cuspidal_manifolds_certified": len(all_11),
            "rotation_dilation_dichotomy_exact_matches": f"{len(all_11)}/{len(all_11)}",
            "manifolds_with_nonzero_cuspidal_hit": sum(1 for r in all_11 if r["cusp_hit"] > 0),
            "manifolds_with_100pct_cuspidal_surjection": full_surj,
            "all_exact_Q_pairings_nonzero": all(r["exact_det_nonzero"] for r in all_11),
            "total_direct_h2_hecke_prime_certifications": total_hecke,
            "curve_prime_comparisons": sum(
                sum(k.startswith("ec_trace_") for k in h)
                for r in all_11 for h in r.get("direct_h2_hecke", [])
            ),
            "zi_central_involution_L_plus_obeyed": "5/5",
            "borromean_exact_Q_triple_massey_det": br_massey["exact_2x2_minor_det"],
        },
        "g2_character_v6_zi": g2_char,
        "borromean_triple_massey_exact_q": br_massey,
        "zi_manifolds": zi_results,
        "zw_manifolds": zw_results,
        "o7_manifolds": o7_results,
        "elliptic_curves_matched": {
            "E_4_plus_i_over_Qi": {
                "equation": "y^2 = x^3 + (-1 + 2i)x^2 - x",
                "c4": "-64i",
                "Delta": "16 - 64i = -16i(4+i)",
                "norm_Delta": 4352,
                "j_invariant": "(-65536 + 16384i)/17",
                "base_change": False,
                "primes_matched": 6,
            },
            "E_24a1_over_Qi": {
                "equation": "y^2 = x^3 - x^2 - 4x + 4 (2-torsion shifted: y^2 = x^3 + 2x^2 - 3x)",
                "base_change": True,
                "primes_matched": 4,
            },
            "E_14a1_over_Qsqrtm7": {
                "equation": "y^2 + xy + y = x^3 + 4x - 6",
                "base_change": True,
                "primes_matched": 5,
            },
            "E_1_plus_2tau7_f1_over_Qsqrtm7": {
                "equation": "y^2 + xy = x^3 + (1 - tau_7)x^2 + x + 1",
                "c4": "-55 - 24*tau_7",
                "Delta": "84 - 316*tau_7",
                "norm_Delta": 180224,
                "j_invariant": "22133027/22528 - (2222449/45056)*tau_7",
                "base_change": False,
                "multiplicity_in_H2_cusp": 4,
                "primes_matched": 9,
            },
            "E_1_plus_2tau7_f2_over_Qsqrtm7": {
                "equation": "y^2 + tau_7*xy + tau_7*y = x^3 - tau_7*x + (1 - tau_7)",
                "c4": "50 + 21*tau_7",
                "Delta": "384 + 64*tau_7",
                "norm_Delta": 180224,
                "j_invariant": "31003/352 + (328039/704)*tau_7",
                "base_change": False,
                "multiplicity_in_H2_cusp": 2,
                "primes_matched": 9,
            },
        },
    }
    print(f"ALL PAPER 4 AUDITS PASSED in {time.perf_counter() - t0:.2f}s!")
    return payload


def main() -> int:
    parser = argparse.ArgumentParser(description="Run certified Paper 4 Bianchi cup-product audit.")
    parser.add_argument("--dry-run", action="store_true", help="Run all certifications without writing JSON.")
    parser.add_argument(
        "--out",
        default=str(ROOT / "results" / "bianchi_sczech_cup_products_audit.json"),
        help="Output JSON path.",
    )
    args = parser.parse_args()
    payload = run_audit()
    if not args.dry_run:
        out_path = pathlib.Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(payload, indent=2, sort_keys=False) + "\n", encoding="utf-8")
        print(f"Wrote certified audit JSON to {out_path}")
    else:
        print("[DRY RUN] Verified cleanly; no files written.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
