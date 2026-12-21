"""Deterministic unit tests for Paper 07 (Gaussian Global Extremality & Modular-Curve Sczech Tower)."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from ecdlp_barriers.gaussian_envelope import certify_gaussian_envelope
from ecdlp_barriers.modular_jets import certify_span_ranks, expansion_matrix
from ecdlp_barriers.modular_twists import certify_odd_twists
from ecdlp_barriers.modular_winding import certify_winding_ranks
from ecdlp_barriers.modular_tower import (
    certify_e14a1_and_e11a1_modular_symbols,
    certify_gaussian_voronoi_extremality,
    certify_riemann_roch_and_bsd_selection,
    verify_octant_bsp_certificate,
)
from ecdlp_barriers.symbolic_tower import verify_exact_symbolic_tables_Q


def test_gaussian_octant_bsp_and_base_case_extremality() -> None:
    bsp = verify_octant_bsp_certificate()
    assert bsp["octant_disk_classes"] == 9
    assert bsp["full_diamond_disks"] == 45
    assert bsp["max_squared_radius_ratio"] <= 1.0

    # Certify exhaustive Gaussian extremality & unique mod-p lifting up to N(c) <= 200
    res = certify_gaussian_voronoi_extremality(norm_bound=200)
    assert res["primary_moduli_certified"] >= 30
    assert res["violations_half_sqrt_bound"] == 0
    assert res["violations_M_bound"] == 0
    assert res["unique_lift_failures"] == 0
    assert res["max_ratio_observed"] < 0.5


def test_modular_curve_congruences_and_e14a1_e11a1_symbols() -> None:
    res = certify_e14a1_and_e11a1_modular_symbols(dps=40)
    assert res["X1_5_states"] == 100
    assert res["X1_6_states"] == 144
    assert res["X1_7_states"] == 196
    assert res["X1_11_states"] == 484
    assert res["X1_5_mod5_congruence_all_rows"] is True
    assert res["X1_7_mod7_congruence_all_rows"] is True

    e14 = res["modular_symbols"]["E_14a1"]
    assert e14["level"] == 14
    assert e14["divisor_scale"] == 56
    assert e14["all_cusps_zero"] is True
    assert e14["atkin_lehner"] == {"W_2": 1, "W_7": -1, "W_14": -1}
    assert e14["hecke_eigenvalues"]["3"] == -2
    assert e14["hecke_eigenvalues"]["13"] == -4
    assert e14["hecke_eigenvalues"]["17"] == 6
    assert e14["hecke_eigenvalues"]["29"] == -6
    assert e14["max_pairwise_ratio_spread"] < 4e-50
    assert e14["max_ratio_deviation_from_first"] < 2e-50
    assert e14["working_dps"] == 50
    assert e14["stored_digits"] == 35
    assert float(e14["max_deligne_tail_bound_unscaled"]) < 5.0e-48
    assert float(e14["max_deligne_tail_bound_scaled"]) < 3.84e-47
    # D = -3 tail must be stored as an exact outward-rounded scientific string (never underflowed to 0.0)
    d3_e14 = next(r for r in e14["birch_stevens_lvalues"] if r["D"] == -3)
    assert "e-97" in d3_e14["deligne_tail_bound_unscaled"]
    assert "e-97" in d3_e14["deligne_tail_bound_scaled"]

    e11 = res["modular_symbols"]["E_11a1"]
    assert e11["level"] == 22
    assert e11["divisor_scale"] == 88
    assert e11["all_cusps_zero"] is True
    assert e11["atkin_lehner"] == {"W_2": 1, "W_11": -1, "W_22": -1}
    assert e11["hecke_eigenvalues"]["3"] == -1
    assert e11["hecke_eigenvalues"]["5"] == 1
    assert e11["hecke_eigenvalues"]["7"] == -2
    assert e11["hecke_eigenvalues"]["13"] == 4
    assert e11["max_pairwise_ratio_spread"] < 4e-50
    assert e11["max_ratio_deviation_from_first"] < 3e-50
    assert e11["working_dps"] == 50
    assert e11["stored_digits"] == 35
    assert float(e11["max_deligne_tail_bound_unscaled"]) < 1.0e-68
    assert float(e11["max_deligne_tail_bound_scaled"]) < 2.0e-67
    d3_e11 = next(r for r in e11["birch_stevens_lvalues"] if r["D"] == -3)
    assert "e-109" in d3_e11["deligne_tail_bound_unscaled"]
    assert d3_e11["deligne_tail_bound_scaled"] == "0"


def test_exact_symbolic_rational_function_tables_match_lean() -> None:
    sym = verify_exact_symbolic_tables_Q()
    assert sym["characteristic"] == 0
    assert sym["uses_modular_interpolation"] is False
    assert sym["X1_5_exact_entries_verified"] == 200
    assert sym["X1_6_exact_entries_verified"] == 288
    assert sym["X1_6_state_1_0_3_1_at_t1"] == "-3/2"
    assert sym["X1_7_exact_entries_verified"] == 392
    assert sym["X1_11_exact_entries_verified"] == 968
    assert sym["total_symbolic_entries_verified"] == 1848
    assert sym["all_lean_tables_exact_match"] is True
    assert sym["gaussian_e4_tables_and_27_init_states_derived_exact_Qi"] is True
    coords = sym["coordinate_lattices"]
    for n, factors in {
        5: [1, 10], 6: [1, 2, 12], 7: [1, 2, 14, 28],
        11: [1, 2, 2, 2, 22, 44, 44, 44, 44, 44],
    }.items():
        assert coords[str(n)]["cocycle_states"] == 4*n*n
        assert coords[str(n)]["smith"] == factors
    assert coords["11"]["reduced_image_rref"] == [
        [1, 0, 0, 0, 10, 0], [0, 1, 0, 0, 9, 9],
        [0, 0, 1, 0, 7, 4], [0, 0, 0, 1, 3, 6],
    ]


def test_riemann_roch_and_bsd_selection_rank1_exclusion() -> None:
    res = certify_riemann_roch_and_bsd_selection()
    for N, expected in [("5", 2), ("7", 4), ("11", 10), ("13", 14)]:
        assert res["riemann_roch_dimensions"][N]["observed_rank"] == expected

    bsd = res["bsd_selection_levels"]
    assert bsd["7"]["parabolic_dim"] == 1
    assert bsd["11"]["parabolic_dim"] == 1
    assert bsd["13"]["parabolic_dim"] == 2
    assert bsd["29"]["parabolic_dim"] == 3
    assert bsd["37"]["parabolic_dim"] == 5
    # Rank-1 E_58a1 excluded at N=29; Rank-1 E_37a1 excluded while Rank-0 E_37b1 is captured at N=37!
    assert bsd["29"]["hecke_selection_checks"]["E_58a1"]["eigen_multiplicity_in_Psi_N"] == 0
    assert bsd["37"]["hecke_selection_checks"]["E_37a1"]["eigen_multiplicity_in_Psi_N"] == 0
    assert bsd["37"]["hecke_selection_checks"]["E_37b1"]["eigen_multiplicity_in_Psi_N"] == 1


def test_exact_gaussian_maximum_and_exceptional_classes() -> None:
    from ecdlp_barriers.bianchi_knots import eval_k_plus_cocycle

    result = certify_gaussian_envelope()
    assert result["states_by_squared_slope"] == {"0": 192, "2": 128, "4": 64}
    assert result["affine"]["progressions_by_norm"] == {"1": 4, "2": 8, "4": 16, "5": 64}
    assert result["affine"]["norm5_relative_equality_rows"] == 4
    census = result["census"]
    assert (census["moduli"], census["classes"], census["maximizing_classes"]) == (
        1603, 2900608, 1880,
    )
    extra = census["outside_short_families"]
    assert len(extra) == 30
    assert len({(r, s) for r, s, *_ in extra}) == 11
    assert max(r*r+s*s for r, s, *_ in extra) == 289
    # Compare signed residues from the two independent censuses, including
    # the six classes at 3±2i which are in the twelve but outside S5.
    certificate = (Path(__file__).resolve().parents[2] / "preprints/explicit-class-field-theory"
                   / "20-sharp-gaussian-extremality-maximizer-classification"
                   / "results/paper20_certificates.json")
    sporadic = json.loads(certificate.read_text())["finite_census"]["sporadic_moduli_catalog"]
    expected = {(*row["c"], *m["k"], m["K"]) for row in sporadic for m in row["extra_maximizers"]}
    assert len(sporadic) == 13 and len(expected) == len(census["outside_s5"]) == 36
    assert set(map(tuple, census["outside_s5"])) == expected
    assert set(map(tuple, extra)) == {row for row in expected if row[:2] not in {(3, 2), (3, -2)}}
    for r, s, x, y, value in expected:
        assert eval_k_plus_cocycle((x, y), (r, s))[0] == value
        assert 4*abs(value) == max(2*abs(s), abs(r-1)+abs(s))
    assert census["directional_equalities"] == 188
    assert census["relative_equalities_by_modulus"] == {"17": 4, "37": 4, "57": 4}
    for t in (0, 3, 100):
        r = 17 + 20*t
        for sign in (-1, 1):
            for k in ((1, 2*sign), (pow(5, -1, r), -2*sign*pow(5, -1, r))):
                assert eval_k_plus_cocycle(k, (r, 0))[0] == sign*(4+4*t)
    for t in (1, 10, 100):
        c = (-5-8*t, 2+4*t)
        assert eval_k_plus_cocycle((1, 2), c)[0] == -2-2*t


def test_prime_level_jets_and_first_missing_dimension() -> None:
    with pytest.raises(ValueError):
        expansion_matrix(25)
    ranks = certify_span_ranks()
    assert [row["deficit"] for row in ranks.values()] == [
        0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1,
    ]
    assert ranks["23"] == {
        "dimension": 44, "entries": 110, "jet_length": 56, "rank": 43, "deficit": 1,
    }
    assert ranks["59"]["rank"] == 289


def test_rational_winding_spaces() -> None:
    spaces = certify_winding_ranks()
    assert [spaces[str(p)]["parabolic_rank"] for p in (7, 11, 13, 29, 37, 59)] == [
        1, 1, 2, 3, 5, 8,
    ]
    assert spaces["59"]["winding_ranks"] == [5, 13]
    for p in ("29", "37"):
        poly = spaces[p]["T3_coefficients_descending"]
        assert sum(a*(-3)**j for j, a in enumerate(reversed(poly))) != 0
        assert (sum(poly) == 0) == (p == "37")


def test_signed_periods_and_double_zeros() -> None:
    r = certify_odd_twists()
    assert r["interval_denominator"] == 10**12
    assert r["lambda_14"] == [1325491239682, 1325491239683]
    assert r["lambda_22"] == [-1458816616939, -1458816616938]
    assert r["unscaled_L_11_minus3"] == [1684496332975, 1684496332976]
    assert r["second_derivative_14_minus23"] == [6169271768586, 6169271768587]
    assert r["second_derivative_11_minus47"] == [5797629005086, 5797629005087]
