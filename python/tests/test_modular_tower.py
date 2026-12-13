"""Deterministic unit tests for Paper 07 (Gaussian Global Extremality & Modular-Curve Sczech Tower)."""
from __future__ import annotations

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
