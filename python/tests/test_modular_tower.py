"""Deterministic unit tests for Paper 07 (Gaussian Global Extremality & Modular-Curve Sczech Tower)."""
from __future__ import annotations

from ecdlp_barriers.modular_tower import (
    certify_e14a1_and_e11a1_modular_symbols,
    certify_gaussian_voronoi_extremality,
    certify_riemann_roch_and_bsd_selection,
    verify_octant_bsp_certificate,
)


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
    res = certify_e14a1_and_e11a1_modular_symbols(dps=25)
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
    assert e14["max_25digit_ratio_discrepancy"] < 1e-22

    e11 = res["modular_symbols"]["E_11a1"]
    assert e11["level"] == 22
    assert e11["divisor_scale"] == 88
    assert e11["all_cusps_zero"] is True
    assert e11["atkin_lehner"] == {"W_2": 1, "W_11": -1, "W_22": -1}
    assert e11["hecke_eigenvalues"]["3"] == -1
    assert e11["hecke_eigenvalues"]["5"] == 1
    assert e11["hecke_eigenvalues"]["7"] == -2
    assert e11["hecke_eigenvalues"]["13"] == 4
    assert e11["max_25digit_ratio_discrepancy"] < 1e-22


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
