"""Automated pytest suite for Paper 08: Overconvergent Sczech Cocycles & Non-Abelian Stark-Heegner Points."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from ecdlp_barriers.overconvergent_sczech import (
    CERTIFIED_STARK_HEEGNER_CATALOG,
    OverconvergentSczechSymbol,
    TateCurve,
    build_paper07_manin_tables,
    certify_paper08_full,
    fundamental_pell_unit,
    get_traceless_Wp,
)


def test_gamma0_22_to_11_descent_and_traceless_involutions() -> None:
    u14, u11, u14_arr, u11_arr = build_paper07_manin_tables()
    assert len(u14_arr) == 24
    assert len(u11_arr) == 12
    assert u14(0, 1) == 0 and u11(0, 1) == 0
    W7 = get_traceless_Wp(14, 7)
    W11 = get_traceless_Wp(11, 11)
    assert W7 == ((7, -4), (14, -7))
    assert W11 == ((0, -1), (11, 0))
    # Regression check for exact fundamental Pell units on even fundamental discriminants
    assert fundamental_pell_unit(316) == (160, 9)
    assert fundamental_pell_unit(876) == (148, 5)
    assert fundamental_pell_unit(745) == (25538002, 935640)


def test_overconvergent_lifts_mtt_and_harmonic_invariance() -> None:
    u14, u11, _, _ = build_paper07_manin_tables()
    oc14 = OverconvergentSczechSymbol(14, 7, 1, u14, prec=10)
    oc14.lift()
    assert oc14.min_moment_val == 0
    assert oc14.check_harmonic_invariance(((1, 0), (2, 1)))
    tate14 = TateCurve(1, 0, 1, 4, -6, 7, 10)
    bs, l0, l1, _ = oc14.padic_L_derivatives(3, [0, 1, -1])
    assert l0 == 0 and (l1 * pow(bs, -1, 7**10)) % (7**10) == tate14.L_inv % (7**10)

    oc11 = OverconvergentSczechSymbol(11, 11, 1, u11, prec=10)
    oc11.lift()
    assert oc11.min_moment_val == 0
    assert oc11.check_harmonic_invariance(((0, -1), (1, 0)))
    tate11 = TateCurve(0, -1, 1, -10, -20, 11, 10)
    mod11 = 11**10
    bs_re, l0_re, l1_re, _ = oc11.padic_L_derivatives(5, [0, 1, 0, 0, -1])
    bs_im, l0_im, l1_im, _ = oc11.padic_L_derivatives(5, [0, 0, 1, -1, 0])
    assert l0_re == 0 and l0_im == 0
    inv_n = pow((bs_re * bs_re + bs_im * bs_im) % mod11, -1, mod11)
    assert ((l1_im * bs_re - l1_re * bs_im) * inv_n) % mod11 == 0
    assert ((l1_re * bs_re + l1_im * bs_im) * inv_n) % mod11 == tate11.L_inv % mod11


@pytest.fixture(scope="module")
def report():
    return certify_paper08_full()


def test_full_paper08_certification_and_audit_json(report) -> None:
    assert len(CERTIFIED_STARK_HEEGNER_CATALOG) == 17
    assert report["stark_heegner_points_count"] == 17
    assert all(p["infinite_order"]["infinite_order_proved"] for p in report["stark_heegner_points"])
    assert len(report["inversion_orbit_census_Z6"]) == 4

    audit_path = Path(__file__).resolve().parents[1] / "results" / "overconvergent_sczech_stark_heegner_audit.json"
    assert audit_path.exists(), f"Missing certified Paper 08 JSON at {audit_path}"
    stored = json.loads(audit_path.read_text(encoding="utf-8"))
    assert stored == report


def test_moment_certificate_detects_bad_lift() -> None:
    from ecdlp_barriers.sczech_measures import certify_measure_lift

    _, u11, _, _ = build_paper07_manin_tables()
    oc = OverconvergentSczechSymbol(11, 11, 1, u11, prec=10)
    oc.lift()
    assert certify_measure_lift(oc)["fixed_point_coordinates"] == 12*13
    for j in (0, 1, oc.M_filt-1):
        oc.mus[1][j] += 1
        with pytest.raises(ArithmeticError):
            certify_measure_lift(oc)
        oc.mus[1][j] -= 1


def test_cyclotomic_orders_and_complex_derivatives(report) -> None:
    from collections import Counter

    blocks = report["cyclotomic"]
    orders = Counter(b["order"] for block in blocks.values()
                     for t in block["twists"].values() for b in t["branches"])
    assert orders == {0: 53, 1: 8, 2: 3}
    for D, a, b in [("-7", 5, 9), ("-8", 4, 4), ("-19", 6, 8)]:
        row = blocks["11"]["twists"][D]["branches"]
        assert row[0]["leading_mod_p"] == [a, 0] and row[0]["order"] == 2
        assert row[5]["leading_mod_p"] == [b, 0] and row[5]["order"] == 1
    assert blocks["11"]["twists"]["quartic"]["birch_stevens"] == [0, -2]
    values = report["complex_zeros"]
    assert set(map(int, values)) == {-43, -7, -8, -19, 77, 88, 209}
    for row in values.values():
        lo, hi = row["derivative_times_10^12"]
        assert lo > 0 and hi == lo+1


def test_signed_comparison_and_local_indices(report) -> None:
    points = report["stark_heegner_points"]
    assert [r["recognition"]["closure_index"] for r in points] == [
        2, 1, 7, 2, 1, 4, 2, 44, 1, 2, 1, 2, 3, 4, 1, 2, 3]
    for r in points:
        assert r["padic_digits_certified"] == {7: 18, 11: 16}[r["p"]]
        info = r["recognition"]
        assert info["dual_certificate"]["height_limit"] >= 2*max(map(abs, r["f_desc"]))
        assert info["b_valuation"] == int(r["D"] == 745)
    for row in report["inversion_orbit_census_Z6"]:
        assert row["symmetry"]["signs_relative_to_first"] == [1, -1, 1, -1, 0, 0]
        assert row["symmetry"]["negation"] == [2, 3, 0, 1, 5, 4]


def test_frobenius_lifts_and_trace_obstruction(report) -> None:
    orbit = report["galois_modules"]
    assert orbit["orbit_ranks"] == {"E_14a1": 11, "E_11a1": 22}
    assert orbit["ranks_with_lifts"] == {"E_14a1": 11, "E_11a1": 25}
    lifts = orbit["cubic_lifts"]
    assert {d for d, lift in lifts.items() if lift["trace_obstruction"] is None} == {"469"}
    assert [r["trace_order"] for r in orbit["E14_321_reductions"]] == [6, 3]
