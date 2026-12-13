"""Automated pytest suite for Paper 08: Overconvergent Sczech Cocycles & Non-Abelian Stark-Heegner Points."""
from __future__ import annotations

import json
from pathlib import Path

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


def test_full_paper08_certification_and_audit_json() -> None:
    assert len(CERTIFIED_STARK_HEEGNER_CATALOG) == 17
    report = certify_paper08_full(prec_14=18, prec_11=16)
    assert report["stark_heegner_points_count"] == 17
    assert all(p["infinite_order"]["infinite_order_proved"] for p in report["stark_heegner_points"])
    assert len(report["inversion_orbit_census_Z6"]) == 4

    audit_path = Path(__file__).resolve().parents[1] / "results" / "overconvergent_sczech_stark_heegner_audit.json"
    assert audit_path.exists(), f"Missing certified Paper 08 JSON at {audit_path}"
    stored = json.loads(audit_path.read_text(encoding="utf-8"))
    assert stored == report
