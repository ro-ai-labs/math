"""Regression tests for Paper 09, From Sczech Cocycles to Projected Gross–Stark Units."""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import pytest

import ecdlp_barriers
from ecdlp_barriers.overconvergent_eisenstein_gs import (
    CERTIFIED_GROSS_STARK_SPECS,
    OverconvergentEisensteinCocycle,
    _verify_algebraic_classfield_certificate,
    certify_sczech_eisenstein_descent,
    dedekind_sum_fast,
    exp_p_exact,
    find_irreducible_prime,
    is_irreducible_mod_q,
    mat_mul,
    nth_roots_unit_qpquad,
    orient_form_B_mod_4,
    palindromic_from_trace_poly,
    period_gcd,
)
from ecdlp_barriers.overconvergent_sczech import QpQuad, fundamental_pell_unit, narrow_class_forms

ROOT = Path(__file__).resolve().parents[2]


def test_dedekind_sum_fast_vs_direct() -> None:
    """Verify O(log c) reciprocity Dedekind sum against the direct definition."""
    for c in (2, 3, 5, 6, 7, 10, 14, 19, 31):
        for a in range(1, c):
            if Fraction(a, c).denominator != c:
                continue
            direct = sum(Fraction(k, c) * (Fraction((a * k) % c, c) - Fraction(1, 2)) for k in range(1, c))
            assert dedekind_sum_fast(a, c) == direct


def test_act1_sczech_eisenstein_and_nebentypus() -> None:
    """Verify exact Sczech-to-Eisenstein descent on X_1(5), X_1(6), X_1(7),
    simultaneous E_14a1 + Eisenstein splitting on Gamma_0(14), and chi_5 nebentypus splitting."""
    desc = certify_sczech_eisenstein_descent()
    assert desc["X1_6_Gamma0_6"]["exact_orbit_decomposition_verified"]
    assert desc["X1_6_Gamma0_6"]["operators"]["Wp_verified_all_gens"]
    assert desc["X1_6_Gamma0_6"]["operators"]["Up_verified_all_gens"]

    assert desc["X1_5_Gamma0_10"]["exact_orbit_decomposition_verified"]
    assert desc["X1_5_Gamma0_10"]["corestriction_Gamma0_5_verified"]
    assert desc["X1_5_Gamma0_10"]["operators"]["Wp_verified_all_gens"]
    assert desc["X1_5_Gamma0_10"]["operators"]["Up_verified_all_gens"]

    chi = desc["X1_5_chi5_nebentypus_Gamma0_5"]
    assert chi["left_twisted_cocycle_25_pairs_verified"]
    assert chi["psi_crt_U5_eigenvalue"] == 5
    assert chi["psi_ord_U5_eigenvalue"] == 1

    assert desc["X1_7_Gamma0_14"]["exact_simultaneous_splitting_verified"]
    assert desc["X1_7_Gamma0_14"]["corestriction_Gamma0_7_kills_u14_verified"]
    assert desc["X1_7_Gamma0_14"]["operators"]["Wp_verified_all_gens"]
    assert desc["X1_7_Gamma0_14"]["operators"]["Up_verified_all_gens"]


def test_act2_overconvergent_lifts_and_numerical_counterexamples() -> None:
    """Verify fast low-precision overconvergent lifts for p=3,5,7 and Astra 6.3 regression cases:
    - H5: non-monotone k - v_3(k!) at prec=6 (exp_3(3) == 229 mod 729, not 715) and prec=39;
    - H6: p-divisible root extraction raises ValueError;
    - H8: large exact integer masses (1092, -364, -364) at prec=1, M=6 give (1, 0) mod 3, not (2, 0);
    - H3: Gamma_0(2)-orientation invariance vs S-flip at D=817, p=5."""
    # H5 regression: p=3, prec=6 (k=8 has 8-v_3(8!)=6, k=9 has 9-v_3(9!)=5!)
    K6 = QpQuad(3, 305, 6)
    assert exp_p_exact(K6, (3, 0)) == (229, 0)

    # H5 regression: p=3, prec=39 vs prec=48 and prec=40 vs prec=50
    K39 = QpQuad(3, 305, 39)
    K48 = QpQuad(3, 305, 48)
    e39 = exp_p_exact(K39, (3, 0))
    e48 = exp_p_exact(K48, (3, 0))
    assert e39 == (e48[0] % K39.M, e48[1] % K39.M)

    K40 = QpQuad(3, 305, 40)
    K50 = QpQuad(3, 305, 50)
    z = (21, 33)
    e40 = exp_p_exact(K40, z)
    e50 = exp_p_exact(K50, z)
    assert e40 == (e50[0] % K40.M, e50[1] % K40.M)

    # H6 regression: p-divisible root degree must raise ValueError
    with pytest.raises(ValueError):
        nth_roots_unit_qpquad(K6, (64, 0), 3)

    # M-R2-1 & R3-m2 regression: degree-1 irreducible polynomials pass; empty/constant polynomials rejected
    assert is_irreducible_mod_q([1, 1], 3) is True
    assert is_irreducible_mod_q([1, 0], 2) is True
    assert is_irreducible_mod_q([1, 0, 1], 3) is True
    assert is_irreducible_mod_q([], 3) is False
    assert is_irreducible_mod_q([1], 3) is False
    assert find_irreducible_prime([1]) is None

    # M-R2-2 regression: insufficient guard (M - floor(log_p(M)) < prec) raises ValueError,
    # whereas valid guard=1 produces exact (17, 24) mod 27 on G1, tau = sqrt(305)
    with pytest.raises(ValueError):
        OverconvergentEisensteinCocycle(p=3, prec=3, guard=0)
    coc3_g1 = OverconvergentEisensteinCocycle(p=3, prec=3, guard=1)
    coc3_g1.lift(max_iters=40)
    Kq_g1 = QpQuad(3, 305, coc3_g1.M)
    assert coc3_g1.integrate_ratio(((5, -1), (6, -1)), Kq_g1, (0, 1)) == (17, 24)

    # H-R2-2 regression: one-level integration rejects tau reducing into F_p (p | tau[1])
    with pytest.raises(ValueError):
        coc3_g1.integrate_ratio(((5, -1), (6, -1)), Kq_g1, (0, 3))

    # H8 regression: exact integer masses (1092, -364, -364) at prec=1, M=6
    coc3_low = OverconvergentEisensteinCocycle(p=3, prec=1, guard=5)
    coc3_low.lift(max_iters=40)
    Kq_h8 = QpQuad(3, 305, coc3_low.M)
    u_h8 = coc3_low.integrate_ratio(((1, 0), (-2184, 1)), Kq_h8, (0, 1))
    assert u_h8 == (1, 0)

    for p, prec in ((3, 12), (5, 10), (7, 8)):
        coc = OverconvergentEisensteinCocycle(p=p, prec=prec, guard=4)
        coc.lift(max_iters=40)
        chk = coc.check_cocycle_and_elliptic_relations()
        assert chk["Up_fixed_point_mod_FilM"]
        assert chk["elliptic_relations_mod_FilM"]
        assert chk["right_cocycle_spot_checks_mod_FilM"]

    # H3 regression: Gamma_0(2) preserves B mod 4 and u_5(Q), whereas S flips B mod 4 (1 -> 3)
    coc5 = OverconvergentEisensteinCocycle(p=5, prec=8, guard=4)
    coc5.lift(max_iters=40)
    Kq5_full = QpQuad(5, 817, coc5.M)
    t0, u0 = fundamental_pell_unit(817)

    def _eval_817(A: int, B: int, C: int) -> tuple[int, int]:
        gam = (((t0 - B * u0) // 2, -C * u0), (A * u0, (t0 + B * u0) // 2))
        gp = gam
        while gp[1][0] % 10 != 0:
            gp = mat_mul(gp, gam)
        inv2A = pow((2 * A) % Kq5_full.M, -1, Kq5_full.M)
        tau = ((-B * inv2A) % Kq5_full.M, inv2A % Kq5_full.M)
        return coc5.integrate_ratio(gp, Kq5_full, tau)

    u_Q = _eval_817(-16, -7, 12)          # B = -7 == 1 (mod 4)
    u_Q_L2 = _eval_817(18, 41, 12)        # L2 = [[1,0],[2,1]] in Gamma_0(2) \ Gamma_0(10), B = 41 == 1 (mod 4)
    u_Q_S = _eval_817(12, 7, -16)         # S = [[0,-1],[1,0]] not in Gamma_0(2), B = 7 == 3 (mod 4)
    assert u_Q == u_Q_L2
    assert u_Q != u_Q_S


def test_act3_all_16_algebraic_certificates_and_negative_perturbations() -> None:
    """Verify all 16 primitive palindromic projected Gross-Stark p-units and confirm that
    perturbing any critical algebraic witness raises ValueError (M6 negative tests)."""
    assert len(CERTIFIED_GROSS_STARK_SPECS) == 16
    assert len({s["D"] for s in CERTIFIED_GROSS_STARK_SPECS}) == 13
    for spec in CERTIFIED_GROSS_STARK_SPECS:
        Q = palindromic_from_trace_poly(spec["P_trace"])
        assert Q == list(reversed(Q))
        cert = _verify_algebraic_classfield_certificate(spec)
        assert cert["primitive"] and cert["Q_irreducible_over_Q_certified"] and cert["infinite_order_by_gauss_lemma"]

    # Negative perturbation tests (M6)
    by_id = {s["id"]: s for s in CERTIFIED_GROSS_STARK_SPECS}

    bad_d8 = copy.deepcopy(by_id["p3_D305"])
    bad_d8["beta0_half"] = (-9, 1)  # wrong norm/sign
    with pytest.raises(ValueError):
        _verify_algebraic_classfield_certificate(bad_d8)

    bad_d12 = copy.deepcopy(by_id["p5_D473"])
    bad_d12["monic_cubic"] = [1, 0, -5, -2]  # wrong cubic
    with pytest.raises(ValueError):
        _verify_algebraic_classfield_certificate(bad_d12)

    bad_d16 = copy.deepcopy(by_id["p3_D689"])
    bad_d16["C_sigma_coeffs"][0] += Fraction(1, 12)  # perturbed H4 witness
    with pytest.raises(ValueError):
        _verify_algebraic_classfield_certificate(bad_d16)

    bad_c4c2 = copy.deepcopy(by_id["p5_D897"])
    bad_c4c2["d_star"] = 13  # wrong genus discriminant
    with pytest.raises(ValueError):
        _verify_algebraic_classfield_certificate(bad_c4c2)

    bad_d20 = copy.deepcopy(by_id["p5_D817"])
    bad_d20["monic_quintic"] = [1, -1, -6, 5, 3, -2]  # perturbed quintic
    with pytest.raises(ValueError):
        _verify_algebraic_classfield_certificate(bad_d20)

    # M-R2-3 negative perturbation tests (metadata, unknown cert_type, trivial factorization)
    bad_777 = copy.deepcopy(by_id["p5_D777"])
    bad_777["full_H_K_plus"] = True
    bad_777["galois_over_Q"] = "D_20"
    with pytest.raises(ValueError):
        _verify_algebraic_classfield_certificate(bad_777)

    bad_unk = copy.deepcopy(by_id["p3_D377"])
    bad_unk["cert_type"] = "unknown"
    bad_unk["d1"], bad_unk["d2"] = 1, 377
    with pytest.raises(ValueError):
        _verify_algebraic_classfield_certificate(bad_unk)

    bad_993 = copy.deepcopy(by_id["p5_D993"])
    bad_993["d1"], bad_993["d2"] = 1, 993
    with pytest.raises(ValueError):
        _verify_algebraic_classfield_certificate(bad_993)

    # M-R3-1 negative test: invalid non-divisor signed-genus d_star=12 scaled by 2
    bad_897_scaled = copy.deepcopy(by_id["p5_D897"])
    bad_897_scaled["d_star"] = 12
    bad_897_scaled["gamma_num"] = [2 * c for c in bad_897_scaled["gamma_num"]]
    with pytest.raises(ValueError):
        _verify_algebraic_classfield_certificate(bad_897_scaled)

    # R3-m6 negative test: extra 9th H4 coefficient must be rejected
    bad_689_len = copy.deepcopy(by_id["p3_D689"])
    bad_689_len["C_sigma_coeffs"] = bad_689_len["C_sigma_coeffs"] + [Fraction(9000)]
    with pytest.raises(ValueError):
        _verify_algebraic_classfield_certificate(bad_689_len)


def test_audit_script_rejects_python_O_flag() -> None:
    """H9 regression test: python -O must NEVER falsely certify a mismatching audit."""
    proc = subprocess.run(
        [
            sys.executable, "-B", "-O",
            str(ROOT / "python" / "scripts" / "audit_paper09.py"),
            "--dry-run", "--prec3", "9", "--prec5", "9", "--prec7", "9",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0
    assert "python -O" in (proc.stderr + proc.stdout)


def test_paper09_certified_json_and_sha256() -> None:
    """Verify stored Paper 09 certified JSON integrity, SHA256SUMS, valuation law,
    both Hensel margins (H7), full 70 Farey conjugations, and uniform B mod 4 = 1 orientation."""
    json_path = ROOT / "python" / "results" / "overconvergent_eisenstein_gross_stark_audit.json"
    sha_path = ROOT / "python" / "results" / "SHA256SUMS"
    assert json_path.exists() and sha_path.exists()
    raw = json_path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    lines = [ln.strip() for ln in sha_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert f"{digest}  {json_path.name}" in lines

    data = json.loads(raw.decode("utf-8"))
    assert data["act3_projected_gross_stark_units_count"] == 16
    assert data["act3_distinct_discriminants_count"] == 13
    assert data["act3_D377_orthogonal_leg_identity"]["verified"] is True

    total_farey_conj = 0
    total_g02_checks = 0
    total_indexed_classes = 0
    for u in data["act3_projected_gross_stark_units"]:
        ivc = u["class_indexed_valuation_certificate"]
        assert ivc["verified"] is True
        assert ivc["group_homomorphism_verified"] is True
        assert ivc["arithmetic_frobenius_witnesses_verified"] is True
        assert len(ivc["classes"]) == ivc["class_count"] == u["h_plus"]
        total_indexed_classes += ivc["class_count"]
        ac = u["algebraic_certificate"]
        assert ac["all_trace_roots_strictly_in_m2_2"] is True
        assert ac["Q_irreducible_over_K_certified"] is True
        assert u["farey_generators_conjugation_verified"] is True
        total_farey_conj += u["farey_generators_conjugation_count"]
        assert u["gamma0_2_representative_checks"] == 2
        total_g02_checks += u["gamma0_2_representative_checks"]
        m = u["padic_lift_match"]
        assert m["orientation_B_mod_4"] == 1
        assert m["v_p_P_prime"] == 0
        assert m["trace_hensel_margin"] >= 22
        assert m["unit_hensel_margin"] == m["working_prec"] - m["v_p_Q_prime"]
        assert m["independent_algebraic_root_power_matched"] is True
        if u["id"] == "p3_D689":
            assert m["v_p_Q_prime"] == 3 and m["unit_hensel_margin"] == 33
    assert total_farey_conj == 70
    assert total_g02_checks == 32
    assert total_indexed_classes == 96


def test_package_version_synchronization() -> None:
    """M-R3-2 regression: runtime __version__, CLI --version, pyproject.toml, and installed metadata match."""
    from importlib.metadata import PackageNotFoundError, version as pkg_version

    pyproject_text = (ROOT / "python" / "pyproject.toml").read_text(encoding="utf-8")
    assert f'version = "{ecdlp_barriers.__version__}"' in pyproject_text
    assert ecdlp_barriers.__version__ == "4.8.0"
    try:
        assert ecdlp_barriers.__version__ == pkg_version("ecdlp-barriers")
    except PackageNotFoundError:
        pass
    proc = subprocess.run(
        [sys.executable, "-B", "-m", "ecdlp_barriers.cli", "--version"],
        capture_output=True,
        text=True,
        check=True,
        env={"PYTHONPATH": str(ROOT / "python" / "src")},
    )
    assert proc.stdout.strip() == f"ecdlp-barriers {ecdlp_barriers.__version__}"


def test_reduced_cycles_and_direct_winding_sign() -> None:
    from ecdlp_barriers.gross_stark_residues import direct_ratio, reduced_cycles

    gamma = ((-1171, 312), (-6144, 1637))
    form = (-256, 117, -13)
    for p, k, b in [(3, 1, 6), (5, 3, 15), (7, 4, 14)]:
        h = gamma
        for _ in range(k - 1):
            h = mat_mul(h, gamma)
        assert direct_ratio(p, 377, form, h) == (1, b)
        with pytest.raises(ValueError):
            direct_ratio(p, 377, (form[0], -form[1], form[2]), h)
    assert sorted(reduced_cycles(377).values()) == [4, 4, 6, 6]
    assert list(reduced_cycles(817).values()) == [6]*10
    assert list(reduced_cycles(905).values()) == [6]*8


def test_two_further_inert_primes_at_305() -> None:
    """Check the two trace polynomials, choice of roots and direct products in §5."""
    from ecdlp_barriers.gross_stark_residues import direct_ratio

    D, form = 305, (-196, 65, -5)
    gamma = ((-1331, 280), (-10976, 2309))
    assert fundamental_pell_unit(D) == (978, 56)
    for p, k, r, a, b, root, value in [
        (11, 3, 12, -9, -1, (69, 45), (1, 33)),
        (13, 7, 14, -29, 15, (35, 3), (1, 78)),
    ]:
        h = gamma
        for _ in range(k - 1):
            assert h[1][0] % p
            h = mat_mul(h, gamma)
        assert h[1][0] % (2*p) == 0
        assert 24*k == r*period_gcd(p)
        field = QpQuad(p, D, 2)
        assert field.mul(root, field.conj(root)) == (1, 0)
        t = 2*root[0]
        assert (p*t*t + a*t + b) % (p*p) == 0
        assert direct_ratio(p, D, form, h) == field.pow(root, r) == value
        assert field.pow(root, -r) != value


def test_action_recurrence_against_series_expansion() -> None:
    from math import comb

    for p in (3, 5, 7):
        coc = OverconvergentEisensteinCocycle(p, 5)
        moments = [i*i + 3*i + 1 for i in range(coc.K)]
        for h in list(coc.gen_mat.values()) + [((1, p-1), (0, p))]:
            (a, b), (c, d) = h
            inv = pow(a, -1, coc.mod)
            expected = [moments[0]]
            for j in range(1, coc.K):
                # (b+dz)^j a^{-j} (1+cz/a)^{-j} by the two binomial formulas.
                expected.append(sum(
                    comb(j, i) * b**(j-i) * d**i * inv**j
                    * comb(j+k-1, k) * (-c*inv)**k * moments[i+k]
                    for i in range(j+1) for k in range(coc.K-i)
                ) % coc.mod)
            assert coc.act(moments, h) == expected
            assert coc.act(moments, h) == expected


def test_orbit_lattices_and_torsion_corrections() -> None:
    report = json.loads((ROOT / "python/results/overconvergent_eisenstein_gross_stark_audit.json").read_text())
    rows = report["act3_projected_gross_stark_units"]
    orbits = [r["class_indexed_valuation_certificate"]["orbit"] for r in rows]
    assert sum(o["rank"] for o in orbits) == 40
    assert sum(o["projected_rank"] for o in orbits) == 20
    assert sum(len(o["classes"]) for o in orbits) == 96
    for row, orbit in zip(rows, orbits, strict=True):
        direct = row["direct_products"]
        assert len(direct["ratios_mod_p2"]) == row["h_plus"] == len(orbit["classes"])
        assert orbit["min_relative_precision"] >= orbit["comparison_precision"]
        assert orbit["projected_smith"] == [
            24*direct["stabilizer_exponent"] // period_gcd(row["p"])
        ] * orbit["projected_rank"]
        denominators = [c["original_denominator"] for c in orbit["classes"]]
        corrections = [c["relation_exponent"] for c in orbit["classes"]]
        if row["D"] == 905:
            assert orbit["smith"] == [1, 1, 7, 7] and orbit["basis_unit"] == "z"
            assert sorted(denominators) == [1, 1] + [7]*6
        else:
            assert set(denominators) == {1}
        if row["D"] == 897:
            assert orbit["relation_order"] == 6 and orbit["relation_mod_p"] == [3, 3]
            assert corrections == [2, -2, 0, 0, -2, 2, 0, 0]
        else:
            assert not any(corrections)
