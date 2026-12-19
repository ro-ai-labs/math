"""Regression and adversarial perturbation tests for Paper 11:
All-Orders Weight-Deformed Overconvergent Sczech Hida Families.

Author: Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.overconvergent_eisenstein_gs import mat_mul, padic_val, phi_dd_ell2
from ecdlp_barriers.overconvergent_sczech import TateCurve
from ecdlp_barriers.weight_deformed_gross_stark import log_p_unit_scalar
from ecdlp_barriers.weight_deformed_hida_families import (
    AllOrdersWeightDeformedCocycle,
    GAMMA0_11_GENS,
    _exp_p_scalar,
    certify_E11a1_hida_family_and_delta_periods,
    certify_E14a1_hida_family,
    certify_eisenstein_all_orders_and_coupling,
    compute_classical_eigenforms_exact,
    compute_staircase_depths,
    factor_gamma0_11,
    filtration_shift_bound,
    hensel_unit_root_quadratic,
    tail_precision_bound,
    verify_staircase_depths,
)


def test_staircase_filtration_shift_and_adversarial_stability() -> None:
    """Verify exact monotonicity of t -> t - floor(t/p), explicit non-monotonicity counterexamples
    to K - shift_p(K, j), exact tail_precision_bound & _exp_p_scalar, direct filtration verification
    on delta |_{eps^j} gamma, and adversarial rejection of broken staircases."""
    # 1. True monotonicity lemma: t -> t - floor(t / p) is non-decreasing for all consecutive t >= 0
    for p in (2, 3, 5, 7, 11):
        vals = [t - t // p for t in range(0, 200)]
        assert all(vals[i] <= vals[i + 1] for i in range(len(vals) - 1))

    # 2. Explicit counterexamples showing K -> K - shift_p(K, j) is NOT monotone for j = 2
    assert 26 - filtration_shift_bound(3, 26, 2) == 20
    assert 27 - filtration_shift_bound(3, 27, 2) == 19
    assert 48 - filtration_shift_bound(7, 48, 2) == 44
    assert 49 - filtration_shift_bound(7, 49, 2) == 43

    # 3. Exact global minimum tail_precision_bound (fixing M4 counterexamples where r = R+2 drops!)
    assert tail_precision_bound(3, 7) == 5    # r=8 gives 6, r=9 gives 5
    assert tail_precision_bound(5, 23) == 19  # r=24 gives 20, r=25 gives 19
    assert tail_precision_bound(7, 47) == 41  # r=48 gives 42, r=49 gives 41
    assert tail_precision_bound(11, 119) == 109  # r=120 gives 110, r=121 gives 109
    # Verify exact tail bounds on all six published Paper 11 schedules
    assert tail_precision_bound(3, 8) == 5
    assert tail_precision_bound(5, 8) == 8
    assert tail_precision_bound(7, 8) == 8
    assert tail_precision_bound(11, 6) == 7
    assert tail_precision_bound(7, 11) == 11
    assert tail_precision_bound(11, 13) == 13

    # 4. Exact _exp_p_scalar (fixing M5 premature termination counterexamples)
    assert _exp_p_scalar(3, 3, 11) == 27202
    assert _exp_p_scalar(5, 5, 20) == 55100931209206

    for p in (3, 5, 7, 11):
        Ks = compute_staircase_depths(p, R=6, target_KR=8)
        verify_staircase_depths(p, Ks)
        assert Ks[-1] == 8
        # Explicitly check every pairwise staircase constraint
        for r in range(1, len(Ks)):
            for j in range(1, r + 1):
                assert Ks[r - j] - filtration_shift_bound(p, Ks[r - j], j) >= Ks[r]
        # Adversarial: decrementing Ks[0] by 1 violates staircase stability
        if Ks[0] > Ks[1]:
            bad_Ks = list(Ks)
            bad_Ks[0] -= 1
            with pytest.raises(ValueError, match="Staircase"):
                verify_staircase_depths(p, bad_Ks)
        # Adversarial: non-increasing violation
        bad_inc = list(Ks)
        bad_inc[3] = bad_inc[2] + 1
        with pytest.raises(ValueError, match="not non-increasing"):
            verify_staircase_depths(p, bad_inc)

        # Direct filtration shift check on genuine delta in Fil^K D(Z_p)
        eng = AllOrdersWeightDeformedCocycle(11 if p == 11 else 2 * p, p, R=4, target_KR=10)
        K_test = eng.K0
        gamma = eng.gen_mat["G1"]
        Lp = eng._get_L_pows(gamma)
        # Construct delta in Fil^{K_test}: delta[i] = p^{K_test - i} for i < K_test
        delta = [p ** (K_test - i) for i in range(eng.K0)]
        for j in range(1, 5):
            tw = eng.act_twisted(delta, Lp[j], gamma)
            target_d = K_test - filtration_shift_bound(p, K_test, j)
            assert target_d >= 1
            assert eng.equal_mod_fil(tw, [0] * eng.K0, target_d)


def test_classical_eigenforms_exact_and_hensel_quadratic() -> None:
    """Verify exact eta-product / Eisenstein q-expansions and quadratic Hensel unit roots."""
    cl = compute_classical_eigenforms_exact()
    assert cl["f_2_8"] == {"weight": 8, "level": 2, "a2": -8, "a3": 12, "a7": 1016}
    assert cl["f_2_14_minus"] == {"weight": 14, "level": 2, "a2": -64, "a3": -1836, "a7": -433432}
    assert cl["Delta"] == {"weight": 12, "level": 1, "a2": -24, "a3": 252, "a11": 534612}
    assert cl["f_1_22"] == {"weight": 22, "level": 1, "a2": -288, "a3": -128844, "a11": -94724929188}

    u11 = hensel_unit_root_quadratic(11, 534612, 12, 13)
    mod13 = 11 ** 13
    assert (u11 * u11 - 534612 * u11 + pow(11, 11, mod13)) % mod13 == 0
    assert ((u11 - 534612) % mod13) // (11 ** 11) == 32

    with pytest.raises(ValueError):
        hensel_unit_root_quadratic(11, 11, 12, 5)


def test_gamma0_11_kulkarni_factorization_and_hecke_matrices() -> None:
    """Verify Kulkarni Farey factorization on Gamma_0(11) and exact U_11 = I_3, T_2, T_3 matrices."""
    eng = AllOrdersWeightDeformedCocycle(11, 11, R=2, target_KR=4)
    assert eng.Up_mat == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    assert eng.get_hecke_hom_matrix(2) == [[3, 0, 0], [1, -2, 0], [1, 0, -2]]
    assert eng.get_hecke_hom_matrix(3) == [[4, 0, 0], [1, -1, 0], [1, 0, -1]]

    # Spot-check composite words
    G1, G2, T = GAMMA0_11_GENS["G1"], GAMMA0_11_GENS["G2"], GAMMA0_11_GENS["T"]
    for M in (
        mat_mul(G1, G2),
        mat_mul(mat_mul(G2, T), G1),
        mat_mul(mat_mul(G1, G1), mat_mul(GAMMA0_11_GENS["G2i"], T)),
    ):
        w = factor_gamma0_11(M)
        assert len(w) >= 1

    # Reject non-Gamma_0(11) matrix
    with pytest.raises(ValueError):
        factor_gamma0_11(((0, -1), (1, 0)))


def test_all_orders_eisenstein_elliptic_seed_and_adversarial_corruptions() -> None:
    """Verify fast all-orders Eisenstein lifts (p=3,5,7,11), elliptic seeds on Gamma_0(10),
    non-parabolic coboundary on Gamma_0(11), and adversarial staircase/elliptic corruptions."""
    # Gamma_0(10) (p=5, elliptic E_0, E_5) at R=4, K_R=6
    eng5 = AllOrdersWeightDeformedCocycle(10, 5, R=4, target_KR=6)
    phi5 = [phi_dd_ell2(5, eng5.gen_mat[nm]) for nm in eng5.inf_gens]
    kappas5 = [eng5.lift_weight2_base(phi5)]
    mod_w = eng5.mod
    log2 = log_p_unit_scalar(2, 5, eng5.work_exp) % mod_w
    u2_ser = [2 % mod_w]
    lp, ft = 1, 1
    for r in range(1, 5):
        lp = (lp * log2) % mod_w
        ft *= r
        vf = padic_val(ft, 5)
        u2_ser.append((2 * (lp // (5 ** vf)) * pow(ft // (5 ** vf), -1, mod_w)) % mod_w)
    for order in range(1, 5):
        kr = eng5.build_elliptic_seed_at_order(kappas5, order)
        B_o = eng5.compute_B_order(kappas5, order)
        mod_r = 5 ** eng5.Ks[order]
        rho_b = [(eng5.apply_hecke_0(kr, nm, 5)[0] + B_o[nm][0] - kr[nm][0]) % mod_r for nm in eng5.inf_gens]
        assert all(x == 0 for x in eng5.ordinary_projector_hom(rho_b, mod_r))
        kappas5.append(eng5.solve_order_from_B(kappas5, B_o, kr, [0] * (order + 1), order))

    rel5 = eng5.verify_jet_relations_staircase(kappas5, [1, 0, 0, 0, 0], ell_eigens=[(2, u2_ser)])
    assert rel5["Up_eigenrelation_all_orders_verified"] is True
    assert rel5["elliptic_all_orders_verified"] is True
    assert rel5["secondary_hecke_all_orders_verified"] is True

    # Adversarial 1: corrupt base order-0 moment inside Fil^{K_0 - 1} \ Fil^{K_0} (would pass mod Fil^{K_4}!)
    orig = kappas5[0]["G1"][1]
    kappas5[0]["G1"][1] = (orig + 5 ** (eng5.Ks[0] - 2)) % mod_w
    with pytest.raises(ValueError, match="Staircase U_5 eigenrelation failed"):
        eng5.verify_jet_relations_staircase(kappas5, [1, 0, 0, 0, 0])
    kappas5[0]["G1"][1] = orig

    # Adversarial 2: corrupt elliptic order-2 seed at order 2
    orig_e = kappas5[2]["E0"][0]
    kappas5[2]["E0"][0] = (orig_e + 5 ** (eng5.Ks[2] - 1)) % mod_w
    with pytest.raises(ValueError, match="Staircase"):
        eng5.verify_jet_relations_staircase(kappas5, [1, 0, 0, 0, 0])
    kappas5[2]["E0"][0] = orig_e

    # Non-parabolic coboundary check on Gamma_0(11) Eisenstein: raw T_2(k0_e) != 3*k0_e,
    # whereas U_11-fixed projection of T_2(k0_e) == 3*k0_e identically!
    eng11 = AllOrdersWeightDeformedCocycle(11, 11, R=2, target_KR=6)
    k0_e11 = eng11.lift_weight2_base([5, 1, 1])
    raw_t2 = {nm: eng11.apply_hecke_0(k0_e11, nm, 2) for nm in eng11.gen_names}
    assert not eng11.equal_mod_fil(raw_t2["T"], [(3 * x) % eng11.mod for x in k0_e11["T"]], eng11.Ks[0])
    ord_t2 = eng11.project_Up_fixed_jet([raw_t2], 0)[0]
    for nm in eng11.gen_names:
        assert eng11.equal_mod_fil(ord_t2[nm], [(3 * x) % eng11.mod for x in k0_e11[nm]], eng11.Ks[0])

    # H7 adversarial check: simple powers U_11^n in project_Up_fixed_jet MUST fail to converge
    # on a non-U_11-fixed cuspidal first-order jet (where alpha_1 = -(1/2) L_11 != 0)!
    k0_m11 = eng11.lift_weight2_base([0, 1, 1])
    B1_m = eng11.compute_B_order([k0_m11], 1)
    a1_m = B1_m["G2"][0] % (11 ** eng11.Ks[1])
    k1_m = eng11.solve_order_from_B([k0_m11], B1_m, {nm: [0] * eng11.K0 for nm in eng11.gen_names}, [1, a1_m], 1)
    with pytest.raises(ValueError, match="did not converge"):
        eng11.project_Up_fixed_jet([k0_m11, k1_m], 1, max_iters=25)

    # Also test R_eis=7 at p=3 (M4 boundary case where tail_precision_bound(3, 7) = 5 < 8 - v_3(8!) = 6)
    act1_r7 = certify_eisenstein_all_orders_and_coupling(R_eis=7, target_KR_eis=8)
    assert act1_r7["Gamma0_6_p3"]["classical_spec_prec"] == 5
    assert act1_r7["Gamma0_6_p3"]["U2_spec_verified"] is True

    # Validate minimum R_eis >= 2 guard
    with pytest.raises(ValueError, match="R_eis >= 2"):
        certify_eisenstein_all_orders_and_coupling(R_eis=1, target_KR_eis=6)


def test_second_order_eisenstein_cuspidal_coupling_positive_and_negative() -> None:
    """Certify exact p=7 second-order Eisenstein-cuspidal coupling law at R=3, K_R=6, AND verify
    that adding c * Phi_{E_14a1}^- to kappa_7^(1) shifts obs_2 by -(1/2) L_7(E_14a1) * c * Phi^-."""
    act1 = certify_eisenstein_all_orders_and_coupling(R_eis=3, target_KR_eis=6)
    coup = act1["Gamma0_14_p7"]["second_order_eisenstein_cuspidal_coupling"]
    assert coup["exact_coupling_formula_verified_mod_7pK2"] is True
    assert coup["cuspidal_projection_kills_obs2_identically"] is True
    assert coup["v7_L7_E14a1"] == 1

    # Explicit linearity check: adding 13 * k0_cuspM to pure kappa_7^(1) produces
    # obs_2 == -(1/2) * L_7(E_14a1) * 13 * [0, 1, 2, 2, 1] mod 7^{K_2}!
    eng = AllOrdersWeightDeformedCocycle(14, 7, R=2, target_KR=6)
    k0_e = eng.lift_weight2_base([phi_dd_ell2(7, eng.gen_mat[nm]) for nm in eng.inf_gens])
    k0_m = eng.lift_weight2_base([0, 1, 2, 2, 1])
    k0_p = eng.lift_weight2_base([0, -1, 0, 0, 1])
    B1 = eng.compute_B_order([k0_e], 1)
    k1 = eng.solve_order_from_B([k0_e], B1, {nm: [0] * eng.K0 for nm in eng.gen_names}, [1, 0], 1)
    mod1 = 7 ** eng.Ks[1]
    lg2 = log_p_unit_scalar(2, 7, eng.work_exp) % eng.mod
    res1 = [
        (eng.apply_hecke_jet([k0_e, k1], nm, 1, 2)[1][0] - 2 * k1[nm][0] - 2 * lg2 * k0_e[nm][0]) % mod1
        for nm in eng.inf_gens
    ]
    cusp1 = [(x * pow(-3, -1, mod1)) % mod1 for x in res1]
    inv2 = pow(2, -1, mod1)
    cM = ((cusp1[1] + cusp1[4]) * inv2) % mod1
    cP = ((cusp1[4] - cusp1[1]) * inv2) % mod1
    k1_pure = {
        nm: [(k1[nm][m] - cM * k0_m[nm][m] - cP * k0_p[nm][m]) % eng.mod for m in range(eng.K0)]
        for nm in eng.gen_names
    }
    # Pure lift has obs_2 == 0!
    mod2 = 7 ** eng.Ks[2]
    B2_pure = eng.compute_B_order([k0_e, k1_pure], 2)
    obs2_pure = eng.ordinary_projector_hom([B2_pure[nm][0] % mod2 for nm in eng.inf_gens], mod2)
    assert all(x == 0 for x in obs2_pure)

    # Shifted lift k1_pure + 13 * k0_m has obs_2 == -(1/2) * L_7(E_14a1) * 13 * CuspM!
    k1_shift = {
        nm: [(k1_pure[nm][m] + 13 * k0_m[nm][m]) % eng.mod for m in range(eng.K0)]
        for nm in eng.gen_names
    }
    B2_shift = eng.compute_B_order([k0_e, k1_shift], 2)
    obs2_shift = eng.ordinary_projector_hom([B2_shift[nm][0] % mod2 for nm in eng.inf_gens], mod2)
    L7 = TateCurve(1, 0, 1, 4, -6, 7, eng.Ks[2] + 4).L_inv % mod2
    inv2_2 = pow(2, -1, mod2)
    expected = [(-inv2_2 * L7 * 13 * v) % mod2 for v in (0, 1, 2, 2, 1)]
    assert obs2_shift == expected

    # H5 adversarial check: isolate deformation source B = rho_0(A_1 k_0), verify B == [0,42,28,14,0] mod 49,
    # and prove omitting A_1 k_0 fails the coupling law mod 343 by exactly [0, 147, 98, 49, 0]!
    zero_k = {nm: [0] * eng.K0 for nm in eng.gen_names}
    B_A1 = [eng.apply_hecke_jet([k0_e, zero_k], nm, 1, 2)[1][0] for nm in eng.inf_gens]
    assert [x % 49 for x in B_A1] == [0, 42, 28, 14, 0]
    assert coup["rho_A1_k0_mod_49"] == [0, 42, 28, 14, 0]
    D1_no_A1 = [
        (eng.apply_hecke_0(k1, nm, 2)[0] - 2 * k1[nm][0] - 2 * lg2 * k0_e[nm][0]) % 343
        for nm in eng.inf_gens
    ]
    B2_unproj = eng.compute_B_order([k0_e, k1], 2)
    obs2_unproj_343 = eng.ordinary_projector_hom([B2_unproj[nm][0] % 343 for nm in eng.inf_gens], 343)
    pred_no_A1 = [(pow(6, -1, 343) * (L7 % 343) * D1_no_A1[i]) % 343 for i in range(5)]
    diff_no_A1 = [(obs2_unproj_343[i] - pred_no_A1[i]) % 343 for i in range(5)]
    assert diff_no_A1 == [0, 147, 98, 49, 0]
    assert pred_no_A1 != obs2_unproj_343

    # R2-H1 check: verify exact vanishing equivalence obs_2 = 0 <=> P_cusp(rho_0(k1 - k1_pure)) = 0,
    # while P_cusp(rho_0(k1_pure)) = (1/3) P_cusp(B) = [0, 21, 175, 175, 154] != 0 mod 343
    # and P_cusp(rho_0(k1)) = 0 mod 343 even though obs_2(k1) != 0!
    U2_mat = eng.get_hecke_hom_matrix(2)
    def apply_P_cusp(v: list[int], m: int) -> list[int]:
        inv6 = pow(6, -1, m)
        w1 = [(sum(U2_mat[i][j] * v[j] for j in range(5)) - 2 * v[i]) % m for i in range(5)]
        w2 = [(sum(U2_mat[i][j] * w1[j] for j in range(5)) - w1[i]) % m for i in range(5)]
        return [(inv6 * x) % m for x in w2]

    v_pure_343 = [k1_pure[nm][0] % 343 for nm in eng.inf_gens]
    v_unproj_343 = [k1[nm][0] % 343 for nm in eng.inf_gens]
    B_343 = [x % 343 for x in B_A1]
    assert apply_P_cusp(v_pure_343, 343) == [0, 21, 175, 175, 154]
    assert apply_P_cusp(B_343, 343) == [0, 63, 182, 182, 119]
    assert [(3 * x) % 343 for x in apply_P_cusp(v_pure_343, 343)] == apply_P_cusp(B_343, 343)
    assert apply_P_cusp(v_unproj_343, 343) == [0, 0, 0, 0, 0]
    diff_343 = [(v_unproj_343[i] - v_pure_343[i]) % 343 for i in range(5)]
    assert apply_P_cusp(diff_343, 343) != [0, 0, 0, 0, 0]


def test_elliptic_word_independence_commutator_and_precision_guards() -> None:
    """Verify:
      (1) R2-H2: inserting identity word E_0^2 in a Gamma_0(10) Farey word changes raw rho_0(B_1)
          from [0,55,55,55,70] to [0,110,55,55,70] (and raw free projection to [0,55,0]),
          while the admissibly seeded obstruction e_1 rho_0((U_5^(0)-I)s_1 + B_1) remains [0,0,0]!
      (2) R2-M1: exact parity-Hecke commutator coboundary iota(H k) - H(iota k) = d(sum_{b=1}^{q-1} (iota k)(T^-1)|g_b)
          on weight-2 level-11 Eisenstein (k(T) = 5*delta_0) for H in {U_11, T_2, T_3}!
      (3) R2-M6: configurable precision tagging in certify_eisenstein_all_orders_and_coupling
          for (2, 3) and explicit ValueError rejection on (2, 2) where K_2 = 2 < 3."""
    # (1) R2-H2 adversarial Farey-word insertion on Gamma_0(10) (p=5)
    eng5 = AllOrdersWeightDeformedCocycle(10, 5, R=2, target_KR=3)
    k0 = eng5.lift_weight2_base([phi_dd_ell2(5, eng5.gen_mat[nm]) for nm in eng5.inf_gens])
    s1 = eng5.build_elliptic_seed_at_order([k0], 1)
    B1_orig = eng5.compute_B_order([k0], 1)
    assert [B1_orig[nm][0] % 125 for nm in eng5.gen_names] == [0, 55, 55, 55, 70]
    assert [s1[nm][0] % 125 for nm in eng5.gen_names] == [0, 0, 0, 35, 90]
    raw_proj_orig = eng5.ordinary_projector_hom([B1_orig[nm][0] % 125 for nm in eng5.inf_gens], 125)
    assert raw_proj_orig == [0, 0, 0]

    gam0, _ = eng5.get_hecke_table(5)["G1"][0]
    eng5._word_cache[gam0] = ["E0", "E0"] + list(eng5._word_cache[gam0])
    B1_alt = eng5.compute_B_order([k0], 1)
    assert [B1_alt[nm][0] % 125 for nm in eng5.gen_names] == [0, 110, 55, 55, 70]
    raw_proj_alt = eng5.ordinary_projector_hom([B1_alt[nm][0] % 125 for nm in eng5.inf_gens], 125)
    assert raw_proj_alt == [0, 55, 0]
    seeded_proj_alt = eng5.ordinary_projector_hom(
        [(eng5.apply_hecke_0(s1, nm, 5)[0] + B1_alt[nm][0] - s1[nm][0]) % 125 for nm in eng5.inf_gens],
        125,
    )
    assert seeded_proj_alt == [0, 0, 0]

    # (2) R2-M1 exact parity-Hecke commutator coboundary on weight-2 level-11 Eisenstein
    eng11 = AllOrdersWeightDeformedCocycle(11, 11, R=1, target_KR=4)
    k0_e = eng11.lift_weight2_base([5, 1, 1])
    mod = eng11.mod
    expected_comm = {11: [0, 50, 600], 2: [0, 5, 15], 3: [0, 10, 40]}
    for q, exp_vec in expected_comm.items():
        Hk = {nm: eng11.apply_hecke_0(k0_e, nm, q) for nm in eng11.gen_names}
        iot_k = eng11.apply_iota_jet([k0_e], 0)[0]
        iot_Hk = eng11.apply_iota_jet([Hk], 0)[0]
        H_iot_k = {nm: eng11.apply_hecke_0(iot_k, nm, q) for nm in eng11.gen_names}
        comm_T = [(iot_Hk["T"][m] - H_iot_k["T"][m]) % mod for m in range(3)]
        assert comm_T == exp_vec
        # Exact coboundary d(sum_{b=1}^{q-1} (iota k)(T^-1) | g_b)(T), where (iota k)(T^-1) = k(T) | J
        kT_J = [(((-1) ** m) * k0_e["T"][m]) % mod for m in range(eng11.K0)]
        nu = [0] * eng11.K0
        for b in range(1, q):
            v = eng11.act0(kT_J, ((1, b), (0, q)))
            nu = [(x + y) % mod for x, y in zip(nu, v)]
        dnu_T = [(x - y) % mod for x, y in zip(eng11.act0(nu, eng11.gen_mat["T"]), nu)]
        assert dnu_T[:3] == comm_T

    # (3) R2-M6 configurable precision tagging & K_2 >= 3 guard
    r23 = certify_eisenstein_all_orders_and_coupling(R_eis=2, target_KR_eis=3)
    c23 = r23["Gamma0_14_p7"]["second_order_eisenstein_cuspidal_coupling"]
    assert c23["mod_precision"] == 3
    assert c23["obs2_sample_prec"] == 3
    assert c23["obs2_unprojected_mod_sample"] == [0, 49, 294, 294, 245]
    with pytest.raises(ValueError, match="K_2 >= 3"):
        certify_eisenstein_all_orders_and_coupling(R_eis=2, target_KR_eis=2)


def test_cuspidal_hida_families_greenberg_stevens_and_specializations_fast() -> None:
    """Verify fast cuspidal Hida families for E_14a1 (p=7, R=5) and E_11a1 (p=11, R=7):
    exact Greenberg-Stevens L-invariants, full deformed parity, A_p-integrality, parity independence,
    classical specializations, and exact Delta period polynomials with zero opposite-parity leak."""
    cl = compute_classical_eigenforms_exact()
    e14 = certify_E14a1_hida_family(cl, R=5, target_KR=6)
    assert e14["parity_independence_all_taylor_coeffs"] is True
    for pkey in ("CuspM", "CuspP"):
        assert e14[pkey]["greenberg_stevens_exact_match"] is True
        assert e14[pkey]["relations_U2_T3"]["deformed_parity_all_orders_verified"] is True
        assert e14[pkey]["relations_U2_T3"]["Ap_integrality_all_moments_verified"] is True
        assert all(e14[pkey]["v7_alphas_exact_at_native_Kr"])
        assert e14[pkey]["weight_8_f28"]["exact_match"] is True
        assert e14[pkey]["weight_14_f214_minus"]["exact_match"] is True

    # Also test E_11a1 at R=7, target_KR=18 (prec_spec = prec_per = 8, reconstructing BOTH Delta period polynomials!)
    e11 = certify_E11a1_hida_family_and_delta_periods(cl, R=7, target_KR=18)
    assert e11["parity_independence_all_taylor_coeffs"] is True
    assert e11["dummit_et_al_2016_a2_mod_11p5"] == [-2, -41118, -22748, 37268, 43923]
    for pkey in ("CuspM", "CuspP"):
        assert e11[pkey]["greenberg_stevens_exact_match"] is True
        assert e11[pkey]["relations_T2_T3"]["deformed_parity_all_orders_verified"] is True
        assert e11[pkey]["relations_T2_T3"]["Ap_integrality_all_moments_verified"] is True
        assert all(e11[pkey]["v11_alphas_exact_at_native_Kr"])
        assert e11[pkey]["weight_12_Delta"]["exact_match"] is True
        assert e11[pkey]["weight_12_Delta"]["quadratic_nontrivial_digits_above_11p11"] == 0
        assert e11[pkey]["weight_12_Delta"]["diff_from_tau11_div_11p11"] is None
        assert e11[pkey]["weight_22_E10_Delta"]["exact_match"] is True
        assert e11[pkey]["delta_period_polynomial"]["opposite_parity_moments_identically_zero"] is True
    assert e11["CuspM"]["delta_period_polynomial"]["period_poly_coeffs_j1_3_5_7_9"] == ["4", "-25", "42", "-25", "4"]
    assert e11["CuspP"]["delta_period_polynomial"]["period_poly_coeffs_j0_2_4_6_8_10"] == [
        "-36/691", "1", "-3", "3", "-1", "36/691"
    ]


def test_certified_json_sha256_and_python_O_refusal() -> None:
    """Verify certified Paper 11 JSON matches SHA256SUMS, has uncensored native valuations and
    exact deformed parity flags, and audit_paper11.py refuses python -O."""
    json_path = ROOT / "python" / "results" / "all_orders_sczech_hida_audit.json"
    sha_path = ROOT / "python" / "results" / "SHA256SUMS"
    assert json_path.exists(), f"Missing {json_path}"
    digest = hashlib.sha256(json_path.read_bytes()).hexdigest()
    lines = [ln.strip() for ln in sha_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert f"{digest}  {json_path.name}" in lines

    data = json.loads(json_path.read_text(encoding="utf-8"))
    tot = data["summary_totals"]
    assert tot["congruence_subgroups_certified"] == 4
    assert tot["eisenstein_hida_families_verified"] == 4
    assert tot["cuspidal_hida_families_verified"] == 2
    assert tot["parity_components_verified"] == 4
    assert tot["classical_cuspidal_specializations_verified"] == 4
    assert tot["delta_period_polynomials_exact_verified"] == 2
    assert tot["ramanujan_prime_691_verified"] is True
    assert tot["second_order_eisenstein_cuspidal_coupling_verified"] is True

    e14 = data["act23_E14a1_hida_family"]
    e11 = data["act23_E11a1_hida_family_and_delta_periods"]
    coup_j = data["act1_all_orders_eisenstein_and_coupling"]["Gamma0_14_p7"][
        "second_order_eisenstein_cuspidal_coupling"
    ]
    assert coup_j["mod_precision"] == 16
    assert coup_j["obs2_sample_prec"] == 10
    assert coup_j["obs2_unprojected_mod_sample"] == [0, 128109863, 191995916, 191995916, 63886053]
    assert all(e14["CuspM"]["v7_alphas_exact_at_native_Kr"])
    assert all(e11["CuspM"]["v11_alphas_exact_at_native_Kr"])
    assert all(v < k for v, k in zip(e14["CuspM"]["v7_alphas"], e14["staircase_depths"]))
    assert all(v < k for v, k in zip(e11["CuspM"]["v11_alphas"], e11["staircase_depths"]))
    assert e11["dummit_et_al_2016_a2_mod_11p5"] == [-2, -41118, -22748, 37268, 43923]
    assert e11["CuspM"]["weight_12_Delta"]["diff_from_tau11_div_11p11"] == 32
    assert e11["CuspM"]["delta_period_polynomial"]["opposite_parity_moments_identically_zero"] is True
    assert e11["CuspP"]["delta_period_polynomial"]["opposite_parity_moments_identically_zero"] is True
    assert e11["CuspM"]["delta_period_polynomial"]["period_poly_coeffs_j1_3_5_7_9"] == ["4", "-25", "42", "-25", "4"]
    assert e11["CuspP"]["delta_period_polynomial"]["period_poly_coeffs_j0_2_4_6_8_10"] == [
        "-36/691", "1", "-3", "3", "-1", "36/691"
    ]

    # Verify audit_paper11.py refuses python -O
    proc = subprocess.run(
        [sys.executable, "-O", str(ROOT / "python" / "scripts" / "audit_paper11.py"), "--dry-run"],
        capture_output=True,
        text=True,
    )
    assert proc.returncode != 0
    assert "python -O" in proc.stderr or "python -O" in proc.stdout


def test_order3_elliptic_recursion_iterated_torsion_and_congruence_boundary() -> None:
    """Verify the three general-level extensions of Paper 11:
      (1) All-orders order-3 elliptic seed recursion (Theorem 2.2(3) generalized to order d coprime to p)
          for E = [[2, -1], [7, -3]] in Gamma_0(7) subset Sigma_0(7) (E^3 = I_2) to order R = 5;
      (2) Iterated coboundary torsion annihilation p^m | V^{2m}(nu)_j for p in {5, 7, 11}, m in {1, 2, 3};
      (3) Sharp Eisenstein-congruence prime boundary at p = 5 on Gamma_0(55), where
          a_ell(E_11a1) == 1 + ell (mod 5) for all primes ell <= 29 (ell != 5, 11)."""
    # (1) Explicit order-3 elliptic matrix E in Gamma_0(7) subset Sigma_0(7)
    E = ((2, -1), (7, -3))
    E2 = ((-3, 1), (-7, 2))
    # Verify E^2 = E2 and E^3 = I_2
    assert (
        E[0][0] * E[0][0] + E[0][1] * E[1][0],
        E[0][0] * E[0][1] + E[0][1] * E[1][1],
        E[1][0] * E[0][0] + E[1][1] * E[1][0],
        E[1][0] * E[0][1] + E[1][1] * E[1][1],
    ) == (E2[0][0], E2[0][1], E2[1][0], E2[1][1])
    assert (
        E2[0][0] * E[0][0] + E2[0][1] * E[1][0],
        E2[0][0] * E[0][1] + E2[0][1] * E[1][1],
        E2[1][0] * E[0][0] + E2[1][1] * E[1][0],
        E2[1][0] * E[0][1] + E2[1][1] * E[1][1],
    ) == (1, 0, 0, 1)

    eng7 = AllOrdersWeightDeformedCocycle(14, 7, R=5, target_KR=8)
    mod7 = eng7.mod
    inv3 = pow(3, -1, mod7)
    # Build an arbitrary order-0 vector in ker(I + E + E^2) via (2I - E - E^2)/3
    seed0 = [0, 3, 17, 5, 11] + [0] * (eng7.K0 - 5)
    sE = eng7.act0(seed0, E)
    sE2 = eng7.act0(seed0, E2)
    mu0 = [((2 * seed0[m] - sE[m] - sE2[m]) * inv3) % mod7 for m in range(eng7.K0)]
    assert any(x != 0 for x in mu0)
    # Verify order-0 relation mu0 + mu0|E + mu0|E^2 == 0 mod Fil^{K_0}
    m0E = eng7.act0(mu0, E)
    m0E2 = eng7.act0(mu0, E2)
    z0 = [0] * eng7.K0
    assert eng7.equal_mod_fil([(mu0[m] + m0E[m] + m0E2[m]) % mod7 for m in range(eng7.K0)], z0, eng7.Ks[0])

    # Recursively lift to order R = 5 using mu_r = -(1/3) * eta_r
    jet = [mu0]
    for r in range(1, 6):
        trial = jet + [z0]
        tE = eng7.act_jet(trial, E, r)[r]
        tE2 = eng7.act_jet(trial, E2, r)[r]
        eta_r = [(tE[m] + tE2[m]) % mod7 for m in range(eng7.K0)]
        # Verify E-invariance eta_r |_0 E == eta_r mod Fil^{K_r}!
        assert eng7.equal_mod_fil(eng7.act0(eta_r, E), eta_r, eng7.Ks[r])
        mu_r = [(-inv3 * eta_r[m]) % mod7 for m in range(eng7.K0)]
        jet.append(mu_r)
        # Verify full order-3 deformed relation (mu + mu|_eps E + mu|_eps E^2)_r == 0 mod Fil^{K_r}
        fE = eng7.act_jet(jet, E, r)[r]
        fE2 = eng7.act_jet(jet, E2, r)[r]
        assert eng7.equal_mod_fil([(mu_r[m] + fE[m] + fE2[m]) % mod7 for m in range(eng7.K0)], z0, eng7.Ks[r])

    # (2) Iterated coboundary torsion annihilation p^m | V^{2m}(nu)_j
    from math import comb

    for p_t in (5, 7, 11):
        def apply_V(nu: list[int]) -> list[int]:
            out = []
            for j in range(len(nu)):
                tot = 0
                for b in range(p_t):
                    for i in range(j + 1):
                        tot += comb(j, i) * (b ** (j - i)) * (p_t ** i) * nu[i]
                out.append(tot)
            return out

        nu0 = [1, 2, -3, 5, 7, -11, 13, 17, 19, -23, 29, 31]
        cur = list(nu0)
        for m_step in range(1, 4):
            cur = apply_V(apply_V(cur))
            assert all(val % (p_t ** m_step) == 0 for val in cur)

    # (2b) Sharp ONE-STEP U_p torsion annihilation on (T, L)-invariant primitives mod p^m
    # for p in {2, 3, 5, 7}, d in {1, 2, 4, 6}, verifying nu | g_b == 0 (mod p^m) individually!
    from math import gcd as _gcd

    for p_t, N_t, d_t, m_t in [(2, 3, 4, 3), (3, 2, 4, 3), (5, 2, 6, 2), (7, 1, 1, 3)]:
        mod_t = p_t**m_t
        e_vals = [((mod_t // _gcd(mod_t, i + 1)) * (2 * i + 1)) % mod_t for i in range(d_t)]
        S = [[0] * (d_t + 1) for _ in range(d_t + 1)]
        S[0][0] = 1
        for r in range(1, d_t):
            for i in range(1, r + 1):
                S[r][i] = i * S[r - 1][i] + S[r - 1][i - 1]
        nu_t = [sum(S[r][i] * e_vals[i] for i in range(r + 1)) % mod_t for r in range(d_t)]
        nu_t.append((mod_t // p_t) * 3 % mod_t)
        for k in range(d_t + 1):
            t_k = sum(comb(k, i) * nu_t[i] for i in range(k + 1)) % mod_t
            assert (t_k - nu_t[k]) % mod_t == 0
        assert (N_t * p_t * nu_t[d_t]) % mod_t == 0
        for b in range(p_t):
            for j in range(d_t + 1):
                val = sum(comb(j, r) * (b ** (j - r)) * (p_t**r) * nu_t[r] for r in range(j + 1))
                assert val % mod_t == 0

    # (3) Sharp Eisenstein congruence prime boundary at p = 5 on Gamma_0(55):
    # f_{E_11a1}(tau) = q * prod_{n>=1} (1 - q^n)^2 (1 - q^{11n})^2 satisfies a_ell == 1 + ell (mod 5)
    max_n = 30
    coeffs = [0] * (max_n + 1)
    coeffs[1] = 1
    for step in (1, 11):
        for mult in range(step, max_n + 1, step):
            for _ in range(2):
                for idx in range(max_n, mult, -1):
                    coeffs[idx] -= coeffs[idx - mult]
    for ell in (2, 3, 7, 13, 17, 19, 23, 29):
        assert (coeffs[ell] - (1 + ell)) % 5 == 0
    assert coeffs[2] == -2 and coeffs[3] == -1 and coeffs[5] == 1 and coeffs[11] == 1
