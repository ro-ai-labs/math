"""Regression tests for Paper 10, Recovering Gross–Stark Units from a Weight Derivative."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
import pytest
import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python" / "src"))

from ecdlp_barriers.modular_tower import mat_inv_2 as mat_inv, mat_mul_2 as mat_mul
from ecdlp_barriers.overconvergent_sczech import QpQuad, fundamental_pell_unit, narrow_class_forms, padic_val
from ecdlp_barriers.overconvergent_eisenstein_gs import (
    CERTIFIED_GROSS_STARK_SPECS,
    OverconvergentEisensteinCocycle,
    _gauss_reduce_cycle_id,
    compose_indefinite_forms,
    conj_Wp,
    eval_poly_mod,
    exp_p_exact,
    lift_algebraic_unit_from_trace,
    nth_roots_unit_qpquad,
    orient_form_B_mod_4,
    palindromic_from_trace_poly,
    phi_dd_ell2,
    zagier_partial_zeta0,
)
from ecdlp_barriers.weight_deformed_gross_stark import (
    CERTIFIED_GENUS_UNIT_SPECS,
    WeightDeformedEisensteinCocycle,
    _eval_sigma_w_qpquad,
    _form_genus_char,
    _imag_quad_class_number_and_prime_order,
    _reconstruct_galois_action_on_w,
    certify_act1_measure_comparison,
    lift_genus_unit_qp,
    verify_chart_bruhat_tits_balls,
    verify_unprojected_class_comparison,
)


def test_act1_bruhat_tits_and_spectral_equivalence():
    """Verify Act I: depth n=0,1,2,3 dual-chart recursive per-ball Bruhat-Tits masses (5,774 balls),
    exact U_p/W_p spectral equivalence, C1 negative check on p=3, G_1, b=0, AND R2-M3 negative
    check rejecting a sibling-ball perturbation (+27 / -27) that preserves additivity & 5 moments."""
    res = certify_act1_measure_comparison()
    assert set(res.keys()) == {"Gamma0_6_p3", "Gamma0_10_p5", "Gamma0_14_p7"}
    total_balls = 0
    for key, entry in res.items():
        assert entry["both_charts_verified"] is True
        assert entry["recursive_per_ball_verified"] is True
        assert entry["finite_chart_balls_checked"] == entry["complementary_chart_balls_checked"]
        assert entry["total_bruhat_tits_balls_checked"] == 2 * entry["finite_chart_balls_checked"]
        total_balls += entry["total_bruhat_tits_balls_checked"]
        assert entry["finite_additivity_verified"] is True
        assert entry["riemann_stieltjes_moments_0_to_4_verified"] is True
        assert entry["spectral_identities_verified"] is True
        assert entry["ker_Up1_equals_ker_Wp_neg1"] is True
    assert total_balls == 5774
    assert res["Gamma0_6_p3"]["dim_Up1_Wp_neg1"] == 2
    assert res["Gamma0_10_p5"]["dim_Up1_Wp_neg1"] == 2
    assert res["Gamma0_14_p7"]["dim_Up1_Wp_neg1"] == 4

    # C1 negative regression test: on p=3, G1 = [[5,-1],[6,-1]], b=0,
    # the naive W_3-conjugate of gamma_{2,1} gives -3 whereas the true Chart-2 transfer (gamma^W)_{1,1} gives +1.
    g1 = ((5, -1), (6, -1))
    g1_a2 = ((17, -1), (18, -1))
    g1_W = conj_Wp(3, g1)
    assert g1_W == ((-1, 1), (-6, 5))
    g1_W_a1 = ((-7, 2), (-18, 5))
    assert phi_dd_ell2(3, g1_a2) == 3
    assert phi_dd_ell2(3, conj_Wp(3, g1_a2)) == -3
    assert phi_dd_ell2(3, g1_W_a1) == 1
    assert phi_dd_ell2(3, conj_Wp(3, g1_a2)) != phi_dd_ell2(3, g1_W_a1)

    # R2-M3 negative regression test: shifting sibling Chart-2 balls b=0 (+27) and b=9 (-27)
    # at p=3, n=3 preserves additivity and all 5 moments mod 27, yet is strictly REJECTED by
    # our production recursive per-ball verifier!
    coc3 = OverconvergentEisensteinCocycle(3, prec=6, guard=5)
    coc3.lift(max_iters=45)
    mu_W = coc3.eval_gamma(g1_W)
    # Build genuine depth-3 Chart-2 masses
    A, B = g1_W[0]
    C, D = g1_W[1]
    true_d3: dict[int, int] = {}
    for a in range(27):
        b = ((B + a * D) * pow((A + a * C) % 27, -1, 27)) % 27
        num = B + a * D - b * (A + a * C)
        true_d3[b] = phi_dd_ell2(3, ((A + a * C, num // 27), (27 * C, D - b * C)))
    corrupted_d3 = dict(true_d3)
    corrupted_d3[0] += 27
    corrupted_d3[9] -= 27
    # Confirm corrupted masses still satisfy sibling additivity & all 5 Riemann-Stieltjes moments mod 27!
    assert corrupted_d3[0] + corrupted_d3[9] + corrupted_d3[18] == true_d3[0] + true_d3[9] + true_d3[18]
    for j in range(5):
        assert (sum((b ** j) * m for b, m in corrupted_d3.items()) - mu_W[j]) % 27 == 0
    # Production recursive per-ball verifier strictly rejects the sibling perturbation!
    with pytest.raises(ValueError, match="Per-ball mass mismatch"):
        verify_chart_bruhat_tits_balls(3, g1_W, mu_W, "G1:chart2_W_corrupted", candidate_masses_by_depth={3: corrupted_d3})


def test_act2_weight2eps_lifts_and_negative_perturbation():
    """Verify weight-(2+eps) lifts, elliptic relations, literal Farey invariance, AND negative
    checks proving that omitting mu1 OR omitting tau_7 breaks literal conjugation invariance."""
    for p, D in ((3, 377), (5, 473), (7, 321)):
        prec = 10
        w2e = WeightDeformedEisensteinCocycle(p, prec=prec, guard=6)
        w2e.lift(max_iters=60)
        rel = w2e.check_relations()
        assert rel["log_shift_guard_verified"] is True
        assert rel["obstruction_e1_rho_b_zero_mod_pM"] is True
        assert rel["Up_fixed_point_mod_FilM"] is True
        assert rel["base_component_verified_mod_FilK"] is True
        assert rel["elliptic_relations_mod_FilM"] is True
        assert rel["parabolic_T_zero_mod_FilM"] is True
        assert rel["right_cocycle_spot_checks_mod_FilM"] is True
        assert rel["teichmuller_cochain_law_verified"] is True

        # Negative check 0 (R3-M1): corrupting the weight-zero base first moment kappa0["G1"][1] by p^(K - 2)
        # (which vanishes mod Fil^M since K - 2 >= M - 1, but violates Fil^K!) MUST fail check_relations()!
        orig_k0_1 = w2e.kappa0["G1"][1]
        w2e.kappa0["G1"][1] = (orig_k0_1 + p ** (w2e.K - 2)) % w2e.mod
        with pytest.raises(ValueError, match="fixed point failed"):
            w2e.check_relations()
        w2e.kappa0["G1"][1] = orig_k0_1

        Kq_full = QpQuad(p, D, w2e.M)
        Kq = QpQuad(p, D, prec)
        t0, u0 = fundamental_pell_unit(D)
        A0, B0, C0 = narrow_class_forms(D, p, 2)[0][0]
        A, B, C = orient_form_B_mod_4(A0, B0, C0, D, p, target_b_mod4=1)
        gam = (((t0 - B * u0) // 2, -C * u0), (A * u0, (t0 + B * u0) // 2))
        gpow = gam
        while gpow[1][0] % (2 * p) != 0:
            gpow = mat_mul(gpow, gam)
        inv2A = pow((2 * A) % Kq_full.M, -1, Kq_full.M)
        tau = ((-B * inv2A) % Kq_full.M, inv2A % Kq_full.M)

        u_full, u_inv, m1_sum = w2e.integrate_unprojected_full(gpow, Kq_full, tau)
        assert m1_sum != 0  # genuine nontrivial weight-(2+eps) correction

        # Positive: LITERAL conjugation invariance across ALL Farey generators!
        raw_teich_broken_p7 = False
        for nm in w2e.gen_names:
            gc = w2e.gen_mat[nm]
            g_c = mat_mul(gc, mat_mul(gpow, mat_inv(gc)))
            ga, gb = gc[0]
            gc_c, gd = gc[1]
            num_t = Kq_full.add(Kq_full.scale(ga, tau), (gb % Kq_full.M, 0))
            den_t = Kq_full.add(Kq_full.scale(gc_c, tau), (gd % Kq_full.M, 0))
            tau_c = Kq_full.mul(num_t, Kq_full.inv(den_t))
            u_c_full, u_c_inv, _ = w2e.integrate_unprojected_full(g_c, Kq_full, tau_c)
            assert u_c_full == u_full
            if p == 7 and u_c_inv != u_inv:
                raw_teich_broken_p7 = True
        if p == 7:
            # Negative check: without tau_7, G1/G4 introduce a nontrivial cube root of unity!
            assert raw_teich_broken_p7 is True

        # Negative check 1: omitting exp_p(mu1(gamma) + mu1(gamma^W)) destroys Gamma_0(2p)
        # conjugation invariance of the unprojected two-chart integral!
        gc = w2e.gen_mat["G1"]
        g_c = mat_mul(gc, mat_mul(gpow, mat_inv(gc)))
        ga, gb = gc[0]
        gc_c, gd = gc[1]
        tau_c = Kq_full.mul(
            Kq_full.add(Kq_full.scale(ga, tau), (gb % Kq_full.M, 0)),
            Kq_full.inv(Kq_full.add(Kq_full.scale(gc_c, tau), (gd % Kq_full.M, 0))),
        )
        u_c_full, _, m1_sum_c = w2e.integrate_unprojected_full(g_c, Kq_full, tau_c)
        assert u_c_full == u_full
        exp_neg2_m1 = exp_p_exact(Kq, ((-2 * m1_sum) % Kq.M, 0))[0]
        exp_neg2_m1_c = exp_p_exact(Kq, ((-2 * m1_sum_c) % Kq.M, 0))[0]
        raw_norm = (Kq.norm(u_full) * exp_neg2_m1) % Kq.M
        raw_norm_c = (Kq.norm(u_c_full) * exp_neg2_m1_c) % Kq.M
        assert raw_norm != raw_norm_c

        # Negative check 2: an un-lifted weight-(2+eps) seed (kappa1 = 0 on infinite-order gens)
        # fails the U_p fixed-point condition and produces a strictly different unit norm!
        w2e_zero = WeightDeformedEisensteinCocycle(p, prec=prec, guard=6)
        w2e_zero._lifted = True
        with pytest.raises(ValueError, match="fixed point failed"):
            w2e_zero.check_relations()
        u0_f, _, _ = w2e_zero.integrate_unprojected_full(gpow, Kq_full, tau)
        assert Kq.norm(u0_f) != Kq.norm(u_full)


def test_act3_all_8_genus_units_and_negative_perturbation():
    """Verify all 8 non-torsion odd-genus p-units, class-order valuation law, live p=5/p=7
    exact signed genus-product matching at prec=12, and negative perturbation test."""
    for gspec in CERTIFIED_GENUS_UNIT_SPECS:
        h_sp, ord_p = _imag_quad_class_number_and_prime_order(gspec["d_split"], gspec["p"])
        assert h_sp == gspec["h_split"]
        assert ord_p == gspec["ord_p_in_cl"]
        assert gspec["k_pow"] == ord_p // (2 if ord_p % 2 == 0 else 1)

    prec = 12
    for p, target_ids in ((5, {"p5_D473_m11", "p5_D897_m299", "p5_D897_m39"}), (7, {"p7_D321_m3"})):
        w2e = WeightDeformedEisensteinCocycle(p, prec=prec, guard=6)
        w2e.lift(max_iters=60)
        mod = p ** prec
        g_p = 12 if p == 5 else 6
        for gspec in CERTIFIED_GENUS_UNIT_SPECS:
            if gspec["id"] not in target_ids:
                continue
            D = gspec["D"]
            Kq_full = QpQuad(p, D, w2e.M)
            Kq = QpQuad(p, D, prec)
            t0, u0 = fundamental_pell_unit(D)
            G_chi_unit = 1
            sum_2v = 0
            for (A0, B0, C0), _, _, _ in narrow_class_forms(D, p, 2):
                A, B, C = orient_form_B_mod_4(A0, B0, C0, D, p, target_b_mod4=1)
                gam = (((t0 - B * u0) // 2, -C * u0), (A * u0, (t0 + B * u0) // 2))
                gpow, kp = gam, 1
                while gpow[1][0] % (2 * p) != 0:
                    gpow = mat_mul(gpow, gam)
                    kp += 1
                inv2A = pow((2 * A) % Kq_full.M, -1, Kq_full.M)
                tau = ((-B * inv2A) % Kq_full.M, inv2A % Kq_full.M)
                u_inv_full, _, _ = w2e.integrate_unprojected_full(gpow, Kq_full, tau)
                nu_full = Kq.norm(u_inv_full)
                z_a = zagier_partial_zeta0(A, B, C, D)
                z_p2a = zagier_partial_zeta0(A // 2, B, 2 * C, D)
                two_v = int(2 * (12 * kp // g_p) * (z_p2a - 2 * z_a))
                chi = _form_genus_char((A, B, C), gspec["d_split"])
                if chi == 1:
                    G_chi_unit = (G_chi_unit * pow(nu_full, -1, mod)) % mod
                    sum_2v += two_v
                else:
                    G_chi_unit = (G_chi_unit * nu_full) % mod
                    sum_2v -= two_v
            assert sum_2v < 0
            r_exp = (-sum_2v) // gspec["k_pow"]
            u_alg, _, v_df = lift_genus_unit_qp(p, gspec["a"], gspec["b"], prec)
            assert v_df == 0
            assert (G_chi_unit * pow(u_alg, r_exp, mod)) % mod == 1
            b_bad = gspec["b"] + 1
            while b_bad % p == 0 or abs(b_bad) == abs(gspec["b"]):
                b_bad += 1
            u_bad, _, _ = lift_genus_unit_qp(p, gspec["a"], b_bad, prec)
            assert (G_chi_unit * pow(u_bad, r_exp, mod)) % mod != 1


def _build_field_unprojected_setup(p: int, D: int, spec_id: str, prec_adv: int, prec_work: int):
    """Helper building genuine lifted unprojected class data and rational basis for an entry."""
    spec = next(s for s in CERTIFIED_GROSS_STARK_SPECS if s["id"] == spec_id)
    gspecs = [g for g in CERTIFIED_GENUS_UNIT_SPECS if g["parent_id"] == spec_id]
    g_p = 12 if p == 5 else 6
    w2e = WeightDeformedEisensteinCocycle(p, prec=prec_work, guard=6)
    w2e.lift(max_iters=80)
    Kq_full = QpQuad(p, D, w2e.M)
    Kq_work = QpQuad(p, D, prec_work)
    Kq_adv = QpQuad(p, D, prec_adv)
    mod_adv = p ** prec_adv

    P_desc = spec["P_trace"]
    Q_desc = palindromic_from_trace_poly(P_desc)
    t0_pell, u0_pell = fundamental_pell_unit(D)
    oriented = []
    for (A0, B0, C0), _, _, _ in narrow_class_forms(D, p, 2):
        A, B, C = orient_form_B_mod_4(A0, B0, C0, D, p, target_b_mod4=1)
        gam = (((t0_pell - B * u0_pell) // 2, -C * u0_pell), (A * u0_pell, (t0_pell + B * u0_pell) // 2))
        oriented.append(((A, B, C), gam))

    cyc_ids = [_gauss_reduce_cycle_id(A, B, C, D) for (A, B, C), _ in oriented]
    classes_sorted = sorted(cyc_ids)
    id_to_idx = {cid: i for i, cid in enumerate(cyc_ids)}
    canon_to_zeta0 = {cid: zagier_partial_zeta0(A, B, C, D) for cid, ((A, B, C), _) in zip(cyc_ids, oriented)}

    rows = []
    w_seed = None
    for (A, B, C), gam in oriented:
        inv2A = pow((2 * A) % Kq_full.M, -1, Kq_full.M)
        tau = ((-B * inv2A) % Kq_full.M, inv2A % Kq_full.M)
        gpow, kp = gam, 1
        while gpow[1][0] % (2 * p) != 0:
            gpow = mat_mul(gpow, gam)
            kp += 1
        u_w, _, _ = w2e.integrate_unprojected_full(gpow, Kq_full, tau)
        u_adv = (u_w[0] % mod_adv, u_w[1] % mod_adv)
        u_proj = Kq_adv.mul(u_adv, Kq_adv.inv(Kq_adv.conj(u_adv)))
        if w_seed is None:
            for r_deg in range(1, 13):
                if math.gcd(r_deg, p) != 1:
                    continue
                for wc in ([u_proj] if r_deg == 1 else nth_roots_unit_qpquad(Kq_adv, u_proj, r_deg)):
                    if Kq_adv.norm(wc) == 1 and eval_poly_mod(P_desc, (2 * wc[0]) % mod_adv, mod_adv) == 0:
                        w_seed = ((2 * wc[0]) % p, wc)
                        break
                if w_seed is not None:
                    break
        rows.append({"form": (A, B, C), "kp": kp, "u_work": u_w, "nu_work": Kq_work.norm(u_w), "u_proj": u_proj})

    assert w_seed is not None
    w_hi, _, _, _ = lift_algebraic_unit_from_trace(p, D, P_desc, Q_desc, w_seed[0], w_seed[1], prec_work + 26)
    act, _ = _reconstruct_galois_action_on_w(D, Q_desc, classes_sorted)
    sigma_vals = {}
    sigma_units_work = {}
    for cl in classes_sorted:
        vw, uw = _eval_sigma_w_qpquad(act[cl][0], act[cl][1], w_hi, p, D, prec_work)
        sigma_vals[cl] = vw
        sigma_units_work[cl] = uw

    genus_gens = []
    for gspec in gspecs:
        u_alg_work, k_pow, _ = lift_genus_unit_qp(p, gspec["a"], gspec["b"], prec_work)
        chi_vec = [k_pow * _form_genus_char(cl, gspec["d_split"]) for cl in classes_sorted]
        genus_gens.append((gspec["d_split"], u_alg_work, k_pow, chi_vec))

    cols = [
        [sigma_vals[_gauss_reduce_cycle_id(*compose_indefinite_forms(b_cl, c_cl, D), D)] for b_cl in classes_sorted]
        for c_cl in classes_sorted
    ] + [g[3] for g in genus_gens]
    col_meta = [("sigma", c_cl) for c_cl in classes_sorted] + [("genus", i) for i in range(len(genus_gens))]
    M_sp = sp.Matrix(cols).T
    _, pivot_cols = M_sp.rref()
    B_sp = M_sp[:, list(pivot_cols)]
    basis_meta = [col_meta[j] for j in pivot_cols]

    p2_form = (2, 1, (1 - D) // 8)
    p2_inv_form = (2, -1, (1 - D) // 8)
    row_sols = []
    for row in rows:
        a_form, kp = row["form"], row["kp"]
        a_inv = (a_form[0], -a_form[1], a_form[2])
        target_vec = []
        for b_cl in classes_sorted:
            b_inv = (b_cl[0], -b_cl[1], b_cl[2])
            ab = _gauss_reduce_cycle_id(*compose_indefinite_forms(a_form, b_inv, D), D)
            p2mab = _gauss_reduce_cycle_id(*compose_indefinite_forms(p2_inv_form, compose_indefinite_forms(a_form, b_inv, D), D), D)
            ainvb = _gauss_reduce_cycle_id(*compose_indefinite_forms(a_inv, b_inv, D), D)
            p2painvb = _gauss_reduce_cycle_id(*compose_indefinite_forms(p2_form, compose_indefinite_forms(a_inv, b_inv, D), D), D)
            val_p = Fraction(12 * kp, g_p) * (
                (canon_to_zeta0[p2mab] - 2 * canon_to_zeta0[ab])
                + (canon_to_zeta0[p2painvb] - 2 * canon_to_zeta0[ainvb])
            )
            target_vec.append(sp.Rational(val_p.numerator, val_p.denominator))
        sol = B_sp.gauss_jordan_solve(sp.Matrix(target_vec))[0]
        den_L = 1
        for qv in sol:
            den_L = math.lcm(den_L, int(qv.q))
        int_exps = [int(qv * den_L) for qv in sol]
        row_sols.append((den_L, int_exps))

    return rows, row_sols, id_to_idx, basis_meta, sigma_units_work, genus_gens


def test_act3_D817_full_4class_adversarial_perturbation_rejected():
    """H3 / R2-M2 full production adversarial regression test: on D=817, p=5 at FULL advertised
    precision prec=22 (prec_work=24, L=5, v_5(L)=1), multiplying four classes (two sigma_infty
    pairs of opposite genus character chi) by (1 + 5^21)^(+1, -1, -1, +1) preserves ALL 10
    norm-one projections, ALL 5 sigma_infty norm pairs, and the full genus product G_chi mod 5^22,
    passes a naive 5^22 fifth-power check, and is strictly REJECTED on all 4 perturbed classes
    by the production function verify_unprojected_class_comparison (mod 5^23)."""
    p, D, prec_adv, prec_work = 5, 817, 22, 24
    mod_adv = p ** prec_adv
    mod_work = p ** prec_work
    Kq_work = QpQuad(p, D, prec_work)
    Kq_adv = QpQuad(p, D, prec_adv)

    rows, row_sols, id_to_idx, basis_meta, sigma_units_work, genus_gens = _build_field_unprojected_setup(
        p, D, "p5_D817", prec_adv, prec_work
    )
    # 1. All 10 unperturbed classes pass the production verifier at mod 5^23!
    for i, (row, (den_L, int_exps)) in enumerate(zip(rows, row_sols)):
        v_p_L, prec_cmp, tors_exp, _ = verify_unprojected_class_comparison(
            p, D, prec_adv, prec_work, row["nu_work"], den_L, int_exps, basis_meta, sigma_units_work, genus_gens, f"D817[{i}]"
        )
        assert den_L == 5 and v_p_L == 1 and prec_cmp == 23 and tors_exp == 24

    # 2. Pick two distinct sigma_infty pairs of opposite genus character chi (indices i1, j1 with chi=+1, i2, j2 with chi=-1)
    pair_pos = None
    pair_neg = None
    for i, row in enumerate(rows):
        A, B, C = row["form"]
        j = id_to_idx[_gauss_reduce_cycle_id(-A, B, -C, D)]
        if i >= j:
            continue
        chi_v = _form_genus_char(row["form"], -19)
        if chi_v == 1 and pair_pos is None:
            pair_pos = (i, j)
        elif chi_v == -1 and pair_neg is None:
            pair_neg = (i, j)
    assert pair_pos is not None and pair_neg is not None
    # Note chi is odd: chi(pair_pos[0])=+1, chi(pair_pos[1])=-1, while chi(pair_neg[0])=-1, chi(pair_neg[1])=+1.
    # Assigning +1/-1 on pair_pos and +1/-1 on pair_neg gives exponents (+1,-1) on chi=+1 and (-1,+1) on chi=-1,
    # cancelling identically in BOTH sigma_infty norm pairs AND the full odd genus product G_chi!
    pert_map = {pair_pos[0]: 1, pair_pos[1]: -1, pair_neg[0]: 1, pair_neg[1]: -1}

    eps_pos = (1 + p ** (prec_adv - 1)) % mod_work
    eps_neg = pow(eps_pos, -1, mod_work)
    u_pert = []
    nu_pert = []
    for i, row in enumerate(rows):
        fac = eps_pos if pert_map.get(i, 0) == 1 else (eps_neg if pert_map.get(i, 0) == -1 else 1)
        uw_p = ((row["u_work"][0] * fac) % mod_work, (row["u_work"][1] * fac) % mod_work)
        u_pert.append(uw_p)
        nu_pert.append(Kq_work.norm(uw_p))

    # 3. Confirm perturbation leaves projections, sigma_infty pairs, and G_chi IDENTICAL mod 5^22!
    G_orig, G_pert = 1, 1
    for i, row in enumerate(rows):
        up_adv = (u_pert[i][0] % mod_adv, u_pert[i][1] % mod_adv)
        assert Kq_adv.mul(up_adv, Kq_adv.inv(Kq_adv.conj(up_adv))) == row["u_proj"]
        A, B, C = row["form"]
        j = id_to_idx[_gauss_reduce_cycle_id(-A, B, -C, D)]
        assert (nu_pert[i] * nu_pert[j]) % mod_adv == (row["nu_work"] * rows[j]["nu_work"]) % mod_adv
        chi_v = _form_genus_char(row["form"], -19)
        if chi_v == 1:
            G_orig = (G_orig * pow(row["nu_work"] % mod_adv, -1, mod_adv)) % mod_adv
            G_pert = (G_pert * pow(nu_pert[i] % mod_adv, -1, mod_adv)) % mod_adv
        else:
            G_orig = (G_orig * (row["nu_work"] % mod_adv)) % mod_adv
            G_pert = (G_pert * (nu_pert[i] % mod_adv)) % mod_adv
    assert G_orig == G_pert

    # 4. Naive mod 5^22 check erroneously accepts all 4 perturbed classes, while production mod 5^23 REJECTS all 4!
    for idx in pert_map:
        den_L, int_exps = row_sols[idx]
        # Naive uncompensated check (prec_adv - 1 -> prec_cmp = 22) passes erroneously!
        verify_unprojected_class_comparison(
            p, D, prec_adv - 1, prec_work, nu_pert[idx], den_L, int_exps, basis_meta, sigma_units_work, genus_gens, f"naive_D817[{idx}]"
        )
        # Production denominator-compensated check (prec_adv = 22 -> prec_cmp = 23) strictly REJECTS!
        with pytest.raises(ValueError, match="unprojected match failed"):
            verify_unprojected_class_comparison(
                p, D, prec_adv, prec_work, nu_pert[idx], den_L, int_exps, basis_meta, sigma_units_work, genus_gens, f"prod_D817[{idx}]"
            )


def test_act3_D305_full_2class_adversarial_perturbation_rejected():
    """R2-H2 full production adversarial regression test: on D=305, p=3 at FULL advertised
    precision prec=28, multiplying the first sigma_infty inversion pair by (1 + 3^27)^(+1, -1)
    preserves projections and sigma_infty pairs and would have passed the old buggy exponent
    6*(p-1)=12 (divisible by 3!), but is strictly REJECTED by the production prime-to-p
    comparison verify_unprojected_class_comparison (tors_exp = gcd(12, 8) = 4)."""
    p, D, prec_adv, prec_work = 3, 305, 28, 28
    mod_adv = p ** prec_adv
    Kq_adv = QpQuad(p, D, prec_adv)

    rows, row_sols, id_to_idx, basis_meta, sigma_units_work, genus_gens = _build_field_unprojected_setup(
        p, D, "p3_D305", prec_adv, prec_work
    )
    # 1. All 4 unperturbed classes pass with prime-to-3 tors_exp == 4!
    for i, (row, (den_L, int_exps)) in enumerate(zip(rows, row_sols)):
        v_p_L, prec_cmp, tors_exp, tors_ord = verify_unprojected_class_comparison(
            p, D, prec_adv, prec_work, row["nu_work"], den_L, int_exps, basis_meta, sigma_units_work, genus_gens, f"D305[{i}]"
        )
        assert den_L == 1 and v_p_L == 0 and prec_cmp == 28 and tors_exp == 4 and tors_ord == 1

    # 2. Perturb first sigma_infty inversion pair (0, neg_0) by (1 + 3^27)^(+1, -1)
    A0, B0, C0 = rows[0]["form"]
    j0 = id_to_idx[_gauss_reduce_cycle_id(-A0, B0, -C0, D)]
    assert j0 != 0
    eps_pos = (1 + p ** (prec_adv - 1)) % mod_adv
    eps_neg = pow(eps_pos, -1, mod_adv)
    u0_p = ((rows[0]["u_work"][0] * eps_pos) % mod_adv, (rows[0]["u_work"][1] * eps_pos) % mod_adv)
    uj_p = ((rows[j0]["u_work"][0] * eps_neg) % mod_adv, (rows[j0]["u_work"][1] * eps_neg) % mod_adv)
    nu0_p = Kq_adv.norm(u0_p)
    nuj_p = Kq_adv.norm(uj_p)

    # Confirm projections and sigma_infty pair norm product are preserved mod 3^28
    assert Kq_adv.mul(u0_p, Kq_adv.inv(Kq_adv.conj(u0_p))) == rows[0]["u_proj"]
    assert Kq_adv.mul(uj_p, Kq_adv.inv(Kq_adv.conj(uj_p))) == rows[j0]["u_proj"]
    assert (nu0_p * nuj_p) % mod_adv == (rows[0]["nu_work"] * rows[j0]["nu_work"]) % mod_adv

    # Confirm the corrupted principal-unit ratio x = (1 + 3^27)^2 satisfies x^12 == 1 != x^4 mod 3^28
    x_shift = (nu0_p * pow(rows[0]["nu_work"], -1, mod_adv)) % mod_adv
    assert pow(x_shift, 12, mod_adv) == 1
    assert pow(x_shift, 4, mod_adv) != 1

    # Production prime-to-3 verifier (tors_exp = 4) strictly REJECTS both corrupted classes!
    for idx, nu_bad in ((0, nu0_p), (j0, nuj_p)):
        den_L, int_exps = row_sols[idx]
        with pytest.raises(ValueError, match="unprojected match failed"):
            verify_unprojected_class_comparison(
                p, D, prec_adv, prec_work, nu_bad, den_L, int_exps, basis_meta, sigma_units_work, genus_gens, f"prod_D305[{idx}]"
            )


def test_paper10_certified_json_and_sha256():
    """Verify stored certified Paper 10 JSON matches SHA256SUMS and all headline totals."""
    audit_path = ROOT / "python" / "results" / "weight_deformed_gross_stark_audit.json"
    sha_path = ROOT / "python" / "results" / "SHA256SUMS"
    assert audit_path.exists(), f"Missing {audit_path}"
    raw = audit_path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    manifest = [ln.strip() for ln in sha_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert f"{digest}  {audit_path.name}" in manifest

    data = json.loads(raw.decode("utf-8"))
    tot = data["summary_totals"]
    assert tot == {
        "bruhat_tits_balls_both_charts": 5774,
        "non_torsion_genus_units": 8,
        "entries_certified": 16,
        "distinct_real_quadratic_fields": 13,
        "full_odd_rational_rank_entries": 16,
        "oriented_classes_certified": 96,
        "half_integral_v0_classes": 38,
        "exact_projection_matches": 96,
        "artin_exact_closures": 96,
        "artin_fresh_frobenius_witnesses": 96,
        "artin_group_compositions": 640,
        "literal_farey_conjugation_checks": 70,
        "gamma0_2_literal_checks": 30,
        "gamma0_2_mod_teich_checks": 32,
        "sigma_infty_literal_pairs": 45,
        "sigma_infty_mod_teich_pairs": 48,
    }
    for v in data["act1_measure_comparison_and_spectral"].values():
        assert v["recursive_per_ball_verified"] is True
    for v in data["act2_weight_deformed_lifts"].values():
        assert v["base_component_verified_mod_FilK"] is True
    d905 = data["act3_D905_complementary_D16_unit"]
    assert d905["lc"] == 27
    assert d905["total_classes_in_field"] == 8
    assert d905["matched_classes_count"] == 4
    assert sorted(c["signed_exponent"] for c in d905["matched_classes"]) == [-8, -4, 4, 8]
    assert len(data["act3_non_torsion_genus_units"]) == 8
    assert all(u["signed_congruence_p_negS_Gchi_eq_ualg_neg_r"] is True for u in data["act3_non_torsion_genus_units"])
    expected_tors_exp = {3: 4, 5: 24, 7: 12}
    for entry in data["act3_all_16_unprojected_entries"]:
        p = entry["p"]
        assert all(c["torsion_test_exponent"] == expected_tors_exp[p] for c in entry["classes"])
    d817 = next(e for e in data["act3_all_16_unprojected_entries"] if e["id"] == "p5_D817")
    assert all(c["denominator_L"] == 5 and c["v_p_L"] == 1 and c["comparison_prec"] == 23 and c["effective_unpowered_prec"] == 22 for c in d817["classes"])


def test_paper10_audit_refuses_python_O():
    """Verify audit_paper10.py refuses execution under python -O."""
    proc = subprocess.run(
        [sys.executable, "-O", str(ROOT / "python" / "scripts" / "audit_paper10.py"), "--dry-run"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0
    assert "python -O" in proc.stderr or "python -O" in proc.stdout


def test_norm_sign_modulo_nine():
    from ecdlp_barriers.gross_stark_calibration import certify_calibration

    check = certify_calibration()
    assert check["derivative_masses"] == [6, 0]
    assert check["corrected_norm_mod_p2"] == 4
    assert check["analytic_unit_mod_p2"] == check["algebraic_unit_mod_p2"] == 7
    assert check["inverse_unit_mod_p2"] == 4


def test_exact_change_of_representative_and_seed_formula():
    from ecdlp_barriers.gross_stark_characters import certify_character, character

    p, D, prec = 7, 377, 7
    c = WeightDeformedEisensteinCocycle(p, prec)
    values = certify_character(c)["generators"]
    assert list(values.values()) == [1, 2, 4, 1, 4]
    t, u = fundamental_pell_unit(D)
    pairs = []
    field = QpQuad(p, D, c.M)
    for a, b, d in [(-188, 93, -11), (-46, 49, -11)]:
        g = (((t-b*u)//2, -d*u), (a*u, (t+b*u)//2))
        h = g
        while h[1][0] % (2*p):
            h = mat_mul(h, g)
        inv = pow(2*a, -1, field.M)
        pairs.append((h, (-b*inv % field.M, inv), c.derivative_sum_from_seed(h)))
    c.lift()
    local = QpQuad(p, D, prec)
    original, corrected = [], []
    for h, tau, seed in pairs:
        val, _, mass = c.integrate_unprojected_full(h, field, tau)
        assert mass == seed % local.M
        norm = pow(local.norm(val), -1, local.M)
        original.append(norm)
        corrected.append(norm*character(c, values, h, prec) % local.M)
    assert original[1] * pow(original[0], -1, p) % p == 4
    assert corrected[0] == corrected[1]


def test_character_ranks_and_integral_generators():
    data = json.loads((ROOT / "python/results/weight_deformed_gross_stark_audit.json").read_text())
    assert data["ranks"] == {"projected": 20, "norm": 28, "full": 48}
    assert data["sign_calibration"]["sign"] == 1
    entries = data["act3_all_16_unprojected_entries"]
    for entry in entries:
        sat = entry["saturation"]
        p, h = entry["p"], entry["h_plus"]
        assert sat["normalized_products_verified"] == len(sat["classes"]) == h
        assert entry["ranks"]["norm"] == sat["complementary_rank"]
        assert sp.Matrix(sat["basis_valuations"]).rank() == entry["ranks"]["norm"]
        assert entry["ranks"]["norm"] - entry["ranks"]["projected"] == entry["genus_units_count"]
        assert entry["corrected_norm_checks"] == {
            "seed_formula": h, "direct_residues": h, "inversion": h//2, "change_of_representative": 2,
        }
        for i, row in enumerate(sat["classes"]):
            e = row["exponents"]
            assert all(isinstance(n, int) for n in e)
            assert all(x + y == 0 for x, y in zip(e, sat["classes"][i-h//2]["exponents"], strict=True))
            product = math.prod(pow(x, n, p) for x, n in zip(sat["normalized_basis_parts_mod_p"], e, strict=True))
            assert row["normalized_match"] and product % p == row["analytic_part_mod_p"]
    quintic = next(e["saturation"] for e in entries if e["D"] == 817)
    assert quintic["basis_smith"] == [1, 1, 1]
    assert quintic["witness"]["fifth_power_w_exponents"] == [-2, 4, -1, 3]
    assert quintic["witness"]["genus_sign"] == -1
