"""Self-contained automated test suite for ecdlp_barriers."""
from __future__ import annotations

import unittest

from ecdlp_barriers.barriers import (
    verify_algebraic_closure_identities,
    verify_mellin_thermalization,
    verify_secp256k1_invariants,
    verify_two_isogeny_su2_collapse,
)
from ecdlp_barriers.blueprint_closures import (
    verify_object_i_closures,
    verify_object_ii_closures,
    verify_object_iii_closures,
)
from ecdlp_barriers.cross_trace import (
    run_mk_spectrum_census,
    verify_all_heegner_cross_traces,
)
from ecdlp_barriers.reciprocity import (
    j2_closed_form_eisenstein,
    run_e7_reciprocity_census,
    verify_modular_rigidity_i3,
)


class TestEcdlpBarriers(unittest.TestCase):
    def test_secp256k1_invariants(self):
        inv = verify_secp256k1_invariants()
        self.assertEqual(inv["p_bits"], 256)
        self.assertEqual(inv["p_minus_1_large_prime_bits"], 237)
        self.assertEqual(inv["E7_F5_order"], 6)
        self.assertEqual(inv["E7_F13_order"], 7)

    def test_two_isogeny_su2_collapse(self):
        res = verify_two_isogeny_su2_collapse(p=8467, n=8563)
        self.assertLessEqual(res["chi_y"]["max_over_sqrtp"], 2.02)
        self.assertGreater(res["chi_y_plus_1"]["max_over_sqrtp"], 2.35)

    def test_mellin_thermalization(self):
        res = verify_mellin_thermalization(p=8467, n=8563)
        m2, m4, m6 = res["mellin_even_moments_2_4_6"]
        self.assertAlmostEqual(m2, 1.0, places=2)
        self.assertGreater(m4, 5.0)
        self.assertLess(m4, 7.2)
        self.assertLess(abs(res["legendre_z_score"]), 3.0)

    def test_algebraic_closure_identities(self):
        res = verify_algebraic_closure_identities()
        self.assertEqual(res["adjunction_solutions"], [[3], [2, 2]])
        self.assertTrue(res["bezout_two_thirds_identity_exact"])
        self.assertTrue(res["eisenstein_identities_exact"])

    def test_universal_heegner_all_9_discriminants(self):
        rows = verify_all_heegner_cross_traces(dps=100, verbose=False)
        self.assertEqual(len(rows), 9)
        for row in rows:
            for key in ("Y", "U_psi3_over_y3", "Ustar_y3_over_psi3"):
                self.assertEqual(row["tests"][key]["integral"], 4)
                self.assertEqual(row["tests"][key]["congruence_ok"], 4)
                self.assertEqual(row["tests"][key]["padic_p4_ok"], 4)

    def test_mk_spectrum_and_exact_witnesses(self):
        res = run_mk_spectrum_census(targets=[31, 79, 139, 199, 829, 2089], verbose=False)
        self.assertEqual(res["total_p2_ok"], res["total_labels"])
        self.assertTrue(all(r["witnesses_4_exact"] for r in res["curves"]))

    def test_mod_p2_sublinear_blind_recovery(self):
        try:
            from ecdlp_barriers.sublinear_eval import run_sublinear_blind_benchmark
        except ImportError:
            self.skipTest("python-flint not installed")
        res = run_sublinear_blind_benchmark(full=False, verbose=False)
        self.assertEqual(res["total_blind_recoveries"], 42)
        self.assertEqual(len(res["crt"]), 4)

    def test_holomorphic_eisenstein_reciprocity_and_mod_p1_lifting(self):
        res = run_e7_reciprocity_census(
            targets=[31, 67, 139, 199],
            verify_pure_fp_targets=[31, 79],
            verbose=False,
        )
        self.assertEqual(res["total_p1_unique"], res["total_labels"])
        self.assertEqual(res["total_involution_exact"], res["total_labels"])
        self.assertEqual(res["pure_fp_exact"], res["pure_fp_total"])
        self.assertEqual(res["pure_fp_total"], 108)
        self.assertEqual(j2_closed_form_eisenstein((6, 1)), (-2, -1))

    def test_jplus_positive_vs_negative_branch_normalization(self):
        """Regression test verifying the positive-branch requirement a == 1 mod (1 - omega)
        on E_7(F_43) (n=31, alpha=6+omega): a=1 (aU=+U) gives D=0 mod 43 while
        a=125 == 1 mod alpha with 125 == -1 mod (1-omega) (aU=-U) gives D=34 = -D_+(-1, alpha) mod 43."""
        from ecdlp_barriers.arithmetic import ec_mul_proj_mod_M

        p, n = 43, 31
        G = next(
            (x0, pow((x0**3 + 7) % p, (p + 1) // 4, p))
            for x0 in range(1, p)
            if pow((x0**3 + 7) % p, (p - 1) // 2, p) == 1
        )

        def D_branch_mod_p(k_mod_n: int, eps_U: int) -> int:
            tot = 0
            for m in range(1, n):
                P = ec_mul_proj_mod_M(m, (G[0], G[1], 1), 0, 7, p)
                iz = pow(P[2], -1, p)
                x, y = (P[0] * iz) % p, (P[1] * iz) % p
                Q = ec_mul_proj_mod_M((k_mod_n * m) % n, (G[0], G[1], 1), 0, 7, p)
                izq = pow(Q[2], -1, p)
                xk, yk = (Q[0] * izq) % p, (Q[1] * izq) % p
                num = (63 * x * (yk - eps_U * y)) % p
                den = (xk * y * (56 - pow(x, 3, p))) % p
                tot = (tot + num * pow(den, -1, p)) % p
            return tot

        # a = 1: k = 1, aU = +U (eps_U = +1)
        self.assertEqual(D_branch_mod_p(1, +1), 0)
        # a = 125 = 1 + 4*31: k = 1, aU = -U (eps_U = -1) -> distinct branch value 34 mod 43
        self.assertEqual(D_branch_mod_p(1, -1), 34)
        # Branch parity identity: D_-(k, alpha) == -D_+(-k, alpha) mod p
        self.assertEqual(D_branch_mod_p(1, -1), (-D_branch_mod_p(n - 1, +1)) % p)
        # Closed form a = 2 (eps_U = -1) vs positive branch k = -2 (eps_U = +1) and k = +2 (eps_U = +1)
        self.assertEqual(D_branch_mod_p(2, +1), 0)
        self.assertEqual(D_branch_mod_p(2, -1), 23)
        self.assertEqual(D_branch_mod_p(n - 2, +1), (-23) % p)

    def test_modular_rigidity_i3_over_upper_half_plane(self):
        res = verify_modular_rigidity_i3()
        self.assertLess(res["max_diff"], 1e-8)
        self.assertEqual(res["values"]["(5,7)"], 0)
        self.assertEqual(res["values"]["(5,11)"], -1)
        self.assertEqual(res["values"]["(7,13)"], 1)

    def test_blueprint_object_i_closures(self):
        res = verify_object_i_closures()
        self.assertTrue(res["picard_fuchs_curve_invariance"])
        self.assertTrue(res["picard_fuchs_jet2_perfect_square"])
        self.assertEqual(res["cauchy_disp_rank_k1"], 2)
        self.assertEqual(res["cauchy_disp_rank_k_ne_1"], res["cauchy_dim"])
        self.assertGreater(res["kitaev_f1_pow"], 15.0)

    def test_blueprint_object_ii_closures(self):
        res = verify_object_ii_closures()
        self.assertEqual(res["singular_monoid_idempotent_rank"], 2)
        self.assertTrue(res["twist_E7_15_mod_127_hom_exact"])
        self.assertEqual(res["x0_27_tate_3iso_invariance"], "36/36")
        self.assertEqual(res["x0_27_z3_trace_invariance"], "36/36")
        self.assertEqual(res["berkovich_b1_all_places"], 0)

    def test_blueprint_object_iii_closures(self):
        res = verify_object_iii_closures()
        self.assertEqual(res["s3_e7_monomials"], 9)
        self.assertTrue(res["s3_z3_fixed_slice_exact"])
        self.assertGreater(res["parseval_pos_ctrl_AP_ratio"], 10.0)
        self.assertEqual(res["real_lifted_L5O_cells"], "64/64")
        self.assertGreater(res["wagner_pos_ctrl_Zp_amp"], 3.5)
        self.assertTrue(res["general_r_ksum_threshold_verified"])


if __name__ == "__main__":
    unittest.main()
