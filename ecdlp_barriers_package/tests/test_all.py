"""Self-contained automated test suite for ecdlp_barriers."""
from __future__ import annotations

import unittest

from ecdlp_barriers.barriers import (
    verify_algebraic_closure_identities,
    verify_mellin_thermalization,
    verify_secp256k1_invariants,
    verify_two_isogeny_su2_collapse,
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

    def test_modular_rigidity_i3_over_upper_half_plane(self):
        res = verify_modular_rigidity_i3()
        self.assertLess(res["max_diff"], 1e-8)
        self.assertEqual(res["values"]["(5,7)"], 0)
        self.assertEqual(res["values"]["(5,11)"], -1)
        self.assertEqual(res["values"]["(7,13)"], 1)


if __name__ == "__main__":
    unittest.main()
