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

    def test_unconditional_integrality_models_and_composite_moduli(self):
        """Verify 2-adic/3-adic good-reduction identities (Theorem 3.3) and exact
        Z[omega]-integrality + duplication-conjugation involution (Theorem 3.6)
        on rational c=5 and composite Eisenstein c=-5+3*omega (N=49)."""
        import sympy as sp
        import mpmath as mp

        # Exact algebraic verification of 2-adic and 3-adic good-reduction models
        u, x0, y0, r, xp, yp = sp.symbols("u x0 y0 r xp yp")
        e2 = sp.expand((2 * y0 + 1) ** 2 - ((u**2 * x0) ** 3 + 1)).subs(u**6, 4)
        self.assertEqual(sp.expand(e2 - 4 * (y0**2 + y0 - x0**3)), 0)
        e3 = sp.expand((r**3 * yp) ** 2 - ((r**2 * xp - 1) ** 3 + 1))
        diff3 = sp.expand(e3 - 3 * r**2 * (yp**2 - (xp**3 - r**2 * xp**2 + xp))).subs(r**6, 3 * r**2).subs(r**4, 3)
        self.assertEqual(sp.expand(diff3), 0)

        # Complex-analytic check on E_1: y^2 = x^3 + 1 for c = -5 + 3*omega (N=49, composite!)
        mp.mp.dps = 25
        tau = mp.mpc(-0.5, mp.sqrt(3) / 2)
        q = mp.exp(1j * mp.pi * tau)
        t2, t3, t4 = mp.jtheta(2, 0, q), mp.jtheta(3, 0, q), mp.jtheta(4, 0, q)
        e1 = (mp.pi**2 / 3) * (t3**4 + t4**4)
        e2v = (mp.pi**2 / 3) * (t2**4 - t4**4)
        e3v = -(mp.pi**2 / 3) * (t2**4 + t3**4)
        s = (mp.re(4 * e1 * e2v * e3v) / 4) ** (mp.mpf(1) / 6) * mp.exp(1j * mp.pi / 6)
        eta1 = -(mp.pi**2 / 3) * (mp.jtheta(1, 0, q, derivative=3) / mp.jtheta(1, 0, q, derivative=1))

        def xy_of(u_val):
            z = mp.pi * u_val
            th1 = mp.jtheta(1, z, q)
            r1 = mp.jtheta(1, z, q, derivative=1) / th1
            r2 = mp.jtheta(1, z, q, derivative=2) / th1
            r3 = mp.jtheta(1, z, q, derivative=3) / th1
            xv = (-eta1 - mp.pi**2 * (r2 - r1**2)) / s**2
            yv = (-mp.pi**3 * (r3 - 3 * r1 * r2 + 2 * r1**3)) / (2 * s**3)
            return xv, yv

        c = -5 + 3 * tau  # pi_7^2, N(c) = 49, delta_c = tau^2
        Nc = 49
        dc = tau**2
        pts, seen = [], set()
        for m in range(-10, 11):
            for n_i in range(-10, 11):
                u0 = (m + n_i * tau) / c
                br = mp.im(u0) / mp.im(tau)
                ar = mp.re(u0) - br * mp.re(tau)
                am = ar - mp.floor(ar + mp.mpf("1e-12"))
                bm = br - mp.floor(br + mp.mpf("1e-12"))
                key = (int(mp.nint(am * Nc)), int(mp.nint(bm * Nc)))
                if key not in seen:
                    seen.add(key)
                    if key != (0, 0):
                        pts.append(am + bm * tau)
        self.assertEqual(len(pts), 48)

        def J_plus_c(k_val):
            tot = mp.mpc(0)
            for u0 in pts:
                x, y = xy_of(u0)
                xk, yk = xy_of(k_val * u0)
                tot += 9 * x * (yk - y) / (xk * y * (8 - x**3))
            return tot / (3 * mp.sqrt(-3) * c)

        # Check integrality & involution at k = 3 and 2 * 3^-1 mod 49 = 17
        J3 = J_plus_c(3)
        J17 = J_plus_c(17)
        # Verify J3 in Z[omega]
        v3 = mp.im(J3) / (mp.sqrt(3) / 2)
        u3 = mp.re(J3) + 0.5 * v3
        self.assertLess(abs(u3 - mp.nint(u3)), 1e-18)
        self.assertLess(abs(v3 - mp.nint(v3)), 1e-18)
        # Verify exact duplication-conjugation involution J_+(17, c) == delta_c * conj(J_+(3, c))
        self.assertLess(abs(J17 - dc * mp.conj(J3)), 1e-18)

    def test_finite_fourier_self_duality_and_three_term_formula(self):
        """Verify Lemma 3.5 (finite Fourier self-duality of Z and 1/f on ker[c] and ker[theta*c])
        and Theorem 3.6's exact three-term K_Z decomposition on c = 6 + omega (N = 31)."""
        import mpmath as mp

        mp.mp.dps = 25
        tau = mp.mpc(-0.5, mp.sqrt(3) / 2)
        theta = 1 - tau
        thetab = 1 - mp.conj(tau)
        q = mp.exp(1j * mp.pi * tau)
        t2, t3, t4 = mp.jtheta(2, 0, q), mp.jtheta(3, 0, q), mp.jtheta(4, 0, q)
        e1 = (mp.pi**2 / 3) * (t3**4 + t4**4)
        e2v = (mp.pi**2 / 3) * (t2**4 - t4**4)
        e3v = -(mp.pi**2 / 3) * (t2**4 + t3**4)
        s = (mp.re(4 * e1 * e2v * e3v) / 4) ** (mp.mpf(1) / 6) * mp.exp(1j * mp.pi / 6)
        eta1 = -(mp.pi**2 / 3) * (mp.jtheta(1, 0, q, derivative=3) / mp.jtheta(1, 0, q, derivative=1))

        def wp_Z(u_val):
            z = mp.pi * u_val
            th1 = mp.jtheta(1, z, q)
            r1 = mp.jtheta(1, z, q, derivative=1) / th1
            r2 = mp.jtheta(1, z, q, derivative=2) / th1
            r3 = mp.jtheta(1, z, q, derivative=3) / th1
            xv = (-eta1 - mp.pi**2 * (r2 - r1**2)) / s**2
            yv = (-mp.pi**3 * (r3 - 3 * r1 * r2 + 2 * r1**3)) / (2 * s**3)
            Zv = (mp.pi * r1 + mp.pi * (u_val - mp.conj(u_val)) / mp.im(tau)) / s
            return xv, yv, Zv

        c = 6 + tau  # N = 31, delta_c = tau
        Nc = 31
        dc = tau
        pts = [mp.mpc(m) / c for m in range(1, Nc)]
        data = [(u0, *wp_Z(u0)) for u0 in pts]

        # Lemma 3.4: Z_hat(Q) = c * Z(Q) and (1/f)_hat(Q) = delta_c * c / f(Q/2)
        v = mp.conj(pts[0])
        vh = 16 * v  # 2 * 16 == 1 mod 31
        psi = [mp.exp(2 * mp.pi * 1j * mp.im(c * u0 * mp.conj(v)) / mp.im(tau)) for u0, *_ in data]
        Z_hat = sum(Z * p for (_, _, _, Z), p in zip(data, psi))
        invf_hat = sum((x / y) * p for (_, x, y, _), p in zip(data, psi))
        _, _, Zq = wp_Z(v)
        xh, yh, _ = wp_Z(vh)
        self.assertLess(abs(Z_hat - c * Zq), 1e-18)
        self.assertLess(abs(invf_hat - dc * c * (xh / yh)), 1e-18)

        # Theorem 3.5 Step 2: Three-term K_Z decomposition at k = 3
        tc = theta * c  # norm 93
        pts_tc, seen = [], set()
        for m in range(-12, 13):
            for n_i in range(-12, 13):
                u0 = (m + n_i * tau) / tc
                br = mp.im(u0) / mp.im(tau)
                ar = mp.re(u0) - br * mp.re(tau)
                am = ar - mp.floor(ar + mp.mpf("1e-12"))
                bm = br - mp.floor(br + mp.mpf("1e-12"))
                key = (int(mp.nint(am * 93)), int(mp.nint(bm * 93)))
                if key not in seen:
                    seen.add(key)
                    if key != (0, 0):
                        pts_tc.append(am + bm * tau)
        self.assertEqual(len(pts_tc), 92)

        def invf_s(u0):
            x, y, _ = wp_Z(u0)
            return mp.mpc(0) if abs(x) < 1e-18 else x / y

        k = 3
        a_plus = k + c  # 3 + (6+tau) = 9+tau == 1 mod theta!
        D_dir = sum(9 * x * (wp_Z(k * u0)[1] - y) / (wp_Z(k * u0)[0] * y * (8 - x**3)) for u0, x, y, _ in data)
        KZ_k = sum(wp_Z(k * u0)[2] * (x / y) for u0, x, y, _ in data)
        KZ_thk = sum(wp_Z(theta * k * u0)[2] * (x / y) for u0, x, y, _ in data)
        KZ_p = sum(wp_Z(a_plus * u0)[2] * invf_s(u0) for u0 in pts_tc)
        D_3term = -mp.mpf(3) / 2 * KZ_k + (3 * theta / 4) * KZ_thk + mp.mpf(3) / 4 * KZ_p
        self.assertLess(abs(D_dir - D_3term), 1e-18)


if __name__ == "__main__":
    unittest.main()
