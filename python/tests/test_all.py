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

    def test_unconditional_fourier_peaks_and_real_projection(self):
        """Verify Theorem 5.2 (cubic-character shift identity for Phi_Q(+-U_1) and
        12-peak Chowla-Selberg convergence + real projection Re(delta_alpha^-1 J_+)),
        Theorem 5.3 (zero mean), and Corollary 5.5 (zero-calibration blind Kitaev recovery)
        on E_7(F_823) (n = 829, alpha = 13 + 33*omega)."""
        import math
        import random
        import mpmath as mp
        import numpy as np

        # 1. High-precision check of (1/alpha) Phi_Q(+-U_1) == chi_{+-mu0}(Q) * H_{+-eps}(Q) == omega^{-+(u mod theta)} Psi_{+-eps}(Q)
        mp.mp.dps = 22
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
        B = 2 * mp.pi / (mp.sqrt(3) * abs(s) ** 2)
        u_U1 = -theta / 3
        U1 = u_U1 * s

        def Z_u(u_val):
            z = mp.pi * u_val
            r1 = mp.jtheta(1, z, q, derivative=1) / mp.jtheta(1, z, q)
            return (mp.pi * r1 + mp.pi * (u_val - mp.conj(u_val)) / mp.im(tau)) / s

        def sigma_E1(z_val):
            u = z_val / s
            return s * (mp.exp(eta1 * u * u / 2) * mp.jtheta(1, mp.pi * u, q) / (mp.pi * mp.jtheta(1, 0, q, derivative=1)))

        al = 6 + tau
        al_bar = mp.conj(al)
        mu0 = -(al - 1) / thetab
        lam0 = mu0 * s
        u = 1 + tau  # u mod theta = 2
        Q = (u / al_bar) * s
        phi_p = sum(
            Z_u(u_U1 + mp.mpc(m) / al)
            * mp.exp(B * (al * (mp.mpc(m) / al * s) * mp.conj(Q) - al_bar * mp.conj(mp.mpc(m) / al * s) * Q))
            for m in range(31)
        )
        chi_p = mp.exp(B * (mp.conj(lam0) * Q - lam0 * mp.conj(Q)))
        H_p = (sigma_E1(Q + U1) / (sigma_E1(U1) * sigma_E1(Q))) * mp.exp(-U1 * B * mp.conj(Q))
        Psi_p = (sigma_E1(Q + U1) / (sigma_E1(U1) * sigma_E1(Q))) * mp.exp(-U1 * B * Q)
        self.assertLess(abs(phi_p / al - chi_p * H_p), 1e-18)
        self.assertLess(abs(phi_p / al - (tau ** (-2)) * Psi_p), 1e-18)

        # 1b. Numerical finite-difference check at z0 = 0.25 + 0.31j of the PDE Delta H_+(z) = -4*B*U1 * M'_+(z) * exp(-B*U1*conj(z)) used in multiplicative smooth excision
        def M_plus_fn(z_val):
            return sigma_E1(z_val + U1) / (sigma_E1(U1) * sigma_E1(z_val))

        def H_plus_fn(z_val):
            return M_plus_fn(z_val) * mp.exp(-B * U1 * mp.conj(z_val))

        z0 = mp.mpc(0.25, 0.31)
        h_fd = mp.mpf("1e-6")
        lap_H = (H_plus_fn(z0 + h_fd) + H_plus_fn(z0 - h_fd) + H_plus_fn(z0 + 1j * h_fd) + H_plus_fn(z0 - 1j * h_fd) - 4 * H_plus_fn(z0)) / (h_fd ** 2)
        Mp_prime = (M_plus_fn(z0 + h_fd) - M_plus_fn(z0 - h_fd)) / (2 * h_fd)
        self.assertLess(abs(lap_H - (-4 * B * U1 * Mp_prime * mp.exp(-B * U1 * mp.conj(z0)))), 1e-8)

        # 2. Exact DFT peak, real projection & blind zero-calibration Kitaev on E_7(F_823), n=829, alpha=13+33*omega
        p, n, a, b = 823, 829, 13, 33
        w = complex(-0.5, math.sqrt(3.0) / 2.0)
        s_abs = math.gamma(1.0 / 3.0) ** 3 / (2.0 ** (4.0 / 3.0) * math.pi)
        s2 = s_abs**2
        da = w**2  # 13+33w == 1+w == w^2 mod 2

        G = next(
            (x0, pow((x0**3 + 7) % p, (p + 1) // 4, p))
            for x0 in range(1, p)
            if pow((x0**3 + 7) % p, (p - 1) // 2, p) == 1
        )
        xs, ys = [0] * n, [0] * n
        xs[1], ys[1] = G
        cx, cy = G
        for m in range(2, n):
            lam = (3 * cx * cx * pow(2 * cy, -1, p)) % p if cx == G[0] else ((cy - G[1]) * pow(cx - G[0], -1, p)) % p
            nx = (lam * lam - cx - G[0]) % p
            ny = (lam * (G[0] - nx) - G[1]) % p
            xs[m], ys[m] = nx, ny
            cx, cy = nx, ny
        inv_x = [0] + [pow(xs[m], -1, p) for m in range(1, n)]
        f_val = [0] + [(ys[m] * inv_x[m]) % p for m in range(1, n)]
        c1 = [0] + [(63 * xs[m] * pow((ys[m] * (56 - pow(xs[m], 3, p))) % p, -1, p)) % p for m in range(1, n)]
        c2 = [0] + [(-c1[m] * ys[m]) % p for m in range(1, n)]
        D_m2 = sum((c1[m] * f_val[((n - 2) * m) % n] + c2[m] * inv_x[((n - 2) * m) % n]) for m in range(1, n)) % p
        w_pi = (-(a + 1) * pow(b, -1, p)) % p
        # eps_al for 13+33w: 13+33=46==1 mod 3, 13==1, 33==1 mod 2 => eps_al = w^2 = -1-w!
        eps_c = w**2
        Jm2_c = (eps_c ** (-2)) * ((a + b * w) - eps_c) / (2.0 * 1j * math.sqrt(3.0))
        v0 = round(Jm2_c.imag / (math.sqrt(3.0) / 2.0))
        u0 = round(Jm2_c.real + 0.5 * v0)
        inv_scale, pi_c = None, (a + 1) + b * w
        for ww in (w_pi, (w_pi * w_pi) % p):
            sq3 = (2 * ww + 1) % p
            al_p = (a + b * ww) % p
            if (3 * sq3 * al_p * (u0 + v0 * ww)) % p == D_m2:
                inv_scale = pow((3 * sq3 * al_p) % p, -1, p)
                if ww != w_pi:
                    pi_c = (a + 1) + b * (w**2)
                break
        self.assertIsNotNone(inv_scale)
        J = np.zeros(n, dtype=np.complex128)
        for k in range(1, n):
            Dk = sum((c1[m] * f_val[(k * m) % n] + c2[m] * inv_x[(k * m) % n]) for m in range(1, n)) % p
            jkp = (Dk * inv_scale) % p
            qc = jkp / pi_c
            qv = round(qc.imag / (math.sqrt(3.0) / 2.0))
            qu = round(qc.real + 0.5 * qv)
            best = min(
                (jkp - ((qu + du) + (qv + dv) * w) * pi_c for du in (-1, 0, 1) for dv in (-1, 0, 1)),
                key=abs,
            )
            J[k] = best

        # Zero mean (Theorem 5.3)
        self.assertLess(abs(np.mean(J)), 1e-10)
        # Proved Chowla-Selberg peaks & real projection (Theorem 5.2)
        r0 = (b * pow(2, -1, n)) % n
        f1 = ((a - 2 * b) * pow(6, -1, n)) % n
        dft = np.fft.fft(J)
        self.assertLess(abs(dft[r0] / n - 2j * da / (math.sqrt(3.0) * s2)), 0.04)
        self.assertLess(abs(dft[f1] / n - (-da / s2)), 0.03)
        psi_R = (J * np.conj(da)).real
        dft_R = np.fft.fft(psi_R)
        self.assertLess(abs(dft_R[r0] / n - 2j / (math.sqrt(3.0) * s2)), 0.03)

        # 5/5 blind zero-calibration Kitaev recoveries using ONLY proved r0 & phase pi/2 (Corollary 5.5)
        rng = random.Random(2026)
        L = (n - 1).bit_length()
        K_s, T_b = 48, 11
        r_tab = np.array([rng.randrange(n) for _ in range(K_s * T_b)], dtype=np.int64)
        rp_tab = np.array([rng.randrange(n) for _ in range(K_s * T_b)], dtype=np.int64)
        tw = np.exp((-2j * np.pi * ((r0 * r_tab) % n)) / n)
        for _ in range(5):
            k_true = rng.randrange(1, n)
            phis = []
            for j in range(L):
                sj = (pow(2, j, n) * k_true) % n
                W = ((psi_R[(sj + r_tab) % n] - psi_R[(sj + rp_tab) % n]) * tw).reshape(T_b, K_s)
                ms = W.mean(axis=1)
                est = complex(float(np.median(ms.real)), float(np.median(ms.imag))) / 1j
                phis.append((math.atan2(est.imag, est.real) / (2.0 * math.pi)) % 1.0)
            pt = phis[L - 1]
            for j in range(L - 2, -1, -1):
                c0, c1p, h = 0.5 * pt, (0.5 * pt + 0.5) % 1.0, phis[j]
                pt = c0 if min((c0 - h) % 1.0, (h - c0) % 1.0) <= min((c1p - h) % 1.0, (h - c1p) % 1.0) else c1p
            k_rec = (int(round(n * pt)) % n * pow(r0, -1, n)) % n
            self.assertEqual(k_rec, k_true)

    def test_even_and_diagonal_quasi_periodicity_laws(self):
        """Verify Theorem 3.7(1) (Even Quasi-Periodicity) and Theorem 3.7(2) (Diagonal
        Quasi-Periodicity, both theta nmid r and theta | r, even and odd r) directly against
        the complex elliptic definition on E_1: y^2 = x^3 + 1."""
        import cmath
        import math
        from ecdlp_barriers.arithmetic import eisenstein_mul, eisenstein_norm
        from ecdlp_barriers.reciprocity import (
            _OMEGA,
            _OMEGA2,
            _THETA,
            _TWO_THETA,
            _chi2_lift,
            _eps_mod_2theta,
            _ez_add,
            _ez_conj,
            _ez_sub,
            eval_j_neg3_euclidean,
        )

        tau = complex(0.5, math.sqrt(3.0) / 2.0)
        q_nom = cmath.exp(1j * math.pi * tau)
        w_c = tau - 1.0
        U1 = (1.0 + tau) / 3.0

        def red(z):
            y = z.imag / tau.imag
            x = z.real - y * tau.real
            x -= math.floor(x + 1e-11)
            y -= math.floor(y + 1e-11)
            return x + y * tau

        def fU(z):
            z = red(z)
            def L(t):
                s = 0j
                ds = 0j
                for n_i in range(10):
                    cc = ((-1) ** n_i) * (q_nom ** (n_i * (n_i + 1)))
                    k = (2 * n_i + 1) * math.pi
                    s += cc * cmath.sin(k * t)
                    ds += cc * k * cmath.cos(k * t)
                return ds / s
            return 0.5 * (L(z + U1) + L(z - U1)) - L(z)

        def to_c(x):
            return x[0] + x[1] * w_c

        def J_analytic(a, c):
            nc = eisenstein_norm(c)
            cc = to_c(c)
            ac = to_c(a)
            pts, seen = [], set()
            bnd = math.isqrt(nc) + 4
            for m in range(-bnd, bnd + 1):
                for n_i in range(-bnd, bnd + 1):
                    z = red((m + n_i * tau) / cc)
                    key = (round(z.real * 1e7), round(z.imag * 1e7))
                    if key not in seen:
                        seen.add(key)
                        pts.append(z)
            aU = ac * U1
            s = sum(
                fU(ac * P) / fU(P) - 0.5 * fU(ac * P + aU) / fU(P + U1) - 0.5 * fU(ac * P - aU) / fU(P - U1)
                for P in pts
                if abs(P) > 1e-9
            )
            return s / (3.0 * 1j * math.sqrt(3.0) * cc)

        # 1. Even Quasi-Periodicity: J(a, c + a*theta*q) = J(a, c) - eps_c^-2 * omega^2 * q
        for a, c, q in [((2, 0), (6, 1), (1, 0)), ((4, 0), (5, 0), (0, 1)), ((2, 4), (5, 2), (1, -1))]:
            if (a[0] + a[1]) % 3 == 0:
                continue
            c2 = _ez_add(c, eisenstein_mul(eisenstein_mul(a, _THETA), q))
            J1 = J_analytic(a, c)
            J2 = J_analytic(a, c2)
            ec = _eps_mod_2theta(c)
            ec2_inv = _ez_conj(eisenstein_mul(ec, ec))
            pred_diff = eisenstein_mul(eisenstein_mul((-ec2_inv[0], -ec2_inv[1]), _OMEGA2), q)
            self.assertLess(abs((J2 - J1) - to_c(pred_diff)), 1e-11)
            je1, _, _ = eval_j_neg3_euclidean(a, c, verify_shrinkage=True)
            je2, _, _ = eval_j_neg3_euclidean(a, c2, verify_shrinkage=True)
            self.assertLess(abs(to_c(je1) - J1), 1e-11)
            self.assertEqual(_ez_sub(je2, je1), pred_diff)

        # 2. Diagonal Quasi-Periodicity: J(eta*(c + 2*theta*r*q) + r, c + 2*theta*r*q) = J(eta*c + r, c) - omega*chi2(r)*conj(q)
        diag_cases = [
            ((6, 1), (-1, 0), (1, 1), (1, 0)),   # r=-1 (odd, th nmid r)
            ((6, 1), (2, 0), (1, 1), (0, 1)),    # r=2 (even, th nmid r -> 0 slope)
            ((6, 1), (1, -1), (1, 0), (1, 0)),   # r=theta (odd, th | r -> double pole!)
            ((6, 1), (2, -2), (1, 0), (1, 1)),   # r=2*theta (even, th | r -> 0 slope)
        ]
        for c, r, eta, q in diag_cases:
            a1 = _ez_add(eisenstein_mul(eta, c), r)
            c2 = _ez_add(c, eisenstein_mul(eisenstein_mul(_TWO_THETA, r), q))
            a2 = _ez_add(eisenstein_mul(eta, c2), r)
            J1 = J_analytic(a1, c)
            J2 = J_analytic(a2, c2)
            ur = _chi2_lift(r)
            pred_diff = (0, 0) if ur == (0, 0) else eisenstein_mul(eisenstein_mul((0, -1), ur), _ez_conj(q))
            self.assertLess(abs((J2 - J1) - to_c(pred_diff)), 1e-10)
            je1, _, _ = eval_j_neg3_euclidean(a1, c, verify_shrinkage=True)
            je2, _, _ = eval_j_neg3_euclidean(a2, c2, verify_shrinkage=True)
            self.assertEqual(_ez_sub(je2, je1), pred_diff)

    def test_ologn_euclidean_algorithm_and_secp256k1_256bit(self):
        """Verify Theorem 3.8 (provably O(log N(c)) Eisenstein-Euclidean algorithm with
        strict 19/25 shrinkage) on n=829 and 256-bit secp256k1 (random + adversarial keys
        + exact Theorem 3.6 involution cross-check at 256-bit scale)."""
        import random
        from ecdlp_barriers.arithmetic import eisenstein_mul, eisenstein_norm
        from ecdlp_barriers.reciprocity import (
            _EISENSTEIN_UNITS,
            _ez_conj,
            eisenstein_gcd,
            eval_j_plus_euclidean,
            j2_closed_form_eisenstein,
        )

        # 1. All 828 labels of n=829: max_steps <= 10 and exact involution + extremum
        c829 = (13, 33)
        dc829 = (-1, -1)  # 13+33w == 1+w == w^2 mod 2
        j2_829 = eisenstein_norm(j2_closed_form_eisenstein(c829))
        max_steps = 0
        for k in range(1, 829):
            J, steps, _ = eval_j_plus_euclidean(k, c829, verify_shrinkage=True)
            max_steps = max(max_steps, steps)
            self.assertLessEqual(eisenstein_norm(J), j2_829)
            J_dual, _, _ = eval_j_plus_euclidean((2 * pow(k, -1, 829)) % 829, c829, verify_shrinkage=True)
            self.assertEqual(eisenstein_mul(dc829, _ez_conj(J_dual)), J)
        self.assertLessEqual(max_steps, 10)

        # 2. 256-bit secp256k1 exact evaluation, involution, and extremality check
        n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
        lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
        alpha = eisenstein_gcd((n_secp, 0), (lam, -1))
        self.assertEqual(eisenstein_norm(alpha), n_secp)
        exact_max = eisenstein_norm(j2_closed_form_eisenstein(alpha))

        J_m1, s_m1, _ = eval_j_plus_euclidean(n_secp - 1, alpha, verify_shrinkage=True)
        J_m2, s_m2, _ = eval_j_plus_euclidean(n_secp - 2, alpha, verify_shrinkage=True)
        self.assertEqual(eisenstein_norm(J_m1), exact_max)
        self.assertEqual(eisenstein_norm(J_m2), exact_max)
        self.assertLessEqual(max(s_m1, s_m2), 5)
        delta_secp = next(u for u in _EISENSTEIN_UNITS if eisenstein_mul(u, _ez_conj(J_m2)) == J_m1)

        rng = random.Random(2026)
        for _ in range(25):
            k = rng.randrange(1, n_secp)
            J, s, _ = eval_j_plus_euclidean(k, alpha, verify_shrinkage=True)
            self.assertLessEqual(s, 256)
            self.assertLessEqual(eisenstein_norm(J), exact_max)
            k_dual = (2 * pow(k, -1, n_secp)) % n_secp
            J_dual, _, _ = eval_j_plus_euclidean(k_dual, alpha, verify_shrinkage=True)
            self.assertEqual(eisenstein_mul(delta_secp, _ez_conj(J_dual)), J)

        # Adversarial half-lattice key k = -2^-1 (would stall naive Euclid!)
        inv2 = (n_secp + 1) // 2
        J_half, s_half, _ = eval_j_plus_euclidean(n_secp - inv2, alpha, verify_shrinkage=True)
        self.assertEqual(J_half, (0, 0))
        self.assertLessEqual(s_half, 5)

    def test_global_extremality_and_uniqueness_small_moduli(self):
        """Verify Theorem 3.9 (Global Extremality & Strict Uniqueness above N(c)=19)
        exhaustively across all canonical Eisenstein moduli with 1 < N(c) <= 100."""
        import math
        from ecdlp_barriers.arithmetic import eisenstein_mul, eisenstein_norm
        from ecdlp_barriers.reciprocity import (
            _eps_mod_2theta,
            _ez_add,
            _ez_is_even,
            _ez_sub,
            eisenstein_gcd,
            eval_j_neg3_euclidean,
            j2_closed_form_eisenstein,
        )

        def egcd(a, b):
            if b == 0:
                return a, 1, 0
            g, x1, y1 = egcd(b, a % b)
            return g, y1, x1 - (a // b) * y1

        tie_norms = set()
        moduli_checked = 0
        for x in range(-12, 13):
            for y in range(-12, 13):
                c = (x, y)
                nc = eisenstein_norm(c)
                if not (1 < nc <= 100 and not _ez_is_even(c) and (x + y) % 3 != 0 and _eps_mod_2theta(c) == (1, 0)):
                    continue
                moduli_checked += 1
                exact_max = eisenstein_norm(j2_closed_form_eisenstein(c))
                g2, u2, v2 = egcd(c[1], c[0] - c[1])
                if g2 < 0:
                    g2, u2, v2 = -g2, -u2, -v2
                d = nc // g2
                s_x = u2 * c[0] - v2 * c[1]
                ext_set = set()
                for u in ((1, 0), (0, 1), (-1, -1)):
                    for mult in ((-1, 0), (-2, 0)):
                        val = eisenstein_mul(mult, u)
                        qy, ry = divmod(val[1], g2)
                        rx = (val[0] - qy * s_x) % d
                        ext_set.add((rx, ry))
                for rx in range(d):
                    for ry in range(g2):
                        r = (rx, ry)
                        if eisenstein_norm(eisenstein_gcd(r, c)) != 1:
                            continue
                        rm3 = (rx + ry) % 3
                        a = r if rm3 == 1 else (_ez_add(r, c) if rm3 == 0 else _ez_sub(r, c))
                        J, _, _ = eval_j_neg3_euclidean(a, c, verify_shrinkage=True)
                        nj = eisenstein_norm(J)
                        self.assertLessEqual(nj, exact_max)
                        if nj == exact_max and r not in ext_set:
                            tie_norms.add(nc)
        self.assertGreaterEqual(moduli_checked, 20)
        self.assertEqual(tie_norms, {19})

    def test_lucky_2d_eisenstein_rational_ratio_shortcut(self):
        """Verify the mu_6-invariant x(P)^3 2D Eisenstein rational-ratio shortcut solver
        recovers full-entropy-looking keys k == u/v (mod alpha) on a synthetic 28-bit
        E_7(F_p) curve in O(B) << O(sqrt(n)) group operations."""
        import math
        import random
        import sympy as sp
        from ecdlp_barriers.arithmetic import ec_mul_fp, eisenstein_mul, eisenstein_norm
        from ecdlp_barriers.reciprocity import (
            _EISENSTEIN_UNITS,
            eisenstein_gcd,
            solve_eisenstein_rational_ratio_2d,
        )

        # Synthetic 28-bit prime-order E_7(F_p): p = 268435987, n = 268414693
        p = 268435987
        n = 268414693
        self.assertTrue(sp.isprime(p) and sp.isprime(n))
        G = next(
            (x, pow((x**3 + 7) % p, (p + 1) // 4, p))
            for x in range(1, 50)
            if pow((x**3 + 7) % p, (p - 1) // 2, p) == 1
        )
        self.assertIsNone(ec_mul_fp(n, G, 0, p))
        g = 2
        while pow(g, (p - 1) // 3, p) == 1:
            g += 1
        beta = pow(g, (p - 1) // 3, p)
        psiG = ((beta * G[0]) % p, G[1])
        g2 = 2
        while pow(g2, (n - 1) // 3, n) == 1:
            g2 += 1
        l1 = pow(g2, (n - 1) // 3, n)
        lam = l1 if ec_mul_fp(l1, G, 0, p) == psiG else (n - 1 - l1) % n
        self.assertEqual(ec_mul_fp(lam, G, 0, p), psiG)

        B = 256
        max_a = math.isqrt(B)
        sector_u = [
            (a + b, b)
            for b in range(0, max_a + 1)
            for a in range(1, max_a + 1)
            if a * a + a * b + b * b <= B
        ]
        rng = random.Random(2026)
        for _ in range(10):
            while True:
                u = rng.choice(sector_u)
                v = rng.choice(sector_u)
                u_full = eisenstein_mul(rng.choice(_EISENSTEIN_UNITS), u)
                if eisenstein_norm(eisenstein_gcd(u_full, v)) == 1 and eisenstein_norm(v) > 1:
                    break
            k_true = ((u_full[0] + u_full[1] * lam) * pow(v[0] + v[1] * lam, -1, n)) % n
            R = ec_mul_fp(k_true, G, 0, p)
            k_rec, build_ops, lookup_ops = solve_eisenstein_rational_ratio_2d(R, G, p, n, beta, lam, B)
            self.assertEqual(k_rec, k_true)
            self.assertLess(build_ops + lookup_ops, 400)  # vs ~8380 for mu_6-Pollard rho!

    def test_paired_half_kernel_normalization_and_norm19_ties(self):
        """Regression test for v2.4.1 review findings:
        1. Paired H* = ker[c]*/{+-1} pure-F_p formulas require prefactors 42/(sqrt(-3)*c) and
           -21/(2*sqrt(-3)*c) (NOT 21 and -21/4), matching J_+(-1, 5) = sqrt(-3) and all 30/30
           labels on E_7(F_43) (n = 31);
        2. Unique exceptional norm N(c) = 19 is realized by the two conjugate nonassociate
           primary moduli c = 3 - 2*omega and c = 5 + 2*omega, each with 6 non-extremizer ties;
        3. Theorem 3.9 corrected iteration bound floor(log_{25/19}(N(c))) + 1 <= 2.53 log2 N(c) + 1."""
        import math
        from ecdlp_barriers.arithmetic import ec_add_fp, eisenstein_mul, eisenstein_norm
        from ecdlp_barriers.reciprocity import (
            _eps_mod_2theta,
            _ez_add,
            _ez_sub,
            eisenstein_gcd,
            eval_j_neg3_euclidean,
            eval_j_plus_euclidean,
            j2_closed_form_eisenstein,
        )

        # 1a. Exact check J_+(-1, 5) = sqrt(-3) = (1, 2) (since D(11, 5) = 45 => D(-11, 5) = -45)
        J_m1_5, _, _ = eval_j_plus_euclidean(-1, (5, 0), verify_shrinkage=True)
        self.assertEqual(J_m1_5, (1, 2))  # 1 + 2*omega = sqrt(-3)

        # 1b. Paired H* formulas with prefactors 42 and -21/2 on E_7(F_43), n = 31, alpha = 6 + omega
        p, n, al = 43, 31, (6, 1)
        pi_c = (7, 1)
        G = next(
            (x0, pow((x0**3 + 7) % p, (p + 1) // 4, p))
            for x0 in range(1, p)
            if pow((x0**3 + 7) % p, (p - 1) // 2, p) == 1
        )
        pts = [None] * n
        cur = G
        for m in range(1, n):
            pts[m] = cur
            cur = ec_add_fp(cur, G, 0, p)

        # Pick embedding w_p of omega mod p matching pi_c = 7 + omega = 0 mod 43
        w_p = (-pi_c[0] * pow(pi_c[1], -1, p)) % p
        sq3_p = (1 + 2 * w_p) % p
        al_p = (al[0] + al[1] * w_p) % p
        # Verify sign alignment of w_p via J_+(-2, al)
        Jm2, _, _ = eval_j_plus_euclidean(n - 2, al)
        inv_2 = pow(2, -1, p)
        # Paired H* representatives: m = 1 .. (n-1)//2
        half = (n - 1) // 2
        for w_cand in (w_p, (-1 - w_p) % p):
            s3_c = (1 + 2 * w_cand) % p
            al_c = (al[0] + al[1] * w_cand) % p
            s_half = sum(
                (42 * pts[m][0] * (pts[((n - 2) * m) % n][1] - pts[m][1]))
                * pow((pts[((n - 2) * m) % n][0] * pts[m][1] * (56 - pow(pts[m][0], 3, p))) % p, -1, p)
                for m in range(1, half + 1)
            ) % p
            lhs = (s_half * pow((s3_c * al_c) % p, -1, p)) % p
            rhs = (Jm2[0] + Jm2[1] * w_cand) % p
            if lhs == rhs:
                w_p, sq3_p, al_p = w_cand, s3_c, al_c
                break
        for k in range(1, n):
            J_true, _, _ = eval_j_plus_euclidean(k, al, verify_shrinkage=True)
            J_mod_p = (J_true[0] + J_true[1] * w_p) % p
            # Formula 1 (paired H* with prefactor 42)
            sum1 = sum(
                (42 * pts[m][0] * (pts[(k * m) % n][1] - pts[m][1]))
                * pow((pts[(k * m) % n][0] * pts[m][1] * (56 - pow(pts[m][0], 3, p))) % p, -1, p)
                for m in range(1, half + 1)
            ) % p
            val1 = (sum1 * pow((sq3_p * al_p) % p, -1, p)) % p
            # Formula 2 (paired H* with x(2P) and prefactor -21/2)
            sum2 = sum(
                (-21 * inv_2 * pts[m][0] * pts[m][0] * (pts[(k * m) % n][1] - pts[m][1]))
                * pow((pts[(k * m) % n][0] * pow(pts[m][1], 3, p) * pts[(2 * m) % n][0]) % p, -1, p)
                for m in range(1, half + 1)
            ) % p
            val2 = (sum2 * pow((sq3_p * al_p) % p, -1, p)) % p
            self.assertEqual(val1, J_mod_p)
            self.assertEqual(val2, J_mod_p)

        # 2. Both conjugate nonassociate primary moduli of norm 19 have exactly 6 non-extremizer ties each
        for c19 in ((3, -2), (5, 2)):
            self.assertEqual(eisenstein_norm(c19), 19)
            self.assertEqual(_eps_mod_2theta(c19), (1, 0))
            exact_max = eisenstein_norm(j2_closed_form_eisenstein(c19))
            self.assertEqual(exact_max, 1)
            # Represent Z[w]/(c19) via Z/19Z using w_19 = -c0 * c1^-1 mod 19
            w19 = (-c19[0] * pow(c19[1], -1, 19)) % 19
            ext = {((-1) * u) % 19 for u in (1, w19, (w19 * w19) % 19)} | {
                ((-2) * u) % 19 for u in (1, w19, (w19 * w19) % 19)
            }
            self.assertEqual(len(ext), 6)
            ties = 0
            for k in range(1, 19):
                Jk, _, _ = eval_j_plus_euclidean(k, c19, verify_shrinkage=True)
                self.assertLessEqual(eisenstein_norm(Jk), exact_max)
                if eisenstein_norm(Jk) == exact_max and k not in ext:
                    ties += 1
            self.assertEqual(ties, 6)

        # 3. Verify Theorem 3.9 exact inequality at N = 7 (where ceil(log_{25/19}(7)) = 8 > 2.53 log2 7)
        bound_floor = math.floor(math.log(7) / math.log(25 / 19)) + 1
        self.assertEqual(bound_floor, 8)
        self.assertLessEqual(bound_floor, 2.53 * math.log2(7) + 1.0)

    def test_pure_algebraic_k4_cocycle_and_256bit_reciprocity(self):
        """Verify pure-integer O(log N) Gaussian K_{-4}(a, c) cocycle evaluation,
        primary closed forms K_+(-1), K_+(+-i), and 256-bit zero-constant reciprocity."""
        import random
        from ecdlp_barriers.bianchi_knots import (
            eval_k_neg4_cocycle,
            eval_k_plus_cocycle,
            gauss_canon8,
            gauss_egcd,
            gauss_norm,
        )

        # Primary closed forms: K_+(-1) = Im(c)/2, K_+(+i) = (Re-Im-1)/4, K_+(-i) = (-Re-Im+1)/4
        for c in [(1, 4), (3, 2), (5, 4), (-5, 2), (-7, 4), (-7, 0), (9, 0), (-1, 22), (17, 12)]:
            self.assertEqual(gauss_canon8(c), (1, 0))
            cr, ci = c
            self.assertEqual(eval_k_plus_cocycle((-1, 0), c)[0], ci // 2)
            self.assertEqual(eval_k_plus_cocycle((0, 1), c)[0], (cr - ci - 1) // 4)
            self.assertEqual(eval_k_plus_cocycle((0, -1), c)[0], (-cr - ci + 1) // 4)

        # 10 random 256-bit Gaussian reciprocity checks K(a, c) + K(c, a) == 0
        rng = random.Random(25604)
        checked = 0
        while checked < 10:
            a = (rng.getrandbits(128) | 1, rng.getrandbits(128) & ~1)
            c = (rng.getrandbits(128) | 1, rng.getrandbits(128) & ~1)
            if gauss_norm(gauss_egcd(a, c)[0]) != 1:
                continue
            k1, st1 = eval_k_neg4_cocycle(a, c)
            k2, _ = eval_k_neg4_cocycle(c, a)
            self.assertEqual(k1 + k2, 0)
            self.assertLessEqual(st1, 260)
            checked += 1

    def test_schreier_unconditional_certificates_e4_and_fig8(self):
        """Verify unconditional Schreier-Lemma certificates across all 235 Schreier generators
        of Gamma(2(1+i)) <| SL_2(Z[i]) and all 886 Schreier generators of Gamma(2*theta) <| SL_2(Z[omega])."""
        from ecdlp_barriers.bianchi_knots import (
            certify_figure_eight_schreier_theorem,
            certify_gaussian_schreier_theorems,
        )

        g_cert = certify_gaussian_schreier_theorems()
        self.assertEqual(g_cert["index_sl2_zi"], 384)
        self.assertEqual(g_cert["schreier_generators"], 235)
        self.assertEqual(g_cert["k4_integrality_schreier_fails"], 0)
        self.assertEqual(g_cert["k4_integrality_odd_rep_fails"], 0)
        self.assertEqual(g_cert["borromean_conjugation_fails"], 0)
        self.assertEqual(g_cert["borromean_generator_squares"], [2, 0, 0])
        self.assertEqual(g_cert["whitehead_conjugation_fails"], 0)
        self.assertEqual(g_cert["whitehead_generator_powers"], [[4, 0], [0, 2]])

        e_cert = certify_figure_eight_schreier_theorem()
        self.assertEqual(e_cert["index_sl2_zw"], 1440)
        self.assertEqual(e_cert["schreier_generators"], 886)
        self.assertEqual(e_cert["fig8_conjugation_fails"], 0)
        self.assertEqual(e_cert["fig8_X6"], 6)
        self.assertEqual(e_cert["fig8_Y6"], 6)

    def test_hyperbolic_links_4_1_5_1_2_6_2_3_linking_numbers(self):
        """Verify exact O(log ||gamma||) linking-number recovery on out-of-sample random words
        for Figure-Eight Knot (4_1), Whitehead Link (5_1^2), and Borromean Rings (6_2^3), plus
        all exact group presentations and peripheral longitudes."""
        import random
        from ecdlp_barriers.bianchi_knots import (
            BR_A,
            BR_B,
            BR_C,
            BR_M3,
            E_I,
            FIG8_X,
            FIG8_Y,
            G_I,
            WL_X,
            WL_Y,
            borromean_rings_linking_numbers,
            emat_inv,
            emat_mul,
            figure_eight_linking_number,
            gmat_comm,
            gmat_inv,
            gmat_mul,
            whitehead_link_linking_numbers,
        )

        # Group presentations & peripheral longitudes
        W_f8 = emat_mul(emat_mul(FIG8_X, emat_inv(FIG8_Y)), emat_mul(emat_inv(FIG8_X), FIG8_Y))
        self.assertEqual(emat_mul(W_f8, FIG8_X), emat_mul(FIG8_Y, W_f8))
        self.assertEqual(gmat_mul(gmat_mul(BR_M3, BR_A), gmat_inv(BR_M3)), BR_B)
        self.assertEqual(gmat_mul(gmat_mul(BR_M3, BR_B), gmat_inv(BR_M3)), BR_C)
        self.assertEqual(gmat_mul(gmat_mul(BR_M3, BR_C), gmat_inv(BR_M3)), BR_A)
        self.assertEqual(gmat_comm(BR_A, gmat_comm(gmat_inv(BR_B), BR_C)), G_I)
        self.assertEqual(gmat_comm(BR_B, gmat_comm(gmat_inv(BR_C), BR_A)), G_I)
        self.assertEqual(gmat_comm(BR_C, gmat_comm(gmat_inv(BR_A), BR_B)), G_I)

        rng = random.Random(62351241)
        f8_gens = [(FIG8_X, 1), (emat_inv(FIG8_X), -1), (FIG8_Y, 1), (emat_inv(FIG8_Y), -1)]
        for _ in range(25):
            M, lk = E_I, 0
            for _ in range(rng.randint(5, 25)):
                g, sgn = rng.choice(f8_gens)
                M = emat_mul(M, g)
                lk += sgn
            self.assertEqual(figure_eight_linking_number(M)[0], lk)

        wl_gens = [(WL_X, 0, 1), (gmat_inv(WL_X), 0, -1), (WL_Y, 1, 1), (gmat_inv(WL_Y), 1, -1)]
        for _ in range(25):
            M, exps = G_I, [0, 0]
            for _ in range(rng.randint(5, 25)):
                g, idx, sgn = rng.choice(wl_gens)
                M = gmat_mul(M, g)
                exps[idx] += sgn
            self.assertEqual(whitehead_link_linking_numbers(M, use_3term_y=True)[0], (exps[0], exps[1]))
            self.assertEqual(whitehead_link_linking_numbers(M, use_3term_y=False)[0], (exps[0], exps[1]))

        br_gens = [
            (BR_A, 0, 1), (gmat_inv(BR_A), 0, -1),
            (BR_B, 1, 1), (gmat_inv(BR_B), 1, -1),
            (BR_C, 2, 1), (gmat_inv(BR_C), 2, -1),
        ]
        for _ in range(25):
            M, exps3 = G_I, [0, 0, 0]
            for _ in range(rng.randint(5, 25)):
                g, idx, sgn = rng.choice(br_gens)
                M = gmat_mul(M, g)
                exps3[idx] += sgn
            self.assertEqual(borromean_rings_linking_numbers(M)[0], (exps3[0], exps3[1], exps3[2]))

    def test_k4_extremality_small_moduli(self):
        """Verify exact K_+(k, c) extremality bound |K_+| <= max(|Im|/2, |Re-+Im-1|/4) < sqrt(N)/2
        exhaustively on all primary Gaussian moduli 1 < N(c) <= 100."""
        import math
        from ecdlp_barriers.bianchi_knots import eval_k_plus_cocycle, gauss_canon8, gauss_egcd, gauss_norm

        moduli = [
            (cr, ci)
            for cr in range(-11, 12)
            for ci in range(-11, 12)
            if 1 < gauss_norm((cr, ci)) <= 100 and gauss_canon8((cr, ci)) == (1, 0)
        ]
        self.assertGreater(len(moduli), 20)
        for c in moduli:
            cr, ci = c
            nc = gauss_norm(c)
            M_c = max(abs(ci) // 2, abs(cr - ci - 1) // 4, abs(cr + ci - 1) // 4)
            g0 = math.gcd(abs(cr), abs(ci))
            obs_max = 0
            for y in range(g0):
                for x in range(nc // g0):
                    k = (x, y)
                    if k == (0, 0) or gauss_norm(gauss_egcd(k, c)[0]) != 1:
                        continue
                    kv, _ = eval_k_plus_cocycle(k, c)
                    obs_max = max(obs_max, abs(kv))
            self.assertEqual(obs_max, M_c)
            self.assertLess(obs_max, math.sqrt(nc) / 2.0)

    def test_mixed_weight2_variance_proof_lemmas(self):
        """Verify key structural lemmas of Theorem 5.4 (unconditional O(ln^2 n) variance upper
        bound): exact (g in S1, h != 0, gcd(x,y)=1) bijection and exact integer radial bound
        |S_r(T)| <= 51/49 across all 12 classes mod 2*theta through T = 30."""
        from fractions import Fraction
        from ecdlp_barriers.arithmetic import eisenstein_mul, eisenstein_norm
        from ecdlp_barriers.reciprocity import eisenstein_gcd

        # 1. Exact bijection check on N(z_i), N(w_i) <= 9
        box = [
            (a, b)
            for a in range(-4, 5)
            for b in range(-4, 5)
            if (a, b) != (0, 0) and eisenstein_norm((a, b)) <= 9
        ]
        by_prod = {}
        for z1 in box:
            for w2 in box:
                p = eisenstein_mul(z1, w2)
                by_prod[p] = by_prod.get(p, 0) + 1
        direct = sum(c * c for c in by_prod.values())
        s1_box = [z for z in box if z[0] > z[1] >= 0]
        bij = 0
        for g in s1_box:
            for x in box:
                if eisenstein_norm(eisenstein_mul(g, x)) > 9:
                    continue
                for y in box:
                    if eisenstein_norm(eisenstein_mul(g, y)) > 9:
                        continue
                    if eisenstein_norm(eisenstein_gcd(x, y)) != 1:
                        continue
                    for h in box:
                        if eisenstein_norm(eisenstein_mul(h, x)) <= 9 and eisenstein_norm(eisenstein_mul(h, y)) <= 9:
                            bij += 1
        self.assertEqual(direct, bij)

        # 2. Exact integer verification: S_r(T) == 0 on all 3 even classes and |S_r(T)| <= 51/49
        #    (attained at T = sqrt(7) in 6 classes) on all 12 classes through T = 30
        N_max = 900
        SCALE = 10**18
        bound = Fraction(51, 49)
        by_cls_norm: dict[tuple[int, int, int], dict[int, list[int]]] = {}
        for a in range(-36, 37):
            for b in range(-36, 37):
                if a == 0 and b == 0:
                    continue
                nz = a * a - a * b + b * b
                if nz <= N_max:
                    u, v = a - b, -b
                    c0 = u * u - v * v
                    c1 = 2 * u * v - v * v
                    key = (a & 1, b & 1, (a + b) % 3)
                    slot = by_cls_norm.setdefault(key, {}).get(nz)
                    if slot is None:
                        by_cls_norm[key][nz] = [c0, c1]
                    else:
                        slot[0] += c0
                        slot[1] += c1
        self.assertEqual(len(by_cls_norm), 12)
        hits_51_49 = 0
        for key, norms in by_cls_norm.items():
            if key[0] == 0 and key[1] == 0:
                for c0, c1 in norms.values():
                    self.assertEqual((c0, c1), (0, 0))
                continue
            s0, s1 = 0, 0
            for nz in sorted(norms):
                c0, c1 = norms[nz]
                d = nz * nz
                s0 += (c0 * SCALE) // d
                s1 += (c1 * SCALE) // d
                margin = bound.numerator * SCALE - 2 * nz * bound.denominator
                self.assertGreater(margin, 0)
                if (s0 * s0 - s0 * s1 + s1 * s1) * (bound.denominator**2) >= margin * margin:
                    self.assertEqual(nz, 7)
                    ex0 = sum(Fraction(norms[m][0], m * m) for m in norms if m <= 7)
                    ex1 = sum(Fraction(norms[m][1], m * m) for m in norms if m <= 7)
                    self.assertEqual(ex0 * ex0 - ex0 * ex1 + ex1 * ex1, bound * bound)
                    hits_51_49 += 1
        self.assertEqual(hits_51_49, 6)

    def test_v301_whitehead_2term_and_domain_guards(self):
        """Verify v3.0.1/v3.0.2 fixes: 2-term Whitehead Link equivalence, singular-column guards,
        conjugated-shear Proposition 6.4 identity W(M_eta(c)) = W(H L_z H^{-1}) + W(H),
        and Figure-Eight exact division breakdown."""
        import random
        from ecdlp_barriers.bianchi_knots import (
            FIG8_X,
            FIG8_Y,
            G_I,
            WL_X,
            WL_Y,
            emat_mul,
            eval_k_neg4_cocycle_128,
            eval_w_scz_gaussian_128,
            figure_eight_linking_number,
            figure_eight_linking_number_detailed,
            gauss_add,
            gauss_mul,
            gauss_sub,
            gmat_inv,
            gmat_mod8,
            gmat_mul,
            whitehead_link_linking_numbers,
        )

        # 1. Domain guards reject singular (1+i)|c and non-odd numerator a = i
        with self.assertRaises(ValueError):
            eval_k_neg4_cocycle_128((1, 0), (1, 1))
        with self.assertRaises(ValueError):
            eval_k_neg4_cocycle_128((0, 1), (3, 0))

        # 2. All three Whitehead Link formulas (2-term, 4+3-term, 4+5-term) agree on random words
        rng = random.Random(301)
        wl_gens = [(WL_X, 0, 1), (gmat_inv(WL_X), 0, -1), (WL_Y, 1, 1), (gmat_inv(WL_Y), 1, -1)]
        for _ in range(15):
            M = G_I
            exps = [0, 0]
            for _ in range(rng.randint(5, 18)):
                g, idx, sgn = rng.choice(wl_gens)
                M = gmat_mul(M, g)
                exps[idx] += sgn
            v2, m2, _ = whitehead_link_linking_numbers(M, use_2term=True)
            v3, m3, _ = whitehead_link_linking_numbers(M, use_2term=False, use_3term_y=True)
            v5, m5, _ = whitehead_link_linking_numbers(M, use_2term=False, use_3term_y=False)
            self.assertEqual((v2, m2), (tuple(exps), m3))
            self.assertEqual(v2, v3)
            self.assertEqual(v2, v5)
            self.assertEqual(m2, m5)

        # 3. Conjugated-shear Proposition 6.4 proof identity on primary c in {1, 5, 3 + 2i, 5 + 4i, -1 + 2i}
        for eta in ((-1, 0), (0, 1), (0, -1)):
            eta_inv = (eta[0], -eta[1])
            H = (((1, 0), gauss_sub(eta_inv, (1, 0))), ((1, 0), eta_inv))
            H_inv = gmat_inv(H)
            w_H = eval_w_scz_gaussian_128(H, (1, 0), (1, 0))
            self.assertEqual(w_H, (0, 0))
            for c in ((1, 0), (5, 0), (3, 2), (5, 4), (-1, 2)):
                a = gauss_add(eta, gauss_mul(gauss_sub((1, 0), eta), c))
                M_c = ((a, gauss_sub(eta_inv, (1, 0))), (c, eta_inv))
                z = gauss_mul(eta, gauss_sub(c, (1, 0)))
                L_z = (((1, 0), (0, 0)), (z, (1, 0)))
                N_z = gmat_mul(gmat_mul(H, L_z), H_inv)
                self.assertEqual(gmat_mod8(N_z), G_I)
                self.assertEqual(gmat_mul(N_z, H), M_c)
                self.assertEqual(eval_w_scz_gaussian_128(L_z, (1, 0), (1, 0)), (0, 0))
                w_N = eval_w_scz_gaussian_128(N_z, (1, 0), (1, 0))
                w = eval_w_scz_gaussian_128(M_c, (1, 0), (1, 0))
                self.assertEqual(w, gauss_add(w_N, w_H))
                self.assertEqual(w[1], 0)
                self.assertEqual(w[0] & 127, 0)
                r, s = c
                expected = {(-1, 0): s // 2, (0, 1): (r - s - 1) // 4, (0, -1): (-r - s + 1) // 4}[eta]
                self.assertEqual(w[0] // 128, expected)

        # 4. Figure-Eight exact division breakdown matches total_divisions returned by figure_eight_linking_number
        M_f8 = emat_mul(emat_mul(FIG8_X, FIG8_Y), FIG8_X)
        lk_d, m_d, stats = figure_eight_linking_number_detailed(M_f8)
        lk_s, m_s, tot_s = figure_eight_linking_number(M_f8)
        self.assertEqual((lk_d, m_d), (3, m_s))
        self.assertEqual(lk_d, lk_s)
        self.assertEqual(stats["core_divisions"] + stats["gcd_divisions"], stats["total_divisions"])
        self.assertEqual(stats["total_divisions"], tot_s)
        self.assertGreaterEqual(stats["core_divisions"], stats["iterations"])

    def test_v310_universal_g2star_sczech_cocycle_arbitrary_curves(self):
        """Verify the universal G_2*-corrected Sczech 1-cocycle theorem (Paper 3) across
        D=-7 (h=1), D=-15 (h=2), and non-CM tau=sqrt(2)/7+1.3i on generic, exceptional, and (0,0) rows."""
        import mpmath as mp

        mp.mp.dps = 40

        def check_curve(tau_val, mats):
            q = mp.exp(2j * mp.pi * tau_val)

            def th1(z):
                return 2 * (q ** (mp.mpf(1) / 8)) * sum(
                    ((-1) ** n) * (q ** (mp.mpf(n * (n + 1)) / 2)) * mp.sin((2 * n + 1) * mp.pi * z)
                    for n in range(18)
                )

            def th1p(z):
                return 2 * (q ** (mp.mpf(1) / 8)) * sum(
                    ((-1) ** n) * (q ** (mp.mpf(n * (n + 1)) / 2)) * ((2 * n + 1) * mp.pi) * mp.cos((2 * n + 1) * mp.pi * z)
                    for n in range(18)
                )

            def th1pp(z):
                return 2 * (q ** (mp.mpf(1) / 8)) * sum(
                    ((-1) ** n) * (q ** (mp.mpf(n * (n + 1)) / 2)) * (-(((2 * n + 1) * mp.pi) ** 2)) * mp.sin((2 * n + 1) * mp.pi * z)
                    for n in range(18)
                )

            def th1ppp(z):
                return 2 * (q ** (mp.mpf(1) / 8)) * sum(
                    ((-1) ** n) * (q ** (mp.mpf(n * (n + 1)) / 2)) * (-(((2 * n + 1) * mp.pi) ** 3)) * mp.cos((2 * n + 1) * mp.pi * z)
                    for n in range(18)
                )

            eta1 = -th1ppp(0) / (3 * th1p(0))
            B = mp.pi / mp.im(tau_val)
            G2s = B - eta1

            def is0(z):
                y = mp.im(z) / mp.im(tau_val)
                x = mp.re(z) - y * mp.re(tau_val)
                return abs(x - mp.nint(x)) < 1e-18 and abs(y - mp.nint(y)) < 1e-18

            def red_lam(z):
                y = mp.im(z) / mp.im(tau_val)
                x = mp.re(z) - y * mp.re(tau_val)
                xr = x - mp.nint(x)
                yr = y - mp.nint(y)
                return xr + yr * tau_val

            def Z(z):
                if is0(z):
                    return mp.mpc(0)
                zr = red_lam(z)
                return th1p(zr) / th1(zr) + B * (zr - mp.conj(zr))

            def wp(z):
                if is0(z):
                    return mp.mpc(0)
                zr = red_lam(z)
                t0, t1, t2 = th1(zr), th1p(zr), th1pp(zr)
                return -(t2 * t0 - t1 * t1) / (t0 * t0) - eta1

            def F2(z):
                if is0(z):
                    return mp.mpc(0)
                zv = Z(z)
                return (zv * zv - wp(z)) / 2

            def Phi(M, u, v):
                a, b = mp.mpc(M[0][0]), mp.mpc(M[0][1])
                c, d = mp.mpc(M[1][0]), mp.mpc(M[1][1])
                if abs(c) < 1e-20:
                    q_s = b / d
                    res = -mp.conj(q_s) * F2(u)
                    if is0(u):
                        res -= q_s * wp(v) - (q_s - mp.conj(q_s)) * G2s
                    return res
                Up = a * u + c * v
                Vp = b * u + d * v
                res = -mp.conj(a / c) * F2(u) - mp.conj(d / c) * F2(Up)
                if is0(u):
                    res -= (a / c) * wp(v) - (a / c - mp.conj(a / c)) * G2s
                if is0(Up):
                    res -= (d / c) * wp(Vp) - (d / c - mp.conj(d / c)) * G2s
                # Sum over c*t = u: since c is in End(E), use lattice representatives of ker[c]
                nc = int(mp.nint(abs(c) ** 2))
                # Build ker[c] for integer or End(E) c (all test c have small norm <= 9)
                pts = []
                for m1 in range(-nc, nc + 1):
                    for m2 in range(-nc, nc + 1):
                        t = (u + m1 + m2 * tau_val) / c
                        # reduce mod Lambda
                        y = mp.im(t) / mp.im(tau_val)
                        x = mp.re(t) - y * mp.re(tau_val)
                        xr = x - mp.floor(x + mp.mpf("1e-12"))
                        yr = y - mp.floor(y + mp.mpf("1e-12"))
                        key = (int(mp.nint(xr * 10**9)), int(mp.nint(yr * 10**9)))
                        if key not in [p[0] for p in pts]:
                            pts.append((key, xr + yr * tau_val))
                        if len(pts) == nc:
                            break
                    if len(pts) == nc:
                        break
                assert len(pts) == nc
                for _, t in pts:
                    res += Z(a * t + v) * Z(t) / c
                return res

            def mmul(A, B):
                return (
                    (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
                    (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
                )

            rows = [
                (mp.mpc(0), mp.mpc(0)),
                (mp.mpc(0), mp.mpf("0.5")),
                (mp.mpf("0.17") + mp.mpf("0.29") * tau_val, mp.mpf("0.41") + mp.mpf("0.13") * tau_val),
            ]
            max_err = 0.0
            for M in mats:
                for N in mats:
                    MN = mmul(M, N)
                    for u, v in rows:
                        Up = M[0][0] * u + M[1][0] * v
                        Vp = M[0][1] * u + M[1][1] * v
                        lhs = Phi(MN, u, v)
                        rhs = Phi(M, u, v) + Phi(N, Up, Vp)
                        max_err = max(max_err, float(abs(lhs - rhs)))
            return max_err

        # D = -7 (h = 1), D = -15 (h = 2), non-CM tau = sqrt(2)/7 + 1.3i
        t7 = (1 + 1j * mp.sqrt(7)) / 2
        e7 = check_curve(t7, [((1, t7), (0, 1)), ((0, -1), (1, 0)), ((1, 1), (t7, 1 + t7))])
        self.assertLess(e7, 1e-32)

        t15 = (1 + 1j * mp.sqrt(15)) / 2
        e15 = check_curve(t15, [((1, t15), (0, 1)), ((0, -1), (1, 0)), ((1, 1), (1, 2))])
        self.assertLess(e15, 1e-32)

        tnc = mp.mpc(mp.sqrt(2) / 7, "1.3")
        enc = check_curve(tnc, [((1, 2), (0, 1)), ((0, -1), (1, 0)), ((2, 1), (1, 1))])
        self.assertLess(enc, 1e-32)

    def test_v310_d_neg7_reciprocity_and_all_two_bridge_links(self):
        """Verify Paper 3's pure-integer D=-7 reciprocity K_{-7} in O_{-7}, primary closed forms,
        6_2^2 and 6_3^2 O(log ||gamma||) linking-number formulas, Schreier & 18/18 cusp-boundary
        certificates, Gaussian unipotent quasi-periodicity, and imaginary-branch integrality."""
        import random
        from ecdlp_barriers.bianchi_knots import (
            E_I,
            G_I,
            emat_inv,
            emat_mul,
            eval_k_plus_cocycle,
            gauss_add,
            gauss_mul,
            gauss_sub,
        )
        from ecdlp_barriers.universal_sczech import (
            L622_X,
            L622_Y,
            L632_X,
            L632_Y,
            O7_I,
            certify_6_2_2_schreier_theorem,
            certify_gaussian_imaginary_branch_and_unipotent,
            certify_link_transversals,
            certify_o7_cusp_boundary_ranks,
            certify_o7_schreier_theorems,
            eval_k_neg4_imaginary_cocycle,
            eval_k_neg7_cocycle,
            eval_k_neg7_plus,
            eval_w_scz_o7_896,
            gaussian_unipotent_shift_matrix,
            link_6_2_2_linking_numbers,
            link_6_2_2_linking_numbers_detailed,
            link_6_2_2_linking_numbers_direct,
            link_6_3_2_linking_numbers,
            link_6_3_2_linking_numbers_direct,
            m7_inv,
            m7_mod8,
            m7_mul,
            o7_add,
            o7_canon8,
            o7_mul,
            o7_norm,
            o7_sub,
        )

        # 1. Domain guards & zero-constant reciprocity for K_{-7}
        with self.assertRaises(ValueError):
            eval_k_neg7_cocycle((1, 0), (0, 1))  # 2 | N(tau_7)
        with self.assertRaises(ValueError):
            eval_k_neg7_cocycle((2, 0), (5, 0))  # 2*U = T_2 != +/-U
        for a, c in [((1, 0), (5, 0)), ((3, 0), (1, 2)), ((5, 2), (3, 2)), ((-1, 2), (5, -2))]:
            k1, _ = eval_k_neg7_cocycle(a, c)
            k2, _ = eval_k_neg7_cocycle(c, a)
            self.assertEqual(o7_add(k1, k2), (0, 0))

        # 2. Primary closed forms K_{-7,+}(-1, c) = s*tau_7 and K_{-7,+}(2, c) = 0 + conjugated shear
        H = (((1, 0), (-2, 0)), ((1, 0), (-1, 0)))
        H_inv = m7_inv(H)
        self.assertEqual(eval_w_scz_o7_896(H, (1, 0), (1, 0)), (0, 0))
        for c in ((5, 0), (1, 2), (1, -2), (-3, 2), (5, 2), (-7, 4)):
            self.assertEqual(o7_canon8(c), (1, 0))
            self.assertEqual(eval_k_neg7_plus(-1, c)[0], (0, c[1]))
            self.assertEqual(eval_k_neg7_plus(2, c)[0], (0, 0))
            L_1mc = (((1, 0), (0, 0)), (o7_sub((1, 0), c), (1, 0)))
            N_c = m7_mul(m7_mul(H, L_1mc), H_inv)
            self.assertEqual(m7_mod8(N_c), O7_I)
            M_m1 = ((o7_sub(o7_mul((2, 0), c), (1, 0)), (-2, 0)), (c, (-1, 0)))
            self.assertEqual(m7_mul(N_c, H), M_m1)
            self.assertEqual(eval_w_scz_o7_896(M_m1, (1, 0), (1, 0)), eval_w_scz_o7_896(N_c, (1, 0), (1, 0)))

        # 3. Unconditional Schreier & 18/18 cusp-boundary certificates on Gamma(2*tau_7)
        o7_cert = certify_o7_schreier_theorems()
        self.assertEqual(o7_cert["index_sl2_o7"], 288)
        self.assertEqual(o7_cert["schreier_generators"], 178)
        self.assertEqual(o7_cert["k7_integrality_schreier_fails"], 0)
        self.assertEqual(o7_cert["k7_integrality_admissible_rep_fails"], 0)
        self.assertEqual(o7_cert["link_6_3_2_conjugation_fails"], 0)
        self.assertEqual(o7_cert["link_6_3_2_phi_X_on_X4_Y2"], [4, 0])

        self.assertEqual(o7_cert["exact_ideal_classes"], 8)
        self.assertEqual(o7_cert["admissible_rep_values"], {"(0,0)": 54, "(0,2)": 8, "(2,1)": 2})

        cusp7 = certify_o7_cusp_boundary_ranks()
        self.assertEqual(cusp7["unit_pivots"], 271)
        self.assertEqual(cusp7["abelianization_rank_bound"], 18)
        self.assertEqual(cusp7["smith_factors"], [1] * 6 + [2] + [4] * 11)
        self.assertEqual(cusp7["normalized_smith_factors"], [1] * 12 + [2] * 4 + [4] * 2)
        self.assertEqual(cusp7["smith_factors_with_phi_x"], [1] * 6 + [2] * 2 + [4] * 10)
        self.assertEqual(cusp7["cusp_table"]["orbit_size"], 36)
        self.assertEqual(cusp7["cusp_table"]["two_term_supports_excluded"], 630)
        eisenstein = certify_6_2_2_schreier_theorem()
        self.assertEqual(eisenstein["link_6_2_2_conjugation_fails"], 0)
        self.assertEqual(eisenstein["link_6_2_2_phi_X_on_X6_Y2"], [6, 0])
        self.assertEqual(eisenstein["cusp_table"]["orbit_size"], 90)
        self.assertEqual(eisenstein["cusp_table"]["three_term_supports_excluded"], 117480)
        self.assertEqual(eisenstein["cusp_table"]["smith_factors"], [1] * 12 + [2] * 8)
        tables = certify_link_transversals()
        for link, count, ell in [("link_6_2_2", 30, 3), ("link_6_3_2", 48, 2)]:
            self.assertEqual(tables[link]["normal_forms"], count)
            self.assertEqual(tables[link]["edges_checked"], 2 * count)
            self.assertEqual(tables[link]["preferred_longitudes"], [[0, ell], [ell, 0]])
        self.assertEqual(cusp7["num_cusps"], 18)
        self.assertEqual(cusp7["cusp_boundary_rank"], 18)
        self.assertEqual(cusp7["full_h1_rank_on_schreier"], 18)
        self.assertEqual(cusp7["kernel_of_boundary_dim"], 0)
        self.assertEqual(abs(cusp7["cusp_minor_det"]), 1 << 27)

        # 4. Random word checks for 6_2^2 = S(10, 3) and 6_3^2 = S(12, 5) (both components!)
        rng = random.Random(310)
        gens62 = [(L622_X, 0, 1), (emat_inv(L622_X), 0, -1), (L622_Y, 1, 1), (emat_inv(L622_Y), 1, -1)]
        for _ in range(15):
            M = E_I
            exps = [0, 0]
            for _ in range(rng.randint(5, 18)):
                g, idx, sgn = rng.choice(gens62)
                M = emat_mul(M, g)
                exps[idx] += sgn
            lks, _m, stats = link_6_2_2_linking_numbers_detailed(M)
            self.assertEqual(link_6_2_2_linking_numbers_direct(M)[0], lks)
            self.assertEqual(lks, tuple(exps))
            self.assertEqual(stats["core_divisions"] + stats["gcd_divisions"], stats["total_divisions"])

        gens63 = [(L632_X, 0, 1), (m7_inv(L632_X), 0, -1), (L632_Y, 1, 1), (m7_inv(L632_Y), 1, -1)]
        for _ in range(15):
            M = O7_I
            exps = [0, 0]
            for _ in range(rng.randint(5, 18)):
                g, idx, sgn = rng.choice(gens63)
                M = m7_mul(M, g)
                exps[idx] += sgn
            lks, _m, _divs = link_6_3_2_linking_numbers(M)
            self.assertEqual(link_6_3_2_linking_numbers_direct(M)[0], lks)
            self.assertEqual(lks, tuple(exps))

        # 5. Gaussian imaginary branch & universal unipotent quasi-periodicity
        gcert = certify_gaussian_imaginary_branch_and_unipotent()
        self.assertEqual(gcert["imaginary_schreier_fails"], 0)
        self.assertEqual(gcert["imaginary_reciprocity_schreier_fails"], 0)
        self.assertEqual(gcert["imaginary_rep_fails"], 0)
        self.assertEqual(gcert["imaginary_reciprocity_rep_fails"], 0)
        m1, _ = eval_k_neg4_imaginary_cocycle((3, 2), (2, 1))
        m2, _ = eval_k_neg4_imaginary_cocycle(gauss_mul((0, -1), (2, 1)), gauss_mul((0, 1), (3, 2)))
        self.assertEqual(m1 + m2, 0)

        for r, q, expected_slope in [
            ((3, 0), (2, 1), -3),
            ((0, 1), (2, 1), -2),
            ((2, 1), (2, 1), -1),
            ((1, 1), (2, 1), 0),
        ]:
            c = (5, 4)
            c2 = gauss_add(c, gauss_mul(gauss_mul((2, 2), r), q))
            k1, _ = eval_k_plus_cocycle(r, c)
            k2, _ = eval_k_plus_cocycle(r, c2)
            self.assertEqual(k2 - k1, expected_slope)
            N = gaussian_unipotent_shift_matrix(r, q)
            self.assertEqual(N[0][0][0] * N[1][1][0] - N[0][0][1] * N[1][1][1] - (N[0][1][0] * N[1][0][0] - N[0][1][1] * N[1][0][1]), 1)

    def test_30_bianchi_sczech_cup_products_and_direct_hecke(self):
        """Paper 4: Orbit-averaged Sczech cup products into H^2_cusp across Z[i] & O_{-7},
        Rotation-Dilation Boundary Dichotomy, exact Z-cycle det != 0, and direct H^2 Hecke
        matching non-base-change elliptic curves E_{1+2*tau_7}^{(1)}, E_{1+2*tau_7}^{(2)} & 14a1."""
        from ecdlp_barriers.bianchi_cup_products import (
            build_o7_bianchi_complex,
            build_o7_branch_orbit_sczech_basis,
            build_zi_bianchi_complex,
            build_zi_orbit_averaged_sczech_basis,
            certify_joint_hecke_eigenspaces,
            certify_zi_central_involution_parity,
            count_ec_trace_o7_general,
            direct_h2_hecke_o7,
            evaluate_cup_ranks_and_exact_cycles,
        )

        # 1. O_{-7} ramified level 1-2*tau_7 (N=7): 100% (4/4) cuspidal hit + full bdry 17/17 + 14a1 Hecke
        cx7 = build_o7_bianchi_complex((1, -2))
        vecs7, eval7, _ = build_o7_branch_orbit_sczech_basis(cx7)
        cup7 = evaluate_cup_ranks_and_exact_cycles(len(cx7["gens"]), cx7["rels"], vecs7, cx7["tori"], extract_z_cycles=True)
        self.assertEqual(cup7["rk_bdry"], 17)
        self.assertEqual(cup7["rk_total"], 21)
        self.assertEqual(cup7["cusp_hit"], 4)
        self.assertNotEqual(cup7["exact_det"], 0)
        self.assertEqual(cup7["lattices"]["saturated_characters"]["total"], [1]*21)
        h7_3 = direct_h2_hecke_o7(cx7, (3, 0), eval7, cup7)
        self.assertEqual(h7_3["eisenstein_mult"], 17)
        self.assertEqual(h7_3["cuspidal_eigs"], {"-2": 4})

        # 2. O_{-7} inert level 3 (N=9): exact -1 Rotation-Dilation drop (bdry=16/17, cusp_hit=0/5)
        cx9 = build_o7_bianchi_complex((3, 0))
        vecs9, _, _ = build_o7_branch_orbit_sczech_basis(cx9)
        cup9 = evaluate_cup_ranks_and_exact_cycles(len(cx9["gens"]), cx9["rels"], vecs9, cx9["tori"], extract_z_cycles=False)
        self.assertEqual(cup9["rk_bdry"], 16)
        self.assertEqual(cup9["cusp_hit"], 0)

        # 3. O_{-7} split level 1+2*tau_7 (N=11): 100% (6/6) cuspidal hit + direct H^2 Hecke splitting 4 + 2!
        cx11 = build_o7_bianchi_complex((1, 2))
        vecs11, eval11, _ = build_o7_branch_orbit_sczech_basis(cx11)
        cup11 = evaluate_cup_ranks_and_exact_cycles(len(cx11["gens"]), cx11["rels"], vecs11, cx11["tori"], extract_z_cycles=True)
        self.assertEqual(cup11["rk_bdry"], 17)
        self.assertEqual(cup11["rk_total"], 23)
        self.assertEqual(cup11["cusp_hit"], 6)
        self.assertNotEqual(cup11["exact_det"], 0)
        ec_f1 = ((1, 0), (1, -1), (0, 0), (1, 0), (1, 0))
        ec_f2 = ((0, 1), (0, 0), (0, 1), (0, -1), (1, -1))
        sat = cup11["lattices"]["saturated_characters"]
        self.assertEqual(sat["cuspidal"], [1]*4 + [2, 2])
        self.assertEqual(sat["boundary"], [1]*17)
        matrices, records = [], []
        for pi in ((1, -2), (3, 0), (3, -2)):
            hr = direct_h2_hecke_o7(cx11, pi, eval11, cup11, matrices=matrices)
            self.assertEqual(hr["rem_deg"], 0)
            self.assertEqual(hr["eisenstein_mult"], 17)
            t1 = count_ec_trace_o7_general(*ec_f1, pi)
            t2 = count_ec_trace_o7_general(*ec_f2, pi)
            exp = {}
            exp[str(t1)] = exp.get(str(t1), 0) + 4
            exp[str(t2)] = exp.get(str(t2), 0) + 2
            self.assertEqual(hr["cuspidal_eigs"], exp)
            hr.update(ec_trace_f1_dim4=t1, ec_trace_f2_dim2=t2)
            records.append(hr)
        joint = certify_joint_hecke_eigenspaces(matrices, records, cup11)
        self.assertEqual(sorted(joint["dimensions"].values()), [2, 4, 17])
        self.assertEqual(joint["integral"]["joint_quotient"], [3]*5)
        self.assertEqual(joint["integral"]["boundary_cusp_quotient"], [3]*4)
        self.assertEqual(joint["integral"]["cuspidal_quotient"], [3])
        self.assertEqual(set(joint["integral"]["projector_denominators"].values()), {3})
        with self.assertRaises(ValueError):
            direct_h2_hecke_o7(cx11, (1, 2), eval11, cup11)
        matrices[-1][0][0] += 1
        with self.assertRaises(AssertionError):
            certify_joint_hecke_eigenspaces(matrices, records, cup11)

        # 4. Z[i] inert level 3 (N=9): bdry=10/11 (-1 drop), cusp_hit=3/5 = 100% of L=+1 (3/3 vs 0/2)!
        cx_z3 = build_zi_bianchi_complex((3, 0))
        vecs_z3, _, orbs_z3 = build_zi_orbit_averaged_sczech_basis(cx_z3)
        self.assertEqual(orbs_z3, [4, 4, 4, 4])
        cup_z3 = evaluate_cup_ranks_and_exact_cycles(len(cx_z3["gens"]), cx_z3["rels"], vecs_z3, cx_z3["tori"], extract_z_cycles=True)
        par_z3 = certify_zi_central_involution_parity(cx_z3)
        self.assertEqual(cup_z3["rk_bdry"], 10)
        self.assertEqual(cup_z3["cusp_hit"], 3)
        self.assertEqual(par_z3["h1_cusp_L_plus"], 3)
        self.assertEqual(par_z3["h1_cusp_L_minus"], 2)
        self.assertNotEqual(cup_z3["exact_det"], 0)

    def test_31_borromean_exact_q_massey_and_g2_parity(self):
        """Paper 4: Exact Q Borromean Rings (6_2^3) unimodular triple Massey basis (det = +1)
        and exact G_2 = SL_2(Z[i]/(2)) character certification (chi_L = -6, <V_6, V_6> = 2)."""
        from ecdlp_barriers.bianchi_cup_products import (
            certify_base_cup_tables,
            certify_borromean_triple_massey_exact_q,
            certify_g2_character_v6_zi,
        )

        from ecdlp_barriers.bianchi_cup_boundary import certify_boundary_formula
        from ecdlp_barriers.bianchi_cup_lattices import integral_cup_lattices

        base = certify_base_cup_tables()
        boundary = certify_boundary_formula(base)
        for key, rank in (("zi", 20), ("zw", 18), ("o7", 35)):
            self.assertEqual(abs(base[key]["cup_minor_det"]), 1)
            self.assertEqual(boundary[key]["squarefree"]["rank"], rank)
        self.assertEqual(boundary["o7"]["primes"][2]["torsion_smith"], [2] + [8]*8)

        # Residual nonunit relation rows give the primitive cycle (-2,1).
        # Half of (-2,1)·(2,16) is 6. Saturating the two inputs divides by 6.
        toy = integral_cup_lattices(3, [{2: 2}, {2: 4}], [[2, 0, 0], [0, 3, 0]],
                                    [[2, 16]], [[0]])
        self.assertEqual(toy["unit_pivots"], 0)
        self.assertEqual(toy["chosen_characters"]["cuspidal"], [6])
        self.assertEqual(toy["saturated_characters"]["cuspidal"], [1])
        with self.assertRaises(AssertionError):
            integral_cup_lattices(2, [{}], [[1, 0], [0, 1]], [[1]], [[0]])

        br = certify_borromean_triple_massey_exact_q()
        self.assertEqual(br["index_in_psl2_zi"], 24)
        self.assertEqual(br["pairwise_cup_rank_exact_Q"], 0)
        self.assertEqual(br["triple_massey_rank_exact_Q"], 2)
        self.assertEqual(br["torus_pairings_ABC"], [-1, 0, 1])
        self.assertEqual(br["torus_pairings_BCA"], [1, -1, 0])
        self.assertEqual(br["exact_2x2_minor_det"], 1)

        g2 = certify_g2_character_v6_zi()
        self.assertEqual(g2["order_G2"], 48)
        self.assertEqual(g2["chi_L"], -6)
        self.assertTrue(g2["L_acts_as_minus_identity"])
        self.assertEqual(g2["inner_product_V6_V6"], 2)
        self.assertEqual(g2["trivial_multiplicity"], 0)

    def test_32_paper5_three_ring_characters_lutz_and_L_values(self):
        """Paper 5: Exact three-ring (A_5, S_4, S_3 x S_3) Sym^2/Wedge^2 character tables,
        odd-prime Lutz Mordell-Weil rank >= 1 & hit-curve 3/9-torsion certificates,
        Two-Prime Absolute Irreducibility Criterion, and 12-curve K_1-Bessel L(E/K, 1) dichotomy."""
        from ecdlp_barriers.bianchi_torsion_and_lvalues import (
            certify_all_bianchi_central_L_values,
            certify_mordell_weil_points,
            certify_three_rings_sym2_wedge2_tables,
            certify_two_prime_abs_irreducibility,
        )

        reps = certify_three_rings_sym2_wedge2_tables()
        self.assertTrue(reps["trivial_wedge2_zero_all_three_rings"])
        self.assertEqual(reps["Z_omega_A5_V5"]["V5"]["mult_Wedge2"], 0)
        self.assertEqual(reps["Z_i_S4_V6"]["V3*sgn"]["mult_Sym2"], 1)
        self.assertEqual(reps["Z_i_S4_V6"]["V3*sgn"]["mult_Wedge2"], 3)
        self.assertEqual(reps["O_m7_S3xS3_V9"]["sgnxsgn"]["mult_Wedge2"], 0)

        mw = certify_mordell_weil_points()
        self.assertEqual([c["unramified_odd_prime"] for c in mw["missed_curves_rank_ge_1"]], [13, 29, 17])
        self.assertEqual([c["exact_order"] for c in mw["hit_curves_torsion"]], [3, 9])

        ir3 = certify_two_prime_abs_irreducibility(3, "-1-2i", 1, 5, "-1+2i", 0, 5)
        self.assertTrue(ir3["two_prime_criterion_satisfied"])
        ir5 = certify_two_prime_abs_irreducibility(5, "3+2i", 3, 13, "3-2i", 4, 13)
        self.assertTrue(ir5["two_prime_criterion_satisfied"])

        L_vals = certify_all_bianchi_central_L_values(M=800)
        self.assertEqual(len(L_vals), 12)
        hits = [x for x in L_vals if "HIT" in x["name"]]
        missed_v3 = [x for x in L_vals if "V3*sgn" in x["name"] and "MISSED" in x["name"]]
        self.assertEqual(len(hits), 8)
        self.assertTrue(all(x["root_number_eps"] == 1 and x["L_E_K_1"] > 0.3 for x in hits))
        self.assertEqual(len(missed_v3), 3)
        self.assertTrue(all(x["root_number_eps"] == -1 and x["L_E_K_1"] == 0.0 for x in missed_v3))

    def test_33_paper5_scalar_action_requires_more_than_multiplicity(self):
        from ecdlp_barriers.bianchi_torsion_and_lvalues import (
            _scalar_on_boundary_kernel,
            charpoly_fq_berkowitz,
            factor_linear_fq,
        )

        # Row coordinates: the boundary map is projection onto coordinate 0.
        # Both matrices have only the root 1, but only the first is scalar
        # on the kernel. Transposing the first would also break this check.
        B = [[1], [0], [0]]
        scalar = [[1, 1, 0], [0, 1, 0], [0, 0, 1]]
        jordan = [[1, 0, 0], [0, 1, 1], [0, 0, 1]]
        for X, expected in [(scalar, 1), (jordan, None)]:
            roots, rem = factor_linear_fq(charpoly_fq_berkowitz(X, 3), 3)
            self.assertEqual((roots, rem), ({1: 3}, [1]))
            self.assertEqual(_scalar_on_boundary_kernel(X, B, 3, roots), expected)

    def test_33_paper5_torsion_surjection_and_mod_q_bar_hecke(self):
        """Paper 5: Live exact mod-q torsion surjection & direct bar-resolution Berkowitz
        Hecke extraction on Z[i] 4+i (q=3: 16/16 non-Eisenstein matching E_{4+i} mod 3) and
        O_{-7} 1+2*tau_7 (q=5: 24/24 Eisenstein torsion control)."""
        from ecdlp_barriers.bianchi_torsion_and_lvalues import (
            certify_torsion_cup_surjection,
            extract_mod_q_bar_hecke_spectrum,
        )

        # 1. Z[i] 4+i at q = 3: 16/16 surjection + non-Eisenstein conjugate-asymmetric 3-torsion
        t4 = certify_torsion_cup_surjection("zi", (4, 1), [3])
        self.assertTrue(t4["moduli"]["3"]["surjects_full_H2_Fq"])
        self.assertEqual(t4["moduli"]["3"]["dim_H1_tors_Fq"], 1)
        h4 = extract_mod_q_bar_hecke_spectrum("zi", (4, 1), 3, [("-1+2i", (-1, 2)), ("-1-2i", (-1, -2))])
        self.assertEqual(h4["hecke_spectra"][0]["charpoly_roots_mod_q"], {"0": 11, "1": 5})
        self.assertEqual(h4["hecke_spectra"][1]["charpoly_roots_mod_q"], {"0": 11, "2": 5})
        self.assertEqual(h4["boundary_rank"], 11)
        self.assertEqual(h4["interior_dimension"], 5)

        # 2. O_{-7} 1+2*tau_7 at q = 5: 24/24 surjection + Eisenstein 5-torsion control
        t11 = certify_torsion_cup_surjection("o7", (1, 2), [5])
        self.assertTrue(t11["moduli"]["5"]["surjects_full_H2_Fq"])
        h11 = extract_mod_q_bar_hecke_spectrum("o7", (1, 2), 5, [("1-2t", (1, -2))])
        self.assertEqual(h11["hecke_spectra"][0]["charpoly_roots_mod_q"], {"1": 4, "2": 2, "3": 18})

    def test_33_paper5_integral_cups_local_algebras_and_images(self):
        import json
        import pathlib
        from ecdlp_barriers.bianchi_torsion_and_lvalues import certify_gaussian_image
        from ecdlp_barriers.bianchi_torsion_lattices import integral_torsion_cups
        from flint import nmod_mat

        audit_p = pathlib.Path(__file__).resolve().parents[1] / "results" / "bianchi_torsion_and_lvalues_audit.json"
        aud = json.loads(audit_p.read_text(encoding="utf-8"))
        self.assertEqual(aud["schema_version"], "4.0.0")
        # A commutator equal to a square. The alternating cochain
        # vanishes mod two but the integral cup generates Z/2.
        cx = {"gens": [0, 1, 2], "tori": [],
              "rels": [[(0, 1), (1, 1), (0, -1), (1, -1), (2, -1), (2, -1)]]}
        cup = integral_torsion_cups(cx, [[1, 0, 0], [0, 1, 0]])
        self.assertEqual(cup["cup_rank"], 0)
        self.assertEqual(cup["torsion_smith"], [2])
        self.assertEqual(cup["chosen_characters"]["torsion_in_image"], [2])
        rows = aud["torsion_cohomology_census"]
        self.assertEqual([r["integral"]["combination_order"] for r in rows[:4]], [3, 3, 3, 15])
        for i, prime, ranks in [(2, "5", (6, 3, 0, 0)), (3, "3", (5, 3, 1, 0)),
                                (4, "2", (21, 0, 2, 2)), (6, "3", (9, 0, 0, 1))]:
            layers = rows[i]["moduli"][prime]["layers"]["saturated_characters"]
            self.assertEqual(tuple(layers[k] for k in (
                "free_rank", "torsion_from_integral_torsion",
                "torsion_from_divisible_free_part", "invisible_torsion")), ranks)
        self.assertEqual(rows[4]["moduli"]["3"]["dim_H1_tors_Fq"], 0)
        jordan = aud["norm_eleven_mod_three"]["hecke_spectra"][0]
        self.assertEqual(jordan["interior_ranks_after_degree_shift"], [1, 0])
        bounds = aud["conditional_central_bounds"]
        self.assertEqual([b["conditional_analytic_rank"] for b in bounds], [0]*5 + [1]*3 + [0]*4)
        for b in bounds:
            self.assertGreater(b["wrong_sign_gap_numerators"][0], 0)
            lo, hi = b["value_or_derivative_numerators"]
            self.assertEqual(hi - lo, 1)
            self.assertGreater(lo, 0)
            witness = b["modularity_witness_mod_5"]
            self.assertIn(witness["discriminant_mod_5"], (2, 3))
            self.assertNotEqual(witness["inertia_ord_minimal_discriminant"] % 5, 0)
        systems = {tuple(s["level"]): s for s in aud["mod_q_bar_hecke_spectra"] if s["ring"] == "zi"}
        # A rank-one projection gives a short, independent certificate of the
        # local algebra. Use all rows/columns to avoid choosing a normalization.
        for level, col_rank in [((4, 1), 4), ((5, 2), 6), ((6, 1), 5)]:
            spec = systems[level]
            q, w = spec["modulus_q"], spec["interior_dimension"]
            aux = spec["auxiliary"]
            U, V, L, D = [nmod_mat(aux["interior_matrices"][name], q)
                          for name in ("T_1", "T_i", "lower", "dyadic")]
            identity = nmod_mat([[int(i == j) for j in range(w)] for i in range(w)], q)
            P = (identity + U) * (identity - V)
            self.assertEqual(P.rank(), 1)
            right = (identity, L, L*U, L*D, L*D*U, L*D*D)[:w]
            left = (identity, L, D, U*L, L*D, D*D)[:col_rank]
            self.assertEqual(nmod_mat([r for b in right for r in (P*b).tolist()], q).rank(), w)
            cols = [r for a in left for r in (a*P).transpose().tolist()]
            self.assertEqual(nmod_mat(cols, q).rank(), col_rank)
            self.assertEqual(aux["generated_algebra_dimension"], w*col_rank + int(w != col_rank))
        for level, q, dim, values, key in [
            ((5, 2), 3, 6, [0, 1, 1, 1, 0, 2, 1, 1], "Z_i_5plus2i_mod3"),
            ((6, 1), 5, 5, [3, 4, 4, 3, 4], "Z_i_6plusi_mod5"),
        ]:
            spec = systems[level]
            aux = spec["auxiliary"]
            self.assertEqual(aux["commutant_dimension"], 1)
            self.assertEqual(aux["unit_fixed_dimension"], 1)
            self.assertEqual(aux["generated_algebra_dimension"], dim**2)
            image = certify_gaussian_image(spec)
            self.assertEqual(image, aud["gaussian_image_certificates"][0 if q == 3 else 1])
            self.assertEqual(image["image_order"], (q*q-1)*(q*q-q))
            self.assertEqual(spec["modulus_q"], q)
            self.assertEqual(spec["boundary_rank"], 11)
            self.assertEqual(spec["interior_dimension"], dim)
            self.assertEqual(spec["joint_eigenspace_dimension"], dim)
            self.assertEqual(spec["interior_deck_sign_dimensions"],
                             {"++": dim - 3, "+-": 1, "-+": 1, "--": 1})
            ops = spec["hecke_spectra"]
            self.assertTrue(all(x["boundary_action_is_eisenstein"] for x in ops))
            self.assertEqual([x["interior_scalar_mod_q"] for x in ops], values)
            test = aud["two_prime_tests"][key]
            self.assertTrue(test["two_prime_criterion_satisfied"])
            self.assertIn("entire group", test["hypothesis"])

    def test_34_paper2_modular_cusp_series_and_x1_n5_obstruction(self):
        """Paper 2 Theorem 4.3: Independent exact integer formal-series verification for
        N=5 (U=tau/5 vs 2U obstructing X_0(5)-descent), N=6, 7<=N<=24 (with N=7,8 resonances),
        F_379 two-generator contrast, and N=3 sharpness I_3(11,5)=1."""
        import importlib.util
        import pathlib

        script_path = pathlib.Path(__file__).resolve().parents[1] / "scripts" / "audit_modular_cusp_series.py"
        spec = importlib.util.spec_from_file_location("audit_modular_cusp_series", script_path)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)

        res = mod.run_audit(max_N=24)
        self.assertEqual(res["n5_tau_over_5"], {"-1": 9, "0": 108})
        self.assertEqual(res["n5_2tau_over_5"], {"0": 63})
        self.assertEqual(res["n6_tau_over_6"], {"-1": 10, "0": 55})
        self.assertEqual(res["n7_to_n24_count"], 18)
        self.assertTrue(res["n7_to_n24_all_exact"])
        self.assertEqual(res["f379_x0_5_obstruction"]["D_19_9_mod_p"], [173, 300, 300, 173])
        self.assertEqual(res["n3_sharpness"]["D_11_5"], 45)
        self.assertEqual(res["n3_sharpness"]["I3_11_5"], 1)


if __name__ == "__main__":
    unittest.main()
