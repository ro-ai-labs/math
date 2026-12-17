"""Exact FLINT algebraic, residual Galois, finite-image, self-contained p-adic lift,
mixed-level, and p-adic analytic splitting checks for Paper 16.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any

import numpy as np


def _candidate_orders(p: int) -> list[int]:
    return [
        p**3 * (p**2 - 1),
        p * (p + 1) ** 2 * (p - 1),
        6 * (p + 1) ** 2,
        3 * (p**2 - p + 1),
        p * (p**2 - 1),
        216,
        72,
        168,
        360,
        720,
        2520,
    ]


def verify_galois_and_lift(verbose: bool = False) -> dict[str, Any]:
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    from flint import fmpq, fmpq_mat, fmpz, fmpz_poly, fq_default_ctx, fq_default_poly_ctx

    # 1. Level-127 arithmetic, inertness, non-essential self-duality, projector descent, Ramanujan
    p = 127
    assert fmpz(p).is_prime()
    assert pow(-15 % p, (p - 1) // 2, p) == p - 1  # 127 is inert in Q(sqrt(-15))
    assert (1**2 - 4) == -3 != 0  # (a^3 - bar(a)^3)/(a - bar(a)) = 1 - 4 = -3 != 0
    assert fmpz(13).is_prime() and fmpz(1231).is_prime()
    assert 13 * 1231 == 16003 == p**2 - p + 1
    assert p**2 - 1 == 16128

    # Check exact rank-1 projector e = (2/3)(B^2 - (1/2)B + I) in Q[B]/(B^3 - (3/2)B^2 + (3/2)B - 1)
    # Companion matrix of (Z - 1)(Z^2 - (1/2)Z + 1) = Z^3 - (3/2)Z^2 + (3/2)Z - 1
    B = fmpq_mat(
        [
            [fmpq(0), fmpq(0), fmpq(1)],
            [fmpq(1), fmpq(0), fmpq(-3, 2)],
            [fmpq(0), fmpq(1), fmpq(3, 2)],
        ]
    )
    I3q = fmpq_mat([[fmpq(1 if i == j else 0) for j in range(3)] for i in range(3)])
    assert B * B * B - fmpq(3, 2) * B * B + fmpq(3, 2) * B - I3q == fmpq_mat(3, 3)
    e_proj = fmpq(2, 3) * (B * B - fmpq(1, 2) * B + I3q)
    assert e_proj * e_proj == e_proj
    assert B * e_proj == e_proj
    assert e_proj[0, 0] + e_proj[1, 1] + e_proj[2, 2] == fmpq(1)
    assert e_proj.rank() == 1

    # Exact rational Ramanujan certificate: for P_tilde(Z) = Z^3 - c Z^2 + bar(c) Z - 1,
    # all three roots are distinct on |Z| = 1 iff Delta(P_tilde) = |c|^4 + 18|c|^2 - 4(c^3+bar(c)^3) - 27 < 0.
    # For a3^2 - a3 + 4 = 0: |a3|^2 = 4, a3^3 + bar(a3)^3 = 1^3 - 3*4*1 = -11.
    ramanujan_discriminants: dict[str, str] = {}
    exact_cases = [
        (2, fmpq(9, 4), fmpq(27, 4)),          # c2 = 3/2
        (3, fmpq(4, 9), fmpq(-11, 27)),        # c3 = a3/3
        (5, fmpq(36, 25), fmpq(297, 125)),     # c5 = -3*a3/5
    ]
    for t_val, norm_sq, tr_cube in exact_cases:
        disc = norm_sq * norm_sq + 18 * norm_sq - 4 * tr_cube - 27
        assert disc < 0
        ramanujan_discriminants[f"t_{t_val}"] = f"{disc.p}/{disc.q}"
    assert ramanujan_discriminants == {"t_2": "-135/16", "t_3": "-1391/81", "t_5": "-5319/625"}

    # Internal numerical cross-check (not serialized into canonical JSON to guarantee bit-exact portability)
    a3_c = (1 + 1j * np.sqrt(15)) / 2
    for t_val, a_t in [(2, 3.0 + 0j), (3, a3_c), (5, -3 * a3_c)]:
        roots = np.roots([1.0, -a_t, t_val * np.conj(a_t), -(t_val**3)])
        assert float(np.max(np.abs(np.abs(roots) - t_val))) < 1e-12

    # 2. Residual irreducibility, decomposed genericity, and exact normalized Frobenius orders at p = 127
    F127 = fq_default_ctx(p, 2, "a")
    R127 = fq_default_poly_ctx(F127)
    X = R127.gen()
    roots_127 = (X**2 - X + 4).roots()
    assert len(roots_127) == 2
    for a, _ in roots_127:
        assert a**p == 1 - a and a**p != a
        P3 = X**3 - a * X**2 + 3 * (a**p) * X - 27
        assert P3.is_irreducible()
        assert P3.gcd(X.pow_mod(126, P3) - 1) == 1
        assert P3.gcd(X.pow_mod(p * p, P3) - X) == 1
        assert P3.gcd(P3.compose(3 * X)) == 1
        # Normalized Frob_3 order = 16003 = 13 * 1231
        y3 = X * pow(3, -1, p)
        assert y3.pow_mod(16003, P3) == 1
        assert y3.pow_mod(1231, P3) != 1 and y3.pow_mod(13, P3) != 1
        # Normalized Frob_2 order = 128 on (Y - 2)(Y^2 - Y + 4)
        Q2 = X**2 - X + 4
        y2 = X * pow(2, -1, p)
        assert y2.pow_mod(64, Q2) == -R127.one() and y2.pow_mod(128, Q2) == 1
        # Normalized Frob_5 order = 16128 = 127^2 - 1 (extra split-torus consistency check!)
        a5 = -3 * a
        P5 = X**3 - a5 * X**2 + 5 * (a5**p) * X - 125
        y5 = X * pow(5, -1, p)
        assert y5.pow_mod(16128, P5) == 1
        for pr in (2, 3, 7):
            assert y5.pow_mod(16128 // pr, P5) != 1

    # 3. Complete maximal subgroup exclusion at p = 127
    cands = _candidate_orders(p)
    assert all(not (n % 128 == 0 and n % 16003 == 0) for n in cands)
    divisible_by_1231 = [n for n in cands if n % 1231 == 0]
    assert divisible_by_1231 == [3 * (p**2 - p + 1)] and divisible_by_1231[0] % 2 == 1

    # 4. Self-contained p-adic lift checks:
    # 4a. Transvection powering u_tilde^p == I + p*delta*E13 (mod p^2) for random lifts at p=5, 7, 127
    I3 = np.eye(3, dtype=np.int64)
    E13 = np.zeros((3, 3), dtype=np.int64)
    E13[0, 2] = 1
    J_mat = np.array([[0, 0, 1], [0, 1, 0], [1, 0, 0]], dtype=np.int64)
    for p_t in (5, 7, 127):
        d_nr = next(k for k in range(2, p_t) if pow(k, (p_t - 1) // 2, p_t) == p_t - 1)
        mod = p_t * p_t

        def mul_m(A, B):
            return (
                (A[0] @ B[0] + d_nr * (A[1] @ B[1])) % mod,
                (A[0] @ B[1] + A[1] @ B[0]) % mod,
            )

        def hconj(A):
            return ((J_mat @ A[0].T @ J_mat) % mod, (-J_mat @ A[1].T @ J_mat) % mod)

        rng = np.random.default_rng(p_t)
        for _ in range(5):
            X0 = np.zeros((3, 3), dtype=np.int64)
            a0, b0, c0 = rng.integers(0, p_t, size=3)
            X0[0, 0], X0[2, 2] = a0, (-a0) % p_t
            X0[0, 1], X0[1, 2] = b0, (-b0) % p_t
            X0[1, 0], X0[2, 1] = c0, (-c0) % p_t
            X1 = np.zeros((3, 3), dtype=np.int64)
            e0, f0, g0, h0, k0 = rng.integers(0, p_t, size=5)
            X1[0, 0], X1[2, 2], X1[1, 1] = e0, e0, (-2 * e0) % p_t
            X1[0, 1], X1[1, 2] = f0, f0
            X1[1, 0], X1[2, 1] = g0, g0
            X1[0, 2], X1[2, 0] = h0, k0
            utilde = mul_m((I3.copy(), E13.copy()), (I3 + p_t * X0, p_t * X1))
            chk = mul_m(hconj(utilde), utilde)
            assert np.array_equal(chk[0], I3) and np.array_equal(chk[1], np.zeros((3, 3), dtype=np.int64))
            cur = (I3.copy(), np.zeros((3, 3), dtype=np.int64))
            for _ in range(p_t):
                cur = mul_m(cur, utilde)
            assert np.array_equal(cur[0], I3) and np.array_equal(cur[1], (p_t * E13) % mod)

    # 4b. Universal 8-conjugate su_3 spanning determinant in Q[d]:
    # Only rows 2, 6, 7 depend linearly on d (all other rows are constant in d),
    # so det M(d) in Q[d] has degree <= 3. Exact interpolation over 4 distinct points
    # uniquely determines det M(d) in Q[d], and we cross-check at 6 points d in {1,2,3,5,7,11}.
    F = Fraction
    I3o = np.eye(3, dtype=object)
    Z3o = np.zeros((3, 3), dtype=object)
    Jo = np.array([[0, 0, 1], [0, 1, 0], [1, 0, 0]], dtype=object)
    Jmo = (np.array([[0, 0, 1], [0, -1, 0], [1, 0, 0]], dtype=object), Z3o.copy())
    E13o = (Z3o.copy(), np.array([[0, 0, 1], [0, 0, 0], [0, 0, 0]], dtype=object))

    def mul_q(A, B, d_val):
        return (A[0] @ B[0] + d_val * (A[1] @ B[1]), A[0] @ B[1] + A[1] @ B[0])

    def inv_q(A):
        return (Jo @ A[0].T @ Jo, -Jo @ A[1].T @ Jo)

    def eval_M8(d_val: int):
        h = F(1, 2)

        def u_mat(a0, a1, t_im):
            norm = a0 * a0 - d_val * a1 * a1
            b0 = -norm * h
            M0 = np.array([[F(1), a0, b0], [F(0), F(1), -a0], [F(0), F(0), F(1)]], dtype=object)
            M1 = np.array([[F(0), a1, t_im], [F(0), F(0), a1], [F(0), F(0), F(0)]], dtype=object)
            return (M0, M1)

        def l_mat(a0, a1, t_im):
            return mul_q(mul_q(Jmo, u_mat(a0, a1, t_im), d_val), Jmo, d_val)

        gens = [
            (I3o * F(1), Z3o * F(0)),
            Jmo,
            l_mat(F(0), F(0), F(1)),
            l_mat(F(1), F(0), F(0)),
            l_mat(F(-1), F(0), F(0)),
            mul_q(u_mat(F(1), F(0), F(0)), Jmo, d_val),
            l_mat(F(1), F(0), F(1)),
            mul_q(u_mat(F(1), F(0), F(1)), Jmo, d_val),
        ]
        rows_q = []
        for g in gens:
            chk = mul_q(inv_q(g), g, d_val)
            assert all(
                chk[0][i, j] == (1 if i == j else 0) and chk[1][i, j] == 0
                for i in range(3)
                for j in range(3)
            )
            X0, X1 = mul_q(mul_q(g, E13o, d_val), inv_q(g), d_val)
            rows_q.append([X0[0, 0], X0[0, 1], X0[1, 0], X1[0, 0], X1[0, 1], X1[1, 0], X1[0, 2], X1[2, 0]])
        return fmpq_mat([[fmpq(x.numerator, x.denominator) for x in r] for r in rows_q])

    # Confirm rows 0, 1, 3, 4, 5 are independent of d and rows 2, 6, 7 are affine-linear in d => deg <= 3.
    M_d1, M_d2, M_d3 = eval_M8(1), eval_M8(2), eval_M8(3)
    for r_const in (0, 1, 3, 4, 5):
        for c_j in range(8):
            assert M_d1[r_const, c_j] == M_d2[r_const, c_j] == M_d3[r_const, c_j]
    for r_lin in (2, 6, 7):
        for c_j in range(8):
            assert M_d3[r_lin, c_j] - 2 * M_d2[r_lin, c_j] + M_d1[r_lin, c_j] == 0
    # Exact polynomial interpolation in Q[d] from 4 points {1, 2, 3, 5} (degree bound <= 3):
    interp_pts = [1, 2, 3, 5]
    V4 = fmpq_mat([[fmpq(pt**k) for k in range(4)] for pt in interp_pts])
    y4 = fmpq_mat([[eval_M8(pt).det()] for pt in interp_pts])
    c_vec = V4.inv() * y4
    det_poly_coeffs = [c_vec[k, 0] for k in range(4)]
    assert det_poly_coeffs == [fmpq(0), fmpq(0), fmpq(0), fmpq(-3, 4)]
    for d_val in (1, 2, 3, 5, 7, 11):
        assert eval_M8(d_val).det() == fmpq(-3, 4) * fmpq(d_val**3)

    # 5. Mixed-level (31, 7) residual irreducibility & decomposed genericity
    assert pow(7, 15, 31) == 1 and all(pow(7, j, 31) != 1 for j in range(1, 15))  # exact ord_31(7) = 15
    F7 = fq_default_ctx(7, 2, "a")
    R7 = fq_default_poly_ctx(F7)
    X7 = R7.gen()
    roots_7 = (X7**2 - 3 * X7 + 8).roots()
    assert len(roots_7) == 2
    for a7, _ in roots_7:
        assert a7**7 == 3 - a7 and a7**7 != a7
        for sign in (1, -1):
            b7 = sign * a7
            P7 = X7**3 - b7 * X7**2 - 3 * (b7**7) * X7 + 27
            assert P7.gcd(X7.pow_mod(30, P7) - 1) == 1
            assert P7.gcd(P7.compose(3 * X7)) == 1

    # 6. Mixed-level (43, 5) quartic X^4 - 2X^3 + X^2 + 6X + 3: positivity & distinct cubes
    f4 = fmpz_poly([3, 6, 1, -2, 1])
    assert f4.factor() == (1, [(f4, 1)])
    # Check exact cube polynomial X^4 + 16X^3 + 172X^2 + 108X + 27 via companion matrix A^3
    C4 = fmpq_mat(
        [
            [fmpq(0), fmpq(0), fmpq(0), fmpq(-3)],
            [fmpq(1), fmpq(0), fmpq(0), fmpq(-6)],
            [fmpq(0), fmpq(1), fmpq(0), fmpq(-1)],
            [fmpq(0), fmpq(0), fmpq(1), fmpq(2)],
        ]
    )
    cp3 = (C4 * C4 * C4).charpoly()
    cube_poly = fmpz_poly([int(c) for c in cp3.coeffs()])
    assert cube_poly == fmpz_poly([27, 108, 172, 16, 1])
    assert cube_poly.gcd(cube_poly.derivative()) == fmpz_poly([1])  # 4 distinct cubes!
    # Check positivity identity: for x >= 0, x^2(x-1)^2 + 6x + 3 > 0; for x = -y < 0, (y^2+y-1)^2 + 2(y-1)^2 > 0
    y = fmpz_poly([0, 1])
    assert (y**2 + y - 1) ** 2 + 2 * (y - 1) ** 2 == fmpz_poly([3, -6, 1, 2, 1])

    # 7. Exact p-adic consistency diagnostic for the analytic splitting operator R (B_g, C_g)
    # using a genuine element u = diag(-ell^{-2}, ell * U) in SL_3(Q_ell) (det(U) = -1 => det(u) = +1!),
    # whose affine contraction on B_1(V) is v -> -ell^3 * U v (a = 3), tested at ell = 5, 7, 13
    # across seven regimes: interior of B_1(V), unit-sphere gluing locus partial B_1(V) on H_1 & H_2,
    # X_{>1} over chart H_1 & chart H_2 (with 1 <= v_ell(z) < 3), and hyperplane at infinity H on H_1 & H_2.
    analytic_splitting_digits = {}
    for ell_t in (5, 7, 13):
        prec = 21  # divisible by a = 3
        a_exp = 3
        scale = ell_t**a_exp
        mod_l = ell_t**prec
        mod_hi = ell_t ** (prec + a_exp)
        # U in GL_2(Z_ell) with det(U) = -1, so u = diag(-ell^{-2}, ell * U) has det(u) = (-ell^{-2})*(ell^2 * -1) = +1!
        U_mat = np.array([[1, 2], [3, 5]], dtype=object)
        U_inv = np.array([[-5, 2], [3, -1]], dtype=object)
        assert int(U_mat[0, 0] * U_mat[1, 1] - U_mat[0, 1] * U_mat[1, 0]) == -1
        assert (U_mat @ U_inv == np.eye(2, dtype=object)).all()
        # Projective action of u = diag(-ell^{-2}, ell*U) = -ell^{-2} * diag(1, -ell^3 * U):
        # On [1 : v]: u([1 : v]) = [1 : -ell^3 * U v] = [1 : ell^3 * (-U) v].
        # Put A_unit = -U in GL_2(Z_ell) with A_unit^{-1} = -U_inv.
        A_unit = -U_mat
        A_uinv = -U_inv

        def eval_f(pt_type: str, a_c: int, b_c: int) -> int:
            if pt_type == "V":
                return (3 + 5 * a_c + 7 * b_c + 11 * a_c * a_c + 13 * a_c * b_c) % mod_l
            if pt_type == "U1":
                return (17 + 19 * a_c + 23 * b_c + 29 * a_c * a_c * b_c) % mod_l
            return (31 + 37 * a_c + 41 * b_c + 43 * a_c * b_c * b_c) % mod_l

        def act_u_V(v1: int, v2: int):
            w1 = (scale * (A_unit[0, 0] * v1 + A_unit[0, 1] * v2)) % mod_hi
            w2 = (scale * (A_unit[1, 0] * v1 + A_unit[1, 1] * v2)) % mod_hi
            return w1, w2

        def normalize_X(z: int, w1: int, w2: int):
            if w1 % ell_t != 0:
                inv_w1 = pow(w1, -1, mod_l)
                return "U1", (z * inv_w1) % mod_l, (w2 * inv_w1) % mod_l
            inv_w2 = pow(w2, -1, mod_l)
            return "U2", (z * inv_w2) % mod_l, (w1 * inv_w2) % mod_l

        def eval_pt(z: int, w1: int, w2: int) -> int:
            if z % ell_t != 0:
                inv_z = pow(z, -1, mod_l)
                return eval_f("V", (w1 * inv_z) % mod_l, (w2 * inv_z) % mod_l)
            kind, a_c, b_c = normalize_X(z, w1, w2)
            return eval_f(kind, a_c, b_c)

        def eval_g(z: int, w1: int, w2: int) -> int:
            # g(x) = f(u(x)) - f(x); u([z:w]) = [z : ell^3 * A_unit(w)]
            if z % ell_t != 0:
                inv_z = pow(z, -1, mod_l)
                v1, v2 = (w1 * inv_z) % mod_l, (w2 * inv_z) % mod_l
                nv1, nv2 = act_u_V(v1, v2)
                return (eval_f("V", nv1 % mod_l, nv2 % mod_l) - eval_f("V", v1, v2)) % mod_l
            uw1 = (A_unit[0, 0] * w1 + A_unit[0, 1] * w2) % mod_hi
            uw2 = (A_unit[1, 0] * w1 + A_unit[1, 1] * w2) % mod_hi
            # Note: z = ell^k * z_unit. When ell^3 | z, u([z:w]) = [z / ell^3 : A_unit(w)] in X_{<=1}.
            # When 1 <= v_ell(z) < 3, u([z:w]) = [1 : (ell^3 / z) * A_unit(w)] in B_1(V)!
            if z % scale == 0:
                return (eval_pt(z // scale, uw1, uw2) - eval_pt(z, w1, w2)) % mod_l
            # Compute v_ell(z) in {1, 2}
            vk = 0
            zt = z
            while zt % ell_t == 0:
                zt //= ell_t
                vk += 1
            rem_pow = ell_t ** (a_exp - vk)
            inv_zt = pow(zt, -1, mod_l)
            nv1 = (rem_pow * uw1 * inv_zt) % mod_l
            nv2 = (rem_pow * uw2 * inv_zt) % mod_l
            return (eval_f("V", nv1, nv2) - eval_pt(z, w1, w2)) % mod_l

        def compute_Bg(v1_in: int, v2_in: int) -> int:
            b_sum = 0
            cv1, cv2 = v1_in, v2_in
            for _ in range(prec // a_exp + 3):
                b_sum = (b_sum - (eval_g(1, cv1, cv2) - eval_g(1, 0, 0))) % mod_l
                cv1, cv2 = act_u_V(cv1, cv2)
            return b_sum

        def compute_Cg(z_in: int, w1_in: int, w2_in: int) -> int:
            total = 0
            cw1, cw2 = w1_in, w2_in
            z_cur = z_in
            for _ in range(prec // a_exp + 3):
                cw1, cw2 = (
                    (A_uinv[0, 0] * cw1 + A_uinv[0, 1] * cw2) % mod_hi,
                    (A_uinv[1, 0] * cw1 + A_uinv[1, 1] * cw2) % mod_hi,
                )
                z_cur = (z_cur * scale) % mod_hi
                total = (total + eval_g(z_cur, cw1, cw2) - eval_g(0, cw1, cw2)) % mod_l
            return total

        def eval_Rg(z_in: int, w1_in: int, w2_in: int) -> int:
            if z_in % ell_t != 0:
                inv_z = pow(z_in, -1, mod_l)
                return compute_Bg((w1_in * inv_z) % mod_l, (w2_in * inv_z) % mod_l)
            # Section s(pi([z:w])) on H_1 (w1 unit) vs H_2 (w1 non-unit, w2 unit):
            if w1_in % ell_t != 0:
                inv_w1 = pow(w1_in, -1, mod_l)
                sv1, sv2 = 1, (w2_in * inv_w1) % mod_l
            else:
                inv_w2 = pow(w2_in, -1, mod_l)
                sv1, sv2 = (w1_in * inv_w2) % mod_l, 1
            return (compute_Cg(z_in, w1_in, w2_in) + compute_Bg(sv1, sv2) - compute_Cg(1, sv1, sv2)) % mod_l

        test_points = [
            (1, 4 * ell_t, 9 * ell_t),     # interior of B_1(V)
            (1, 1, 2),                      # unit-sphere gluing locus partial B_1(V) (H_1)
            (1, ell_t * 2, 1),              # unit-sphere gluing locus partial B_1(V) (H_2)
            (ell_t * 3, 1, 2),              # X_{>1} over chart H_1 (with 1 <= v_ell(z) < 3)
            (ell_t**2 * 2, ell_t * 3, 1),   # X_{>1} over second section chart H_2
            (0, 1, 2),                      # hyperplane at infinity H (chart H_1)
            (0, ell_t * 3, 1),              # hyperplane at infinity H (chart H_2)
        ]
        f0 = eval_f("V", 0, 0)
        for z_p, w1_p, w2_p in test_points:
            # Direct diagnostic check of eval_g(x) = f(u(x)) - f(x), explicitly exercising the
            # 1 <= v_ell(z) < 3 annulus branch by scaling u([z:w]) = [z : ell^3 A_unit(w)] via min valuation.
            ux = [z_p, scale * int(A_unit[0, 0] * w1_p + A_unit[0, 1] * w2_p), scale * int(A_unit[1, 0] * w1_p + A_unit[1, 1] * w2_p)]
            min_v = None
            for coord in ux:
                if coord != 0:
                    vc = 0
                    tmp = coord
                    while tmp % ell_t == 0:
                        tmp //= ell_t
                        vc += 1
                    min_v = vc if min_v is None else min(min_v, vc)
            assert min_v is not None
            div_p = ell_t**min_v
            ux_norm = [coord // div_p for coord in ux]
            assert eval_g(z_p, w1_p, w2_p) == (eval_pt(ux_norm[0], ux_norm[1], ux_norm[2]) - eval_pt(z_p, w1_p, w2_p)) % mod_l
            assert eval_Rg(z_p, w1_p, w2_p) == (eval_pt(z_p, w1_p, w2_p) - f0) % mod_l
        analytic_splitting_digits[f"ell_{ell_t}"] = {"digits": prec, "regimes_tested": len(test_points)}

    if verbose:
        print(
            "Verified Galois irreducibility, Frobenius orders (128, 16003, 16128), "
            "maximal subgroup exclusion, self-contained p-adic lift, (31,7)/(43,5) tests, "
            "and 21-digit SL_3(Q_ell) analytic splitting R across ell=5,7,13.",
            flush=True,
        )

    return {
        "level_127": {
            "p": p,
            "inert_disc_legendre": -1,
            "non_self_dual_quotient": -3,
            "projector_rank": 1,
            "residual_irreducible": True,
            "decomposed_generic_at_3": True,
            "frob_orders_normalized": {"t_2": 128, "t_3": 16003, "t_5": 16128},
            "frob3_order_factors": [13, 1231],
            "candidate_maximal_orders": cands,
            "unique_order_divisible_by_1231": 48009,
            "ramanujan_unit_circle_discriminants": ramanujan_discriminants,
        },
        "self_contained_padic_lift": {
            "transvection_pow_tested_primes": [5, 7, 127],
            "su3_span_8x8_det_poly_Q_d": ["0", "0", "0", "-3/4"],
            "su3_span_degree_bound": 3,
            "su3_span_verified_d_values": [1, 2, 3, 5, 7, 11],
        },
        "mixed_level_extras": {
            "q31_ell7_residual_irreducible_and_generic": True,
            "q43_ell5_quartic_distinct_cubes_poly": [27, 108, 172, 16, 1],
            "q43_ell5_quartic_strictly_positive_real": True,
        },
        "analytic_splitting_padic_digits": analytic_splitting_digits,
    }


if __name__ == "__main__":
    print(verify_galois_and_lift(verbose=True))
