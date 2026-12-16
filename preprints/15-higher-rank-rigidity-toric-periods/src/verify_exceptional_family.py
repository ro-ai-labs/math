"""Verification of the exceptional-unit Stark family, complete q > 11 primitivity
classification, unconditional class-number-1 certificates across 17 fields,
corrected first-layer cyclotomic tower obstruction (for both V_1 and A_1 = V_1^2),
and split-prime S-unit tori for Paper 15.

All checks are standalone (zero cross-paper imports) and use FLINT/Arb certified
polynomial root isolation and exact integer arithmetic.
"""
import math
import time
from flint import arb, acb, ctx, fmpq, fmpz, fmpz_poly, nmod_poly, arb_mat

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

# Base complex cubic fields K = Q[t] / (t^3 + f2*t^2 + f1*t + f0), all with f0 = -1
# so N(t) = +1 and t > 0 is the positive fundamental unit.
BASE_FIELDS = {
    -23: (-1, -1, 0),   # t^3 - t - 1 = 0
    -31: (-1, 1, 0),    # t^3 + t - 1 = 0
    -44: (-1, -1, -1),  # t^3 - t^2 - t - 1 = 0
    -59: (-1, 2, 0),    # t^3 + 2t - 1 = 0
}

# 17 unconditionally certified h_H = 1 fields: (D_K, j, q, a mod q)
CERTIFIED_H1_CASES = [
    (-23, 1, 59, 4),
    (-23, -5, 19, 6),
    (-23, -3, 43, 10),
    (-23, -1, 79, 20),
    (-23, -7, 107, 34),
    (-23, -11, 167, 127),
    (-23, -9, 223, 33),
    (-23, -15, 223, 127),
    (-31, -3, 11, 9),
    (-31, -1, 47, 12),
    (-31, 1, 67, 4),
    (-31, 5, 167, 144),
    (-44, 1, 43, 4),
    (-44, -1, 83, 21),
    (-44, -5, 163, 100),
    (-59, -1, 31, 8),
    (-59, 1, 71, 4),
]

# Published exact Table 4 principal witnesses (x in x + Z_j, i.e., y = (1,0,0)):
# maps (D_K, j, q) -> (exact_MH_floor, list of (norm_pK, x_triple, g_fac_coeffs))
PUBLISHED_H1_WITNESSES = {
    (-23, 1, 59): (5, [(5, (0, -1, 0), [3, 1])]),
    (-23, -5, 19): (3, []),
    (-23, -3, 43): (4, []),
    (-23, -1, 79): (6, []),
    (-23, -7, 107): (7, [(5, (-1, 0, 1), [3, 1]), (7, (-1, -1, 2), [2, 1])]),
    (-23, -11, 167): (9, [(8, (0, 0, 1), [1, 1, 0, 1]), (5, (-1, 0, 1), [3, 1])]),
    (-23, -9, 223): (10, [(8, (-1, 0, 1), [1, 1, 0, 1])]),
    (-23, -15, 223): (10, [(8, (-2, 1, 1), [1, 1, 0, 1]), (5, (-1, 0, 1), [3, 1])]),
    (-31, -3, 11): (3, []),
    (-31, -1, 47): (6, []),
    (-31, 1, 67): (8, []),
    (-31, 5, 167): (12, [(8, (0, 1, 0), [1, 1, 0, 1])]),
    (-44, 1, 43): (9, [(7, (0, -1, -1), [4, 1])]),
    (-44, -1, 83): (12, [(11, (-1, -2, -2), [2, 1])]),
    (-44, -5, 163): (17, [
        (7, (-1, 1, 0), [4, 1]),
        (11, (-2, -2, 2), [4, 1]),
        (13, (-1, -1, 1), [6, 1]),
        (17, (1, 2, -1), [3, 1]),
    ]),
    (-59, -1, 31): (10, []),
    (-59, 1, 71): (15, [(13, (0, -1, -1), [2, 1])]),
}

# 10 higher conductors up to q = 6679 (all q > 79, unconditionally primitive;
# class numbers certified independently by bounded-residue analytic proof in verify_hecke_family.py)
HIGHER_CASES = [
    (-23, -17, 827, 676, 1),
    (-31, 9, 283, 34, 1),
    (-31, 11, 331, 230, 1),
    (-31, 13, 431, 384, 1),
    (-31, 15, 1811, 1637, 1),
    (-31, 19, 6679, 5991, 3),
    (-44, -7, 587, 507, 1),
    (-44, -9, 659, 217, 1),
    (-59, 5, 431, 19, 1),
    (-59, 7, 631, 156, 1),
]


def cubic_add(a, b, mod=None):
    if mod is None:
        return (a[0] + b[0], a[1] + b[1], a[2] + b[2])
    return ((a[0] + b[0]) % mod, (a[1] + b[1]) % mod, (a[2] + b[2]) % mod)


def cubic_sub(a, b, mod=None):
    if mod is None:
        return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
    return ((a[0] - b[0]) % mod, (a[1] - b[1]) % mod, (a[2] - b[2]) % mod)


def cubic_scale(s, a, mod=None):
    if mod is None:
        return (s * a[0], s * a[1], s * a[2])
    return ((s * a[0]) % mod, (s * a[1]) % mod, (s * a[2]) % mod)


def cubic_mul(a, b, f0, f1, f2, mod=None):
    c0 = a[0] * b[0]
    c1 = a[0] * b[1] + a[1] * b[0]
    c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0]
    c3 = a[1] * b[2] + a[2] * b[1]
    c4 = a[2] * b[2]
    r0 = c0 - c3 * f0 + c4 * f2 * f0
    r1 = c1 - c3 * f1 + c4 * (f2 * f1 - f0)
    r2 = c2 - c3 * f2 + c4 * (f2 * f2 - f1)
    if mod is not None:
        return (r0 % mod, r1 % mod, r2 % mod)
    return (r0, r1, r2)


def cubic_norm(a, f0, f1, f2):
    e0 = a
    e1 = (-a[2] * f0, a[0] - a[2] * f1, a[1] - a[2] * f2)
    e2 = (-e1[2] * f0, e1[0] - e1[2] * f1, e1[1] - e1[2] * f2)
    return (
        e0[0] * (e1[1] * e2[2] - e1[2] * e2[1])
        - e1[0] * (e0[1] * e2[2] - e0[2] * e2[1])
        + e2[0] * (e0[1] * e1[2] - e0[2] * e1[1])
    )


def cubic_pow_unit(u, exp, f0, f1, f2):
    assert f0 == -1 and u == (0, 1, 0)
    base = (0, 1, 0) if exp >= 0 else (f1, f2, 1)
    e = abs(exp)
    res = (1, 0, 0)
    while e > 0:
        if e & 1:
            res = cubic_mul(res, base, f0, f1, f2)
        base = cubic_mul(base, base, f0, f1, f2)
        e >>= 1
    return res


def certified_cubic_roots(f0, f1, f2):
    """Return certified Arb enclosures (r_real, z_complex_pos_im) via FLINT complex_roots()."""
    poly = fmpz_poly([f0, f1, f2, 1])
    roots = poly.complex_roots()
    real_roots = [z.real for z, mult in roots if z.imag == 0]
    pos_im = [z for z, mult in roots if z.imag > 0]
    assert len(real_roots) == 1 and len(pos_im) == 1
    assert all(mult == 1 for _, mult in roots)
    return real_roots[0], pos_im[0]


def prime_ideal_contains(elem, p, g_fac, f0, f1, f2):
    """Exact test whether elem = (c0, c1, c2) in Z[t]/(f) lies in prime ideal (p, g_fac(t))."""
    d = g_fac.degree()
    if d == 1:
        r = (-int(g_fac[0])) % p
        return (elem[0] + elem[1] * r + elem[2] * r * r) % p == 0
    if d == 2:
        g0, g1 = int(g_fac[0]), int(g_fac[1])
        r0 = (elem[0] - elem[2] * g0) % p
        r1 = (elem[1] - elem[2] * g1) % p
        return r0 == 0 and r1 == 0
    if d == 3:
        return all(x % p == 0 for x in elem)
    raise ValueError(f"Unsupported degree {d}")


def verify_base_fields():
    """Certify base cubic discriminants, order maximality, h_K = 1, and fundamental units
    using FLINT certified root isolation and strict Arb inequalities."""
    ctx.prec = 160
    root_cache = {}
    for disc, (f0, f1, f2) in BASE_FIELDS.items():
        d_calc = f1**2 * f2**2 - 4 * f1**3 - 4 * f2**3 * f0 - 27 * f0**2 + 18 * f2 * f1 * f0
        assert d_calc == disc

        # Certify order maximality:
        if disc in (-23, -31, -59):
            assert fmpz(abs(disc)).is_prime(), f"Expected prime |disc| for {disc}"
        elif disc == -44:
            # D = -4 * 11: verify f(x + 1) = x^3 + 2x^2 - 2 is 2-Eisenstein!
            # Since 11 is prime and f(x+1) is 2-Eisenstein, Z[t] is maximal at both 2 and 11.
            x = fmpz_poly([0, 1])
            f_shift = (x + 1)**3 + f2 * (x + 1)**2 + f1 * (x + 1) + f0
            assert [int(f_shift[k]) for k in range(4)] == [-2, 0, 2, 1]
            assert int(f_shift[0]) % 2 == 0 and int(f_shift[0]) % 4 != 0
            assert int(f_shift[1]) % 2 == 0 and int(f_shift[2]) % 2 == 0
            assert fmpz(11).is_prime()
        else:
            raise AssertionError(f"Unexpected discriminant {disc}")

        r, zc = certified_cubic_roots(f0, f1, f2)
        assert r > 0
        root_cache[disc] = (r, zc)
        re_t, im_t = zc.real, zc.imag

        # Certify theta is fundamental: any unit u with min(1, r) <= iota_0(u) <= max(1, r)
        # has |iota_1(u)| = iota_0(u)^{-1/2} <= max(1, r^{-1/2}) = max(1, |iota_1(theta)|).
        M = arb_mat(3, 3, [
            arb(1), r, r * r,
            arb(1), re_t, re_t * re_t - im_t * im_t,
            arb(0), im_t, 2 * re_t * im_t,
        ])
        Minv = M.inv()
        abs_t = (re_t * re_t + im_t * im_t).sqrt()
        b0 = max(arb(1), r)
        b1 = max(arb(1), abs_t)
        coord_bounds = [
            abs(Minv[i, 0]) * b0 + abs(Minv[i, 1]) * b1 + abs(Minv[i, 2]) * b1
            for i in range(3)
        ]
        # Strict Arb inequality < 2 certifies integer coordinates lie in {-1, 0, 1}!
        for cb in coord_bounds:
            assert cb < arb(2), f"Coordinate bound not strictly < 2 for D={disc}: {cb}"

        r_min, r_max = (arb(1), r) if r > 1 else (r, arb(1))
        qualifying = []
        for a0 in (-1, 0, 1):
            for a1 in (-1, 0, 1):
                for a2 in (-1, 0, 1):
                    if cubic_norm((a0, a1, a2), f0, f1, f2) != 1:
                        continue
                    if (a0, a1, a2) in ((1, 0, 0), (0, 1, 0)):
                        qualifying.append((a0, a1, a2))
                        continue
                    val = a0 + a1 * r + a2 * r * r
                    # Strict Arb exclusion outside [r_min, r_max]!
                    assert (val < r_min) or (val > r_max), (
                        f"Ambiguous unit {(a0, a1, a2)} at D={disc}: {val}"
                    )
        assert qualifying == [(0, 1, 0), (1, 0, 0)]

        # Certified Arb cubic Minkowski bound M_K = (4/pi)*(6/27)*sqrt(|disc|)
        M_K = (arb(4) / arb.pi()) * (arb(6) / 27) * arb(abs(disc)).sqrt()
        if disc == -59:
            assert arb(2) < M_K < arb(3)
            _, facs2 = nmod_poly([f0, f1, f2, 1], 2).factor()
            degs2 = sorted(g.degree() for g, _ in facs2)
            assert degs2 == [1, 2]
            lin2 = [g for g, _ in facs2 if g.degree() == 1][0]
            assert cubic_norm((-1, 1, 0), f0, f1, f2) == -2
            assert prime_ideal_contains((-1, 1, 0), 2, lin2, f0, f1, f2)
        else:
            assert M_K < arb(2)
        cb_upper = max(cb.upper() for cb in coord_bounds)
        scaled = (cb_upper * 10000).ceil().unique_fmpz()
        assert scaled is not None
        max_cb_str = f"{int(scaled) / 10000:.4f}"
        print(f"  Base D={disc:3d}: maximal order, h_K=1 (M_K={float(M_K.mid()):.3f}), fundamental unit certified (max |coord|<={max_cb_str} < 2).")
    return root_cache


def verify_complete_primitivity_classification(root_cache):
    """Prove COMPLETE arithmetic primitivity classification:
       W_j nonprimitive <==> (K, q, m) == (Q[x]/(x^3 - 4x^2 + 3x - 1), q = 11, m = 3)
       (i.e. EVERY admissible prime q > 11 is unconditionally primitive!),
    plus verify the negative control j=7 on D=-31 and the infinitude family."""
    ctx.prec = 160
    # Step 1: Analytic sufficient bound q >= 78 (prime q >= 79) via t = 15/8
    for num, den, q_thresh in [(15, 8, 78), (47, 25, 78), (2, 1, 82)]:
        t = fmpq(num, den)
        lhs = 4 * (t**3 - 2 - t**(-3))**2 - 1
        rhs = 4 * (t + t**(-1) + 2)**2
        assert lhs > rhs and rhs < q_thresh

    t_var = fmpz_poly([0, 1])
    P_poly = 4 * (t_var**6 - 2 * t_var**3 - 1)**2 - t_var**6 - 4 * (t_var**4) * (t_var**2 + 2 * t_var + 1)**2
    scaled = fmpz_poly([0])
    lin = fmpz_poly([15, 8])
    for k in range(P_poly.degree() + 1):
        c = int(P_poly[k])
        if c:
            scaled += (c * (8 ** (12 - k))) * (lin ** k)
    assert all(int(scaled[k]) > 0 for k in range(scaled.degree() + 1))

    # Step 2: Exhaustive certified Arb screening for ALL primes q < 78 (q == 3 mod 4)
    # and ALL -8 <= a <= 12, b = 4a + (q - 63)/4!
    # Also certify R = t^m < 7 (since 4*(7 - 2 - 1/7)^2 - 1 = 4575/49 > 78) and (13/10)^8 > 7.
    assert fmpq(4) * (fmpq(7) - 2 - fmpq(1, 7))**2 - 1 > 78
    assert fmpq(13, 10)**8 > 7
    bound_tt = arb(15) / 8 + arb(8) / 15  # 529/120 - 2 = 289/120
    assert arb(529) / 120 < arb("4.41") and 4 + 2 * arb(529) / 120 < arb(13) and -2 * arb(529) / 120 > arb(-9)

    expected_10 = [
        (7, 4, 2, -107, [16, 16, 729]),
        (7, 6, 10, -211, [4, 256, 1681]),
        (11, 3, -1, -176, [16, 361, 19321]),
        (11, 4, 3, -31, [1, 81, 169]),
        (11, 5, 7, -44, [4, 121, 169]),
        (19, 3, 1, -76, [4, 841, 1681]),
        (19, 4, 5, -23, [25, 121, 729]),
        (23, 3, 2, -23, [25, 361, 64]),
        (23, 4, 6, -139, [64, 1296, 19321]),
        (31, 3, 4, -31, [121, 961, 10816]),
    ]
    retained = []
    for q in range(7, 78, 4):
        if not fmpz(q).is_prime():
            continue
        for a in range(-8, 13):
            b = 4 * a + (q - 63) // 4
            poly = fmpz_poly([-1, b, -a, 1])
            if poly(1) == 0 or poly(-1) == 0:
                continue
            disc = a * a * b * b - 4 * b**3 - 4 * a**3 - 27 + 18 * a * b
            if disc >= 0:
                continue
            r, _ = certified_cubic_roots(-1, b, -a)
            if r <= arb(0) or r >= arb(4):
                assert (r < arb(0)) or (r > arb(4))
                continue
            assert arb(0) < r < arb(4)
            tt = (arb(1) / r.sqrt() + (arb(q) / (arb(4) - r)).sqrt()) / 2
            if tt > bound_tt:
                continue
            assert tt < bound_tt, f"Ambiguous tt at {(q, a, b)}: {tt}"
            t_val = (tt + (tt * tt - 4).sqrt()) / 2
            assert t_val > arb(13) / 10, f"t_val <= 13/10 at {(q, a, b)}: {t_val}"
            f0, f1, f2 = -1, b, -a
            C0, C1 = (2, 0, 0), (-2, 1, 0)
            Cs = [C0, C1]
            for _ in range(2, 8):
                Cs.append(cubic_sub(cubic_mul(C1, Cs[-1], f0, f1, f2), Cs[-2]))
            norms = [cubic_norm(cubic_add(Cs[m], (2, 0, 0)), f0, f1, f2) for m in (3, 5, 7)]
            retained.append((q, a, b, disc, norms))
    assert retained == expected_10
    unit_hits = [(q, a, b, disc, m) for (q, a, b, disc, norms) in retained
                 for m, nv in zip((3, 5, 7), norms) if abs(nv) == 1]
    assert unit_hits == [(11, 4, 3, -31, 3)]
    print("  1. Complete Primitivity Classification: 8^12*P(u+15/8) > 0 (q >= 78) + certified 10-case screening =>")
    print("     NONPRIMITIVE <==> (q=11, X^3-4X^2+3X-1, D=-31, m=3)! Every admissible q > 11 is primitive!")

    # Step 3: Sharp negative control D = -31, q = 11, j = 7 vs j = -3
    f0, f1, f2 = -1, 1, 0
    eps = (0, 1, 0)
    A_m3 = cubic_pow_unit(eps, -3, f0, f1, f2)
    T_m3 = cubic_sub(A_m3, (2, 0, 0))
    assert A_m3 == (2, 1, 1) and T_m3 == (0, 1, 1)
    # Check minimal polynomial of A_{-3} = 2 + theta + theta^2 is X^3 - 4X^2 + 3X - 1!
    A2 = cubic_mul(A_m3, A_m3, f0, f1, f2)
    A3 = cubic_mul(A2, A_m3, f0, f1, f2)
    assert cubic_sub(cubic_add(cubic_sub(A3, cubic_scale(4, A2)), cubic_scale(3, A_m3)), (1, 0, 0)) == (0, 0, 0)
    A_7 = cubic_pow_unit(eps, 7, f0, f1, f2)
    T_7 = cubic_sub(A_7, (2, 0, 0))
    T3 = cubic_mul(cubic_mul(T_m3, T_m3, f0, f1, f2), T_m3, f0, f1, f2)
    assert T_7 == cubic_sub(T3, cubic_scale(3, T_m3))
    assert cubic_norm(cubic_sub((4, 0, 0), A_7), f0, f1, f2) == 11
    # Verify explicit relative-unit quotient identity W_7 = W_{-3}^3 * (A_{-3} - 3) / A_{-3}
    # directly in K[W_{-3}] / (W_{-3}^2 - A_{-3}*W_{-3} + A_{-3}), with u = (A_{-3} - 3)/A_{-3} in O_K^x:
    Am3_minus_3 = cubic_sub(A_m3, (3, 0, 0))
    assert cubic_norm(Am3_minus_3, f0, f1, f2) == 1
    Am3_inv = cubic_pow_unit(eps, 3, f0, f1, f2)
    assert cubic_mul(A_m3, Am3_inv, f0, f1, f2) == (1, 0, 0)
    u_quot = cubic_mul(Am3_minus_3, Am3_inv, f0, f1, f2)
    assert cubic_norm(u_quot, f0, f1, f2) == 1
    # In K[W]/(W^2 - A*W + A): W^2 = A*W - A, so W^3 = (A^2 - A)*W - A^2
    c1_W3 = cubic_sub(A2, A_m3)
    c0_W3 = cubic_scale(-1, A2)
    # W_7 = u_quot * W_{-3}^3 = (w0, w1) in basis (1, W_{-3})
    w0 = cubic_mul(u_quot, c0_W3, f0, f1, f2)
    w1 = cubic_mul(u_quot, c1_W3, f0, f1, f2)
    # Check W_7^2 - A_7 * W_7 + A_7 == 0 in K[W_{-3}] / (W_{-3}^2 - A_{-3}*W_{-3} + A_{-3}):
    w1_sq = cubic_mul(w1, w1, f0, f1, f2)
    w7_sq_0 = cubic_sub(cubic_mul(w0, w0, f0, f1, f2), cubic_mul(w1_sq, A_m3, f0, f1, f2))
    w7_sq_1 = cubic_add(cubic_scale(2, cubic_mul(w0, w1, f0, f1, f2)), cubic_mul(w1_sq, A_m3, f0, f1, f2))
    res0 = cubic_add(cubic_sub(w7_sq_0, cubic_mul(A_7, w0, f0, f1, f2)), A_7)
    res1 = cubic_sub(w7_sq_1, cubic_mul(A_7, w1, f0, f1, f2))
    assert res0 == (0, 0, 0) and res1 == (0, 0, 0)
    print("  2. Unique nonprimitive control D=-31, q=11: minpoly(A_{-3})=X^3-4X^2+3X-1, W_7=W_{-3}^3*(A_{-3}-3)/A_{-3}, Z_7=Z_{-3}^3!")

    # Step 4: Cross-check small-prime exponent uniqueness for all certified cases with q < 79
    for disc, j, q, a in CERTIFIED_H1_CASES:
        if q >= 79:
            continue
        r, _ = root_cache[disc]
        assert max(r, arb(1) / r) ** 31 > arb(25)
        admissible = []
        for j0 in range(-31, 32, 2):
            if pow(a, j0, q) != 4 % q:
                continue
            val = r ** j0
            if val > arb(1) / 25 and val < arb(4):
                admissible.append(j0)
            else:
                assert (val < arb(1) / 25) or (val > arb(4))
        if (disc, q) == (-31, 11):
            assert admissible == [-3, 7]
        else:
            assert admissible == [j]
    print("  3. Independent small-prime exponent check (q < 79): unique admissible j0 on all cases (except D=-31, q=11).")

    # Step 5: Verify infinitude family f_q(X) = X^3 + ((q-63)/4)X - 1 for primes q > 63, q == 7 mod 16
    inf_checked = 0
    for q in range(71, 300, 16):
        if not fmpz(q).is_prime():
            continue
        b = (q - 63) // 4
        assert b % 4 == 2
        disc_f = -4 * b**3 - 27
        assert disc_f < 0
        r_inf, _ = certified_cubic_roots(-1, b, 0)
        assert arb(0) < r_inf < arb(1)
        assert cubic_norm((4, -1, 0), -1, b, 0) == q
        inf_checked += 1
    assert inf_checked >= 5
    print(f"  4. Infinitude family f_q(X) = X^3 + ((q-63)/4)X - 1 verified on {inf_checked} primes q == 7 mod 16 in (63, 300).")


def validate_exceptional_member(disc, j, q, a, root_cache):
    """Exact algebraic & real-place validation for any member (D_K, j, q, a) of the family."""
    f0, f1, f2 = BASE_FIELDS[disc]
    eps = (0, 1, 0)
    assert j % 2 == 1
    assert fmpz(q).is_prime() and q >= 5 and q % 4 == 3
    assert (a**3 + f2 * a**2 + f1 * a + f0) % q == 0
    assert pow(a, j, q) == 4 % q
    assert pow(a, (q - 1) // 2, q) == 1
    A = cubic_pow_unit(eps, j, f0, f1, f2)
    T = cubic_sub(A, (2, 0, 0))
    D = cubic_mul(A, cubic_sub(A, (4, 0, 0)), f0, f1, f2)
    assert cubic_norm(cubic_sub((4, 0, 0), A), f0, f1, f2) == q
    r, _ = root_cache[disc]
    A0 = A[0] + A[1] * r + A[2] * r * r
    assert arb(0) < A0 < arb(4)
    return A, T, D


def verify_all_27_members_and_17_h1_certificates(root_cache):
    """Validate ALL 27 fields (17 certified h_H = 1 + 10 higher conductors up to q = 6679)
    and certify exact class-number-1 principal witnesses x + Z_j for all 17 h_H = 1 fields."""
    ctx.prec = 160
    # First validate all 10 higher conductors with the exact same membership checks!
    for disc, j, q, a, _ in HIGHER_CASES:
        validate_exceptional_member(disc, j, q, a, root_cache)

    all_records = []
    for disc, j, q, a in CERTIFIED_H1_CASES:
        f0, f1, f2 = BASE_FIELDS[disc]
        A, T, D = validate_exceptional_member(disc, j, q, a, root_cache)

        # Certified Arb sextic Minkowski bound and unique interval floor!
        M_H = (arb(720) / (6**6)) * ((arb(4) / arb.pi()) ** 3) * arb(abs(disc)) * arb(q).sqrt()
        max_norm = int(M_H.floor().unique_fmpz())
        exp_floor, exp_wits = PUBLISHED_H1_WITNESSES[(disc, j, q)]
        assert max_norm == exp_floor, f"M_H floor mismatch at {(disc, j, q)}: {max_norm} vs {exp_floor}"

        split_primes = []
        for p in range(2, max_norm + 1):
            if not fmpz(p).is_prime():
                continue
            _, facs = nmod_poly([f0, f1, f2, 1], p).factor()
            for g_fac, _ in facs:
                d = g_fac.degree()
                npk = p ** d
                if npk > max_norm:
                    continue
                if d == 1:
                    rt = (-int(g_fac[0])) % p
                    Av = (A[0] + A[1] * rt + A[2] * rt * rt) % p
                    rw = sum(1 for w in range(p) if (w * w - Av * w + Av) % p == 0)
                elif d == 2:
                    g0, g1 = int(g_fac[0]), int(g_fac[1])
                    a0 = (A[0] - A[2] * g0) % p
                    a1 = (A[1] - A[2] * g1) % p
                    rw = 0
                    for w0 in range(p):
                        for w1 in range(p):
                            sq0 = (w0 * w0 - w1 * w1 * g0) % p
                            sq1 = (2 * w0 * w1 - w1 * w1 * g1) % p
                            aw0 = (a0 * w0 - a1 * w1 * g0) % p
                            aw1 = (a0 * w1 + a1 * w0 - a1 * w1 * g1) % p
                            if (sq0 - aw0 + a0) % p == 0 and (sq1 - aw1 + a1) % p == 0:
                                rw += 1
                elif d == 3:
                    rw = 0
                    for w0 in range(p):
                        for w1 in range(p):
                            for w2 in range(p):
                                w = (w0, w1, w2)
                                w2p = cubic_mul(w, w, f0, f1, f2, p)
                                aw = cubic_mul(A, w, f0, f1, f2, p)
                                if all((w2p[k] - aw[k] + A[k]) % p == 0 for k in range(3)):
                                    rw += 1
                else:
                    raise ValueError(d)
                if rw == 2:
                    split_primes.append((p, d, npk, g_fac))

        # Verify EXACT published witnesses x + Z_j (i.e. y = (1, 0, 0)) against every split prime!
        assert len(split_primes) == len(exp_wits), f"Split prime count mismatch at {(disc, j, q)}"
        for (p, d, npk, g_fac), (ew_npk, x, ew_g) in zip(split_primes, exp_wits):
            assert npk == ew_npk and [int(g_fac[k]) for k in range(d + 1)] == ew_g
            # Relative norm N_{H/K}(x + Z_j) = x^2 + T*x + 1
            nrel = cubic_add(cubic_add(cubic_mul(x, x, f0, f1, f2), cubic_mul(T, x, f0, f1, f2)), (1, 0, 0))
            assert abs(cubic_norm(nrel, f0, f1, f2)) == npk
            assert prime_ideal_contains(nrel, p, g_fac, f0, f1, f2)

        all_records.append({
            "D": disc, "j": j, "q": q, "a": a, "M_H_floor": max_norm,
            "num_split_primes_below_MH": len(split_primes),
        })
    print(f"  5. All 27 family members validated; ALL 17/17 h_H=1 certificates & 16 published x+Z_j witnesses EXACT!")
    return all_records


def verify_first_layer_tower_obstruction():
    """Verify exact norms in E_1 = K(zeta_9)^+ (degree 9 over Q) for BOTH
       V_1 (relative trace T_3 = V_1 + V_1^{-1}) AND
       A_1 = V_1^2 (relative trace U_3 = A_1 + A_1^{-1} = T_3^2 - 2)
    on the two certified degree-18 anti-invariant units of Paper 14."""
    T3_D23 = (13, 19, -23, -75, -57, 86, -44, -38, 54)
    T3_D31 = (20, -13, -22, -1, 0, 3, -7, 5, 7)

    def e1_mul(u, v, f1):
        a = [u[0:3], u[3:6], u[6:9]]
        b = [v[0:3], v[3:6], v[6:9]]
        w = [(0, 0, 0)] * 5
        for i in range(3):
            for j in range(3):
                w[i + j] = cubic_add(w[i + j], cubic_mul(a[i], b[j], -1, f1, 0))
        r0 = cubic_sub(w[0], w[3])
        r1 = cubic_sub(cubic_add(w[1], cubic_scale(3, w[3])), w[4])
        r2 = cubic_add(w[2], cubic_scale(3, w[4]))
        return r0 + r1 + r2

    def e1_sig(u):
        c0, c1, c2 = u[0:3], u[3:6], u[6:9]
        r0 = cubic_add(cubic_sub(c0, cubic_scale(2, c1)), cubic_scale(4, c2))
        r1 = cubic_scale(-1, c2)
        r2 = cubic_sub(c1, c2)
        return r0 + r1 + r2

    def norm_E1(vec, f1):
        s1 = e1_sig(vec)
        s2 = e1_sig(s1)
        assert e1_sig(s2) == vec
        prod = e1_mul(e1_mul(vec, s1, f1), s2, f1)
        assert prod[3:9] == (0, 0, 0, 0, 0, 0)
        return cubic_norm(prod[0:3], -1, f1, 0)

    def add_int(vec, c):
        return (vec[0] + c,) + vec[1:]

    def sub_from_int(c, vec):
        return (c - vec[0],) + tuple(-x for x in vec[1:])

    for name, T3, f1, exp_nT, exp_Vp, exp_Vm, exp_Ap, exp_Am in [
        ("D=-23, q=19", T3_D23, -1, 4448252152, 2534464, 95735836864,
         19786947207772631104, 242639032041680896),
        ("D=-31, q=11", T3_D31, 1, 1399357, 39275289, 1822139,
         1958200013449, 71565035823171),
    ]:
        # U_3 = A_1 + A_1^{-1} = T_3^2 - 2
        T3_sq = e1_mul(T3, T3, f1)
        U3 = add_int(T3_sq, -2)
        nT = abs(norm_E1(T3, f1))
        nVp = abs(norm_E1(add_int(T3, 2), f1))
        nVm = abs(norm_E1(sub_from_int(2, T3), f1))
        nAp = abs(norm_E1(add_int(U3, 2), f1))
        nAm = abs(norm_E1(sub_from_int(2, U3), f1))
        assert nT == exp_nT and nVp == exp_Vp and nVm == exp_Vm
        assert nAp == exp_Ap and nAm == exp_Am
        assert nAp == nT * nT and nAm == nVp * nVm
        print(f"  6. Tower obstruction {name}: |N(2+-T_3)|=({nVp},{nVm}), |N(2+-U_3)|=({nAp},{nAm}) EXACT!")


def verify_split_prime_s_unit_tori():
    """Certify split-prime factorizations (ell) = p_1 p_2 with irreducible mod-ell factors,
    prime-ideal membership of pi_1, pi_2, exact pi_1*pi_2 = +-ell, and all 7 Tate orders."""
    def leg(x, q):
        x %= q
        if x == 0:
            return 0
        return 1 if pow(x, (q - 1) // 2, q) == 1 else -1

    def chi_elem(elem, q, a, f0, f1, f2):
        nrm = cubic_norm(elem, f0, f1, f2)
        sgn = 1 if nrm > 0 else -1
        return sgn * leg(elem[0] + elem[1] * a + elem[2] * a * a, q)

    # First certify exact (1, 2) prime-ideal splitting and generator membership!
    for f0, f1, f2, ell, g1, g2 in [
        (-1, 1, 0, 3, (1, 1, 0), (2, -1, 1)),
        (-1, -1, 0, 5, (-2, 1, 0), (3, 2, 1)),
        (-1, -1, 0, 7, (2, 1, 0), (3, -2, 1)),
    ]:
        _, facs = nmod_poly([f0, f1, f2, 1], ell).factor()
        facs_by_deg = {g.degree(): g for g, mult in facs}
        assert sorted((g.degree(), mult) for g, mult in facs) == [(1, 1), (2, 1)]
        assert prime_ideal_contains(g1, ell, facs_by_deg[1], f0, f1, f2)
        assert prime_ideal_contains(g2, ell, facs_by_deg[2], f0, f1, f2)
        n1 = cubic_norm(g1, f0, f1, f2)
        assert abs(n1) == ell and cubic_norm(g2, f0, f1, f2) == ell * ell
        assert cubic_mul(g1, g2, f0, f1, f2) == (n1, 0, 0)

    matrix = [
        (-31, 11, 9, -1, 1, 0, 3, (1, 1, 0), (2, -1, 1), (-1, -1), 1),
        (-23, 59, 4, -1, -1, 0, 5, (-2, 1, 0), (3, 2, 1), (1, 1), 3),
        (-23, 59, 4, -1, -1, 0, 7, (2, 1, 0), (3, -2, 1), (-1, -1), 1),
        (-23, 19, 6, -1, -1, 0, 5, (-2, 1, 0), (3, 2, 1), (-1, -1), 1),
        (-23, 19, 6, -1, -1, 0, 7, (2, 1, 0), (3, -2, 1), (-1, -1), 1),
        (-23, 43, 10, -1, -1, 0, 5, (-2, 1, 0), (3, 2, 1), (1, -1), 2),
        (-23, 43, 10, -1, -1, 0, 7, (2, 1, 0), (3, -2, 1), (-1, 1), 2),
    ]
    for disc, q, a, f0, f1, f2, ell, g1, g2, exp_signs, exp_ord in matrix:
        s1 = chi_elem(g1, q, a, f0, f1, f2)
        s2 = chi_elem(g2, q, a, f0, f1, f2)
        assert (s1, s2) == exp_signs
        ord0 = 1 + int(s1 == 1) + int(s2 == 1)
        assert ord0 == exp_ord
    print("  7. Split-prime S-unit prime-ideal factorizations & Tate order matrix (7 cases): EXACT PASS!")


def main():
    t0 = time.monotonic()
    print("=== PAPER 15: EXCEPTIONAL-UNIT FAMILY, COMPLETE q > 11 PRIMITIVITY & CERTIFICATES ===")
    root_cache = verify_base_fields()
    verify_complete_primitivity_classification(root_cache)
    verify_all_27_members_and_17_h1_certificates(root_cache)
    verify_first_layer_tower_obstruction()
    verify_split_prime_s_unit_tori()
    print(f"\nALL EXCEPTIONAL-FAMILY ALGEBRAIC CHECKS PASSED IN {time.monotonic() - t0:.2f}s!")


if __name__ == "__main__":
    main()
