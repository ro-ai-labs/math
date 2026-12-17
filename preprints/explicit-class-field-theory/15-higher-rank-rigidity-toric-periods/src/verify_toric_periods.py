"""Verification of the universal SL_3(O_K) logarithmic cup-product period (with the
corrected left-action cocycle J_s(g)(x) = log_p mu_s(g, g^{-1} x)), general odd-prime
Frobenius-normalized period G_p(X) on unramified etale cubic quotient algebras,
and exact p-adic cross-conductor local isometry laws for Paper 15.

Verifies:
  1. Purely cubic p-adic Frobenius-normalized period G_3(A_j) against independent
     quadratic-algebra powering to precision 3^100 across ALL 10 primary benchmarks
     (plus full-precision Frobenius functional equation Psi_3(A_j) G_3(Phi_3(A_j)) == 3 G_3(A_j)
     mod 3^100, and intrinsic residues G_3(A_j) mod 3^8).
  2. Negative control D = -31, j = 7: A_7 == Phi_3(A_{-3}) and Psi_3(A_{-3}) G_3(A_7) == 3 G_3(A_{-3}) mod 3^40.
  3. Multi-prime Chebyshev-Frobenius period G_p(A_{-7}) on D = -23, q = 107 at p = 5 (mod 5^30),
     p = 7 (mod 7^25), and inert p = 13 (mod 13^18), with FULL-PRECISION Frobenius functional equations.
  4. Exact p-adic cross-exponent local isometry + sharp slope congruence:
     - p = 3 on D = -23 (inert, r_3 = 13, c_3 = 1) at five pairs up to v_3 = 5 (mod 3^100);
     - p = 5 on D = -23 (full etale algebra common residue exponent r_5 = 24, c_5 = 1) at two pairs up to v_5 = 3 (mod 5^30).
  5. Corrected left-action SL_3(O_K) logarithmic 1-cocycle J_s(g)(x) = log_p mu_s(g, g^{-1} x):
     - Elementary-matrix non-fixed-point regression test (g = I + 3 E_{12}, h = I + E_{21}, x = [1:0:0])
       confirming the left cocycle identity mod 3^40 and demonstrating the naive right multiplier fails;
     - Full section-independence check on BOTH eigenlines (x_+, x_-), BOTH sections (s_1, s_2), and
       BOTH matrices (g_{-7}, h), verifying the exact undivided cup pairing
       <res(C), T_{-7}> == log_3(eps) * Y * G_3(A_{-7}) mod 3^40 (nonzero residue (45, 18, 63) mod 81).
  6. Negative-input validation regression tests (invalid M_res, inert_deg, and p).
"""
import math
import time
from flint import fmpz, fmpz_poly, nmod_poly

from verify_exceptional_family import (
    BASE_FIELDS,
    cubic_add,
    cubic_mul,
    cubic_pow_unit,
    cubic_scale,
    cubic_sub,
)

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")


def cubic_inv_mod(a, f0, f1, f2, mod):
    e0 = a
    e1 = cubic_mul(a, (0, 1, 0), f0, f1, f2, mod)
    e2 = cubic_mul(a, (0, 0, 1), f0, f1, f2, mod)
    det = (
        e0[0] * (e1[1] * e2[2] - e1[2] * e2[1])
        - e1[0] * (e0[1] * e2[2] - e0[2] * e2[1])
        + e2[0] * (e0[1] * e1[2] - e0[2] * e1[1])
    ) % mod
    idet = pow(det, -1, mod)
    return (
        ((e1[1] * e2[2] - e1[2] * e2[1]) * idet) % mod,
        (-(e0[1] * e2[2] - e0[2] * e2[1]) * idet) % mod,
        ((e0[1] * e1[2] - e0[2] * e1[1]) * idet) % mod,
    )


def chebyshev_phi_psi_p(p):
    """Return polynomial coefficients of Phi_p(X) = 2 + 2*T_p((X-2)/2) and
    Psi_p(X) = U_{p-1}((X-2)/2) = (z^p - z^{-p}) / (z - z^{-1}) for odd prime p."""
    X = fmpz_poly([0, 1])
    u = X - 2
    t0, t1 = fmpz_poly([2]), u
    u0, u1 = fmpz_poly([1]), u
    for _ in range(2, p + 1):
        t0, t1 = t1, u * t1 - t0
    for _ in range(2, p):
        u0, u1 = u1, u * u1 - u0
    phi = t1 + 2
    psi = u1
    for k in range(p):
        assert int(phi[k]) % p == 0
    assert int(phi[p]) == 1
    assert phi.derivative() == p * psi
    return [int(phi[k]) for k in range(p + 1)], [int(psi[k]) for k in range(p)]


def eval_poly_cubic(coeffs, x, f0, f1, f2, mod):
    res = (coeffs[-1] % mod, 0, 0)
    for c in reversed(coeffs[:-1]):
        res = cubic_mul(res, x, f0, f1, f2, mod)
        res = ((res[0] + c) % mod, res[1], res[2])
    return res


def floor_log_p(m, p):
    """Exact integer floor(log_p(m)) for m >= 1, p >= 2."""
    k = 0
    while m >= p:
        m //= p
        k += 1
    return k


def analytic_period_Gp(A, f0, f1, f2, p, n, inert_deg=3):
    """Purely cubic p-adic Frobenius-normalized period G_p(A) mod p^n for an odd prime p
    unramified in the etale cubic quotient R = (Z/p^N)[t]/(f) with A, A-4 invertible mod p
    and every residue-field degree dividing inert_deg.

    Computes the equivalent recentered integral around A:
      G_p(A) = -1/(A(A-4)) * int_0^{X_0 - A} (1 + u/A)^{-1/2} (1 + u/(A-4))^{-1/2} du
    where X_0 = tau_p(A) = lim Phi_p^{k * inert_deg}(A) satisfies X_0 - A in p*R.
    Every omitted term k >= M_terms has valuation >= (k + 1) - v_p(k + 1) >= n + guard.
    """
    if not isinstance(inert_deg, int) or isinstance(inert_deg, bool) or inert_deg < 1:
        raise ValueError("inert_deg must be a positive integer")
    if not isinstance(p, int) or isinstance(p, bool) or p < 3 or not fmpz(p).is_prime():
        raise ValueError("p must be an odd prime")
    if not isinstance(n, int) or isinstance(n, bool) or n < 1:
        raise ValueError("n must be a positive integer")
    fac = nmod_poly([f0, f1, f2, 1], p).factor()[1]
    if any(mult != 1 for _, mult in fac):
        raise ValueError("Ramified cubic quotient unsupported by analytic_period_Gp")
    if any(inert_deg % g.degree() != 0 for g, _ in fac):
        raise ValueError("inert_deg must be divisible by every residue-field degree mod p")

    # Exact integer dynamic guard and truncation bound:
    # For every k >= M_terms, (k + 1) - v_p(k + 1) >= (M_terms + 1) - floor_log_p(M_terms + 1, p) >= work,
    # and division by p^{v_p(k+1)} for 0 <= k < M_terms loses at most floor_log_p(M_terms, p) <= guard digits.
    guard = 10
    while True:
        work = n + guard
        M_terms = work + 1
        while (M_terms + 1) - floor_log_p(M_terms + 1, p) < work:
            M_terms += 1
        loss = floor_log_p(M_terms, p)
        if loss <= guard:
            break
        guard = loss + 2

    mod = p ** work
    phi_c, _ = chebyshev_phi_psi_p(p)
    X = (A[0] % mod, A[1] % mod, A[2] % mod)
    for _ in range(inert_deg * work):
        X = eval_poly_cubic(phi_c, X, f0, f1, f2, mod)
    X_chk = X
    for _ in range(inert_deg):
        X_chk = eval_poly_cubic(phi_c, X_chk, f0, f1, f2, mod)
    assert all((X_chk[i] - X[i]) % mod == 0 for i in range(3))

    H = cubic_sub(X, A, mod)
    assert all(x % p == 0 for x in H), "H = tau_p(A) - A must lie in p*R (unramified scope)"
    A4 = cubic_sub(A, (4, 0, 0), mod)
    D = cubic_mul(A, A4, f0, f1, f2, mod)
    invA = cubic_inv_mod(A, f0, f1, f2, mod)
    invA4 = cubic_inv_mod(A4, f0, f1, f2, mod)

    b_coeff = [1]
    for k in range(1, M_terms):
        num = math.comb(2 * k, k)
        if k & 1:
            num = -num
        b_coeff.append((num * pow(4, -k, mod)) % mod)

    left, right = [(1, 0, 0)], [(1, 0, 0)]
    pA, pA4 = (1, 0, 0), (1, 0, 0)
    for k in range(1, M_terms):
        pA = cubic_mul(pA, invA, f0, f1, f2, mod)
        pA4 = cubic_mul(pA4, invA4, f0, f1, f2, mod)
        left.append(cubic_scale(b_coeff[k], pA, mod))
        right.append(cubic_scale(b_coeff[k], pA4, mod))

    c_ser = []
    for k in range(M_terms):
        acc = (0, 0, 0)
        for j in range(k + 1):
            acc = cubic_add(acc, cubic_mul(left[j], right[k - j], f0, f1, f2, mod), mod)
        c_ser.append(acc)

    val = (0, 0, 0)
    Hpow = (1, 0, 0)
    for k in range(M_terms):
        Hpow = cubic_mul(Hpow, H, f0, f1, f2, mod)
        term = cubic_mul(c_ser[k], Hpow, f0, f1, f2, mod)
        d = k + 1
        vp = 0
        while d % p == 0:
            d //= p
            vp += 1
        pv = p ** vp
        assert all(x % pv == 0 for x in term)
        inv_d = pow(d, -1, mod)
        term_div = tuple(((x // pv) * inv_d) % mod for x in term)
        val = cubic_add(val, term_div, mod)

    invD = cubic_inv_mod(D, f0, f1, f2, mod)
    G = cubic_scale(-1, cubic_mul(val, invD, f0, f1, f2, mod), mod)
    pm = p ** n
    return tuple(x % pm for x in G)


def direct_quad_log_over_Y(A, f0, f1, f2, p, n, M_res):
    """Independent computation of log_p(Z) / Y mod p^n via powering in R[Y]/(Y^2 - D).
    Explicitly verifies M_res > 0, gcd(M_res, p) = 1, and Z^{M_res} == +1 (mod p), preventing sign flips."""
    if not isinstance(p, int) or isinstance(p, bool) or p < 3 or not fmpz(p).is_prime():
        raise ValueError("p must be an odd prime")
    if not isinstance(n, int) or isinstance(n, bool) or n < 1:
        raise ValueError("n must be a positive integer")
    if not isinstance(M_res, int) or isinstance(M_res, bool) or M_res <= 0:
        raise ValueError("M_res must be a positive integer")
    if math.gcd(M_res, p) != 1:
        raise ValueError("M_res must be prime to p")
    m = n + 2
    mod = p ** (2 * n + 4)
    D = cubic_mul(A, cubic_sub(A, (4, 0, 0), mod), f0, f1, f2, mod)
    inv2 = pow(2, -1, mod)
    Z = (cubic_scale(inv2, cubic_sub(A, (2, 0, 0), mod), mod), (inv2, 0, 0))

    def qmul(u, v):
        u0, u1 = u
        v0, v1 = v
        r0 = cubic_add(
            cubic_mul(u0, v0, f0, f1, f2, mod),
            cubic_mul(D, cubic_mul(u1, v1, f0, f1, f2, mod), f0, f1, f2, mod),
            mod,
        )
        r1 = cubic_add(
            cubic_mul(u0, v1, f0, f1, f2, mod),
            cubic_mul(u1, v0, f0, f1, f2, mod),
            mod,
        )
        return (r0, r1)

    def qpow(u, e):
        if not isinstance(e, int) or isinstance(e, bool) or e < 0:
            raise ValueError("Negative exponent unsupported")
        res = ((1, 0, 0), (0, 0, 0))
        b = u
        while e > 0:
            if e & 1:
                res = qmul(res, b)
            b = qmul(b, b)
            e >>= 1
        return res

    r = qpow(Z, M_res)
    # Strict +1 residue check (blocks silent sign flip from Z^{M_res} == -1 mod p!)
    if not all((r[0][i] - int(i == 0)) % p == 0 for i in range(3)):
        raise ValueError("Z^{M_res} != +1 (mod p)")
    if not all(x % p == 0 for x in r[1]):
        raise ValueError("Z^{M_res} odd part != 0 (mod p)")

    for _ in range(m):
        r = qpow(r, p)
    pm = p ** m
    assert all((r[0][i] - int(i == 0)) % pm == 0 for i in range(3))
    assert all(x % pm == 0 for x in r[1])
    invM = pow(M_res, -1, p ** n)
    return tuple((((x // pm) % (p ** n)) * invM) % (p ** n) for x in r[1])


def hensel_sqrt_cubic(D, y0, f0, f1, f2, p, n):
    """Hensel lift Y^2 == D (mod p^n) in (Z/p^n)[t]/(f) starting from y0 mod p."""
    mod = p ** n
    y = tuple(x % mod for x in y0)
    y2 = cubic_mul(y, y, f0, f1, f2, p)
    assert all((y2[k] - D[k]) % p == 0 for k in range(3))
    cur_p = p
    while cur_p < mod:
        next_p = min(mod, cur_p * cur_p)
        diff = cubic_sub(cubic_mul(y, y, f0, f1, f2, next_p), tuple(x % next_p for x in D), next_p)
        invy = cubic_inv_mod(tuple(x % next_p for x in y), f0, f1, f2, next_p)
        corr = cubic_scale(pow(2, -1, next_p), cubic_mul(diff, invy, f0, f1, f2, next_p), next_p)
        y = cubic_sub(tuple(x % next_p for x in y), corr, next_p)
        cur_p = next_p
    assert cubic_mul(y, y, f0, f1, f2, mod) == tuple(x % mod for x in D)
    return y


def p_val_triple(a, p, n):
    v = n
    for x in a:
        x %= p ** n
        if x != 0:
            k = 0
            while x % p == 0:
                x //= p
                k += 1
            v = min(v, k)
    return v


def verify_sl3_left_cocycle_and_cup_product():
    """Verify:
    (a) Elementary-matrix regression test for the corrected left-action cocycle
        J_s(g)(x) = log_p mu_s(g, g^{-1} x) on g = I + 3 E_{12}, h = I + E_{21}, x = [1:0:0],
        confirming J_s(gh)(x) == J_s(g)(x) + J_s(h)(g^{-1} x) mod 3^40 while the uncorrected
        right expression log_p mu_s(g, x) fails;
    (b) Full section-independence on BOTH eigenlines (x_+, x_-), BOTH sections (s_1, s_2), and
        BOTH commuting torus generators (g_{-7}, h) on D = -23, q = 107, checking the exact
        undivided cup pairing <res(C), T_{-7}> == log_3(eps) * Y * G_3(A_{-7}) mod 3^40
        with nonzero residue (45, 18, 63) mod 81."""
    f0, f1, f2 = -1, -1, 0
    n = 40
    p = 3
    mod = p ** n
    m2 = n + 2
    mod2 = p ** (2 * n + 4)
    zero = (0, 0, 0)
    one = (1, 0, 0)

    def cpow2(u, e):
        res = one
        b = u
        while e > 0:
            if e & 1:
                res = cubic_mul(res, b, f0, f1, f2, mod2)
            b = cubic_mul(b, b, f0, f1, f2, mod2)
            e >>= 1
        return res

    def log3_2(u):
        r = cpow2(u, 26)
        assert (r[0] - 1) % 3 == 0 and r[1] % 3 == 0 and r[2] % 3 == 0
        for _ in range(m2):
            r = cpow2(r, 3)
        pm = 3 ** m2
        assert (r[0] - 1) % pm == 0 and r[1] % pm == 0 and r[2] % pm == 0
        inv26 = pow(26, -1, mod)
        return (
            ((((r[0] - 1) // pm) % mod) * inv26) % mod,
            (((r[1] // pm) % mod) * inv26) % mod,
            (((r[2] // pm) % mod) * inv26) % mod,
        )

    def mat_mul2(A, B):
        out = []
        for i in range(3):
            row = []
            for j in range(3):
                acc = zero
                for k in range(3):
                    acc = cubic_add(acc, cubic_mul(A[i][k], B[k][j], f0, f1, f2, mod2), mod2)
                row.append(acc)
            out.append(tuple(row))
        return tuple(out)

    def mat_vec2(M, v):
        out = []
        for row in M:
            acc = zero
            for a, b in zip(row, v):
                acc = cubic_add(acc, cubic_mul(a, b, f0, f1, f2, mod2), mod2)
            out.append(acc)
        return tuple(out)

    def sec_max_norm(v):
        """Standard maximal-coordinate section: normalize first unit coordinate to 1."""
        for c in v:
            if any(x % 3 != 0 for x in c):
                inv_c = cubic_inv_mod(c, f0, f1, f2, mod2)
                return tuple(cubic_mul(inv_c, entry, f0, f1, f2, mod2) for entry in v), c
        raise ValueError("Non-primitive vector")

    def mu_sec(M, x_vec):
        sx, _ = sec_max_norm(x_vec)
        msx = mat_vec2(M, sx)
        _, lam = sec_max_norm(msx)
        return lam

    # (a) Elementary-matrix non-fixed-point regression test!
    # g = I + 3 E_{12}, g^{-1} = I - 3 E_{12}; h = I + E_{21}, h^{-1} = I - E_{21}; x = [1:0:0]
    three = (3, 0, 0)
    neg3 = (mod2 - 3, 0, 0)
    neg1 = (mod2 - 1, 0, 0)
    g_el = ((one, three, zero), (zero, one, zero), (zero, zero, one))
    g_inv = ((one, neg3, zero), (zero, one, zero), (zero, zero, one))
    h_el = ((one, zero, zero), (one, one, zero), (zero, zero, one))
    h_inv = ((one, zero, zero), (neg1, one, zero), (zero, zero, one))
    gh_el = mat_mul2(g_el, h_el)
    gh_inv = mat_mul2(h_inv, g_inv)
    x0 = (one, zero, zero)

    # Corrected left cocycle: J_s(M)(x) = log_3(mu_s(M, M^{-1} x))
    J_gh = log3_2(mu_sec(gh_el, mat_vec2(gh_inv, x0)))
    J_g = log3_2(mu_sec(g_el, mat_vec2(g_inv, x0)))
    J_h_ginvx = log3_2(mu_sec(h_el, mat_vec2(h_inv, mat_vec2(g_inv, x0))))
    assert J_gh == cubic_add(J_g, J_h_ginvx, mod), "Corrected left cocycle identity failed!"

    # Confirm the naive uncorrected expression log_3(mu_s(M, x)) FAILS at (g_el, h_el, x0)!
    bad_gh = log3_2(mu_sec(gh_el, x0))
    bad_g = log3_2(mu_sec(g_el, x0))
    bad_h = log3_2(mu_sec(h_el, mat_vec2(g_inv, x0)))
    assert bad_gh != cubic_add(bad_g, bad_h, mod) and bad_gh == log3_2((4, 0, 0))

    # (b) Full torus cup-product check on D = -23, j = -7, q = 107 with BOTH sections & BOTH eigenlines
    eps = (0, 1, 0)
    A = cubic_pow_unit(eps, -7, f0, f1, f2)
    D = cubic_mul(A, cubic_sub(A, (4, 0, 0)), f0, f1, f2)
    Y2 = hensel_sqrt_cubic(D, (1, 0, 1), f0, f1, f2, p, 2 * n + 4)
    inv2_2 = pow(2, -1, mod2)
    A2 = tuple(x % mod2 for x in A)
    Wp2 = cubic_scale(inv2_2, cubic_add(A2, Y2, mod2), mod2)
    Wm2 = cubic_scale(inv2_2, cubic_sub(A2, Y2, mod2), mod2)
    assert cubic_mul(Wp2, Wm2, f0, f1, f2, mod2) == A2

    Ainv2 = cubic_inv_mod(A2, f0, f1, f2, mod2)
    eps2_inv2 = cubic_inv_mod(cubic_mul(eps, eps, f0, f1, f2, mod2), f0, f1, f2, mod2)
    negA2 = cubic_scale(-1, A2, mod2)
    g_mat = ((zero, negA2, zero), (one, A2, zero), (zero, zero, Ainv2))
    h_mat = ((eps, zero, zero), (zero, eps, zero), (zero, zero, eps2_inv2))
    assert mat_mul2(g_mat, h_mat) == mat_mul2(h_mat, g_mat)

    xp_s1 = (cubic_sub(Wp2, A2, mod2), one, zero)
    xm_s1 = (cubic_sub(Wm2, A2, mod2), one, zero)
    u_sec1, u_sec2 = (1, 1, 0), (2, 0, 1)
    xp_s2 = tuple(cubic_mul(u_sec1, c, f0, f1, f2, mod2) for c in xp_s1)
    xm_s2 = tuple(cubic_mul(u_sec2, c, f0, f1, f2, mod2) for c in xm_s1)

    def get_fixed_mult(M, v):
        mv = mat_vec2(M, v)
        lam = cubic_mul(mv[1], cubic_inv_mod(v[1], f0, f1, f2, mod2), f0, f1, f2, mod2)
        for k in range(3):
            assert mv[k] == cubic_mul(lam, v[k], f0, f1, f2, mod2)
        return lam

    for xp_s, xm_s in [(xp_s1, xm_s1), (xp_s2, xm_s2)]:
        assert get_fixed_mult(g_mat, xp_s) == Wp2
        assert get_fixed_mult(g_mat, xm_s) == Wm2
        assert get_fixed_mult(h_mat, xp_s) == eps
        assert get_fixed_mult(h_mat, xm_s) == eps

    lWp = log3_2(Wp2)
    lWm = log3_2(Wm2)
    leps = log3_2(eps)
    cup = cubic_sub(
        cubic_mul(lWp, leps, f0, f1, f2, mod),
        cubic_mul(leps, lWm, f0, f1, f2, mod),
        mod,
    )
    G3 = analytic_period_Gp(A, f0, f1, f2, p=3, n=n, inert_deg=3)
    Y_mod = tuple(x % mod for x in Y2)
    YG3 = cubic_mul(Y_mod, G3, f0, f1, f2, mod)
    rhs = cubic_mul(leps, YG3, f0, f1, f2, mod)
    assert cup == rhs
    assert tuple(x % 81 for x in cup) == (45, 18, 63)
    print(f"  5. Corrected left-action SL_3(O_K) cocycle regression + cup pairing mod 3^{n} (mod 81 = (45,18,63)): EXACT PASS!")


def main():
    t0 = time.monotonic()
    print("=== PAPER 15: FROBENIUS-NORMALIZED TORIC PERIODS G_p(X) & CROSS-CONDUCTOR ISOMETRY ===")

    # 1. Exact mod 3^100 test + FULL mod 3^100 Frobenius FE across all 10 primary benchmarks!
    # Columns: (D_K, j, q, inert_deg, M_res, intrinsic_G3_mod_3^8)
    bench_100 = [
        (-23, 1, 59, 3, 728, (1689, 3294, 5934)),
        (-23, -5, 19, 3, 728, (5529, 2169, 1299)),
        (-23, -3, 43, 3, 728, (5079, 2676, 783)),
        (-44, 1, 43, 3, 728, (1137, 3081, 5106)),
        (-31, -3, 11, 2, 80, (6351, 4800, 243)),
        (-23, -1, 79, 3, 728, (3942, 6045, 5184)),
        (-23, -7, 107, 3, 728, (4395, 5424, 1725)),
        (-23, -11, 167, 3, 728, (5241, 678, 4053)),
        (-23, -9, 223, 3, 728, (348, 1182, 4419)),
        (-23, -15, 223, 3, 728, (339, 2367, 4461)),
    ]
    n_prec = 100
    mod100 = 3 ** n_prec
    phi3, psi3 = chebyshev_phi_psi_p(3)
    for disc, j, q, indeg, M_res, exp_intrinsic_mod8 in bench_100:
        f0, f1, f2 = BASE_FIELDS[disc]
        A = cubic_pow_unit((0, 1, 0), j, f0, f1, f2)
        G3 = analytic_period_Gp(A, f0, f1, f2, p=3, n=n_prec, inert_deg=indeg)
        L3 = direct_quad_log_over_Y(A, f0, f1, f2, p=3, n=n_prec, M_res=M_res)
        assert G3 == L3
        # Full-precision Frobenius functional equation mod 3^100!
        PhiA = eval_poly_cubic(phi3, tuple(x % mod100 for x in A), f0, f1, f2, mod100)
        PsiA = eval_poly_cubic(psi3, tuple(x % mod100 for x in A), f0, f1, f2, mod100)
        G3_Phi = analytic_period_Gp(PhiA, f0, f1, f2, p=3, n=n_prec, inert_deg=indeg)
        assert cubic_mul(PsiA, G3_Phi, f0, f1, f2, mod100) == cubic_scale(3, G3, mod100)

        g8 = tuple(x % 6561 for x in G3)
        assert g8 == exp_intrinsic_mod8, f"Intrinsic G3 mod 3^8 mismatch at {(disc, j, q)}: {g8}"
        print(f"  1. D={disc:3d} j={j:3d} q={q:3d}: G_3(A_j) == log_3(Z_j)/Y & Frobenius FE mod 3^{n_prec} EXACT! (intrinsic mod 3^8 = {g8})")

    # Scalar Q_27 benchmarks on the two 3-split D=-23 fields: (-23, 59) mod 3^12 & (-23, 107) mod 3^8
    for j, q, y0, exp8, exp12 in [
        (1, 59, (2, 2, 2), (2178, 942, 2517), (448326, 374919, 258396)),
        (-7, 107, (1, 0, 1), (5697, 2394, 4893), None),
    ]:
        f0, f1, f2 = -1, -1, 0
        A = cubic_pow_unit((0, 1, 0), j, f0, f1, f2)
        D = cubic_mul(A, cubic_sub(A, (4, 0, 0)), f0, f1, f2)
        Y12 = hensel_sqrt_cubic(D, y0, f0, f1, f2, 3, 12)
        G12 = analytic_period_Gp(A, f0, f1, f2, p=3, n=12, inert_deg=3)
        logZ12 = cubic_mul(Y12, G12, f0, f1, f2, 3 ** 12)
        assert tuple(x % 6561 for x in logZ12) == exp8
        if exp12 is not None:
            assert logZ12 == exp12
    print("  1b. Scalar Q_27 benchmarks (-23, 59 mod 3^12 & -23, 107 mod 3^8): EXACT!")

    # 2. Negative control D = -31, j = 7: A_7 == Phi_3(A_{-3}) and Psi_3(A_{-3})*G_3(A_7) == 3*G_3(A_{-3}) mod 3^40
    f0, f1, f2 = -1, 1, 0
    A_m3 = cubic_pow_unit((0, 1, 0), -3, f0, f1, f2)
    A_7 = cubic_pow_unit((0, 1, 0), 7, f0, f1, f2)
    G_m3 = analytic_period_Gp(A_m3, f0, f1, f2, p=3, n=40, inert_deg=2)
    G_7 = analytic_period_Gp(A_7, f0, f1, f2, p=3, n=40, inert_deg=2)
    mod40 = 3 ** 40
    assert eval_poly_cubic(phi3, tuple(x % mod40 for x in A_m3), f0, f1, f2, mod40) == tuple(x % mod40 for x in A_7)
    Psi_m3 = eval_poly_cubic(psi3, tuple(x % mod40 for x in A_m3), f0, f1, f2, mod40)
    assert cubic_mul(Psi_m3, G_7, f0, f1, f2, mod40) == cubic_scale(3, G_m3, mod40)
    print("  2. Negative control D=-31, j=7: A_7 == Phi_3(A_{-3}) & Psi_3(A_{-3})*G_3(A_7) == 3*G_3(A_{-3}) mod 3^40 EXACT!")

    # 3. General odd-prime p Chebyshev-Frobenius period G_p(A_{-7}) + FULL-PRECISION FE on D=-23, q=107
    f0, f1, f2 = -1, -1, 0
    A_107 = cubic_pow_unit((0, 1, 0), -7, f0, f1, f2)
    for p, n_p, indeg, M_res, exp_mod4 in [
        (5, 30, 2, 624, (245, 450, 395)),
        (7, 25, 2, 2400, (1176, 749, 658)),
        (13, 18, 3, 13**6 - 1, (22945, 27196, 10036)),
    ]:
        Gp = analytic_period_Gp(A_107, f0, f1, f2, p=p, n=n_p, inert_deg=indeg)
        Lp = direct_quad_log_over_Y(A_107, f0, f1, f2, p=p, n=n_p, M_res=M_res)
        assert Gp == Lp
        assert tuple(x % (p ** 4) for x in Gp) == exp_mod4
        phip, psip = chebyshev_phi_psi_p(p)
        mp = p ** n_p
        PhiA = eval_poly_cubic(phip, tuple(x % mp for x in A_107), f0, f1, f2, mp)
        PsiA = eval_poly_cubic(psip, tuple(x % mp for x in A_107), f0, f1, f2, mp)
        Gp_Phi = analytic_period_Gp(PhiA, f0, f1, f2, p=p, n=n_p, inert_deg=indeg)
        assert cubic_mul(PsiA, Gp_Phi, f0, f1, f2, mp) == cubic_scale(p, Gp, mp)
        print(f"  3. General odd prime p={p:2d} (D=-23, q=107): G_{p}(A_-7) == log_{p}(Z_-7)/Y & FE mod {p}^{n_p} EXACT! (mod p^4={exp_mod4})")

    # 4. Exact cross-conductor local isometry + sharp slope congruence at p = 3 AND p = 5 on D = -23!
    f0, f1, f2 = -1, -1, 0
    b13 = cubic_pow_unit((0, 1, 0), 13, f0, f1, f2)
    assert tuple(x % 9 for x in b13) == (7, 3, 0)
    assert p_val_triple(cubic_sub(b13, (1, 0, 0)), 3, 10) == 1

    def pow_mod_23(e, mod_val):
        base = (0, 1, 0) if e >= 0 else (mod_val - 1, 0, 1)
        e = abs(e)
        res = (1, 0, 0)
        while e > 0:
            if e & 1:
                res = cubic_mul(res, base, f0, f1, f2, mod_val)
            base = cubic_mul(base, base, f0, f1, f2, mod_val)
            e >>= 1
        return res

    mod3_110 = 3 ** 110
    for j, k, exp_v in [(1, -25, 1), (-5, -31, 1), (-31, -265, 3), (-33, -267, 3), (1, -2105, 5)]:
        assert (j - k) % 13 == 0
        Aj, Ak = pow_mod_23(j, mod3_110), pow_mod_23(k, mod3_110)
        vX = p_val_triple(cubic_sub(Aj, Ak, mod3_110), 3, 100)
        Gj = analytic_period_Gp(Aj, f0, f1, f2, p=3, n=100, inert_deg=3)
        Gk = analytic_period_Gp(Ak, f0, f1, f2, p=3, n=100, inert_deg=3)
        dG = cubic_sub(Gj, Gk, mod100)
        vG = p_val_triple(dG, 3, 100)
        assert vX == exp_v and vG == exp_v
        dA = cubic_sub(Aj, Ak, mod100)
        Dj = cubic_mul(Aj, cubic_sub(Aj, (4, 0, 0), mod100), f0, f1, f2, mod100)
        lin = cubic_mul(dA, cubic_inv_mod(Dj, f0, f1, f2, mod100), f0, f1, f2, mod100)
        assert p_val_triple(cubic_sub(dG, lin, mod100), 3, 100) >= exp_v + 1
        print(f"  4a. Cross-conductor isometry p=3 D=-23 (j={j:5d}, k={k:5d}): v_3 = {vG} (+ sharp slope) EXACT!")

    # Also test p = 5 cross-exponent local isometry on D = -23 (full etale algebra
    # common residue exponent r_5 = 24, b^24 == 1 + 15*b mod 25 => c_5 = 1)!
    # Note: (-7, -607) has composite N(4 - beta^{-607}), testing Theorem 1.5(c) at arbitrary exponents.
    b24 = cubic_pow_unit((0, 1, 0), 24, f0, f1, f2)
    assert tuple(x % 25 for x in b24) == (1, 15, 0)
    assert tuple(x % 5 for x in cubic_pow_unit((0, 1, 0), 8, f0, f1, f2)) != (1, 0, 0)
    assert tuple(x % 5 for x in cubic_pow_unit((0, 1, 0), 12, f0, f1, f2)) != (1, 0, 0)
    mod5_30 = 5 ** 30
    mod5_35 = 5 ** 35
    for j, k, exp_v in [(-7, -31, 1), (-7, -607, 3)]:
        assert (j - k) % 24 == 0
        Aj, Ak = pow_mod_23(j, mod5_35), pow_mod_23(k, mod5_35)
        vX = p_val_triple(cubic_sub(Aj, Ak, mod5_35), 5, 30)
        Gj = analytic_period_Gp(Aj, f0, f1, f2, p=5, n=30, inert_deg=2)
        Gk = analytic_period_Gp(Ak, f0, f1, f2, p=5, n=30, inert_deg=2)
        dG = cubic_sub(Gj, Gk, mod5_30)
        vG = p_val_triple(dG, 5, 30)
        assert vX == exp_v and vG == exp_v
        dA = cubic_sub(Aj, Ak, mod5_30)
        Dj = cubic_mul(Aj, cubic_sub(Aj, (4, 0, 0), mod5_30), f0, f1, f2, mod5_30)
        lin = cubic_mul(dA, cubic_inv_mod(Dj, f0, f1, f2, mod5_30), f0, f1, f2, mod5_30)
        assert p_val_triple(cubic_sub(dG, lin, mod5_30), 5, 30) >= exp_v + 1
        print(f"  4b. Cross-exponent isometry p=5 D=-23 (full etale r_5=24, j={j:5d}, k={k:5d}): v_5 = {vG} (+ sharp slope) EXACT!")

    # 5. Corrected left-action SL_3(O_K) cocycle regression + cup-product pairing check
    verify_sl3_left_cocycle_and_cup_product()

    # 6. Negative-input validation regression tests (reject invalid M_res, inert_deg, p)
    for bad_M in (7, -728, 0, 3):
        try:
            direct_quad_log_over_Y((0, 1, 0), -1, -1, 0, 3, 8, bad_M)
        except ValueError:
            pass
        else:
            raise AssertionError(f"direct_quad_log_over_Y failed to reject M_res={bad_M}")
    for bad_deg in (0, -1, 2):
        try:
            analytic_period_Gp((0, 1, 0), -1, -1, 0, 3, 8, inert_deg=bad_deg)
        except ValueError:
            pass
        else:
            raise AssertionError(f"analytic_period_Gp failed to reject inert_deg={bad_deg}")
    for bad_p in (2, 4, 23):  # p=2 even, p=4 composite, p=23 ramified in D=-23
        try:
            analytic_period_Gp((0, 1, 0), -1, -1, 0, bad_p, 4, inert_deg=3)
        except ValueError:
            pass
        else:
            raise AssertionError(f"analytic_period_Gp failed to reject p={bad_p}")
    print("  6. Negative-input validation regressions (M_res in {7,-728,0,3}, inert_deg in {0,-1,2}, p in {2,4,23}): PASS!")

    print(f"\nALL TORIC PERIOD & CROSS-CONDUCTOR CHECKS PASSED IN {time.monotonic() - t0:.2f}s!")


if __name__ == "__main__":
    main()
