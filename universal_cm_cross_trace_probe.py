#!/usr/bin/env python3
"""Universal p-adic Elliptic-Unit Cross-Trace Theorem across ALL 9 class-number-1
CM discriminants D in {-3, -4, -7, -8, -11, -19, -43, -67, -163}.

Tests, for every Heegner discriminant D with h(O_K) = 1:
  1. Exact verification of j(tau_D) = j_D via 120-digit Jacobi theta functions,
     and exact minimal short Weierstrass model E_D: y^2 = x^3 + a*x + b.
  2. Finding an ordinary prime-order reduction E_D(F_p) of order n = N(pi_p - 1)
     with p, n > 3 distinct primes and p not dividing 6*Delta(E_D).
  3. Computing the exact global complex cross-traces over H = ker[alpha] on C/Lambda_D
     at 120-digit precision for:
       - Y_k   = F_y(k)          (div on E[2], ord = -3, res = -1/(2k^3))
       - U_k   = F_{psi3/y^3}(k) (div on E[2] U E[3], ord = +1, res = -k/2)
       - U_k^* = F_{y^3/psi3}(k) (div on E[2] U E[3], ord = -1, res = -1/(2k))
       - M_{k,T} = F_{y/(x-e)}(k) whenever E_D has a Q-rational 2-torsion point T=(e,0)
         (D = -4, -7, -8; div on E[2], ord = -1, res = -1/(2k))
       - X_k   = F_x(k)          (control: integral ONLY when x=0 is torsion, i.e. D=-3,-4;
         FAILS integrality for D = -7, -8, -11, -19, -43, -67, -163!)
  4. Independent p-adic canonical-lift computation in E_D(Z/p^s Z) using ONLY
     (p, n, G, R), verifying exact agreement with the complex O_K algebraic integers
     modulo p^s (under the chosen embedding O_K -> Z_p sending pi_p -> 0 mod p).
"""
from __future__ import annotations

import json
import math
from math import gcd, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))

import mpmath as mp
import sympy as sp


# All 9 Heegner class-number-1 discriminants and their exact j-invariants.
HEEGNER_LIST = [
    (-3, 0),
    (-4, 1728),
    (-7, -3375),
    (-8, 8000),
    (-11, -32768),
    (-19, -884736),
    (-43, -884736000),
    (-67, -147197952000),
    (-163, -262537412640768000),
]


def minimal_short_weierstrass(D: int, j_val: int) -> tuple[int, int]:
    """Return a clean integer model y^2 = x^3 + a*x + b with j(E) = j_val."""
    if D == -3:
        return (0, 7)
    if D == -4:
        return (1, 0)
    k = j_val - 1728
    a = -3 * j_val * k
    b = 2 * j_val * (k * k)
    # Strip maximal u^4 | a and u^6 | b
    g = gcd(abs(a), abs(b))
    for fac, _ in sp.factorint(g).items():
        while a % (fac**4) == 0 and b % (fac**6) == 0:
            a //= fac**4
            b //= fac**6
    # Verify exact j-invariant
    num = 1728 * 4 * (a**3)
    den = 4 * (a**3) + 27 * (b**2)
    assert den != 0 and num == j_val * den
    return (int(a), int(b))


def cornacchia_cm(D: int, p: int) -> tuple[int, int] | None:
    """Solve 4p = t^2 + |D| v^2 with t > 0, v > 0 (when D is a square mod 4p)."""
    absD = -D
    if p == 2 or absD % p == 0:
        return None
    if sp.jacobi_symbol(D, p) != 1:
        return None
    # Find r0 with r0^2 == D (mod 4p)
    r = sp.sqrt_mod(D % p, p)
    if r is None:
        return None
    if (r - D) % 2 != 0:
        r = p - r
    if (r * r - D) % (4 * p) != 0:
        # Adjust mod 2p if needed
        for cand in (r, p - r, r + p, 2 * p - r):
            if (cand * cand - D) % (4 * p) == 0:
                r = cand
                break
    r0, r1 = 2 * p, r
    lim = isqrt(4 * p)
    while r1 > lim:
        r0, r1 = r1, r0 % r1
    rem = 4 * p - r1 * r1
    if rem % absD != 0:
        return None
    v2 = rem // absD
    v = isqrt(v2)
    if v * v != v2:
        return None
    return (int(r1), int(v))


def count_points_fp(a: int, b: int, p: int) -> int:
    """Exact point count #E(F_p) via Legendre symbols."""
    a_m, b_m = a % p, b % p
    total = 1
    for x in range(p):
        rhs = (pow(x, 3, p) + a_m * x + b_m) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            total += 2
    return total


def ok_div(num: tuple[int, int], den: tuple[int, int], D: int) -> tuple[int, int] | None:
    """Exact division num / den in O_K = Z + Z*theta, returning None if not divisible."""
    a, b = num
    c, d = den
    if D == -3:
        # theta^2 + theta + 1 = 0, conj(c + d*th) = (c - d) - d*th, norm = c^2 - cd + d^2
        N = c * c - c * d + d * d
        # (a + b*th)((c - d) - d*th) = a(c-d) + (b(c-d) - ad)*th - bd*(-th-1)
        r0 = a * (c - d) + b * d
        r1 = b * c - a * d
    elif D % 4 == 1:
        # theta^2 - theta + q = 0, q=(1-D)/4, conj(c + d*th) = (c + d) - d*th
        q = (1 - D) // 4
        N = c * c + c * d + q * d * d
        # (a + b*th)((c + d) - d*th) = a(c+d) + (b(c+d) - ad)*th - bd*(th - q)
        r0 = a * (c + d) + q * b * d
        r1 = b * c - a * d
    else:
        # theta^2 + q = 0, q = -D/4, conj(c + d*th) = c - d*th
        q = (-D) // 4
        N = c * c + q * d * d
        r0 = a * c + q * b * d
        r1 = b * c - a * d
    if N == 0 or r0 % N != 0 or r1 % N != 0:
        return None
    return (r0 // N, r1 // N)


def ok_norm(x: tuple[int, int], D: int) -> int:
    a, b = x
    if D == -3:
        return a * a - a * b + b * b
    if D % 4 == 1:
        return a * a + a * b + ((1 - D) // 4) * b * b
    return a * a + ((-D) // 4) * b * b


def factor_alpha_from_pi_minus_1(pi_coords: tuple[int, int], D: int, order_E: int):
    """If order_E = c * n with c in {1, 2, 4} and n > 11 prime, return (c, n, alpha_coords)
    such that alpha | (pi_p - 1) in O_K and N(alpha) = n.
    """
    pm1 = (pi_coords[0] - 1, pi_coords[1])
    assert ok_norm(pm1, D) == order_E
    for c in (1, 2, 4):
        if order_E % c != 0:
            continue
        n = order_E // c
        if n <= 11 or not sp.isprime(n):
            continue
        if c == 1:
            return (1, n, pm1)
        # Candidate norm-2 / norm-4 elements gamma in O_K
        if D == -4:
            gammas = [(1, 1)] if c == 2 else [(2, 0)]
        elif D == -7:
            gammas = [(0, 1), (1, -1)] if c == 2 else [(2, 0), (-1, 1), (1, 1)]
        elif D == -8:
            gammas = [(0, 1)] if c == 2 else [(2, 0)]
        else:
            gammas = [(2, 0)] if c == 4 else []
        for g in gammas:
            q = ok_div(pm1, g, D)
            if q is not None and ok_norm(q, D) == n:
                return (c, n, q)
    return None


def find_prime_order_curve(D: int, a0: int, b0: int, p_min: int = 31, p_max: int = 4000):
    """Find a twist E: y^2 = x^3 + a*x + b and prime p with #E(F_p) = c * n,
    c in {1, 2, 4}, n > 11 prime, n != p, p not dividing 6*Delta(E), and
    exact prime element alpha | (pi_p - 1) of norm n.
    """
    p = sp.nextprime(p_min - 1)
    while p <= p_max:
        sol = cornacchia_cm(D, p)
        if sol is not None:
            t_abs, v_abs = sol
            if D == -4:
                models = [(a_cand, 0) for a_cand in (1, 2, 3, 5, -1, -2, -3)]
            elif D == -3:
                models = [(0, 7)]
            else:
                models = [(a0 * d * d, b0 * d * d * d) for d in (1, -1, 2, -2, 3, -3, 5)]
            for a, b in models:
                disc = -16 * (4 * a**3 + 27 * b**2)
                if disc % p == 0:
                    continue
                order_E = count_points_fp(a, b, p)
                t = p + 1 - order_E
                pi_coords = None
                if D == -4:
                    a_g, b_g = t_abs // 2, v_abs
                    if abs(t) == 2 * a_g:
                        pi_coords = (t // 2, b_g)
                    elif abs(t) == 2 * b_g:
                        pi_coords = (t // 2, a_g)
                elif D == -3:
                    rem = 4 * p - t * t
                    if rem > 0 and rem % 3 == 0:
                        w = isqrt(rem // 3)
                        if 3 * w * w == rem and (t + w) % 2 == 0:
                            pi_coords = ((t + w) // 2, w)
                elif D % 4 == 1:
                    if abs(t) == t_abs and (t - v_abs) % 2 == 0:
                        pi_coords = ((t - v_abs) // 2, v_abs)
                else:
                    if abs(t) == t_abs and t % 2 == 0:
                        pi_coords = (t // 2, v_abs)
                if pi_coords is None:
                    continue
                if ok_norm(pi_coords, D) != p:
                    continue
                fac = factor_alpha_from_pi_minus_1(pi_coords, D, order_E)
                if fac is not None:
                    c, n, alpha_coords = fac
                    if n != p:
                        return (int(p), int(order_E), int(c), int(n), int(a), int(b), int(t), pi_coords, alpha_coords)
        p = sp.nextprime(p)
    raise RuntimeError(f"No suitable curve found for D={D}")


def ec_add_proj_mod_M(P, Q, a: int, b: int, M: int):
    """Complete projective addition on y^2 = x^3 + a*x + b over Z/M Z (Renes-Costello-Batina Alg 1)."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % M
    t0 = (X1 * X2) % M
    t1 = (Y1 * Y2) % M
    t2 = (Z1 * Z2) % M
    t3 = (X1 + Y1) % M
    t4 = (X2 + Y2) % M
    t3 = (t3 * t4) % M
    t4 = (t0 + t1) % M
    t3 = (t3 - t4) % M
    t4 = (X1 + Z1) % M
    t5 = (X2 + Z2) % M
    t4 = (t4 * t5) % M
    t5 = (t0 + t2) % M
    t4 = (t4 - t5) % M
    t5 = (Y1 + Z1) % M
    X3 = (Y2 + Z2) % M
    t5 = (t5 * X3) % M
    X3 = (t1 + t2) % M
    t5 = (t5 - X3) % M
    Z3 = (a * t4) % M
    X3 = (b3 * t2) % M
    Z3 = (X3 + Z3) % M
    X3 = (t1 - Z3) % M
    Z3 = (t1 + Z3) % M
    Y3 = (X3 * Z3) % M
    t1 = (t0 + t0) % M
    t1 = (t1 + t0) % M
    t2 = (a * t2) % M
    t4 = (b3 * t4) % M
    t1 = (t1 + t2) % M
    t2 = (t0 - t2) % M
    t2 = (a * t2) % M
    t4 = (t4 + t2) % M
    t0 = (t1 * t4) % M
    Y3 = (Y3 + t0) % M
    t0 = (t5 * t4) % M
    X3 = (t3 * X3) % M
    X3 = (X3 - t0) % M
    t0 = (t3 * t1) % M
    Z3 = (t5 * Z3) % M
    Z3 = (Z3 + t0) % M
    return (X3, Y3, Z3)


def ec_mul_proj_mod_M(k: int, P, a: int, b: int, M: int):
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_proj_mod_M(R, Q, a, b, M)
        Q = ec_add_proj_mod_M(Q, Q, a, b, M)
        k >>= 1
    return R


def canonical_lift_point(x0: int, y0: int, a: int, b: int, p: int, n: int, prec: int):
    """Exact unique order-n canonical lift in E(Z/p^prec Z) via [p^{prec-1}] projection."""
    M = p**prec
    # Hensel lift y from y^2 = x0^3 + a*x0 + b mod p^prec
    y = y0 % p
    mod = p
    for _ in range(prec - 1):
        mod *= p
        f = (y * y - (x0**3 + a * x0 + b)) % mod
        inv2y = pow(2 * y, -1, mod)
        y = (y - f * inv2y) % mod
    P0 = (x0 % M, y % M, 1)
    # Project onto exact n-torsion: kill the formal-group part of order p^{prec-1}
    pe = p ** (prec - 1)
    inv_pe = pow(pe, -1, n)
    P_tor = ec_mul_proj_mod_M(inv_pe, ec_mul_proj_mod_M(pe, P0, a, b, M), a, b, M)
    # Verify exact order n and reduction mod p
    O_chk = ec_mul_proj_mod_M(n, P_tor, a, b, M)
    assert O_chk[0] % M == 0 and O_chk[2] % M == 0 and gcd(O_chk[1], p) == 1
    invZ = pow(P_tor[2], -1, M)
    ax, ay = (P_tor[0] * invZ) % M, (P_tor[1] * invZ) % M
    assert ax % p == x0 % p and ay % p == y0 % p
    assert (ay * ay - (ax**3 + a * ax + b)) % M == 0
    return (ax, ay, 1)


def weierstrass_setup(D: int, a: int, b: int):
    """Set up 120-digit Weierstrass lattice C/(w1*Z + w2*Z) matching y^2 = x^3 + a*x + b.

    Specifically:
      tau = (1 + sqrt(D))/2 if D == 1 mod 4 (with D=-3 using omega=(-1+sqrt(-3))/2),
      tau = sqrt(D)/2       if D == 0 mod 4.
    Compute g2(tau), g3(tau) for lattice Z + Z*tau via q-series, verify j(tau) = j_D,
    and solve for the exact complex scaling factor lambda so that
      wp_E(z) = lambda^2 * wp_1(lambda*z) satisfies (wp_E'/2)^2 = wp_E^3 + a*wp_E + b.
    Wait: (wp'/2)^2 = wp^3 - (g2/4)*wp - (g3/4), so we need:
      -lambda^4 * g2(tau)/4 = a   AND   -lambda^6 * g3(tau)/4 = b.
    """
    if D == -3:
        tau = (mp.mpf(-1) + mp.mpc(0, mp.sqrt(3))) / 2
    elif D % 4 == 1:
        tau = (mp.mpf(1) + mp.mpc(0, mp.sqrt(-D))) / 2
    else:
        tau = mp.mpc(0, mp.sqrt(-D)) / 2

    q = mp.exp(2 * mp.pi * mp.j * tau)
    # Exact Eisenstein series E4(q), E6(q):
    # E4 = 1 + 240 * sum_{m>=1} m^3 q^m / (1 - q^m)
    # E6 = 1 - 504 * sum_{m>=1} m^5 q^m / (1 - q^m)
    E4 = mp.mpc(1)
    E6 = mp.mpc(1)
    qm = q
    for m in range(1, 300):
        if abs(qm) < mp.mpf("1e-135"):
            break
        term = qm / (1 - qm)
        E4 += 240 * (m**3) * term
        E6 -= 504 * (m**5) * term
        qm *= q

    # For lattice Z + Z*tau: g2 = (4*pi^4/3)*E4, g3 = (8*pi^6/27)*E6
    pi = mp.pi
    g2_1 = (4 * pi**4 / 3) * E4
    g3_1 = (8 * pi**6 / 27) * E6
    j_tau = 1728 * (E4**3) / (E4**3 - E6**2)

    # Solve -lam^4 * g2_1 / 4 = a  and  -lam^6 * g3_1 / 4 = b
    if D == -3:
        # a = 0, -lam^6 * g3_1 / 4 = b
        lam = (-4 * mp.mpf(b) / g3_1) ** (mp.mpf(1) / 6)
    elif D == -4:
        # b = 0, -lam^4 * g2_1 / 4 = a
        lam = (-4 * mp.mpf(a) / g2_1) ** (mp.mpf(1) / 4)
    else:
        # lam^2 = (b / a) * (g2_1 / g3_1)
        lam2 = (mp.mpf(b) / mp.mpf(a)) * (g2_1 / g3_1)
        lam = mp.sqrt(lam2)
        # Verify both equations
        err_a = abs(-lam**4 * g2_1 / 4 - a)
        err_b = abs(-lam**6 * g3_1 / 4 - b)
        assert err_a < mp.mpf("1e-90") * max(1, abs(a)), f"err_a={err_a}"
        assert err_b < mp.mpf("1e-90") * max(1, abs(b)), f"err_b={err_b}"

    # Precompute Jacobi theta constants for lattice Z + Z*tau (nome q_th = exp(i*pi*tau))
    q_th = mp.exp(mp.pi * mp.j * tau)
    th2_0 = mp.jtheta(2, 0, q_th)
    th3_0 = mp.jtheta(3, 0, q_th)
    th4_0 = mp.jtheta(4, 0, q_th)
    th1_d0 = mp.jtheta(1, 0, q_th, 1)
    e1_1 = (pi**2 / 3) * (th3_0**4 + th4_0**4)
    # Check wp_1(u) = e1_1 + (pi * th3_0 * th4_0 * jtheta(2, pi*u, q_th) / jtheta(1, pi*u, q_th))^2
    # Wait: verify with half-period u = 1/2: jtheta(2, pi/2) = 0 -> wp_1(1/2) = e1_1.
    # Better: use universal formula wp_1(u) = -(d/du)^2 log jtheta(1, pi*u, q_th) - eta1_1
    # where eta1_1 = -pi^2/3 * th1'''(0)/th1'(0)! Let's verify directly on a random point!
    th1_ddd0 = mp.jtheta(1, 0, q_th, 3)
    eta1_1 = -(pi**2 / 3) * (th1_ddd0 / th1_d0)  # wait: check sign on u = 0.2 + 0.3j!

    def wp_and_dwp_unit(u):
        """Return (wp_1(u), wp_1'(u)) for lattice Z + Z*tau."""
        v = pi * u
        t0 = mp.jtheta(1, v, q_th, 0)
        t1 = mp.jtheta(1, v, q_th, 1)
        t2 = mp.jtheta(1, v, q_th, 2)
        t3 = mp.jtheta(1, v, q_th, 3)
        # (log t0)' = pi * t1 / t0
        # (log t0)'' = pi^2 * (t2*t0 - t1^2) / t0^2
        # (log t0)''' = pi^3 * (t3*t0^2 - 3*t2*t1*t0 + 2*t1^3) / t0^3
        # wp_1(u) = -(log t0)'' + c0, where near u=0:
        # t0(v) = t1_0 v + t3_0 v^3 / 6 + ..., log t0 = log(t1_0 v) + (t3_0/(6 t1_0)) v^2 + ...
        # -(log t0)'' = 1/u^2 - (t3_0/(3 t1_0)) pi^2 + O(u^2)
        # Since wp_1(u) = 1/u^2 + O(u^2), c0 = +(t3_0/(3 t1_0)) pi^2!
        c0 = (pi**2 / 3) * (th1_ddd0 / th1_d0)
        wp1 = -(pi**2) * (t2 * t0 - t1 * t1) / (t0 * t0) + c0
        dwp1 = -(pi**3) * (t3 * t0 * t0 - 3 * t2 * t1 * t0 + 2 * t1**3) / (t0**3)
        return wp1, dwp1

    # Self-test on u = 0.17 + 0.23j
    u_test = mp.mpc("0.17", "0.23")
    wp_t, dwp_t = wp_and_dwp_unit(u_test)
    x_t = (lam**2) * wp_t
    y_t = (lam**3) * dwp_t / 2
    curve_err = abs(y_t**2 - (x_t**3 + a * x_t + b))
    assert curve_err < mp.mpf("1e-95") * max(1, abs(x_t**3)), f"Weierstrass err={curve_err}"

    def eval_xy(u):
        wp1, dwp1 = wp_and_dwp_unit(u)
        return (lam**2) * wp1, (lam**3) * dwp1 / 2

    return tau, j_tau, eval_xy


def recognize_ok(val: mp.mpc, D: int, tol: str = "1e-50") -> tuple[bool, int, int, float]:
    """Recognize val in O_K = Z + Z*theta and return (is_integral, c0, c1, resid)."""
    if D == -3:
        theta = (mp.mpf(-1) + mp.mpc(0, mp.sqrt(3))) / 2
    elif D % 4 == 1:
        theta = (mp.mpf(1) + mp.mpc(0, mp.sqrt(-D))) / 2
    else:
        theta = mp.mpc(0, mp.sqrt(-D)) / 2
    im_th = mp.im(theta)
    re_th = mp.re(theta)
    c1_f = mp.im(val) / im_th
    c1 = int(mp.nint(c1_f))
    c0_f = mp.re(val) - c1 * re_th
    c0 = int(mp.nint(c0_f))
    resid = float(abs(val - (c0 + c1 * theta)))
    return (resid < float(tol), c0, c1, resid)


def ok_embed_mod_M(c0: int, c1: int, D: int, pi_coords: tuple[int, int], p: int, prec: int) -> int:
    """Evaluate c0 + c1*theta in Z/p^prec Z under the canonical embedding where
    pi_p = u + w*theta maps to 0 (mod p) (i.e. theta_p satisfies the quadratic
    minimal polynomial of theta over Z and u + w*theta_p == 0 mod p).
    """
    M = p**prec
    u, w = pi_coords
    # Minimal polynomial of theta:
    # D == -3: theta^2 + theta + 1 = 0
    # D == 1 mod 4 (D != -3): theta^2 - theta + (1-D)/4 = 0
    # D == 0 mod 4: theta^2 - D/4 = 0
    if D == -3:
        # theta_p == -u/w mod p
        th = (-u * pow(w, -1, p)) % p
        f_fn = lambda t: t * t + t + 1
        df_fn = lambda t: 2 * t + 1
    elif D % 4 == 1:
        th = (-u * pow(w, -1, p)) % p
        c_term = (1 - D) // 4
        f_fn = lambda t: t * t - t + c_term
        df_fn = lambda t: 2 * t - 1
    else:
        th = (-u * pow(w, -1, p)) % p
        c_term = (-D) // 4
        f_fn = lambda t: t * t + c_term
        df_fn = lambda t: 2 * t

    assert f_fn(th) % p == 0
    mod = p
    for _ in range(prec - 1):
        mod *= p
        th = (th - f_fn(th) * pow(df_fn(th), -1, mod)) % mod
    assert f_fn(th) % M == 0
    assert (u + w * th) % p == 0
    return (c0 + c1 * th) % M


def ok_mod_alpha(c0: int, c1: int, D: int, alpha_coords: tuple[int, int], n: int) -> int:
    """Evaluate c0 + c1*theta modulo the prime ideal (alpha) of norm n, as an element of Z/nZ."""
    ua, wa = alpha_coords
    # alpha = ua + wa*theta = 0 in O_K/(alpha) => theta == -ua / wa (mod n)
    th_n = (-ua * pow(wa, -1, n)) % n
    return (c0 + c1 * th_n) % n


def run_all():
    mp.mp.dps = 120
    summary = []
    print("=== UNIVERSAL CLASS-NUMBER-1 CM CROSS-TRACE PROBE (ALL 9 HEEGNER DISCRIMINANTS) ===")

    for D, j_val in HEEGNER_LIST:
        a0, b0 = minimal_short_weierstrass(D, j_val)
        p, order_E, cof, n, a, b, t, pi_coords, alpha_coords = find_prime_order_curve(
            D, a0, b0, p_min=31, p_max=4000
        )
        tau, j_tau, eval_xy = weierstrass_setup(D, a, b)
        j_err = float(abs(j_tau - j_val))
        assert j_err < 1e-80 * max(1, abs(j_val)), f"j mismatch for D={D}: {j_err}"

        alpha_c = alpha_coords[0] + alpha_coords[1] * tau
        assert abs(abs(alpha_c) ** 2 - n) < 1e-100

        # Check rational 2-torsion roots of x^3 + a*x + b = 0
        x_sym = sp.Symbol("x")
        rat_roots = []
        for r, _ in sp.Poly(x_sym**3 + a * x_sym + b, x_sym).ground_roots().items():
            if r.is_integer:
                rat_roots.append(int(r))

        # Generate complex torsion points H^* / +/- = { m / alpha_c : m = 1 .. (n-1)/2 }
        h = (n - 1) // 2
        xs_c = [None] * n
        ys_c = [None] * n
        psi3_c = [None] * n
        for m in range(1, h + 1):
            xm, ym = eval_xy(mp.mpf(m) / alpha_c)
            xs_c[m], ys_c[m] = xm, ym
            xs_c[n - m], ys_c[n - m] = xm, -ym
            p3 = 3 * xm**4 + 6 * a * xm**2 + 12 * b * xm - a**2
            psi3_c[m] = p3
            psi3_c[n - m] = p3

        # Pick a point G0 of exact order n on E(F_p) and canonical-lift to Z/p^prec Z
        prec = 4
        M = p**prec
        G0 = None
        for x0 in range(p):
            rhs = (pow(x0, 3, p) + a * x0 + b) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                y0 = int(sp.sqrt_mod(rhs, p))
                P_cand = ec_mul_proj_mod_M(cof, (x0, y0, 1), a, b, p)
                if P_cand[2] % p != 0:
                    invZp = pow(P_cand[2], -1, p)
                    G0 = ((P_cand[0] * invZp) % p, (P_cand[1] * invZp) % p)
                    # Verify exact order n
                    O_fp = ec_mul_proj_mod_M(n, (G0[0], G0[1], 1), a, b, p)
                    assert O_fp[2] % p == 0
                    break
        assert G0 is not None
        G_lift = canonical_lift_point(G0[0], G0[1], a, b, p, n, prec)
        # Walk multiples m*G_lift mod p^prec
        pts_p = [None] * n
        cur = (0, 1, 0)
        for m in range(1, n):
            cur = ec_add_proj_mod_M(cur, G_lift, a, b, M)
            invZ = pow(cur[2], -1, M)
            pts_p[m] = ((cur[0] * invZ) % M, (cur[1] * invZ) % M)

        # Test multipliers k = 2, 3, 5, (n-1)//2
        test_ks = [2, 3, 5, h]
        rec = {
            "D": D,
            "j": j_val,
            "j_theta_err": j_err,
            "a": a,
            "b": b,
            "p": p,
            "order_E": order_E,
            "cofactor": cof,
            "n": n,
            "trace_t": t,
            "pi_coords": list(pi_coords),
            "alpha_coords": list(alpha_coords),
            "rational_2_torsion_x": rat_roots,
            "tests": {},
        }

        for name in ["Y", "U_psi3_over_y3", "Ustar_y3_over_psi3", "M_rat2tor", "X_control"]:
            if name == "M_rat2tor" and not rat_roots:
                continue
            e_tor = rat_roots[0] if rat_roots else None
            int_ok = 0
            cong_ok = 0
            padic_ok = 0
            padic_conj_ok = 0
            samples = []
            for k in test_ks:
                # Complex sum
                s_c = mp.mpc(0)
                for m in range(1, h + 1):
                    mk = (m * k) % n
                    if name == "Y":
                        s_c += ys_c[mk] / ys_c[m]
                    elif name == "U_psi3_over_y3":
                        s_c += (psi3_c[mk] / (ys_c[mk] ** 3)) / (psi3_c[m] / (ys_c[m] ** 3))
                    elif name == "Ustar_y3_over_psi3":
                        s_c += ((ys_c[mk] ** 3) / psi3_c[mk]) / ((ys_c[m] ** 3) / psi3_c[m])
                    elif name == "M_rat2tor":
                        s_c += (ys_c[mk] / (xs_c[mk] - e_tor)) / (ys_c[m] / (xs_c[m] - e_tor))
                    elif name == "X_control":
                        s_c += xs_c[mk] / xs_c[m]
                is_int, c0, c1, resid = recognize_ok(s_c, D)
                if is_int:
                    int_ok += 1
                    # Check congruence mod alpha
                    val_mod_alpha = ok_mod_alpha(c0, c1, D, alpha_coords, n)
                    if name == "Y":
                        expected = (-pow(2 * pow(k, 3, n), -1, n)) % n
                    elif name == "U_psi3_over_y3":
                        expected = (-k * pow(2, -1, n)) % n
                    elif name == "Ustar_y3_over_psi3":
                        expected = (-pow(2 * k, -1, n)) % n
                    elif name == "M_rat2tor":
                        expected = (-pow(2 * k, -1, n)) % n
                    elif name == "X_control":
                        expected = (-pow(2 * k * k, -1, n)) % n
                    if val_mod_alpha == expected:
                        cong_ok += 1

                    # Independent p-adic trace mod p^prec
                    s_p = 0
                    padic_valid = True
                    for m in range(1, h + 1):
                        mk = (m * k) % n
                        xm, ym = pts_p[m]
                        xk, yk = pts_p[mk]
                        if name == "Y":
                            num_p, den_p = yk, ym
                        elif name == "U_psi3_over_y3":
                            p3m = (3 * pow(xm, 4, M) + 6 * a * pow(xm, 2, M) + 12 * b * xm - a * a) % M
                            p3k = (3 * pow(xk, 4, M) + 6 * a * pow(xk, 2, M) + 12 * b * xk - a * a) % M
                            num_p = (p3k * pow(ym, 3, M)) % M
                            den_p = (p3m * pow(yk, 3, M)) % M
                        elif name == "Ustar_y3_over_psi3":
                            p3m = (3 * pow(xm, 4, M) + 6 * a * pow(xm, 2, M) + 12 * b * xm - a * a) % M
                            p3k = (3 * pow(xk, 4, M) + 6 * a * pow(xk, 2, M) + 12 * b * xk - a * a) % M
                            num_p = (pow(yk, 3, M) * p3m) % M
                            den_p = (pow(ym, 3, M) * p3k) % M
                        elif name == "M_rat2tor":
                            num_p = (yk * (xm - e_tor)) % M
                            den_p = (ym * (xk - e_tor)) % M
                        elif name == "X_control":
                            num_p, den_p = xk, xm
                        if gcd(den_p, p) != 1:
                            padic_valid = False
                            break
                        s_p = (s_p + num_p * pow(den_p, -1, M)) % M
                    if padic_valid:
                        emb = ok_embed_mod_M(c0, c1, D, pi_coords, p, prec)
                        # Also check conjugate pi_bar embedding (depends on which sign of sqrt(D) matches F_p)
                        if D == -3:
                            # conjugate of u + w*omega is (u - w) - w*omega
                            emb_conj = ok_embed_mod_M(c0 - c1, -c1, D, pi_coords, p, prec)
                        elif D % 4 == 1:
                            # conjugate of u + w*(1+sqrt(D))/2 is (u+w) - w*(1+sqrt(D))/2
                            emb_conj = ok_embed_mod_M(c0 + c1, -c1, D, pi_coords, p, prec)
                        else:
                            emb_conj = ok_embed_mod_M(c0, -c1, D, pi_coords, p, prec)
                        if s_p == emb:
                            padic_ok += 1
                        if s_p == emb_conj:
                            padic_conj_ok += 1
                samples.append(
                    dict(
                        k=k,
                        is_int=is_int,
                        c0=c0 if is_int else None,
                        c1=c1 if is_int else None,
                        resid=resid,
                        abs_val=float(abs(s_c)),
                    )
                )
            rec["tests"][name] = {
                "n_tested": len(test_ks),
                "integral_in_OK": int_ok,
                "congruence_mod_alpha_ok": cong_ok,
                "padic_match_emb": padic_ok,
                "padic_match_conj": padic_conj_ok,
                "samples": samples,
            }

        summary.append(rec)
        y_st = rec["tests"]["Y"]
        u_st = rec["tests"]["U_psi3_over_y3"]
        us_st = rec["tests"]["Ustar_y3_over_psi3"]
        x_st = rec["tests"]["X_control"]
        m_st = rec["tests"].get("M_rat2tor")
        m_str = (
            f"M_T={m_st['integral_in_OK']}/{m_st['n_tested']}(cong={m_st['congruence_mod_alpha_ok']},p4={max(m_st['padic_match_emb'],m_st['padic_match_conj'])})"
            if m_st
            else "M_T=N/A"
        )
        print(
            f"D={D:4d} (p={p:4d}, n={n:4d}): "
            f"Y={y_st['integral_in_OK']}/4(cong={y_st['congruence_mod_alpha_ok']},p4={max(y_st['padic_match_emb'],y_st['padic_match_conj'])}) | "
            f"U(psi3/y3)={u_st['integral_in_OK']}/4(cong={u_st['congruence_mod_alpha_ok']},p4={max(u_st['padic_match_emb'],u_st['padic_match_conj'])}) | "
            f"U*(y3/psi3)={us_st['integral_in_OK']}/4(cong={us_st['congruence_mod_alpha_ok']},p4={max(us_st['padic_match_emb'],us_st['padic_match_conj'])}) | "
            f"{m_str} | "
            f"X_ctrl={x_st['integral_in_OK']}/4"
        )

    out_path = ROOT / "universal_cm_cross_trace_results.json"
    out_path.write_text(json.dumps(summary, indent=2))
    print(f"Saved results to {out_path}")


if __name__ == "__main__":
    run_all()
