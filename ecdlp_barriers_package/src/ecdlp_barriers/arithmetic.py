"""Core elliptic-curve, p-adic canonical Deuring lift, quadratic order, and
Weierstrass uniformization primitives (self-contained, zero external repo deps).
"""
from __future__ import annotations

import math
from math import gcd, isqrt

import mpmath as mp
import numpy as np
import sympy as sp

# All 9 Heegner class-number-1 imaginary quadratic discriminants and exact j-invariants.
HEEGNER_LIST: list[tuple[int, int]] = [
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
    """Return a minimal integer model y^2 = x^3 + a*x + b with j(E) = j_val."""
    if D == -3:
        return (0, 7)
    if D == -4:
        return (1, 0)
    k = j_val - 1728
    a = -3 * j_val * k
    b = 2 * j_val * (k * k)
    g = gcd(abs(a), abs(b))
    for fac in sp.factorint(g):
        while a % (fac**4) == 0 and b % (fac**6) == 0:
            a //= fac**4
            b //= fac**6
    den = 4 * (a**3) + 27 * (b**2)
    assert den != 0 and 1728 * 4 * (a**3) == j_val * den
    return (int(a), int(b))


def eisenstein_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    """Multiply in Z[omega] where omega = (-1 + sqrt(-3))/2 (omega^2 = -omega - 1)."""
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def eisenstein_norm(a: tuple[int, int]) -> int:
    """Norm N(a0 + a1*omega) = a0^2 - a0*a1 + a1^2."""
    return a[0] * a[0] - a[0] * a[1] + a[1] * a[1]


def ok_norm(x: tuple[int, int], D: int) -> int:
    """Norm in O_K = Z + Z*theta for a Heegner discriminant D."""
    a, b = x
    if D == -3:
        return a * a - a * b + b * b
    if D % 4 == 1:
        return a * a + a * b + ((1 - D) // 4) * b * b
    return a * a + ((-D) // 4) * b * b


def ok_div(num: tuple[int, int], den: tuple[int, int], D: int) -> tuple[int, int] | None:
    """Exact division num / den in O_K = Z + Z*theta, or None if not divisible."""
    a, b = num
    c, d = den
    if D == -3:
        N = c * c - c * d + d * d
        r0 = a * (c - d) + b * d
        r1 = b * c - a * d
    elif D % 4 == 1:
        q = (1 - D) // 4
        N = c * c + c * d + q * d * d
        r0 = a * (c + d) + q * b * d
        r1 = b * c - a * d
    else:
        q = (-D) // 4
        N = c * c + q * d * d
        r0 = a * c + q * b * d
        r1 = b * c - a * d
    if N == 0 or r0 % N != 0 or r1 % N != 0:
        return None
    return (r0 // N, r1 // N)


def cornacchia_cm(D: int, p: int) -> tuple[int, int] | None:
    """Solve 4p = t^2 + |D| v^2 with t, v > 0 when D is a square mod 4p."""
    absD = -D
    if p == 2 or absD % p == 0 or sp.jacobi_symbol(D, p) != 1:
        return None
    r = sp.sqrt_mod(D % p, p)
    if r is None:
        return None
    if (r - D) % 2 != 0:
        r = p - r
    if (r * r - D) % (4 * p) != 0:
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
    """Exact point count #E(F_p) on y^2 = x^3 + a*x + b via Legendre symbols."""
    a_m, b_m = a % p, b % p
    total = 1
    for x in range(p):
        rhs = (pow(x, 3, p) + a_m * x + b_m) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            total += 2
    return total


def ec_add_fp(P: tuple[int, int] | None, Q: tuple[int, int] | None, a: int, p: int):
    """Affine addition on y^2 = x^3 + a*x + b over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_fp(k: int, P: tuple[int, int] | None, a: int, p: int):
    """Affine scalar multiplication on y^2 = x^3 + a*x + b over F_p."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_fp(R, Q, a, p)
        Q = ec_add_fp(Q, Q, a, p)
        k >>= 1
    return R


def ec_add_proj_mod_M(P, Q, a: int, b: int, M: int) -> tuple[int, int, int]:
    """Complete exception-free projective addition on y^2 = x^3 + a*x + b over Z/M Z
    (Renes-Costello-Batina 2015, Algorithm 1; handles P=Q, P=-Q, and O uniformly).
    """
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % M
    t0 = (X1 * X2) % M
    t1 = (Y1 * Y2) % M
    t2 = (Z1 * Z2) % M
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % M
    t4 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % M
    t5 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % M
    Z3 = (a * t4 + b3 * t2) % M
    X3 = (t1 - Z3) % M
    Z3 = (t1 + Z3) % M
    Y3 = (X3 * Z3) % M
    t1 = (3 * t0) % M
    t2 = (a * t2) % M
    t4 = (b3 * t4) % M
    t1 = (t1 + t2) % M
    t2 = (a * (t0 - t2)) % M
    t4 = (t4 + t2) % M
    Y3 = (Y3 + t1 * t4) % M
    X3 = (t3 * X3 - t5 * t4) % M
    Z3 = (t5 * Z3 + t3 * t1) % M
    return (X3, Y3, Z3)


def ec_mul_proj_mod_M(k: int, P, a: int, b: int, M: int) -> tuple[int, int, int]:
    """Complete projective scalar multiplication over Z/M Z."""
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_proj_mod_M(R, Q, a, b, M)
        Q = ec_add_proj_mod_M(Q, Q, a, b, M)
        k >>= 1
    return R


def canonical_lift_point(
    x0: int, y0: int, a: int, b: int, p: int, n: int, prec: int
) -> tuple[int, int, int]:
    """Compute the unique order-n canonical Deuring lift in E(Z/p^prec Z) of a point
    (x0, y0) of prime order n (coprime to p) via formal-group annihilation [p^{prec-1}].
    """
    M = p**prec
    y = y0 % p
    mod = p
    for _ in range(prec - 1):
        mod *= p
        f = (y * y - (x0**3 + a * x0 + b)) % mod
        y = (y - f * pow(2 * y, -1, mod)) % mod
    P0 = (x0 % M, y % M, 1)
    pe = p ** (prec - 1)
    inv_pe = pow(pe, -1, n)
    P_tor = ec_mul_proj_mod_M(inv_pe, ec_mul_proj_mod_M(pe, P0, a, b, M), a, b, M)
    O_chk = ec_mul_proj_mod_M(n, P_tor, a, b, M)
    assert O_chk[0] % M == 0 and O_chk[2] % M == 0 and gcd(O_chk[1], p) == 1
    invZ = pow(P_tor[2], -1, M)
    ax, ay = (P_tor[0] * invZ) % M, (P_tor[1] * invZ) % M
    assert ax % p == x0 % p and ay % p == y0 % p
    assert (ay * ay - (ax**3 + a * ax + b)) % M == 0
    return (ax, ay, 1)


def find_e7_curves(target_ns: list[int]) -> list[tuple[int, int, tuple[int, int]]]:
    """Find prime-order E_7: y^2 = x^3 + 7 curves (p == 7 mod 12, (7/p)=-1, n prime != p)
    near each requested target order, returning (p, n, alpha_coords) with N(alpha) = n.
    """
    out = []
    seen = set()
    for target in target_ns:
        p = max(43, target - 10)
        p += (7 - p % 12) % 12
        while True:
            if p not in seen and sp.isprime(p) and sp.jacobi_symbol(7, p) == -1:
                sol = cornacchia_cm(-3, p)
                if sol is not None:
                    r1, B = sol
                    cands = {r1, -r1}
                    if (r1 + 3 * B) % 2 == 0:
                        cands.update(
                            [
                                (r1 + 3 * B) // 2,
                                -(r1 + 3 * B) // 2,
                                (r1 - 3 * B) // 2,
                                -(r1 - 3 * B) // 2,
                            ]
                        )
                    P = None
                    for x0 in range(1, 200):
                        rhs = (pow(x0, 3, p) + 7) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            P = (x0, pow(rhs, (p + 1) // 4, p))
                            break
                    if P is not None:
                        good = [
                            (p + 1 - t, t)
                            for t in cands
                            if (p + 1 - t) > 11
                            and (p + 1 - t) != p
                            and sp.isprime(p + 1 - t)
                            and ec_mul_fp(p + 1 - t, P, 0, p) is None
                        ]
                        if len(good) == 1:
                            n_val, t_val = good[0]
                            rem2 = 4 * p - t_val * t_val
                            w = isqrt(rem2 // 3)
                            assert 3 * w * w == rem2
                            if (t_val + w) % 2 != 0:
                                w = -w
                            u = (t_val + w) // 2
                            assert u * u - u * w + w * w == p
                            assert (u - 1) ** 2 - (u - 1) * w + w * w == n_val
                            out.append((int(p), int(n_val), (int(u - 1), int(w))))
                            seen.add(p)
                            break
            p += 12
    return out


def find_pi_for_e7(p: int, n: int, base: tuple[int, int]) -> tuple[int, int]:
    """Return exact Frobenius pi_p = u + w*omega in Z[omega] matching the p-adic
    embedding on E_7(F_p) (so [u + w*omega](G) == G with omega -> -u/w mod p).
    """
    t = p + 1 - n
    rem = 4 * p - t * t
    w = isqrt(rem // 3)
    assert 3 * w * w == rem
    if (t + w) % 2 != 0:
        w = -w
    u = (t + w) // 2
    assert u * u - u * w + w * w == p and (u - 1) ** 2 - (u - 1) * w + w * w == n
    G_fp = (base[0], base[1], 1)
    for uc, wc in [(u, w), (u - w, -w)]:
        om_c = (-uc * pow(wc, -1, p)) % p
        G_om = ((om_c * base[0]) % p, base[1], 1)
        lhs = ec_add_proj_mod_M(
            ec_mul_proj_mod_M((uc - 1) % n, G_fp, 0, 7, p),
            ec_mul_proj_mod_M(wc % n, G_om, 0, 7, p),
            0,
            7,
            p,
        )
        if lhs[2] % p == 0:
            return (int(uc), int(wc))
    raise RuntimeError(f"Could not orient Frobenius pi_p for p={p}, n={n}")


def factor_alpha_from_pi_minus_1(pi_coords: tuple[int, int], D: int, order_E: int):
    """Find minimal cofactor c in {1, 2, 4} and prime alpha | (pi_p - 1) of norm n > 11."""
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


def find_heegner_prime_subgroup_curve(D: int, a0: int, b0: int, p_min: int = 31, p_max: int = 4000):
    """Find a twist E_D: y^2 = x^3 + a*x + b and ordinary prime p with #E_D(F_p) = c*n,
    c in {1,2,4}, n > 11 prime != p, and exact alpha | (pi_p - 1) of norm n.
    """
    p = sp.nextprime(p_min - 1)
    while p <= p_max:
        sol = cornacchia_cm(D, p)
        if sol is not None:
            t_abs, v_abs = sol
            if D == -4:
                models = [(a_c, 0) for a_c in (1, 2, 3, 5, -1, -2, -3)]
            elif D == -3:
                models = [(0, 7)]
            else:
                models = [(a0 * d * d, b0 * d * d * d) for d in (1, -1, 2, -2, 3, -3, 5)]
            for a, b in models:
                if (-16 * (4 * a**3 + 27 * b**2)) % p == 0:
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
                if pi_coords is None or ok_norm(pi_coords, D) != p:
                    continue
                fac = factor_alpha_from_pi_minus_1(pi_coords, D, order_E)
                if fac is not None:
                    c, n, alpha_coords = fac
                    if n != p:
                        return (
                            int(p),
                            int(order_E),
                            int(c),
                            int(n),
                            int(a),
                            int(b),
                            int(t),
                            pi_coords,
                            alpha_coords,
                        )
        p = sp.nextprime(p)
    raise RuntimeError(f"No suitable curve found for D={D}")


def weierstrass_setup(D: int, a: int, b: int, dps: int = 100):
    """High-precision Weierstrass uniformization C/(Z + Z*tau) -> y^2 = x^3 + a*x + b."""
    mp.mp.dps = dps
    if D == -3:
        tau = (mp.mpf(-1) + mp.mpc(0, mp.sqrt(3))) / 2
    elif D % 4 == 1:
        tau = (mp.mpf(1) + mp.mpc(0, mp.sqrt(-D))) / 2
    else:
        tau = mp.mpc(0, mp.sqrt(-D)) / 2

    q = mp.exp(2 * mp.pi * mp.j * tau)
    E4, E6 = mp.mpc(1), mp.mpc(1)
    qm = q
    for m in range(1, 300):
        if abs(qm) < mp.mpf(f"1e-{dps + 15}"):
            break
        term = qm / (1 - qm)
        E4 += 240 * (m**3) * term
        E6 -= 504 * (m**5) * term
        qm *= q

    pi = mp.pi
    g2_1 = (4 * pi**4 / 3) * E4
    g3_1 = (8 * pi**6 / 27) * E6
    j_tau = 1728 * (E4**3) / (E4**3 - E6**2)

    if D == -3:
        lam = (-4 * mp.mpf(b) / g3_1) ** (mp.mpf(1) / 6)
    elif D == -4:
        lam = (-4 * mp.mpf(a) / g2_1) ** (mp.mpf(1) / 4)
    else:
        lam = mp.sqrt((mp.mpf(b) / mp.mpf(a)) * (g2_1 / g3_1))

    q_th = mp.exp(pi * mp.j * tau)
    th1_d0 = mp.jtheta(1, 0, q_th, 1)
    th1_ddd0 = mp.jtheta(1, 0, q_th, 3)
    c0 = (pi**2 / 3) * (th1_ddd0 / th1_d0)

    def eval_xy(u):
        v = pi * u
        t0 = mp.jtheta(1, v, q_th, 0)
        t1 = mp.jtheta(1, v, q_th, 1)
        t2 = mp.jtheta(1, v, q_th, 2)
        t3 = mp.jtheta(1, v, q_th, 3)
        wp1 = -(pi**2) * (t2 * t0 - t1 * t1) / (t0 * t0) + c0
        dwp1 = -(pi**3) * (t3 * t0 * t0 - 3 * t2 * t1 * t0 + 2 * t1**3) / (t0**3)
        return (lam**2) * wp1, (lam**3) * dwp1 / 2

    # Self-test
    xt, yt = eval_xy(mp.mpc("0.17", "0.23"))
    assert abs(yt**2 - (xt**3 + a * xt + b)) < mp.mpf(f"1e-{dps - 25}") * max(1, abs(xt**3))
    return tau, j_tau, lam, c0, eval_xy


def vectorized_e7_f_vals(alpha_coords: tuple[int, int], n: int, lam_c: complex, c0_c: complex):
    """Fast vectorized complex128 evaluation of (x, y, y/x) on E_7 at m/alpha (m=1..(n-1)/2)."""
    h = (n - 1) // 2
    s3_2 = math.sqrt(3.0) / 2.0
    omega = complex(-0.5, s3_2)
    alpha = alpha_coords[0] + alpha_coords[1] * omega
    u = np.arange(1, h + 1, dtype=np.float64) / alpha
    u = u - np.round(u.imag / s3_2) * omega
    u = u - np.round(u.real)
    q_th = -1j * math.exp(-math.pi * s3_2)
    v = math.pi * u

    t0 = np.zeros_like(v, dtype=np.complex128)
    t1 = np.zeros_like(v, dtype=np.complex128)
    t2 = np.zeros_like(v, dtype=np.complex128)
    t3 = np.zeros_like(v, dtype=np.complex128)
    for k in range(8):
        coeff = ((-1) ** k) * (q_th ** (k * (k + 1)))
        freq = 2 * k + 1
        sv = np.sin(freq * v)
        cv = np.cos(freq * v)
        t0 += coeff * sv
        t1 += coeff * freq * cv
        t2 += coeff * (-(freq**2)) * sv
        t3 += coeff * (-(freq**3)) * cv

    pi = math.pi
    wp1 = -(pi**2) * (t2 * t0 - t1 * t1) / (t0 * t0) + c0_c
    dwp1 = -(pi**3) * (t3 * t0 * t0 - 3.0 * t2 * t1 * t0 + 2.0 * t1**3) / (t0**3)
    x_vals = (lam_c**2) * wp1
    y_vals = (lam_c**3) * dwp1 / 2.0
    rel_err = np.max(np.abs(y_vals**2 - (x_vals**3 + 7.0)) / (np.abs(x_vals**3) + 7.0))
    assert rel_err < 1e-12, f"Vectorized Weierstrass err={rel_err}"
    return x_vals, y_vals, y_vals / x_vals
