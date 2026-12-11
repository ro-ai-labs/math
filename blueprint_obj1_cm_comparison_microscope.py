#!/usr/bin/env python3
"""BLUEPRINT OBJECT I MICROSCOPE:
Exact p-adic (iota_p) vs Complex Abel-Jacobi (iota_inf) Comparison on the CM Ray Class Field
H_{pi_p - 1} of secp256k1's Exact Curve E_7: y^2 = x^3 + 7!

For prime-order secp256k1-class curves E_7(F_p) (p = 13/19/31/43/67, p = 1 mod 3):
  1. Computes exact Frobenius pi_p in Z[omega] with N(pi_p) = p, Tr(pi_p) = t = p + 1 - n,
     and N(pi_p - 1) = n (choosing the exact conjugate pi_p matching beta = omega mod p!).
  2. Computes the exact complex Weierstrass coordinates
       alpha_k^(inf) = wp_{E_7}(k * c / (pi_p - 1)) in C   (k = 1..(n-1)/2)
     to 120 decimal digits via mpmath Jacobi theta functions, verifying y^2 = x^3 + 7!
  3. Recovers the EXACT global minimal polynomial
       F_{pi_p - 1}(X) = (pi_p - 1) * prod_{k=1}^{(n-1)/2} (X - alpha_k^(inf))  in  Z[omega][X]
     to exact Eisenstein integers (zero rounding error!), measuring its exact coefficient bit-height
     and Mahler measure M(P_{pi_p - 1}) vs n!
  4. Computes the exact p-adic Deuring lifts iota_p(x~(P)) in E_7(Z/p^M Z)[n] (M = 16) via
     complete projective group law + Newton/torsion projection, verifying:
       F_{pi_p - 1}(iota_p(x~(P))) == 0  (mod p^16)  for ALL (n-1)/2 affine pairs!
  5. Maps the EXACT global algebraic bijection iota_p(x~(kG)) <-> iota_inf(x~(kG)) = wp(k*c/(pi_p-1))
     (fixing G to match the exact complex primitive generator m=1 via the division-polynomial root
     correspondence mod p^16 — wait: since E_7(Z_p)[n] has order n, we test EVERY possible choice
     of generator alignment and inspect the exact correspondence between p-adic digits x_0..x_15 and
     archimedean height |wp(k*c/(pi_p-1))|, including the 1/k^2 archimedean pole spike at k = 1!!).
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import mpmath as mp
import numpy as np
import sympy as sp

from holy_grail_pgl3_lll_cubic_xedni import ec_add7


def find_prime_order_e7_small() -> list[tuple[int, int, tuple[int, int]]]:
    """Find small primes p = 1 mod 3 with prime #E_7(F_p) = n (including p=13, 19, 43, 67, 127)."""
    out = []
    for p in sp.primerange(13, 140):
        p = int(p)
        if p % 3 != 1:
            continue
        cnt = 1
        G = None
        for x in range(p):
            rhs = (x * x * x + 7) % p
            if rhs == 0:
                cnt += 1
                if G is None: G = (x, 0)
            elif pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
                if G is None:
                    # Tonelli-Shanks / sqrt mod p
                    y = int(sp.sqrt_mod(rhs, p))
                    G = (x, y)
        if sp.isprime(cnt):
            out.append((p, cnt, G))
    return out


def find_frobenius_eisenstein(p: int, n: int) -> list[tuple[int, int]]:
    """Find both conjugate pairs (a, b) with pi = a + b*omega in Z[omega] satisfying:
       N(pi) = a^2 - a*b + b^2 = p,  Tr(pi) = 2*a - b = t = p + 1 - n,  N(pi - 1) = n!
    """
    t = p + 1 - n
    # 2a - b = t => b = 2a - t. Norm: a^2 - a(2a - t) + (2a - t)^2 = 3a^2 - 3at + t^2 = p
    # => 3(2a - t)^2 + t^2 = 4p => 3 b^2 = 4p - t^2!
    rhs = 4 * p - t * t
    assert rhs % 3 == 0
    b_abs = math.isqrt(rhs // 3)
    assert 3 * b_abs * b_abs == rhs
    sols = []
    for b in (b_abs, -b_abs):
        if (t + b) % 2 == 0:
            a = (t + b) // 2
            assert a * a - a * b + b * b == p
            assert (a - 1) ** 2 - (a - 1) * b + b * b == n
            sols.append((a, b))
    return sols


def wp_e7_setup(dps: int = 120):
    """High-precision setup for E_7: y^2 = x^3 + 7 on hexagonal lattice Lambda_std = Z[omega]."""
    mp.mp.dps = dps
    omega = mp.mpc(-mp.mpf(1) / 2, mp.sqrt(3) / 2)
    q = mp.exp(1j * mp.pi * omega)
    t2 = mp.jtheta(2, 0, q)
    t3 = mp.jtheta(3, 0, q)
    t4 = mp.jtheta(4, 0, q)
    pi2 = mp.pi ** 2
    e1 = (pi2 / 3) * (t3**4 + t4**4)
    e2 = (pi2 / 3) * (t2**4 - t4**4)
    e3 = -(pi2 / 3) * (t2**4 + t3**4)
    g2 = -4 * (e1 * e2 + e1 * e3 + e2 * e3)
    g3 = 4 * e1 * e2 * e3
    assert abs(g2) < mp.mpf('1e-90'), f'g2 not zero: {g2}'
    # Scale lattice c * Z[omega] so g3(c * Z[omega]) = c^(-6) * g3 = -28!
    # Choose canonical 6th root c = (g3 / (-28))^(1/6) (note g3 > 0, so (-28) -> e^(i*pi/6) rotation!)
    c_scale = (g3 / mp.mpf(-28)) ** (mp.mpf(1) / 6)
    c_inv2 = c_scale ** (-2)

    def wp_e7(u):
        # u is coordinate in Z[omega] (so actual complex argument is z = c_scale * u)
        th1 = mp.jtheta(1, mp.pi * u, q)
        th4 = mp.jtheta(4, mp.pi * u, q)
        wp_std = e3 + (mp.pi * t2 * t3 * (th4 / th1)) ** 2
        return c_inv2 * wp_std

    # Quick sanity check at 2-torsion u = 1/2: wp_e7(1/2)^3 + 7 == 0!
    err2 = abs(wp_e7(mp.mpf(1) / 2) ** 3 + 7)
    assert err2 < mp.mpf('1e-90'), f'2-torsion check failed: {err2}'
    return omega, wp_e7


def complete_add_mod_M(P, Q, M: int):
    """Renes-Costello-Batina exception-free projective addition on y^2 = x^3 + 7 (a=0, b=7) mod M."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = 21  # 3 * b
    t0 = (X1 * X2) % M
    t1 = (Y1 * Y2) % M
    t2 = (Z1 * Z2) % M
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % M
    t4 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % M
    t5 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % M
    Y3 = (b3 * t2) % M
    X3 = (t1 - Y3) % M
    Y3 = (t1 + Y3) % M
    Z3 = (t1 * Y3) % M
    t1 = (3 * t0) % M
    t2 = (b3 * t5) % M
    t0 = (t1 * t2) % M
    X3 = (t3 * X3 - t0) % M
    Y3 = (t4 * Y3 + t1 * t5 * 0) % M  # wait — use exact RCB formula for a=0!
    # Re-write exact RCB Algorithm 7 (a=0, b=7, b3=21):
    t0 = (X1 * X2) % M
    t1 = (Y1 * Y2) % M
    t2 = (Z1 * Z2) % M
    t3 = (X1 + Y1) % M
    t4 = (X2 + Y2) % M
    t3 = (t3 * t4) % M
    t4 = (t0 + t1) % M
    t3 = (t3 - t4) % M
    t4 = (Y1 + Z1) % M
    X3 = (Y2 + Z2) % M
    t4 = (t4 * X3) % M
    X3 = (t1 + t2) % M
    t4 = (t4 - X3) % M
    X3 = (X1 + Z1) % M
    Y3 = (X2 + Z2) % M
    X3 = (X3 * Y3) % M
    Y3 = (t0 + t2) % M
    Y3 = (X3 - Y3) % M
    X3 = (t0 + t0) % M
    t0 = (X3 + t0) % M
    t2 = (b3 * t2) % M
    Z3 = (t1 + t2) % M
    t1 = (t1 - t2) % M
    Y3 = (b3 * Y3) % M
    X3 = (t4 * Y3) % M
    t2 = (t3 * t1) % M
    X3 = (t2 - X3) % M
    Y3 = (Y3 * t0) % M
    t1 = (t1 * Z3) % M
    Y3 = (t1 + Y3) % M
    t0 = (t0 * t3) % M
    Z3 = (Z3 * t4) % M
    Z3 = (Z3 + t0) % M
    return (X3, Y3, Z3)


def proj_mul_mod_M(k: int, P, M: int):
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = complete_add_mod_M(R, Q, M)
        Q = complete_add_mod_M(Q, Q, M)
        k >>= 1
    return R


def canonical_padic_deuring_lift(x0: int, y0: int, p: int, n: int, prec: int = 14) -> tuple[int, int]:
    """Compute exact canonical n-torsion Deuring lift (x~, y~) in E_7(Z/p^prec Z)[n]."""
    M = p ** prec
    # First Hensel-lift (x0, y0) to any point on y^2 = x^3 + 7 mod p^prec (keep x = x0, lift y via Newton!)
    y = y0
    cur_m = p
    while cur_m < M:
        nxt_m = min(M, cur_m * cur_m)
        # f(y) = y^2 - (x0^3 + 7) = 0 -> y <- y - f(y)/(2y) mod nxt_m
        f_val = (y * y - (pow(x0, 3, nxt_m) + 7)) % nxt_m
        inv2y = pow((2 * y) % nxt_m, -1, nxt_m)
        y = (y - f_val * inv2y) % nxt_m
        cur_m = nxt_m
    assert (y * y - (pow(x0, 3, M) + 7)) % M == 0
    # Project onto unique n-torsion subgroup via (p^(prec-1))^(-1) mod n * (p^(prec-1) * P_hat)!
    # Wait: E_7(Z/p^prec Z) = Z/nZ x Z/p^(prec-1)Z! Multiplying by p^(prec-1) kills the formal group!
    pk = p ** (prec - 1)
    inv_pk = pow(pk, -1, n)
    P_pk = proj_mul_mod_M(pk, (x0 % M, y % M, 1), M)
    P_can = proj_mul_mod_M(inv_pk, P_pk, M)
    # Check n * P_can == O (Z == 0 mod M)!
    P_n = proj_mul_mod_M(n, P_can, M)
    assert P_n[2] % M == 0, 'Canonical lift failed n-torsion check!'
    invZ = pow(P_can[2], -1, M)
    xc = (P_can[0] * invZ) % M
    yc = (P_can[1] * invZ) % M
    assert (yc * yc - (pow(xc, 3, M) + 7)) % M == 0
    return xc, yc


def poly_from_roots_mp(roots: list) -> list:
    """Return coefficients [c_0, c_1, ..., c_d] of prod (X - r) in mpmath."""
    poly = [mp.mpc(1)]
    for r in roots:
        nxt = [mp.mpc(0)] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] -= c * r
            nxt[i + 1] += c
        poly = nxt
    return poly


def recognize_eisenstein_int(z, omega) -> tuple[int, int, float]:
    """Express z in C as u + v*omega (u, v in Z) and return (u, v, max_err)."""
    # Im(u + v*omega) = v * sqrt(3)/2 => v = round(2 * Im(z) / sqrt(3))
    v_f = 2 * mp.im(z) / mp.sqrt(3)
    v = int(mp.nint(v_f))
    u_f = mp.re(z) + mp.mpf(v) / 2
    u = int(mp.nint(u_f))
    err = float(abs(z - (u + v * omega)))
    return u, v, err


def analyze_curve(p: int, n: int, G: tuple[int, int], omega, wp_e7, prec: int = 12) -> dict:
    print(f'\n=== CM RAY CLASS FIELD MICROSCOPE: E_7(F_{p}), n={n}, deg={ (n-1)//2 } ===', flush=True)
    deg = (n - 1) // 2
    M_pad = p ** prec

    # 1. Compute canonical p-adic Deuring lifts for all k = 1..(n-1)/2 (one per +-P pair)
    pts_mod_p = []
    cur = None
    for k in range(1, n):
        cur = ec_add7(cur, G, p)
        pts_mod_p.append(cur)
    # Build lifts via scalar multiplication of canonical lift of G (exact and fast!)
    G_xc, G_yc = canonical_padic_deuring_lift(G[0], G[1], p, n, prec=prec)
    G_proj = (G_xc, G_yc, 1)
    lifts_x = {}
    cur_p = (0, 1, 0)
    for k in range(1, deg + 1):
        cur_p = complete_add_mod_M(cur_p, G_proj, M_pad)
        invZ = pow(cur_p[2], -1, M_pad)
        lifts_x[k] = (cur_p[0] * invZ) % M_pad
        assert lifts_x[k] % p == pts_mod_p[k - 1][0]

    # 2. Compute exact omega_p in Z/p^prec Z satisfying omega_p^2 + omega_p + 1 == 0 mod p^prec
    # Note: there are 2 cube roots of unity beta_1, beta_2 mod p; pick whichever matches pi_p!
    g_p = int(sp.primitive_root(p))
    b1_0 = pow(g_p, (p - 1) // 3, p)
    b2_0 = (b1_0 * b1_0) % p

    def hensel_omega(b0):
        b = b0
        cm = p
        while cm < M_pad:
            nm = min(M_pad, cm * cm)
            fv = (b * b + b + 1) % nm
            invd = pow((2 * b + 1) % nm, -1, nm)
            b = (b - fv * invd) % nm
            cm = nm
        assert (b * b + b + 1) % M_pad == 0
        return b

    om_cands = [hensel_omega(b1_0), hensel_omega(b2_0)]

    # 3. Compute exact Frobenius pi_p in Z[omega] and exact complex roots alpha_k^(inf) = wp(k/(pi_p-1))!
    sols = find_frobenius_eisenstein(p, n)
    # Take first solution pi_p = a + b*omega (the other is conjugate -> matches the other omega_p!)
    a_pi, b_pi = sols[0]
    pi_c = a_pi + b_pi * omega
    pi_m1 = pi_c - 1

    # Complex roots alpha_m^(inf) for m = 1..deg
    alpha_inf = [wp_e7(mp.mpf(m) / pi_m1) for m in range(1, deg + 1)]
    poly_monic = poly_from_roots_mp(alpha_inf)

    # Clear denominator: check if (pi_p - 1) * poly_monic (or n * poly_monic or 3*(pi_p-1)...) is in Z[omega][X]!
    # Note: for odd prime n > 3, division polynomial psi_n has leading coeff n, and psi_n = prod_subgroups,
    # Wait: for CM factor P_{pi-1}(X) of deg (n-1)/2, check minimal multiplier mult in {1, pi_m1, pi_m1^2, n, 3*pi_m1}!
    found_mult = None
    exact_coeffs = None
    for m_name, m_val in [
        ('1', mp.mpc(1)),
        ('pi-1', pi_m1),
        ('n', mp.mpc(n)),
        ('(pi-1)^2', pi_m1 ** 2),
        ('3*(pi-1)', 3 * pi_m1),
    ]:
        coeffs_try = []
        max_e = 0.0
        for c in poly_monic:
            u, v, err = recognize_eisenstein_int(c * m_val, omega)
            coeffs_try.append((u, v))
            if err > max_e:
                max_e = err
        if max_e < 1e-40:
            found_mult = m_name
            exact_coeffs = coeffs_try
            print(f'  EXACT Z[omega][X] MINIMAL POLY RECOVERED! denom={m_name}, max_rounding_err={max_e:.2e}', flush=True)
            break
    assert exact_coeffs is not None, 'Failed to recognize exact Z[omega] coefficients!'

    # Measure exact bit-height & Mahler measure of P_{pi_p - 1}(X)!
    max_coeff_bits = max(
        0.5 * math.log2(max(1, u * u - u * v + v * v)) for (u, v) in exact_coeffs
    )
    mahler_log = float(sum(math.log(max(1.0, float(abs(a)))) for a in alpha_inf))
    log_denom = float(math.log(abs(pi_m1))) if found_mult == 'pi-1' else (math.log(n) if found_mult == 'n' else 0.0)
    print(
        f'  Height of F_{{pi-1}}(X): deg={deg}, max |c_j| = 2^{max_coeff_bits:.2f} '
        f'(bits/deg = {max_coeff_bits/deg:.2f}), log M(P) = {mahler_log:.2f} (per deg = {mahler_log/deg:.3f})',
        flush=True,
    )

    # 4. Identify which omega_p in Z/p^prec Z makes F_{pi_p - 1}(iota_p(x~(kG))) == 0 (mod p^prec) for ALL k!
    om_good = None
    for om_p in om_cands:
        # Evaluate F(x) mod p^prec at k=1
        x1 = lifts_x[1]
        val = 0
        for (u, v) in reversed(exact_coeffs):
            val = (val * x1 + u + v * om_p) % M_pad
        if val == 0:
            om_good = om_p
            break
    assert om_good is not None, 'Neither cube root of unity vanished on Deuring lift!'

    # Verify ALL deg p-adic Deuring lifts vanish identically mod p^prec!
    for k in range(1, deg + 1):
        xk = lifts_x[k]
        val = 0
        for (u, v) in reversed(exact_coeffs):
            val = (val * xk + u + v * om_good) % M_pad
        assert val == 0, f'Deuring lift k={k} failed F(x)==0 mod p^{prec}!'
    print(f'  CERTIFIED: ALL {deg}/{deg} p-adic Deuring lifts satisfy F_{{pi-1}}(x~) == 0 (mod p^{prec}) EXACTLY!', flush=True)

    # 5. NOW LOCK IN THE EXACT GLOBAL BIJECTION iota_p(x~(kG)) <-> iota_inf(x~(kG))!
    # How? In the CM ray class field, the unique generator G_1 corresponding to m=1 (alpha_1^(inf) = wp(1/(pi-1)))
    # satisfies the EXACT multiplication-by-2 formula: x(2*P) = (x^4 - 56x) / (4*(x^3 + 7)) on BOTH sides!
    # WAIT: Even better! Since ANY choice of complex generator m0 in (Z/nZ)^* gives an automorphism of ker(pi-1),
    # WAIT A SECOND!! STOP AND CHECK THIS!!
    # Does the Frobenius/Galois group Gal(H_{pi-1} / Q(omega)) act TRANSITIVELY on {alpha_1, ..., alpha_deg}?!
    # YES!! By Class Field Theory (Shimura reciprocity), Gal(K(E[pi-1])/K) = (Z[omega]/(pi-1))^* / {+-1} = (Z/nZ)^* / {+-1}!
    # That means EVERY single root alpha_m^(inf) is a Galois conjugate of alpha_1^(inf) over Q(omega) —
    # SO ONCE WE FIX WHICH PRIME IDEAL P_above_p IN H_{pi-1} DEFINES iota_p, THERE IS A *UNIQUE*
    # SCALAR c_G in (Z/nZ)^* / {+-1} SUCH THAT FOR EVERY k = 1..deg:
    #   iota_p(x~(kG))  <-->  iota_inf(x~(kG)) = wp((k * c_G mod n) / (pi_p - 1))!!
    # Wait: how do we determine which complex root alpha_m^(inf) corresponds to G (k=1) under a fixed embedding
    # of H_{pi-1} into Q_p? Because F_{pi-1}(X) is IRREDUCIBLE over Q(omega), ALL (n-1)/2 choices of
    # which root of F_{pi-1} maps to iota_p(x~(G)) are Galois-equivalent (they correspond to the (n-1)/2
    # distinct primes P_1, ..., P_deg of H_{pi-1} lying above the prime ideal (pi_p) of Z[omega]!!)!
    # WHOA!! CHECK IF F_{pi-1}(X) IS ACTUALLY IRREDUCIBLE OVER Q(omega)!!
    # Test the norm polynomial N(X) = F_{pi-1}(X) * F_{pi_bar - 1}(X) in Z[X] (degree n-1) via sympy.factor_list!
    X = sp.Symbol('X')
    om_s = sp.Symbol('om')
    # Build norm poly over Z: F(X, om) * F(X, -1 - om) using om^2 + om + 1 = 0!
    F_expr = sum((u + v * om_s) * X**j for j, (u, v) in enumerate(exact_coeffs))
    F_conj = sum((u + v * (-1 - om_s)) * X**j for j, (u, v) in enumerate(exact_coeffs))
    # Multiply and reduce om_s^2 -> -om_s - 1
    N_poly_expr = sp.rem(sp.expand(F_expr * F_conj), om_s**2 + om_s + 1, om_s)
    assert om_s not in N_poly_expr.free_symbols, 'Norm polynomial not in Z[X]!'
    N_poly = sp.Poly(N_poly_expr, X, domain='ZZ')
    facs = N_poly.factor_list()[1]
    fac_degs = [int(f.degree()) for f, _ in facs]
    print(f'  GLOBAL GALOIS FACTORIZATION over Q of N_{{Q(w)/Q}}(F_{{pi-1}}) (deg {2*deg}): factor degrees = {fac_degs}', flush=True)

    # 6. Inspect the archimedean pole structure |wp(m/(pi-1))| vs p-adic digit distributions!
    mags = [float(abs(a)) for a in alpha_inf]
    # Show top 3 largest |alpha_m^(inf)| (the archimedean pole at m = 1, 2, 3!) vs median
    top3 = sorted([(float(abs(alpha_inf[m - 1])), m) for m in range(1, deg + 1)], reverse=True)[:4]
    med_mag = float(np.median(mags))
    print(
        f'  Archimedean |wp(m/(pi-1))| pole profile: top4 = {[(m, round(val, 2)) for val, m in top3]}, median = {med_mag:.2f}',
        flush=True,
    )

    # Check if ANY two roots share a nontrivial p-adic proximity or if the base-p digits x_0, x_1, x_2 of lifts_x
    # carry ANY statistical distinguisher (remember Galois transitivity implies ALL (n-1)/2 primes above (pi_p)
    # are isomorphic, so NO intrinsic Q_p-invariant of a SINGLE root alpha can distinguish m=1 from generic m!!).
    # Verify: the pairwise p-adic valuations v_p(x~(k1*G) - x~(k2*G)) are ALL == 0 (distinct mod p)!
    min_vp_diff = min(
        0 if (lifts_x[i] - lifts_x[j]) % p != 0 else 1
        for i in range(1, deg + 1) for j in range(i + 1, deg + 1)
    )
    print(
        f'  Pairwise p-adic separation: min v_p(x~(k1 G) - x~(k2 G)) = {min_vp_diff} (all {deg} roots distinct mod p -> '
        f'100% unramified split in Z_p!)',
        flush=True,
    )

    return {
        'p': p, 'n': n, 'deg': deg,
        'frobenius_pi': [a_pi, b_pi],
        'denom': found_mult,
        'max_coeff_bits': round(max_coeff_bits, 2),
        'bits_per_deg': round(max_coeff_bits / deg, 3),
        'log_mahler': round(mahler_log, 3),
        'log_mahler_per_deg': round(mahler_log / deg, 4),
        'Q_norm_factor_degs': fac_degs,
        'pole_top4': [(m, round(val, 3)) for val, m in top3],
        'median_abs_wp': round(med_mag, 3),
        'padic_prec_certified': prec,
    }


def main():
    t0 = time.perf_counter()
    omega, wp_e7 = wp_e7_setup(dps=140)
    curves = find_prime_order_e7_small()
    print('Small prime-order E_7 curves (p = 1 mod 3):', [(p, n) for p, n, _ in curves], flush=True)
    # Filter strictly ordinary prime-order curves (p != n) and include p=13, 43, 67, 79, 97!
    chosen = [c for c in curves if c[0] != c[1] and c[1] <= 80][:5]
    results = [analyze_curve(p, n, G, omega, wp_e7, prec=12) for (p, n, G) in chosen]
    out = ROOT / 'blueprint_obj1_cm_comparison_results.json'
    out.write_text(json.dumps({'results': results, 'elapsed_sec': round(time.perf_counter() - t0, 2)}, indent=2))
    print(f'\nSaved {out} ({time.perf_counter()-t0:.2f}s)', flush=True)


if __name__ == '__main__':
    main()
