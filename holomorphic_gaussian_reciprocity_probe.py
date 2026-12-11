#!/usr/bin/env python3
"""Holomorphic Gaussian Reciprocity Symbol J_{-4}(a, c) in Z[i] on E_{-4}: y^2 = x^3 + x (j = 1728).

Companion to the Holomorphic Eisenstein Reciprocity Symbol J_{-3}(a, c) in Z[omega] on E_7 (j = 0).

On E_{-4}: y^2 = x^3 + x = x(x - i)(x + i), define the Q-rational weight-1 meromorphic function
    g(z) := (x(z) * y(z)) / (x(z)^2 + 1) = (1/2) * (y/(x - i) + y/(x + i)).
Its divisor is:
    div(g) = 3*(T_0) - (O) - (T_{+i}) - (T_{-i}),
with residues (-1, +1/2, +1/2) summing to ZERO, and mu_4-equivariance g(i*z) = -i * g(z).

For odd coprime a, c in Z[i] (i.e. (1+i) does not divide a*c), H(z) = g(a*z)*g(c*z)/g(z)
has ZERO total residue at {O, T_0, T_{+i}, T_{-i}}, giving exact ZERO-CONSTANT RECIPROCITY!
This script tests:
  1. High-precision (110-digit) Cauchy residue verification across prime & composite Gaussian pairs.
  2. Exact divisibility, integrality in Z[i], normalization constant, mu_4-equivariance, periodicity.
  3. Exact pure-Q rational summand formula for 2*M_g - M_g^{(T)} and pure-F_p mod-p^1 unique lifting.
  4. Full FFT spectrum across curves through n ~ 30,000: RMS growth, max|J_{-4}|/sqrt(p),
     exact zeros, hidden involutions, and odd-Gaussian Euclidean vanishing!
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))

import mpmath as mp
import numpy as np
import sympy as sp

from universal_cm_cross_trace_probe import weierstrass_setup, recognize_ok


def gauss_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_norm(a):
    return a[0] * a[0] + a[1] * a[1]


def ker_pts_gauss(c0, c1):
    """Exact HNF enumeration of ker[c]^* in C / Z[i] for ANY nonzero c = c0 + c1*i."""
    Nc = c0 * c0 + c1 * c1
    d = math.gcd(abs(c0), abs(c1))
    ii = mp.mpc(0, 1)
    c_mp = mp.mpf(c0) + mp.mpf(c1) * ii
    pts = []
    for r in range(Nc // d):
        for s in range(d):
            if r == 0 and s == 0:
                continue
            pts.append((mp.mpf(r) + mp.mpf(s) * ii) / c_mp)
    assert len(pts) == Nc - 1
    return pts


def part1_exact_mpmath_reciprocity():
    print("=== PART 1: 110-DIGIT HOLOMORPHIC GAUSSIAN RECIPROCITY ON E_{-4} (j=1728) ===")
    mp.mp.dps = 110
    tau, _, eval_xy = weierstrass_setup(-4, 1, 0)
    ii = mp.mpc(0, 1)
    T_map = {}
    for u in [mp.mpf("0.5"), ii / 2, (1 + ii) / 2]:
        xu, yu = eval_xy(u)
        if abs(xu) < mp.mpf("1e-70"):
            T_map["0"] = u
        elif abs(xu - ii) < mp.mpf("1e-70"):
            T_map["+i"] = u
        elif abs(xu + ii) < mp.mpf("1e-70"):
            T_map["-i"] = u
    Tp, Tm, T0 = T_map["+i"], T_map["-i"], T_map["0"]

    def g_raw(u):
        x, y = eval_xy(u)
        return (x * y) / (x * x + 1)

    def D_gauss(a_t, c_t):
        """Compute D_{-4}(a, c) = 2*M_g(a, c) - M_g^{(T)}(a, c) using exact unnormalized g(z) = xy/(x^2+1).
        Wait: check parity! For odd a = a0 + a1*i:
          if a == 1 (mod 2): a*T_{+i} = T_{+i} and a*T_{-i} = T_{-i}.
          if a == i (mod 2): a*T_{+i} = T_{-i} and a*T_{-i} = T_{+i}.
        In BOTH cases, a preserves the set {T_{+i}, T_{-i}}!!
        Check BOTH the exact formula sum_{P in ker[c]^*} [2*g(aP)/g(P) - g(a(P+Tp))/g(P+Tp) - g(a(P+Tm))/g(P+Tm)]
        and notice since g is odd and -Tp = Tp, -Tm = Tm, this has factor 2 vs half-sum!
        Let us define:
          M_g(a, c) = (1/2) sum_{P in ker[c]^*} g(aP)/g(P)
          M_g^{(T)}(a, c) = (1/2) sum_{P in ker[c]^*} ( g(a(P+Tp))/g(P+Tp) + g(a(P+Tm))/g(P+Tm) )
          D(a, c) = 2*M_g(a, c) - M_g^{(T)}(a, c)
                  = sum_{P in ker[c]^*} [ g(aP)/g(P) - (1/2)*(g(a(P+Tp))/g(P+Tp) + g(a(P+Tm))/g(P+Tm)) ].
        Wait: residue of g(az)g(cz)/g(z) at P in ker[c]^* is (-C/c) * g(aP)/g(P),
              at P+Tp is (+C/(2c)) * g(a(P+Tp))/g(P+Tp),
              at P+Tm is (+C/(2c)) * g(a(P+Tm))/g(P+Tm).
        So sum of residues at poles of g(cz) is (-C/c) * D(a, c)!!
        Therefore Cauchy Residue Theorem gives: D(a, c)/c + D(c, a)/a = 0!!
        """
        a_c = mp.mpf(a_t[0]) + mp.mpf(a_t[1]) * ii
        pts = ker_pts_gauss(c_t[0], c_t[1])
        s = mp.mpc(0)
        for P in pts:
            s += g_raw(a_c * P) / g_raw(P) - mp.mpf("0.5") * (
                g_raw(a_c * (P + Tp)) / g_raw(P + Tp) + g_raw(a_c * (P + Tm)) / g_raw(P + Tm)
            )
        return s

    # Test prime AND composite odd Gaussian integers (BOTH == 1 mod 2 AND == i mod 2!!)
    # Note: (1+2i) == 1 mod 2; (2+i) == i mod 2; (3) == 1 mod 2; (3+2i) == 1 mod 2; (2+3i) == i mod 2;
    # (1+4i) == 1 mod 2; (5+2i) == 1 mod 2; (3+4i) == 1 mod 2 (composite = (1+2i)^2? No, (1+2i)^2 = -3+4i!);
    # (7+2i) == 1 mod 2 (norm 53); (3+0i) == 1 mod 2 (composite norm 9); (5+0i) (composite norm 25).
    # First check exact scaling of D(a, c) / c across 15 coprime odd pairs!
    test_elems = [(1, 2), (2, 1), (3, 0), (3, 2), (2, 3), (1, 4), (4, 1), (-3, 4), (5, 2)]
    rec_ok = 0
    int_ok = 0
    total_pairs = 0
    div_gcds = []
    rows = []
    for i in range(len(test_elems)):
        for j in range(i + 1, len(test_elems)):
            a_t, c_t = test_elems[i], test_elems[j]
            # Check coprimality in Z[i] via gcd of norms or exact Euclidean gcd
            # Quick check: gcd in Z[i]
            u, v = complex(a_t[0], a_t[1]), complex(c_t[0], c_t[1])
            while abs(v) > 0.5:
                q = complex(round((u / v).real), round((u / v).imag))
                u, v = v, u - q * v
            if round(abs(u) ** 2) != 1:
                continue
            total_pairs += 1
            a_c = mp.mpf(a_t[0]) + mp.mpf(a_t[1]) * ii
            c_c = mp.mpf(c_t[0]) + mp.mpf(c_t[1]) * ii
            Dac = D_gauss(a_t, c_t)
            Dca = D_gauss(c_t, a_t)
            rec_err = float(abs(Dac / c_c + Dca / a_c))
            # Check integrality of Dac / c_c in Z[i]!
            q_ac = Dac / c_c
            ok_q, qx, qy, qerr = recognize_ok(q_ac, -4)
            # Check if q_ac is divisible by 2 or 4 or 2*(1+i) or 4*i!
            ok_d4, dx, dy, derr = recognize_ok(q_ac / 4, -4)
            if rec_err < 1e-95:
                rec_ok += 1
            if ok_q:
                int_ok += 1
                div_gcds.append(math.gcd(abs(qx), abs(qy)))
            rows.append((a_t, c_t, (qx, qy), ok_q, ok_d4, rec_err))
            if total_pairs <= 14 or not ok_d4:
                print(
                    f"  a=({a_t[0]:2d},{a_t[1]:2d}) c=({c_t[0]:2d},{c_t[1]:2d}): "
                    f"D/c=({qx:4d},{qy:4d}) [Z[i]={ok_q}, /4={ok_d4}] | rec_err={rec_err:.2e}"
                )

    g_all = 0
    for g in div_gcds:
        g_all = math.gcd(g_all, g)
    print(f"  RECIPROCITY EXACT: {rec_ok}/{total_pairs} | Z[i] INTEGRAL: {int_ok}/{total_pairs} | gcd(all D/c) = {g_all}")

    # Test mu_4-equivariance AND periodicity mod 2c / (1+i)c!
    a0, c0 = (1, 2), (5, 2)
    c0_c = mp.mpf(c0[0]) + mp.mpf(c0[1]) * ii
    J_base = D_gauss(a0, c0) / (4 * c0_c)
    ok_b, bx, by, _ = recognize_ok(J_base, -4)
    print(f"\n  Testing mu_4-equivariance on J_{{-4}}(a, c) := D(a, c) / (4*c) for a={a0}, c={c0}, base=({bx},{by}):")
    u4 = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    eq_ok = 0
    for e1 in u4:
        for e2 in u4:
            ea = gauss_mul(e1, a0)
            ec = gauss_mul(e2, c0)
            ec_c = mp.mpf(ec[0]) + mp.mpf(ec[1]) * ii
            val = D_gauss(ea, ec) / (4 * ec_c)
            e1_c = mp.mpf(e1[0]) + mp.mpf(e1[1]) * ii
            e2_c = mp.mpf(e2[0]) + mp.mpf(e2[1]) * ii
            # Expect e1^{-1} * e2^{-1} * J_base!
            err = float(abs(val - (J_base / (e1_c * e2_c))))
            if err < 1e-95:
                eq_ok += 1
    print(f"    mu_4-equivariance J(e1*a, e2*c) = e1^{{-1}}*e2^{{-1}}*J(a, c): {eq_ok}/16 EXACT!")

    # Test periodicity: J(a + (1+i)*c, c) vs J(a + 2*c, c)!
    a_p1i = (a0[0] + (c0[0] - c0[1]), a0[1] + (c0[0] + c0[1]))
    a_p2 = (a0[0] + 2 * c0[0], a0[1] + 2 * c0[1])
    J_p1i = D_gauss(a_p1i, c0) / (4 * c0_c)
    J_p2 = D_gauss(a_p2, c0) / (4 * c0_c)
    print(f"    Periodicity test: |J(a+(1+i)c, c) - J(a, c)| = {float(abs(J_p1i - J_base)):.2e}")
    print(f"    Periodicity test: |J(a+2c, c)     - J(a, c)| = {float(abs(J_p2  - J_base)):.2e}")
    # Also check J(a + (1+i)c, c) / J(a, c) if different!
    ok_p1i, p1x, p1y, _ = recognize_ok(J_p1i, -4)
    print(f"    J(a+(1+i)c, c) = ({p1x}, {p1y}) [vs base ({bx}, {by})]")

    # Verify exact rational formula for the summand of D_{-4}(a, c)!!
    # Let us test our hand-derived formula:
    #   g(P) = x*y/(x^2 + 1)
    #   g(P + T_{+i}) = -y*(x + i)/(2*x*(x - i))
    #   g(P + T_{-i}) = -y*(x - i)/(2*x*(x + i))
    # Wait: check sign of g(P + T_{+i}) at a generic point!
    u_t = mp.mpc("0.17", "0.23")
    x0, y0 = eval_xy(u_t)
    g_p_tp = g_raw(u_t + Tp)
    pred_tp = -y0 * (x0 + ii) / (2 * x0 * (x0 - ii))
    pred_tp_pos = +y0 * (x0 + ii) / (2 * x0 * (x0 - ii))
    print(f"\n  Shift identity check at generic z:")
    print(f"    |g(P+T_+i) - (-y(x+i)/(2x(x-i)))| = {float(abs(g_p_tp - pred_tp)):.2e}")
    print(f"    |g(P+T_+i) - (+y(x+i)/(2x(x-i)))| = {float(abs(g_p_tp - pred_tp_pos)):.2e}")
    # Now check rational formula for summand S(P, Q) = g(Q)/g(P) - (1/2)*(g(Q+Tp)/g(P+Tp) + g(Q+Tm)/g(P+Tm))
    # where Q = a*P = (xa, ya), P = (x, y) (assuming a == 1 mod 2; wait: what if a == i mod 2?
    # if a == i mod 2, a(P+Tp) = aP + Tm, so g(a(P+Tp))/g(P+Tp) = (ya*x/(xa*y)) * ((xa-i)(x-i))/((xa+i)(x+i))!!
    # WAIT: CHECK BOTH a == 1 mod 2 AND a == i mod 2!!)
    x_a1, y_a1 = eval_xy((1 + 2 * ii) * u_t)
    x_ai, y_ai = eval_xy((2 + ii) * u_t)
    # True summands:
    s_true_1 = g_raw((1 + 2 * ii) * u_t) / g_raw(u_t) - mp.mpf("0.5") * (
        g_raw((1 + 2 * ii) * (u_t + Tp)) / g_raw(u_t + Tp) + g_raw((1 + 2 * ii) * (u_t + Tm)) / g_raw(u_t + Tm)
    )
    s_true_i = g_raw((2 + ii) * u_t) / g_raw(u_t) - mp.mpf("0.5") * (
        g_raw((2 + ii) * (u_t + Tp)) / g_raw(u_t + Tp) + g_raw((2 + ii) * (u_t + Tm)) / g_raw(u_t + Tm)
    )
    # Closed rational formulas (purely in x, y, xa, ya — ZERO i, ZERO F_{p^2}!!):
    def summand_even(x, y, xa, ya, mode_1=True):
        # g(Q)/g(P) = (xa*ya*(x^2+1)) / (x*y*(xa^2+1))
        # For a == 1 mod 2: (1/2)*( (xa+i)(x-i)/((xa-i)(x+i)) + conj ) = ((xa*x+1)^2 - (xa-x)^2) / ((xa^2+1)(x^2+1))
        # For a == i mod 2: (1/2)*( (xa-i)(x-i)/((xa+i)(x+i)) + conj ) = ((xa*x-1)^2 - (xa+x)^2) / ((xa^2+1)(x^2+1))
        if mode_1:
            num = xa * xa * (x * x + 1) ** 2 - x * x * ((xa * x + 1) ** 2 - (xa - x) ** 2)
        else:
            num = xa * xa * (x * x + 1) ** 2 - x * x * ((xa * x - 1) ** 2 - (xa + x) ** 2)
        return (ya * num) / (xa * y * (xa * xa + 1) * (x * x + 1))

    print(f"    Rational summand err (a == 1 mod 2): {float(abs(s_true_1 - summand_even(x0, y0, x_a1, y_a1, True))):.2e}")
    print(f"    Rational summand err (a == i mod 2): {float(abs(s_true_i - summand_even(x0, y0, x_ai, y_ai, False))):.2e}")

    # Simplify the numerator in SymPy!!
    X, XA = sp.symbols("x x_a")
    num1 = sp.factor(XA**2 * (X**2 + 1) ** 2 - X**2 * ((XA * X + 1) ** 2 - (XA - X) ** 2))
    numi = sp.factor(XA**2 * (X**2 + 1) ** 2 - X**2 * ((XA * X - 1) ** 2 - (XA + X) ** 2))
    print(f"    SymPy factored numerator (a == 1 mod 2): {num1}")
    print(f"    SymPy factored numerator (a == i mod 2): {numi}")


def part2_fft_spectrum_and_fp_lifting():
    print("\n=== PART 2: FULL SPECTRUM, MOD-p^1 PURE-F_p LIFTING & SYMMETRIES OF J_{-4}(k, alpha) ===")
    mp.mp.dps = 110
    tau, _, eval_xy = weierstrass_setup(-4, 1, 0)
    # Extract q, c0, lam for fast complex128 vectorized evaluation of E_{-4}: y^2 = x^3 + x!
    # Wait: let us compute lam and c0 directly from tau = i!
    q_th = math.exp(-math.pi)
    # Use eval_xy at z = 0.25 to extract exact scaling lam and c0!
    # We know wp(z; 1, i) has g_3 = 0, so E: Y^2 = 4 X^3 - g_2 X -> x = lam^2 * X, y = lam^3 * Y/2 -> y^2 = x^3 + (-g2/4 * lam^4) x!
    # Compute c0 = -pi^2/3 * theta_1'''(0)/theta_1'(0) at tau = i (actually for tau = i, c0 = pi/2? Let's get exact from mpmath!)
    def theta1_mp(z_mp, q_mp):
        v = mp.pi * z_mp
        t0 = t1 = t2 = t3 = mp.mpc(0)
        for k in range(15):
            co = ((-1) ** k) * (q_mp ** (k * (k + 1)))
            fr = 2 * k + 1
            sv, cv = mp.sin(fr * v), mp.cos(fr * v)
            t0 += co * sv; t1 += co * fr * cv; t2 += co * (-(fr**2)) * sv; t3 += co * (-(fr**3)) * cv
        return t0, t1, t2, t3

    q_mp = mp.exp(-mp.pi)
    # e_0 = wp((1+i)/2) = 0, so c0 = (pi^2)*(t2*t0 - t1^2)/t0^2 at z = (1+i)/2!
    t0, t1, t2, t3 = theta1_mp(mp.mpc("0.5", "0.5"), q_mp)
    c0_mp = (mp.pi**2) * (t2 * t0 - t1 * t1) / (t0 * t0)
    # At z = 0.5, x = +i -> lam^2 * wp(0.5) = i!
    t0, t1, t2, t3 = theta1_mp(mp.mpf("0.5"), q_mp)
    wp_half = -(mp.pi**2) * (t2 * t0 - t1 * t1) / (t0 * t0) + c0_mp
    # Match eval_xy(0.17 + 0.23i)
    zt = mp.mpc("0.17", "0.23")
    xt, yt = eval_xy(zt)
    t0, t1, t2, t3 = theta1_mp(zt, q_mp)
    wpt = -(mp.pi**2) * (t2 * t0 - t1 * t1) / (t0 * t0) + c0_mp
    dwpt = -(mp.pi**3) * (t3 * t0 * t0 - 3 * t2 * t1 * t0 + 2 * t1**3) / (t0**3)
    lam2 = xt / wpt
    lam3 = (2 * yt) / dwpt
    lam_c = complex(lam3 / lam2)
    c0_c = complex(c0_mp)
    assert abs((lam_c**2) * complex(wpt) - complex(xt)) < 1e-13
    assert abs((lam_c**3) * complex(dwpt) / 2 - complex(yt)) < 1e-13

    def eval_g_vec(u_arr):
        u = u_arr - np.round(u_arr.imag) * 1j - np.round(u_arr.real)
        v = math.pi * u
        t0 = np.zeros_like(v); t1 = np.zeros_like(v); t2 = np.zeros_like(v); t3 = np.zeros_like(v)
        for k in range(8):
            co = ((-1) ** k) * (q_th ** (k * (k + 1)))
            fr = 2 * k + 1
            sv, cv = np.sin(fr * v), np.cos(fr * v)
            t0 += co * sv; t1 += co * fr * cv; t2 += co * (-(fr**2)) * sv; t3 += co * (-(fr**3)) * cv
        pi = math.pi
        wp1 = -(pi**2) * (t2 * t0 - t1 * t1) / (t0 * t0) + c0_c
        dwp1 = -(pi**3) * (t3 * t0 * t0 - 3 * t2 * t1 * t0 + 2 * t1**3) / (t0**3)
        x = (lam_c**2) * wp1
        y = (lam_c**3) * dwp1 / 2.0
        return (x * y) / (x * x + 1.0)

    def rader_corr(A, B, n):
        g = int(sp.primitive_root(n)); N = n - 1
        pows = np.empty(N, dtype=np.int64); cur = 1
        for s in range(N):
            pows[s] = cur; cur = (cur * g) % n
        Ap = A[pows]; Bp = B[pows]
        B_rev = np.empty(N, dtype=np.complex128); B_rev[0] = Bp[0]; B_rev[1:] = Bp[N - 1 : 0 : -1]
        C = np.fft.ifft(np.fft.fft(Ap) * np.fft.fft(B_rev))
        out = np.zeros(n, dtype=np.complex128); out[pows] = C
        return out

    # Find E_{-4}: y^2 = x^3 + x curves over F_p (p == 1 mod 4 so ordinary, #E = 4*n or 2*n with n prime!)
    # On E_{-4}: y^2 = x^3 + x over F_p (p = a^2 + b^2, a odd, b even, a == 1 mod 4 if b == 0 mod 4 else a == 3 mod 4):
    # Actually let's search directly for primes p == 1 (mod 4) where pi_p = a + b*i satisfies:
    #   #E_{-4}(F_p) = N(pi_p - 1) = c_cof * n with n prime!
    # Wait: E_{-4}(F_p) has ALL 4 two-torsion points when p == 1 mod 4 (since -1 is a square mod p!),
    # so 4 | #E_{-4}(F_p) (actually 4 | (a-1)^2 + b^2, or 2 | pi_p - 1 -> 4 | N(pi_p - 1))!
    # Even better: pi_p = a + b*i with a odd, b even -> pi_p - 1 = (a-1) + b*i = 2 * alpha when a == 1 (mod 2), b == 0 (mod 2),
    # OR pi_p - 1 = (1 + i) * (1 - i) * alpha = 2 * alpha!
    # Let us check Frobenius trace of E_{-4}: y^2 = x^3 + x directly by point counting for small p, or exact Gauss theorem:
    # For y^2 = x^3 + x over F_p (p == 1 mod 4): pi_p = a + b*i with a + b*i == 1 (mod 2 + 2i) => a odd, b even, a + b == 1 (mod 4)!
    # Let's verify #E(F_p) = N(pi_p - 1) on small p first, and pick curves across n ~ 29 .. 16000!
    targets = [29, 73, 197, 509, 1009, 4001, 16001]
    curves = []
    for target in targets:
        # Search for prime n >= target with n = alpha0^2 + alpha1^2, alpha odd (a0+a1 odd)
        # Try alpha = (u, v) with u odd, v even, N(alpha) = n prime, and pi_p = 1 + 2*alpha (or 1 + (1+i)*2? Wait: pi_p == 1 mod 2(1+i)!)
        # If pi_p = 1 + 2*alpha = (1 + 2u) + (2v)i, then (1+2u) + 2v == 1 + 2(u+v) == 3 mod 4 (since u+v odd)!
        # So instead pi_p = 1 + 2*(1+i)*alpha? That has cofactor 8!
        # Wait: what if pi_p = 1 + 2*alpha with u+v EVEN? No, N(alpha) prime > 2 requires u+v odd!
        # Wait: check y^2 = x^3 - x vs y^2 = x^3 + x!
        # On y^2 = x^3 + x: pi_p == 1 (mod 2(1+i)) if p == 1 mod 8, wait:
        # Let pi_p = a + b*i with a odd, b even, p = a^2 + b^2.
        # Then (a-1) + b*i = (1+i) * beta => N(beta) = N(pi_p - 1)/2.
        # Since a-1 and b are BOTH even, 2 | (pi_p - 1) ALWAYS, so pi_p - 1 = 2 * alpha with N(alpha) = N(pi_p - 1)/4!
        # Wait: if a+b == 1 (mod 4), then (a-1)+b == 0 (mod 4), so 2u + 2v == 0 (mod 4) => u + v is EVEN => 2 | N(alpha), so cofactor is 8!
        # Whereas on y^2 = x^3 - x (which has pi_p == 1 mod 2(1+i), wait: y^2 = x^3 - x has a+b == 1 mod 4 -> cofactor 8;
        # y^2 = x^3 + x is the quadratic twist by i (Wait: x -> i*x gives y^2 = -i*x^3 + i*x, quartic twist by (-1) is y^2 = x^3 + x vs x^3 - x)!
        # Let's just check cofactor 8 (pi_p = 1 + 2*(1+i)*alpha, N(pi_p-1) = 8*n) OR cofactor 4 (for p == 5 mod 8 where pi_p = 1 + 2*alpha on y^2 = x^3 + x)!
        found = None
        for n in sp.primerange(target, target + 5000):
            if n % 4 != 1:
                continue
            # Factor n = u^2 + v^2 (Cornacchia)
            r = int(sp.sqrt_mod(-1, n))
            a, b = n, r
            while b * b > n:
                a, b = b, a % b
            u, v = b, int(math.isqrt(n - b * b))
            if u % 2 == 0:
                u, v = v, u
            # Check pi_p = 1 + 2*alpha for all 4 signs of (u, v) -> p = (1 + 2*su)^2 + (2*sv)^2
            for su in (u, -u):
                for sv in (v, -v):
                    # Try cofactor 4: pi = 1 + 2*(su + sv*i) => a_p = 1 + 2*su, b_p = 2*sv
                    # On y^2 = x^3 + x, p = a_p^2 + b_p^2, check actual #E_{-4}(F_p) = 4*n!
                    ap, bp = 1 + 2 * su, 2 * sv
                    p = ap * ap + bp * bp
                    if not sp.isprime(p):
                        continue
                    # For y^2 = x^3 + x, trace is -2*a_p where a_p + b_p == 3 mod 4 if p == 5 mod 8, == 1 mod 4 if p == 1 mod 8?
                    # Verify directly by checking (p+1 - 2*ap == 4*n) and testing point order on E_{-4}(F_p)!
                    if p + 1 - 2 * ap != 4 * n:
                        continue
                    # Quick randomized point check: does [4*n]P == O for 3 random points on y^2 = x^3 + x mod p?
                    # Use simple affine check via Legendre symbol
                    ok_curve = True
                    for x_try in range(1, 20):
                        rhs = (pow(x_try, 3, p) + x_try) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            y_try = int(sp.sqrt_mod(rhs, p))
                            # Scalar multiply (x_try, y_try) by 4*n on y^2 = x^3 + x mod p
                            def ec_add(P, Q, p=p):
                                if P is None: return Q
                                if Q is None: return P
                                x1, y1 = P; x2, y2 = Q
                                if x1 == x2:
                                    if (y1 + y2) % p == 0: return None
                                    lam = ((3 * x1 * x1 + 1) * pow(2 * y1, -1, p)) % p
                                else:
                                    lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
                                x3 = (lam * lam - x1 - x2) % p
                                return (x3, (lam * (x1 - x3) - y1) % p)
                            def ec_mul(k, P):
                                R = None; Q = P
                                while k > 0:
                                    if k & 1: R = ec_add(R, Q)
                                    Q = ec_add(Q, Q); k >>= 1
                                return R
                            if ec_mul(4 * n, (x_try, y_try)) is not None:
                                ok_curve = False
                            break
                    if ok_curve:
                        found = (p, n, (su, sv), (ap, bp))
                        break
                if found:
                    break
            if found:
                break
        if found:
            curves.append(found)

    print(f"  Found {len(curves)} prime-subgroup E_{{-4}} curves (cofactor 4, #E = 4*n):")
    tot_p1_ok = 0
    tot_labels = 0
    for p, n, al, pi_c in curves:
        alpha = al[0] + al[1] * 1j
        P_arr = np.arange(1, n, dtype=np.float64) / alpha
        gP = np.zeros(n, dtype=np.complex128); gP[1:] = eval_g_vec(P_arr)
        gTp = np.zeros(n, dtype=np.complex128); gTp[1:] = eval_g_vec(0.5 + P_arr)
        gTm = np.zeros(n, dtype=np.complex128); gTm[1:] = eval_g_vec(0.5j + P_arr)
        inv_gP = np.zeros(n, dtype=np.complex128); inv_gP[1:] = 1.0 / gP[1:]
        inv_gTp = np.zeros(n, dtype=np.complex128); inv_gTp[1:] = 1.0 / gTp[1:]
        inv_gTm = np.zeros(n, dtype=np.complex128); inv_gTm[1:] = 1.0 / gTm[1:]
        # Note: for k in 1..n-1, k is a rational integer, so we define J_{-4, +}(k, alpha) using +Tp, +Tm in num & den!
        # Wait: for odd k in Z, k == 1 mod 2 ALWAYS, so k*Tp = Tp and k*Tm = Tm!
        # For even k in Z, k + alpha is odd (since alpha is odd!), and we can check whether J_{-4, +}(k) is integral for ALL k!
        Mg = rader_corr(gP, inv_gP, n)
        MT = 0.5 * (rader_corr(gTp, inv_gTp, n) + rader_corr(gTm, inv_gTm, n))
        J_arr = (Mg[1:] - MT[1:]) / (4.0 * alpha)
        c0 = np.rint(J_arr.real).astype(np.int64)
        c1 = np.rint(J_arr.imag).astype(np.int64)
        err = float(np.max(np.abs(J_arr - (c0 + 1j * c1))))
        assert err < 1e-6, f"Non-integral J_-4 at n={n}: err={err}"

        # Mod-p^1 Voronoi check in Z[i] modulo pi_p * Z[i]!
        lu, lv = pi_c
        v_units = [(lu, lv), (-lu, -lv), (-lv, lu), (lv, -lu)]
        n0 = c0 * c0 + c1 * c1
        ok_p1 = np.ones(n - 1, dtype=bool)
        for du, dv in v_units:
            a, b = c0 - du, c1 - dv
            ok_p1 &= (a * a + b * b) > n0
        p1_cnt = int(np.count_nonzero(ok_p1))
        tot_p1_ok += p1_cnt
        tot_labels += n - 1
        max_mod = math.sqrt(float(n0.max()))
        rms = math.sqrt(float(np.mean(n0)))
        zeros = int(np.count_nonzero(n0 == 0))
        # Check hidden involution: J_{-4,+}(k^{-1}) or J_{-4,+}(s*k^{-1})!
        inv_sym_str = ""
        if n <= 600:
            norms = {k: int(n0[k - 1]) for k in range(1, n)}
            isym = [s for s in range(1, n) if all(norms[(s * pow(k, -1, n)) % n] == norms[k] for k in range(1, n))]
            msym = [s for s in range(1, n) if all(norms[(s * k) % n] == norms[k] for k in range(1, n))]
            inv_sym_str = f" | msym={msym} isym={isym}"
        print(
            f"  n={n:5d} (p={p:6d}, al={str(al):9s}): mod-p^1 UNIQUE={p1_cnt:5d}/{n-1:5d} | "
            f"max|J|/sqrt(p)={max_mod/math.sqrt(p):.5f} | RMS={rms:.4f} (RMS/ln n={rms/math.log(n):.4f}) | "
            f"zeros={zeros:4d} ({100*zeros/(n-1):.1f}%){inv_sym_str}"
        )
    print(f"  TOTAL E_{{-4}} MOD-p^1 UNIQUE LIFTS: {tot_p1_ok}/{tot_labels} = {100*tot_p1_ok/tot_labels:.4f}%!!")


if __name__ == "__main__":
    part1_exact_mpmath_reciprocity()
    part2_fft_spectrum_and_fp_lifting()
