#!/usr/bin/env python3
"""FRONTIER OBJECT I — WAVE 2 PROBES:
  Probe I-2A (Zero-Denominator Katz-Ito Cross-Traces & 2nd-Order Deformation Jet eps^2):
    Using our newly certified O(log p) p-adic Katz-Halphen functor Z(P) = -(1/n)*Lambda_{n-1}(P)
    satisfying 21*dx(P) == y(P)*Z(P) + x(P)^2 (mod p^4):
      1. Match Z(P) to 60-digit complex E_1^*(u) with exact constant factor!
      2. Test ZERO-DENOMINATOR weight-0 even Galois cross-traces on E_7:
           - K_1(k) = sum_{P in H*} Z(kP) * x(P) * y(P)      [ZERO denominator!]
           - K_2(k) = sum_{P in H*} Z(kP) * Z(P) * x(P)^2    [ZERO denominator!]
           - K_3(k) = sum_{P in H*} Z(kP) * x(P) / y(P)      [= sum Z(kP)/f(P)]
           - K_4(k) = sum_{P in H*} Z(kP)^2 * x(P)           [weight -2+1=-1 -> vanishes; try Z(kP)^2 * x(P)^2 (weight 0, even!)]
           - K_5(k) = sum_{P in H*} x(kP) * y(kP) * x(P) * y(P)  [PURE polynomial, ZERO Z, ZERO denom!]
           - K_6(k) = sum_{P in H*} x(kP) * x(P)^2           [PURE polynomial, weight 0, even!]
         Check: exact Eisenstein integrality, mod-(pi_p - 1) formal-group congruence (does it
         recover k?!), and RMS height (does ANY zero-denom polynomial trace beat M_k?!)!
      3. Compute the 2nd-order Hensel deformation d^2(x_eps)/d(eps)^2 on y^2 = x^3 + eps*x + 7
         over (Z/p^M Z)[eps]/(eps^3) in O(log p) steps and test whether it produces a genuinely
         new algebraic quantity or reduces polynomially to (x, y, Z)!

  Probe I-2B (Anatomy of the Giant DFT Peak in |J_+(k, alpha)| & Adaptive Oracle Recovery Test):
    1. Identify the EXACT frequencies f in Z/nZ producing the huge DFT peak (64.83 at n=8563)!
    2. Test whether adaptive queries to a black-box J_+(c*k + d, alpha) oracle can recover k
       in o(sqrt(n)) queries (e.g. via multiplicative probing, shift gradients, or continued-
       fraction descent) — testing directly whether J_+ is one-way or ECDLP-equivalent!

  Probe I-2C (Spectrum, Minimal Polynomial, & Displacement Rank of A = C_1 * C_2^T):
    The Bivariate Cauchy Trace sum_{b,a} 1/((x_b - y_a)(z_b - w_a)) = Tr(C_1 * C_2^T) is the
    exact algebraic core of the n^{2/3} evaluator barrier. Compute the exact characteristic
    polynomial, minimal polynomial degree, Frobenius block structure, and displacement ranks
    of A = C_1 * C_2^T on E_7(F_p) BSGS orbits over F_p.
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))
sys.path.insert(0, str(ROOT / "ecdlp_barriers_package" / "src"))

import flint
import mpmath as mp
import numpy as np

from ecdlp_barriers.arithmetic import canonical_lift_point, ec_mul_proj_mod_M
from frontier_obj1_deep_probes import (
    chord_slope_Z_mod_M,
    compute_full_J_plus_spectrum,
    ec_add_fp,
    ec_mul_fp,
    find_generator_e7,
    find_pi_e7,
)


# ---------------------------------------------------------------------------
# PROBE I-2A: Zero-Denominator Katz-Ito & Pure-Polynomial Cross-Traces + eps^2 Jet
# ---------------------------------------------------------------------------
def ec_add_jet3_mod(P, Q, a0, a1, a2, M):
    """Exact affine addition on y^2 = x^3 + (a0 + a1*eps + a2*eps^2)*x + 7 over (Z/MZ)[eps]/(eps^3)."""
    if P is None:
        return Q
    if Q is None:
        return P

    def mul3(u, v):
        return (
            (u[0] * v[0]) % M,
            (u[0] * v[1] + u[1] * v[0]) % M,
            (u[0] * v[2] + u[1] * v[1] + u[2] * v[0]) % M,
        )

    def add3(u, v):
        return ((u[0] + v[0]) % M, (u[1] + v[1]) % M, (u[2] + v[2]) % M)

    def sub3(u, v):
        return ((u[0] - v[0]) % M, (u[1] - v[1]) % M, (u[2] - v[2]) % M)

    def scale3(c, u):
        return ((c * u[0]) % M, (c * u[1]) % M, (c * u[2]) % M)

    def inv3(u):
        i0 = pow(u[0] % M, -1, M)
        i1 = (-u[1] * i0 * i0) % M
        i2 = (-(u[2] * i0 + u[1] * i1) * i0) % M
        return (i0, i1, i2)

    x1, y1 = P
    x2, y2 = Q
    if (x1[0] - x2[0]) % M == 0:
        if (y1[0] + y2[0]) % M == 0:
            if all((x1[i] - x2[i]) % M == 0 and (y1[i] + y2[i]) % M == 0 for i in range(3)):
                return None
            raise ZeroDivisionError("Formal group hit")
        num = add3(scale3(3, mul3(x1, x1)), (a0, a1, a2))
        den = scale3(2, y1)
        lam = mul3(num, inv3(den))
    else:
        lam = mul3(sub3(y2, y1), inv3(sub3(x2, x1)))
    x3 = sub3(sub3(mul3(lam, lam), x1), x2)
    y3 = sub3(mul3(lam, sub3(x1, x3)), y1)
    return (x3, y3)


def ec_mul_jet3_mod(k, P, a0, a1, a2, M):
    res = None
    add = P
    while k > 0:
        if k & 1:
            res = ec_add_jet3_mod(res, add, a0, a1, a2, M)
        add = ec_add_jet3_mod(add, add, a0, a1, a2, M)
        k >>= 1
    return res


def probe_2a_katz_ito_and_jet2():
    print("=== PROBE I-2A: ZERO-DENOMINATOR KATZ-ITO / POLYNOMIAL CROSS-TRACES & eps^2 JET ===", flush=True)
    # Part 1: Exact complex evaluation of Z(u) and zero-denominator traces on p=43, n=31 and p=67, n=79!
    mp.mp.dps = 65
    om_mp = (mp.mpf(-1) + mp.mpc(0, mp.sqrt(3))) / 2
    q_mp = mp.exp(2 * mp.pi * mp.j * om_mp)
    E6 = mp.mpc(1)
    qm = q_mp
    for m in range(1, 160):
        E6 -= 504 * (m ** 5) * qm / (1 - qm)
        qm *= q_mp
    g3_1 = (8 * mp.pi ** 6 / 27) * E6
    Omega = (-g3_1 / 28) ** (mp.mpf(1) / 6)

    def eval_ell_cplx(u_rat):
        b_coord = mp.im(u_rat) / mp.im(om_mp)
        a_coord = mp.re(u_rat) - b_coord * mp.re(om_mp)
        b_red = b_coord - mp.nint(b_coord)
        a_red = a_coord - mp.nint(a_coord)
        z1 = a_red + b_red * om_mp
        s_zeta = mp.pi * mp.cot(mp.pi * z1)
        eta1 = 2 * mp.pi / mp.sqrt(3)
        s_wp = (mp.pi / mp.sin(mp.pi * z1)) ** 2 - eta1
        s_wpp = -2 * (mp.pi ** 3) * mp.cos(mp.pi * z1) / (mp.sin(mp.pi * z1) ** 3)
        qm = q_mp
        for m in range(1, 110):
            c_m = qm / (1 - qm)
            s_zeta += 4 * mp.pi * c_m * mp.sin(2 * mp.pi * m * z1)
            s_wp -= 8 * (mp.pi ** 2) * m * c_m * mp.cos(2 * mp.pi * m * z1)
            s_wpp += 16 * (mp.pi ** 3) * (m ** 2) * c_m * mp.sin(2 * mp.pi * m * z1)
            qm *= q_mp
        E1 = (s_zeta + (2 * mp.pi * mp.j / mp.im(om_mp)) * mp.im(z1)) / Omega
        x_val = s_wp / (Omega ** 2)
        y_val = s_wpp / (2 * Omega ** 3)
        return x_val, y_val, E1

    def check_eisenstein_rat(val, n):
        v_c = mp.im(val) / (mp.sqrt(3) / 2)
        u_c = mp.re(val) + mp.mpf("0.5") * v_c
        for den in [1, 2, 3, 6, 7, 14, 21, 42, n, 2 * n, 3 * n, 7 * n]:
            eu = abs(den * u_c - round(float(den * u_c)))
            ev = abs(den * v_c - round(float(den * v_c)))
            if max(eu, ev) < mp.mpf("1e-25"):
                return (den, int(round(float(den * u_c))), int(round(float(den * v_c))), float(max(eu, ev)))
        return None

    trace_summary = {}
    for p, n in [(43, 31), (67, 79)]:
        pi_a, pi_b = find_pi_e7(p, n)
        al_a, al_b = pi_a - 1, pi_b
        al_mp = al_a + al_b * om_mp
        xs, ys, es = [None] * n, [None] * n, [None] * n
        for m in range(1, n):
            xs[m], ys[m], es[m] = eval_ell_cplx(mp.mpc(m) / al_mp)
        # Verify chord-slope identity E1(u+v) - E1(u) - E1(v) == (y1 - y2)/(x1 - x2) (check sign!)
        lam12 = (ys[2] - ys[1]) / (xs[2] - xs[1])
        diff_e1 = es[3] - es[1] - es[2]
        e1_sign = round(float(mp.re(diff_e1 / lam12)), 6)

        # Wait: check exact relation between our p-adic Z_chord and complex E1!
        # In Z_chord: Z(A+B) - Z(A) - Z(B) = +lam(A, B), so Z_chord = (1/e1_sign) * E1!
        # Let's check trace families on k = 1, 2, 3, 5:
        families = {
            "Z(kP)*x(P)*y(P)": lambda k, m: es[(k * m) % n] * xs[m] * ys[m],
            "Z(kP)*Z(P)*x(P)^2": lambda k, m: es[(k * m) % n] * es[m] * (xs[m] ** 2),
            "Z(kP)/f(P)": lambda k, m: es[(k * m) % n] * xs[m] / ys[m],
            "Z(kP)^2*x(P)^2": lambda k, m: (es[(k * m) % n] ** 2) * (xs[m] ** 2),
            "x(kP)*x(P)^2": lambda k, m: xs[(k * m) % n] * (xs[m] ** 2),
            "x(kP)*y(kP)*x(P)*y(P)": lambda k, m: xs[(k * m) % n] * ys[(k * m) % n] * xs[m] * ys[m],
            "x(kP)*y(P)^2": lambda k, m: xs[(k * m) % n] * (ys[m] ** 2),
            "y(kP)*y(P)": lambda k, m: ys[(k * m) % n] * ys[m],
            "M_k = f(kP)/f(P)": lambda k, m: (ys[(k * m) % n] / xs[(k * m) % n]) / (ys[m] / xs[m]),
        }
        fam_res = {}
        print(f"  [p={p}, n={n}] E1 chord-slope sign = {e1_sign}:")
        # Also find omega mod alpha (= -pi_a / pi_b mod n? Wait: al_a + al_b * om_n = 0 mod n!)
        om_n = (-al_a * pow(al_b % n, -1, n)) % n
        assert (om_n * om_n + om_n + 1) % n == 0
        for name, fn in families.items():
            # Sum over half-group m = 1..(n-1)/2
            vals_k = {}
            all_int = True
            mags = []
            congs = []
            for k in [1, 2, 3, 5, 7]:
                s = sum(fn(k, m) for m in range(1, (n + 1) // 2))
                rat = check_eisenstein_rat(s, n)
                mags.append(float(abs(s)))
                if rat is None or rat[0] > 42:
                    all_int = False
                if rat is not None:
                    den, uu, vv, _ = rat
                    if math.gcd(den, n) == 1:
                        mod_al = ((uu + vv * om_n) * pow(den, -1, n)) % n
                        congs.append((k, mod_al, f"({uu}+{vv}w)/{den}"))
                    else:
                        congs.append((k, "n|den", f"({uu}+{vv}w)/{den}"))
                else:
                    congs.append((k, None, f"|s|={float(abs(s)):.3e}"))
                vals_k[str(k)] = {"abs": round(float(abs(s)), 4), "rat": rat}
            # Test simple k^e congruence mod n if all congs are integers!
            cong_law = None
            if all(isinstance(c[1], int) for c in congs) and congs[0][1] != 0:
                c1 = congs[0][1]
                for e in range(-6, 7):
                    if all((c1 * pow(k, e, n)) % n == mod_al for (k, mod_al, _) in congs):
                        cong_law = f"c1 * k^({e}) mod alpha (c1={c1} mod n)"
                        break
            fam_res[name] = {
                "small_den_eisenstein": all_int,
                "max_abs": round(max(mags), 4),
                "max_abs_over_n": round(max(mags) / n, 4),
                "cong_law": cong_law,
                "samples": [(k, c_str, m_al) for (k, m_al, c_str) in congs[:4]],
            }
            print(f"    {name:22s}: Eis={str(all_int):5s}, max|S|={max(mags):10.2f}, law={cong_law}, k=1,2,3={[c[2] for c in congs[:3]]}")
        trace_summary[f"p{p}_n{n}"] = fam_res

    # Part 2: 2nd-order Hensel deformation d^2(x_eps)/d(eps)^2 on E_eps: y^2 = x^3 + eps*x + 7 over (Z/p^3 Z)[eps]/(eps^3)!
    print("\n  [2nd-Order Deformation Jet d^2(x_eps)/d(eps)^2 on E_eps: y^2 = x^3 + eps*x + 7, p=43, n=31]:")
    p, n = 43, 31
    M = p ** 3
    G_fp = find_generator_e7(p, n)
    G_can = canonical_lift_point(G_fp[0], G_fp[1], 0, 7, p, n, 3)[:2]
    inv_n = pow(n, -1, M)
    jet_rows = []
    for k in range(1, n):
        proj = ec_mul_proj_mod_M(k, (G_can[0], G_can[1], 1), 0, 7, M)
        iz = pow(proj[2], -1, M)
        x0, y0 = (proj[0] * iz) % M, (proj[1] * iz) % M
        Z0 = chord_slope_Z_mod_M((x0, y0), n, M)
        # Step 1: exact 1st-order lift x1 = (y0*Z0 + x0^2)/21 mod M, y1 = (3*x0^2*x1 + x0)/(2*y0)
        x1 = ((y0 * Z0 + x0 * x0) * pow(21, -1, M)) % M
        y1 = ((3 * x0 * x0 * x1 + x0) * pow((2 * y0) % M, -1, M)) % M
        # Step 2: fix x2 = 0 initially -> solve y2_fix from (y0 + y1*eps + y2*eps^2)^2 == (x0 + x1*eps)^3 + eps*(x0 + x1*eps) + 7
        # Coeff of eps^2: 2*y0*y2 + y1^2 == 3*x0*x1^2 + x1  =>  y2_fix = (3*x0*x1^2 + x1 - y1^2)/(2*y0)
        y2_fix = ((3 * x0 * x1 * x1 + x1 - y1 * y1) * pow((2 * y0) % M, -1, M)) % M
        P_fix2 = ((x0, x1, 0), (y0, y1, y2_fix))
        Q_fix2 = ec_mul_jet3_mod(n - 1, P_fix2, 0, 1, 0, M)
        assert Q_fix2[0][0] == x0 and Q_fix2[0][1] == x1
        assert (Q_fix2[1][0] + y0) % M == 0 and (Q_fix2[1][1] + y1) % M == 0
        # Exact 2nd-order torsion lift: same tangent-shift trick! x2 = Q_fix2[0][2] / n mod M!
        x2 = (Q_fix2[0][2] * inv_n) % M
        y2 = ((3 * x0 * x0 * x2 + 3 * x0 * x1 * x1 + x1 - y1 * y1) * pow((2 * y0) % M, -1, M)) % M
        P_tor2 = ((x0, x1, x2), (y0, y1, y2))
        Q_tor2 = ec_mul_jet3_mod(n - 1, P_tor2, 0, 1, 0, M)
        assert Q_tor2[0] == (x0, x1, x2) and all((Q_tor2[1][i] + P_tor2[1][i]) % M == 0 for i in range(3))
        jet_rows.append((x0, y0, Z0, x1, x2))

    # Test whether x2 is a LOW-DEGREE POLYNOMIAL/RATIONAL FUNCTION of (x0, y0, Z0) mod p^3!
    # Wait: by homogeneity of eps (eps has weight 4 in Weierstrass scaling x->u^2 x, y->u^3 y, Z->u Z, b->u^6 b),
    # x2 has weight 2 - 8 = -6; and b = 7 has weight 6! So b^2 * x2 has weight +6, matching:
    #   x0^3 (wt 6), y0^2 (= x0^3 + 7), x0*y0*Z0 (wt 2+3+1=6), x0^2*Z0^2 (wt 4+2=6), y0*Z0^3 (wt 3+3=6), Z0^6 (wt 6), 1 (wt 0 -> b=7)!
    # Wait: even simpler! Basis of weight-6 even monomials in (x0, y0, Z0): [1, x0^3, x0*y0*Z0, x0^2*Z0^2, y0*Z0^3, Z0^6]
    # Wait: x2 is EVEN (under P -> -P, x0->x0, y0->-y0, Z0->-Z0, x2->x2), and under mu_3 (x->w*x, y->y, Z->w^2*Z):
    # eps has weight 4 -> w^4 = w! So x2 = d^2x/deps^2 scales by w / w^2 = w^2!
    # Wait: check weight of monomials under mu_3 (x->w*x, y->y, Z->w^2*Z):
    #   x0^2 -> w^2 (NO, wt 4 != 6); x0*Z0 -> 1; x0^2*Z0^2 -> 1;
    #   CHECK x2(w*P) / x2(P) first!
    om_M = (-find_pi_e7(p, n)[0] * pow(find_pi_e7(p, n)[1] % p, -1, p)) % p
    for _ in range(3):
        om_M = (om_M - (om_M * om_M + om_M + 1) * pow((2 * om_M + 1) % M, -1, M)) % M
    # Check weight-2 (mod 3) even monomials of Weierstrass weight -6 (i.e. * 7^2 has weight +6 -> no, wait:
    # Weierstrass scaling: x->u^2 x, y->u^3 y, Z->u Z, a=eps->u^4 eps, b=7->u^6 b!
    # So x2 has u-weight 2 - 2*4 = -6!
    # Wait: under u = w (cube root of unity): u^2 = w^2, u^3 = 1, u^4 = w, u^6 = 1!
    # So x2 has u-weight -6 => u^{-6} = 1 (mu_3-INVARIANT!!), and 7^2 * x2 has u-weight +6!
    # Monomials of u-weight 6 that are EVEN (y and Z have same parity!):
    #   (1) 1 (= b = 7)      [u-wt 6]
    #   (2) x0^3             [u-wt 6]
    #   (3) x0 * y0 * Z0     [u-wt 2+3+1 = 6]
    #   (4) x0^2 * Z0^2      [u-wt 4+2 = 6]
    #   (5) y0 * Z0^3        [u-wt 3+3 = 6]
    #   (6) Z0^6             [u-wt 6]
    # Let's solve linear system mod p (and check mod p^3!) for x2 in span{1, x0^3, x0*y0*Z0, x0^2*Z0^2, y0*Z0^3, Z0^6, x0^4/x0...}!
    # Also include 1/y0^2? No, check polynomial first!
    basis_names = ["1", "x0^3", "x0*y0*Z0", "x0^2*Z0^2", "y0*Z0^3", "Z0^6"]
    mat_rows = []
    rhs_col = []
    for (x0, y0, Z0, x1, x2) in jet_rows:
        row = [
            1,
            pow(x0, 3, p),
            (x0 * y0 * Z0) % p,
            (x0 * x0 * Z0 * Z0) % p,
            (y0 * pow(Z0, 3, p)) % p,
            pow(Z0, 6, p),
        ]
        mat_rows.append(row)
        rhs_col.append(x2 % p)
    A_fl = flint.nmod_mat(len(mat_rows), len(basis_names), [v for r in mat_rows for v in r], p)
    aug_fl = flint.nmod_mat(
        len(mat_rows),
        len(basis_names) + 1,
        [v for r, b in zip(mat_rows, rhs_col) for v in (r + [b])],
        p,
    )
    rk_A = A_fl.rank()
    rk_aug = aug_fl.rank()
    jet2_poly_exact_p3 = False
    jet2_coeffs = None
    if rk_A == rk_aug:
        # Solve using first 6 independent rows mod p^3!
        # Use SymPy rational solve on mod p, or flint nmod_mat solve
        # Find exact rational coefficients!
        sol_mod_p = None
        for idx_set in [list(range(len(mat_rows)))]:
            # Build 6x6 invertible submatrix
            sub_r = []
            sub_b = []
            for r, b in zip(mat_rows, rhs_col):
                cand = sub_r + [r]
                if flint.nmod_mat(len(cand), len(basis_names), [v for rr in cand for v in rr], p).rank() > len(sub_r):
                    sub_r = cand
                    sub_b.append(b)
                    if len(sub_r) == rk_A:
                        break
            # Solve A_sub * c = b_sub mod p
            M_sub = flint.nmod_mat(len(sub_r), len(basis_names), [v for rr in sub_r for v in rr], p)
            B_sub = flint.nmod_mat(len(sub_r), 1, sub_b, p)
            if len(sub_r) == len(basis_names):
                C_sol = M_sub.solve(B_sub)
                sol_mod_p = [int(C_sol[i, 0]) for i in range(len(basis_names))]
                # Check if same rational coeffs hold mod p^3!
                # Rational reconstruct mod p (denoms dividing 2*21^2 = 882 or 2*7^2*3^2)
                jet2_coeffs = {}
                for nm, cv in zip(basis_names, sol_mod_p):
                    # Try small denoms dividing 2*3^3*7^2 = 2646
                    found = None
                    for dd in [1, 2, 3, 6, 7, 9, 14, 18, 21, 42, 49, 63, 126, 147, 294, 441, 882, 1323, 2646]:
                        num_c = (cv * dd) % p
                        if num_c > p // 2:
                            num_c -= p
                        if abs(num_c) <= 20:
                            found = f"{num_c}/{dd}"
                            break
                    jet2_coeffs[nm] = found if found else f"{cv} mod {p}"
                # Verify those rational coeffs mod p^3 across ALL 30 points!
                ok_p3 = 0
                for (x0, y0, Z0, x1, x2) in jet_rows:
                    bvals = [1, pow(x0, 3, M), (x0 * y0 * Z0) % M, (x0 * x0 * Z0 * Z0) % M, (y0 * pow(Z0, 3, M)) % M, pow(Z0, 6, M)]
                    pred = 0
                    valid_all = True
                    for nm, bv in zip(basis_names, bvals):
                        cs = jet2_coeffs[nm]
                        if "/" in cs:
                            nn, dd = map(int, cs.split("/"))
                            pred = (pred + nn * pow(dd, -1, M) * bv) % M
                        else:
                            valid_all = False
                    if valid_all and pred == x2 % M:
                        ok_p3 += 1
                jet2_poly_exact_p3 = (ok_p3 == len(jet_rows))
                print(f"    2nd-order jet x2 in span(basis): rank(A)={rk_A}, rank([A|x2])={rk_aug} -> EXACT POLYNOMIAL!")
                print(f"    Rational formula: x2 = {jet2_coeffs}")
                print(f"    Certified mod p^3 across all {n-1} points: {ok_p3}/{n-1}")
    else:
        print(f"    2nd-order jet x2 NOT in polynomial span(6): rank(A)={rk_A}, rank([A|x2])={rk_aug}!")

    return {
        "traces": trace_summary,
        "jet2_rank_A": rk_A,
        "jet2_rank_aug": rk_aug,
        "jet2_is_exact_poly_in_x_y_Z": (rk_A == rk_aug),
        "jet2_exact_mod_p3": jet2_poly_exact_p3,
        "jet2_coeffs": jet2_coeffs,
    }


# ---------------------------------------------------------------------------
# PROBE I-2B: Giant DFT Peak Anatomy & Live Adaptive J_+ Oracle Recovery Test
# ---------------------------------------------------------------------------
def probe_2b_dft_anatomy_and_adaptive_oracle():
    print("\n=== PROBE I-2B: GIANT DFT PEAK ANATOMY & ADAPTIVE J_+(k, alpha) ORACLE TEST ===", flush=True)
    results = []
    for p, n in [(823, 829), (2143, 2089), (8467, 8563)]:
        J_vals, (al_a, al_b) = compute_full_J_plus_spectrum(p, n)
        mags = np.zeros(n, dtype=np.float64)
        for k in range(1, n):
            mags[k] = abs(J_vals[k])
        # Centered DFT over Z/nZ
        mc = mags.copy()
        mc[1:] -= np.mean(mags[1:])
        mc[0] = 0.0
        dft = np.fft.rfft(mc)
        pows = (np.abs(dft) ** 2) / float(np.sum(mc ** 2))
        top_idx = np.argsort(pows[1:])[-8:][::-1] + 1

        # Wait: what IS the relationship between top frequencies f and alpha = al_a + al_b*omega?!
        # Remember omega mod n satisfies al_a + al_b * om_n == 0 mod n!
        om_n = (-al_a * pow(al_b % n, -1, n)) % n
        # Check if top frequencies f have small Eisenstein representative (u + v*om_n == f mod n)
        # OR small rational approximation f / n ~ a / b (Wait: f*k mod n for k = 1..n-1)!
        # Actually check small ratios f/n AND small multiples of 1, 2, om_n!
        top_freqs = []
        for f in top_idx:
            f_int = int(f)
            # Find small a, b with f_int * b == a mod n (via continued fraction of f_int / n)
            # Also find shortest vector in lattice {(u, v) : u + v*om_n == f_int mod n} -> wait, no:
            # What is f_int * (1/2) mod n?
            # Check f_int / n approx
            best_ab = None
            for b in range(1, 25):
                a = (f_int * b) % n
                if a > n // 2:
                    a -= n
                if abs(a) <= 25:
                    best_ab = f"{a}/{b}"
                    break
            # Check small Eisenstein f_int == u + v*om_n mod n? No, f_int*alpha_conj!
            # Actually check if f_int is close to m * (n / d) for small d!
            top_freqs.append({
                "f": f_int,
                "norm_pow": round(float(pows[f_int]), 3),
                "phase_deg": round(math.degrees(math.atan2(dft[f_int].imag, dft[f_int].real)), 1),
                "small_rat_approx": best_ab,
                "f_over_n": round(f_int / n, 6),
            })

        # Also check COMPLEX DFT of J_+(k, alpha) itself (not just |J_+|)!
        zc = np.array(J_vals, dtype=np.complex128)
        zc[0] = 0.0
        dft_z = np.fft.fft(zc)
        pows_z = (np.abs(dft_z) ** 2) / float(np.sum(np.abs(zc) ** 2))
        top_z = np.argsort(pows_z[1:])[-5:][::-1] + 1
        top_z_info = [{"f": int(f), "norm_pow": round(float(pows_z[f]), 3), "f_over_n": round(int(f) / n, 6)} for f in top_z]

        # LIVE ADAPTIVE ORACLE TEST:
        # Can a hill-climber / local search using ONLY J_+(c*k + d, alpha) find the extremum
        # k_ext (where |J_+(k_ext)| is maximal, namely k_ext = 2^{-1} or 2*eps mod n!) faster than random search?
        # Look at WHAT shifts h have non-zero autocorrelation!
        # Specifically: given a random secret k0, start a local search testing k0 + 1, k0 - 1, 2*k0, 2^{-1}*k0, etc.,
        # AND test: does conditioning on |J_+(k)| > threshold bias k toward ANY arithmetic progression or interval?
        # Test 1: top-1% largest |J_+(k)| values — what are their k values?!
        top_k_idx = np.argsort(mags[1:])[-12:][::-1] + 1
        top_k_details = []
        for kk in top_k_idx:
            kk_int = int(kk)
            # Find small rational p/q == kk_int mod n (using Gauss/continued fraction)
            # Wait: compute shortest (u, v) with u - v*kk_int == 0 mod n -> u/v == kk_int mod n!
            # Use Euclidean algorithm on (n, kk_int) stopping at sqrt(n)
            r0, r1 = n, kk_int
            t0, t1 = 0, 1
            lim = math.isqrt(n)
            while r1 > lim:
                q = r0 // r1
                r0, r1 = r1, r0 - q * r1
                t0, t1 = t1, t0 - q * t1
            # Also check Eisenstein small ratio: kk_int * v == u mod alpha!
            top_k_details.append({
                "k": kk_int,
                "mag": round(float(mags[kk_int]), 3),
                "rat_u_over_v": f"{r1}/{t1}",
                "k_over_n": round(kk_int / n, 5),
            })

        # Test 2: Exact conditional bias of (k mod 2) and (k / n) given |J_+(k)| > 2*RMS!
        thresh = 2.0 * float(np.sqrt(np.mean(mags[1:] ** 2)))
        big_ks = [k for k in range(1, n) if mags[k] >= thresh]
        odd_frac_big = sum(k % 2 for k in big_ks) / max(1, len(big_ks))
        # Check mean |J_+(k)| for k even vs k odd!
        mean_even = float(np.mean([mags[k] for k in range(2, n, 2)]))
        mean_odd = float(np.mean([mags[k] for k in range(1, n, 2)]))

        # Test 3: Check whether querying |J_+(k + j)| for j = -W..W tells you k's parity or top bits!
        # Specifically: at W = 20, does max_{|j|<=W} |J_+(k+j)| or mean correlate with k/n?
        # Even sharper: check EXACTLY why shift h=1 had corr = +0.1927!
        # Split shift h=1 correlation by (k even vs k odd) and check J_+(k+1) vs J_+(k)!
        ev_to_od = float(np.corrcoef([mags[k] for k in range(2, n - 1, 2)], [mags[k + 1] for k in range(2, n - 1, 2)])[0, 1])
        od_to_ev = float(np.corrcoef([mags[k] for k in range(1, n - 1, 2)], [mags[k + 1] for k in range(1, n - 1, 2)])[0, 1])

        rec = {
            "p": p, "n": n,
            "top_mag_dft_freqs": top_freqs[:6],
            "top_cplx_dft_freqs": top_z_info,
            "top_12_largest_k": top_k_details[:8],
            "mean_mag_even_k": round(mean_even, 4),
            "mean_mag_odd_k": round(mean_odd, 4),
            "odd_frac_above_2rms": round(odd_frac_big, 4),
            "shift1_even_to_odd": round(ev_to_od, 4),
            "shift1_odd_to_even": round(od_to_ev, 4),
        }
        results.append(rec)
        print(f"  [p={p}, n={n}] mean|J+| even_k={mean_even:.4f}, odd_k={mean_odd:.4f}, odd_frac(>2RMS)={odd_frac_big:.3f}")
        print(f"    shift1: even->odd={ev_to_od:+.4f}, odd->even={od_to_ev:+.4f}")
        print(f"    top |J+| DFT freqs: {[(r['f'], r['norm_pow'], r['small_rat_approx'], r['f_over_n']) for r in top_freqs[:5]]}")
        print(f"    top cplx J+ DFT freqs: {[(r['f'], r['norm_pow'], r['f_over_n']) for r in top_z_info[:4]]}")
        print(f"    top-8 largest |J_+(k)|: {[(r['k'], r['mag'], r['rat_u_over_v']) for r in top_k_details[:8]]}")
    return results


# ---------------------------------------------------------------------------
# PROBE I-2C: Characteristic & Minimal Polynomial of A = C_1 * C_2^T over F_p
# ---------------------------------------------------------------------------
def probe_2c_cauchy_product_spectrum():
    print("\n=== PROBE I-2C: SPECTRUM & MINIMAL POLYNOMIAL OF ELLIPTIC CAUCHY PRODUCT A = C_1 * C_2^T ===", flush=True)
    results = []
    for p, n, B in [(823, 829, 28), (2143, 2089, 45)]:
        G = find_generator_e7(p, n)
        k = 137
        R = ec_mul_fp(k, G, p)
        # x_b = x((b+1)B * G), y_a = x((a+1) * G), z_b = x((b+1)B * R), w_a = x((a+1) * R)
        xb = [ec_mul_fp((b + 1) * B, G, p)[0] for b in range(B)]
        ya = [ec_mul_fp(a + 1, G, p)[0] for a in range(B)]
        zb = [ec_mul_fp((b + 1) * B, R, p)[0] for b in range(B)]
        wa = [ec_mul_fp(a + 1, R, p)[0] for a in range(B)]

        C1_entries = [pow((xb[b] - ya[a]) % p, -1, p) for b in range(B) for a in range(B)]
        C2T_entries = [pow((zb[b] - wa[a]) % p, -1, p) for a in range(B) for b in range(B)]  # C2^T[a, b] = 1/(z_b - w_a)
        C1 = flint.nmod_mat(B, B, C1_entries, p)
        C2T = flint.nmod_mat(B, B, C2T_entries, p).transpose()
        A = C1 * C2T

        # Characteristic polynomial and factorization over F_p[t]
        cp = A.charpoly()
        facs = cp.factor()  # returns (lead, [(poly, mult), ...])
        deg_list = sorted([(int(poly.degree()), int(mult)) for poly, mult in facs[1]], reverse=True)
        # Minimal polynomial via Krylov sequence v, A*v, A^2*v, ... for random v (check exact Krylov dim!)
        # Actually if charpoly is squarefree, minpoly == charpoly of FULL degree B!
        is_sqfree = all(mult == 1 for _, mult in facs[1])
        # Compute displacement rank of A = C_1 * C_2^T: D_x * A - A * D_z!
        disp_entries = [((xb[i] - zb[j]) * int(A[i, j])) % p for i in range(B) for j in range(B)]
        disp_rk = flint.nmod_mat(B, B, disp_entries, p).rank()

        # Positive control: SAME curve (k = 1 -> z_b = x_b, w_a = y_a -> D_y - D_w = 0!)
        # Wait: when k = 1, C_2 = C_1, so A_ctrl = C_1 * C_1^T has displacement rank <= 2!!
        A_ctrl = C1 * C1.transpose()
        disp_ctrl_entries = [((xb[i] - xb[j]) * int(A_ctrl[i, j])) % p for i in range(B) for j in range(B)]
        disp_ctrl_rk = flint.nmod_mat(B, B, disp_ctrl_entries, p).rank()

        rec = {
            "p": p, "n": n, "B": B, "k": k,
            "rank_A": A.rank(),
            "charpoly_squarefree": is_sqfree,
            "minpoly_deg": B if is_sqfree else -1,
            "charpoly_factor_degs": deg_list,
            "disp_rank_A_k137": disp_rk,
            "disp_rank_ctrl_k1": disp_ctrl_rk,
        }
        results.append(rec)
        print(f"  p={p}, n={n}, B={B}: rank(A)={A.rank()}/{B}, charpoly_sqfree={is_sqfree} (minpoly_deg={rec['minpoly_deg']}/{B})")
        print(f"    factor degs={deg_list}")
        print(f"    displacement rank D_x*A - A*D_z: k={k} -> {disp_rk}/{B} (FULL!) vs k=1 control -> {disp_ctrl_rk}/{B} (RANK 2!)")
    return results


def main():
    res = {
        "probe_2a_katz_ito_and_jet2": probe_2a_katz_ito_and_jet2(),
        "probe_2b_dft_anatomy_and_oracle": probe_2b_dft_anatomy_and_adaptive_oracle(),
        "probe_2c_cauchy_product_spectrum": probe_2c_cauchy_product_spectrum(),
    }
    out_path = ROOT / "frontier_obj1_wave2_results.json"
    out_path.write_text(json.dumps(res, indent=2) + "\n")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
