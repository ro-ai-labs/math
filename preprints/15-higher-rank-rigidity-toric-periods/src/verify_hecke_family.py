"""Certified analytic class-number prover (bounded inverse-Mellin residues + explicit
global tail & contour-shift error balls) AND 260-bit numerical Miller-ODE Hecke
L'(0, chi_j) verification for Paper 15.

Precision schedule:
  - Certified analytic class-number proof: 384-bit Arb, poles through s = -221
    (contour at Re(s) = -221.5), global tail bound k = 25, X_cut = 75, independent
    quadratic-splitting Euler coefficients cross-checked against LLL coefficients,
    plus certified two-split root-number verification W = +1.
  - High-precision Miller-ODE numerical diagnostic: 260 target bits (2^{-260} ~ 5.40e-79),
    330 evaluation bits, 350 kernel precomputation bits, with independent third-split
    t = 0.97 consistency and exact W = 1 control.

Modes:
  default:          17 algebraically certified h_H = 1 fields.
  --full:           all 27 selected benchmark fields with conductors up to q = 6679 (certifying 26 ones and h_H = 3 at q = 6679).
  --write-results:  write results/paper15_summary.json (requires --full).
  --check:          recompute and validate against stored results/paper15_summary.json (requires --full).
"""
import argparse
from decimal import Decimal, ROUND_CEILING
import json
import math
import os
from pathlib import Path
import time
from flint import arb, arb_poly, ctx, fmpz, nmod_poly

from hecke_lfun_engine import KernelTable, SmallXSeries, build_cubic_dirichlet_coeffs
from verify_exceptional_family import (
    BASE_FIELDS,
    CERTIFIED_H1_CASES,
    HIGHER_CASES,
    certified_cubic_roots,
    cubic_mul,
    cubic_pow_unit,
    cubic_sub,
    prime_ideal_contains,
    validate_exceptional_member,
)

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")


def fmt_up(x, sig=4):
    """Strict upward rounding from an exact binary float via Decimal.from_float."""
    if not math.isfinite(x) or x < 0:
        raise ArithmeticError(f"Invalid nonnegative finite bound: {x}")
    if x == 0.0:
        return "0.000e+00"
    d = Decimal.from_float(x)
    exp = d.adjusted()
    q = Decimal(1).scaleb(exp - sig + 1)
    rounded = d.quantize(q, rounding=ROUND_CEILING)
    assert rounded >= d and float(rounded) >= x
    return f"{rounded:.{sig - 1}e}"


def upper(x):
    if not x.is_finite():
        raise ArithmeticError("nonfinite error bound")
    val = math.nextafter(float(x.upper()), math.inf)
    assert math.isfinite(val)
    return val


def build_splitting_dirichlet_coeffs(f0, f1, f2, A_el, q_p, r_q, N_max):
    """Independent Dirichlet coefficient builder using ONLY splitting of W^2 - A*W + A = 0
    over every residue field O_K / p_K (zero LLL), proving chi_j(p_K) directly from Artin
    reciprocity for H_j = K(W_j)."""
    is_p = bytearray(b"\x01") * (N_max + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(N_max) + 1):
        if is_p[i]:
            is_p[i * i : N_max + 1 : i] = bytearray(len(range(i * i, N_max + 1, i)))

    # Discriminant D = A*(A - 4) of W^2 - A*W + A = 0
    D_el = cubic_mul(A_el, cubic_sub(A_el, (4, 0, 0)), f0, f1, f2)
    a = [0] * (N_max + 1)
    a[1] = 1
    for p in range(2, N_max + 1):
        if not is_p[p]:
            continue
        _, facs = nmod_poly([f0, f1, f2, 1], p).factor()
        p_ids = []
        for g_fac, _ in facs:
            d = g_fac.degree()
            if p ** d > N_max:
                continue
            if p == q_p and d == 1 and (-int(g_fac[0])) % p == r_q:
                p_ids.append((1, 0))
                continue
            if p == 2:
                # Over F_{2^d}, W^2 - A*W + A = 0 splits iff Tr_{F_{2^d}/F_2}(A^{-1}) == 0.
                # Directly count roots in F_{2^d} (at most 8 elements!).
                if d == 1:
                    rt = (-int(g_fac[0])) % 2
                    Av = (A_el[0] + A_el[1] * rt + A_el[2] * rt * rt) % 2
                    rw = sum(1 for w in (0, 1) if (w * w - Av * w + Av) % 2 == 0)
                elif d == 2:
                    g0, g1 = int(g_fac[0]), int(g_fac[1])
                    a0 = (A_el[0] - A_el[2] * g0) % 2
                    a1 = (A_el[1] - A_el[2] * g1) % 2
                    rw = 0
                    for w0 in (0, 1):
                        for w1 in (0, 1):
                            sq0 = (w0 * w0 - w1 * w1 * g0) % 2
                            sq1 = (2 * w0 * w1 - w1 * w1 * g1) % 2
                            aw0 = (a0 * w0 - a1 * w1 * g0) % 2
                            aw1 = (a0 * w1 + a1 * w0 - a1 * w1 * g1) % 2
                            if (sq0 - aw0 + a0) % 2 == 0 and (sq1 - aw1 + a1) % 2 == 0:
                                rw += 1
                else:
                    rw = 0
                    for w0 in (0, 1):
                        for w1 in (0, 1):
                            for w2 in (0, 1):
                                w = (w0, w1, w2)
                                w2p = cubic_mul(w, w, f0, f1, f2, 2)
                                aw = cubic_mul(A_el, w, f0, f1, f2, 2)
                                if all((w2p[k] - aw[k] + A_el[k]) % 2 == 0 for k in range(3)):
                                    rw += 1
                p_ids.append((d, 1 if rw == 2 else -1))
            else:
                # Odd prime p: W^2 - A*W + A splits over F_{p^d} iff D^{(p^d - 1)/2} == +1 in F_{p^d}!
                if d == 1:
                    rt = (-int(g_fac[0])) % p
                    Dv = (D_el[0] + D_el[1] * rt + D_el[2] * rt * rt) % p
                    assert Dv != 0
                    ch = 1 if pow(Dv, (p - 1) // 2, p) == 1 else -1
                elif d == 2:
                    # Norm from F_{p^2} to F_p of D0 + D1*t (mod t^2 + g1*t + g0)
                    g0, g1 = int(g_fac[0]), int(g_fac[1])
                    d0 = (D_el[0] - D_el[2] * g0) % p
                    d1 = (D_el[1] - D_el[2] * g1) % p
                    # N_{F_{p^2}/F_p}(d0 + d1*t) = d0^2 - g1*d0*d1 + g0*d1^2
                    nrm = (d0 * d0 - g1 * d0 * d1 + g0 * d1 * d1) % p
                    assert nrm != 0
                    ch = 1 if pow(nrm, (p - 1) // 2, p) == 1 else -1
                else:
                    # Inert p: N_{F_{p^3}/F_p}(D) = N_{K/Q}(D) mod p = (-q) mod p!
                    # Check directly via cubic_norm(D_el) mod p:
                    e0 = D_el
                    e1 = (-e0[2] * f0, e0[0] - e0[2] * f1, e0[1] - e0[2] * f2)
                    e2 = (-e1[2] * f0, e1[0] - e1[2] * f1, e1[1] - e1[2] * f2)
                    nrm = (
                        e0[0] * (e1[1] * e2[2] - e1[2] * e2[1])
                        - e1[0] * (e0[1] * e2[2] - e0[2] * e2[1])
                        + e2[0] * (e0[1] * e1[2] - e0[2] * e1[1])
                    ) % p
                    assert nrm != 0
                    ch = 1 if pow(nrm, (p - 1) // 2, p) == 1 else -1
                p_ids.append((d, ch))
        max_e, pw = 0, 1
        while pw * p <= N_max:
            pw *= p
            max_e += 1
        loc = [0] * (max_e + 1)
        loc[0] = 1
        for d, ch in p_ids:
            if ch:
                for e in range(d, max_e + 1):
                    loc[e] += ch * loc[e - d]
        for n in range(1, N_max // p + 1):
            an = a[n]
            if an and n % p != 0:
                pk, e = p, 1
                while n * pk <= N_max:
                    if loc[e]:
                        a[n * pk] = an * loc[e]
                    pk *= p
                    e += 1
    return a


class CertifiedResidueEvaluator:
    """Certified bounded-residue evaluator for G_0(x) and G_1(x) with explicit rigorous
    contour-shift error ball at Re(s) = -2*K_max - 3/2."""

    def __init__(self, K_max=110):
        self.K_max = K_max
        self.M = 2 * K_max + 1
        ser = SmallXSeries(K_max=K_max)
        self.c0_const = ser.c0_const
        self.sqrt_pi = ser.sqrt_pi

        c0A = [arb(0)] * (2 * K_max + 2)
        c0B = [arb(0)] * (2 * K_max + 2)
        c1A = [arb(0)] * (2 * K_max + 2)
        c1B = [arb(0)] * (2 * K_max + 2)
        for k in range(K_max + 1):
            c0A[2 * k + 1] = ser.odd0_A[k]
            c0B[2 * k + 1] = ser.odd0_B[k]
            c1A[2 * k + 1] = ser.odd1_A[k]
            c1B[2 * k + 1] = ser.odd1_B[k]
            if k >= 1:
                c0A[2 * k] = ser.even0[k]
                c1A[2 * k] = ser.even1[k]
        self.p0A = arb_poly(c0A)
        self.p0B = arb_poly(c0B)
        self.p1A = arb_poly(c1A)
        self.p1B = arb_poly(c1B)
        self.p01A = arb_poly([a + b for a, b in zip(c0A, c1A)])
        self.p01B = arb_poly([a + b for a, b in zip(c0B, c1B)])

        denom = arb(1)
        for r_i in range(self.M + 1):
            denom *= arb(r_i) + arb(1) / 2
        for r_i in range(K_max + 1):
            denom *= arb(r_i) + arb(1) / 4
        self.denom = denom
        # |R_{G_j}(x)| <= (2 * Gamma(3/4) / (sqrt(pi) * M)) * x^{M+1/2} / denom (for each j=0,1);
        # computed directly via Arb Gamma(3/4) (< 1.25) and 2 > 4*sqrt(2)/pi ~ 1.8006.
        gamma34 = (arb(3) / 4).gamma()
        assert gamma34.is_finite() and gamma34 < arb("1.25")
        self.err_pref_single = (arb(2) * gamma34) / (self.sqrt_pi * self.M * self.denom)

    def eval_G0_G1_cert(self, x, x_max_bound):
        lx = x.log()
        err = self.err_pref_single * (x_max_bound ** (self.M + arb(1) / 2))
        g0 = (self.c0_const - self.sqrt_pi * lx + self.p0A(x) - lx * self.p0B(x)) + arb(0, err)
        g1 = (arb(1) / x - self.sqrt_pi + self.p1A(x) - lx * self.p1B(x)) + arb(0, err)
        return g0, g1

    def eval_G01_cert(self, x, x_max_bound):
        lx = x.log()
        err = (2 * self.err_pref_single) * (x_max_bound ** (self.M + arb(1) / 2))
        val = (self.c0_const - self.sqrt_pi) + arb(1) / x - self.sqrt_pi * lx + self.p01A(x) - lx * self.p01B(x)
        return val + arb(0, err)


def certified_cutoff(A_c, X_cut=75):
    """Exact Arb ceiling N_lim = ceil(X_cut * 1.05 * A_c) + 1 with zero float leakage."""
    x = arb(X_cut) * 105 * A_c / 100
    n = x.ceil().unique_fmpz()
    if n is None:
        raise ArithmeticError(f"Ambiguous certified cutoff for A_c={A_c}")
    return int(n) + 1


def certify_class_number_analytic(chi_cert, abs_dK, q, two_logZ, cert_eval, N_lim):
    """Rigorous Arb certification of both root number W = +1 (via W^2 = 1 and certified
    two-split ratio) AND the exact integer class number h_H = L'(0, chi) / (2 log|Z|),
    using the LLL-free quadratic-splitting Euler coefficients chi_cert."""
    pi = arb.pi()
    spi = pi.sqrt()
    A_c = (arb(abs_dK) * arb(q)).sqrt() / (2 * pi * spi)
    k_tail = 25
    assert N_lim < len(chi_cert)

    def tail_bound_single(t_scale):
        # For sum_{n > N_lim} |a_n| G_j(n / (A * t_scale)) <= Gamma(k)*Gamma((k+1)/2) * (A*t_scale)^3 / ((k-3) * (N/(A*t_scale))^{k-3})
        At = A_c * t_scale
        return arb(k_tail).gamma() * (arb(k_tail + 1) / 2).gamma() * (At ** 3) / (
            (k_tail - 3) * (arb(N_lim) / At) ** (k_tail - 3)
        )

    # Step 1: Certify W = +1 unconditionally (since chi is real, W in {+1, -1}, so |W - 1| < 1 proves W = +1!)
    def S_cert(tv):
        s0, s1 = arb(0), arb(0)
        iAt = arb(1) / (A_c * tv)
        iAot = tv / A_c
        xm0 = arb(N_lim) * iAt
        xm1 = arb(N_lim) * iAot
        for n in range(1, N_lim + 1):
            c0 = chi_cert[n]
            if not c0:
                continue
            g0, _ = cert_eval.eval_G0_G1_cert(n * iAt, xm0)
            _, g1 = cert_eval.eval_G0_G1_cert(n * iAot, xm1)
            s0 += c0 * g0
            s1 += c0 * g1
        tb0 = tail_bound_single(tv)
        tb1 = tv * tail_bound_single(arb(1) / tv)
        return s0 + arb(0, tb0), tv * s1 + arb(0, tb1)

    s0a, s1a = S_cert(arb("1.0"))
    s0b, s1b = S_cert(arb("1.05"))
    den = s1a - s1b
    assert abs(den) > 0, f"Degenerate two-split denominator: {den}"
    W_cert = -(s0a - s0b) / den
    assert W_cert.is_finite(), f"Nonfinite W_cert: {W_cert}"
    assert abs(W_cert - 1) < arb("1e-2"), f"Failed to certify W = +1: {W_cert}"

    # Step 2: Using certified W = +1, evaluate L'(0, chi) = (S0(1) + S1(1)) / sqrt(pi) with explicit tail ball!
    lp_cert = (s0a + s1a) / spi
    h_ball = lp_cert / two_logZ
    h_int = h_ball.unique_fmpz()
    if h_int is None:
        raise ArithmeticError(f"No unique integer contained in class-number ball {h_ball}")
    h_unique = int(h_int)
    assert h_unique >= 1
    assert abs(h_ball - h_unique) < arb("1e-3"), f"Loose class-number enclosure: {h_ball}"
    return h_unique, upper(abs(h_ball - h_unique))


def eval_quad_Lprime(chi0, abs_dK, q, kt):
    """Evaluate real quadratic Hecke L'(0, chi) using splits t=1.0, 1.05, third split t=0.97,
    AND independent exact W = 1 control."""
    pi = arb.pi()
    sqrt_pi = pi.sqrt()
    A = (arb(abs_dK) * arb(q)).sqrt() / (2 * pi * sqrt_pi)

    def S_val(tv):
        s0, s1 = arb(0), arb(0)
        iAt = arb(1) / (A * tv)
        iAot = tv / A
        n_lim = int(kt.x_cut * float(A * max(tv, arb(1) / tv))) + 2
        assert n_lim < len(chi0)
        for n in range(1, n_lim + 1):
            c0 = chi0[n]
            if not c0:
                continue
            g0, _ = kt.eval_G0_G1(n * iAt)
            _, g1 = kt.eval_G0_G1(n * iAot)
            if g0 != 0:
                s0 += c0 * g0
            if g1 != 0:
                s1 += c0 * g1
        return s0, tv * s1

    s0a, s1a = S_val(arb("1.0"))
    s0b, s1b = S_val(arb("1.05"))
    s0c, s1c = S_val(arb("0.97"))
    assert abs(s1a - s1b) > 0
    W = -(s0a - s0b) / (s1a - s1b)
    lp_fit = (s0a + W * s1a) / sqrt_pi
    lp_097 = (s0c + W * s1c) / sqrt_pi
    lp_W1 = (s0a + s1a) / sqrt_pi
    return lp_fit, W, upper(abs(lp_097 - lp_fit)), lp_W1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="Include 10 higher conductors up to q=6679 (h_H=3)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write-results", action="store_true", help="Write results/paper15_summary.json (requires --full)")
    mode.add_argument("--check", action="store_true", help="Validate recomputed results against stored results/paper15_summary.json (requires --full)")
    args = parser.parse_args()
    if (args.write_results or args.check) and not args.full:
        parser.error("--write-results and --check require --full")

    t0 = time.monotonic()
    # 1. Initialize certified bounded-residue evaluator at 384 bits
    ctx.prec = 384
    cert_eval = CertifiedResidueEvaluator(K_max=110)

    # 2. Initialize Miller-ODE kernel table (260 target / 350 precomp; evaluated at 330 bits)
    ctx.prec = 330
    kt = KernelTable(target_bits=260, x_split=1.5)
    assert math.isfinite(kt.err_g0) and math.isfinite(kt.err_h1)
    assert kt.err_g0 < 1e-80 and kt.err_h1 < 1e-80, (
        f"Kernel matching diagnostics too large: err_g0={kt.err_g0}, err_h1={kt.err_h1}"
    )
    err_g0_up = math.nextafter(kt.err_g0, math.inf)
    err_h1_up = math.nextafter(kt.err_h1, math.inf)
    print(
        f"=== PAPER 15: CERTIFIED ANALYTIC CLASS NUMBERS + 260-BIT MILLER-ODE HECKE SUITE ===\n"
        f"    Schedule: 260 target bits (2^-260 ~ 5.40e-79) / 330 eval bits / 350 kernel precomp bits\n"
        f"    Kernel matching diagnostics: err_g0 <= {fmt_up(err_g0_up, 3)}, err_h1 <= {fmt_up(err_h1_up, 3)}"
    )

    # Certified high-precision root enclosures at 384 bits
    ctx.prec = 384
    roots = {}
    for disc, (f0, f1, f2) in BASE_FIELDS.items():
        roots[disc] = certified_cubic_roots(f0, f1, f2)

    tasks = [(d, j, q, a, 1, "certified_h1") for d, j, q, a in CERTIFIED_H1_CASES]
    if args.full:
        tasks += [(d, j, q, a, h, "certified_analytic_higher") for d, j, q, a, h in HIGHER_CASES]

    target_260 = arb(2) ** (-260)
    results = []
    max_err_h1 = 0.0
    max_err_all = 0.0
    max_w_err = 0.0
    max_t097_err = 0.0
    max_cert_h_err = 0.0

    for disc, j, q, a, h_expected, grp in tasks:
        f0, f1, f2 = BASE_FIELDS[disc]
        r, zc = roots[disc]
        # Independently validate family membership (odd j, prime q == 3 mod 4, 0 < r^j < 4, N(4-A)=q, root a mod q)
        validate_exceptional_member(disc, j, q, a, roots)
        A_el = cubic_pow_unit((0, 1, 0), j, f0, f1, f2)
        T_el = cubic_sub(A_el, (2, 0, 0))
        D_el = cubic_mul(A_el, cubic_sub(A_el, (4, 0, 0)), f0, f1, f2)

        ctx.prec = 384
        Tv = T_el[0] + T_el[1] * zc + T_el[2] * zc * zc
        Dv = D_el[0] + D_el[1] * zc + D_el[2] * zc * zc
        Z = (Tv + Dv.sqrt()) / 2
        if abs(Z) < 1:
            Z = (Tv - Dv.sqrt()) / 2
        assert abs(Z) > 1, f"Failed to select |Z| > 1 sheet at D={disc}, q={q}: {abs(Z)}"
        two_logZ = 2 * abs(Z).log()
        assert two_logZ.is_finite() and two_logZ > 0

        A_c = (arb(abs(disc)) * arb(q)).sqrt() / (2 * arb.pi() ** arb("1.5"))
        N_cert = certified_cutoff(A_c, X_cut=75)
        N_ode = int(kt.x_cut * float(A_c.upper()) * 1.08) + 500
        N_max = max(N_cert, N_ode)

        # Build Dirichlet coefficients via LLL AND cross-check against direct quadratic splitting up to N_cert!
        chi = build_cubic_dirichlet_coeffs(f0, f1, f2, float(r.mid()), q, a, N_max)
        chi_split = build_splitting_dirichlet_coeffs(f0, f1, f2, A_el, q, a, N_cert)
        assert chi[: N_cert + 1] == chi_split, f"Euler coefficient mismatch at D={disc}, q={q}!"

        # 1. RIGOROUS CERTIFIED ANALYTIC CLASS NUMBER PROOF (using LLL-free chi_split, independent of h_expected!)
        h_cert, h_cert_err = certify_class_number_analytic(chi_split, abs(disc), q, two_logZ, cert_eval, N_cert)
        assert h_cert == h_expected, f"Certified h_H={h_cert} != expected {h_expected} at D={disc}, q={q}"
        max_cert_h_err = max(max_cert_h_err, h_cert_err)

        # 2. 260-BIT MILLER-ODE NUMERICAL DIAGNOSTIC at 330 working bits
        ctx.prec = 330
        target_val = h_cert * two_logZ
        lp_fit, W, err_097, lp_W1 = eval_quad_Lprime(chi, abs(disc), q, kt)
        # Strictly enforce advertised 260-bit target threshold!
        assert abs(lp_fit - target_val) < target_260
        assert abs(lp_W1 - target_val) < target_260
        assert abs(W - 1) < target_260
        assert err_097 < float(target_260.lower())

        err_fit = upper(abs(lp_fit - target_val))
        err_W1 = upper(abs(lp_W1 - target_val))
        w_err = upper(abs(W - 1))
        max_err_all = max(max_err_all, err_fit, err_W1)
        if grp == "certified_h1":
            max_err_h1 = max(max_err_h1, err_fit, err_W1)
        max_w_err = max(max_w_err, w_err)
        max_t097_err = max(max_t097_err, err_097)

        results.append({
            "D": disc, "j": j, "q": q, "a": a, "h_H": h_cert,
            "certification_status": "algebraic_h1_and_certified_analytic" if grp == "certified_h1" else "certified_analytic",
            "cert_h_err_upper": h_cert_err,
            "Lprime_approx": lp_W1.str(22, radius=False),
            "err_W1_upper": err_W1, "err_fit_upper": err_fit,
            "W_minus_1_upper": w_err, "t097_upper": err_097,
        })
        print(
            f"  D={disc:3d} j={j:3d} q={q:4d} (a={a:4d}, cert h={h_cert} +/- {fmt_up(h_cert_err, 2)}): "
            f"|L'_ODE(0)-2h log|Z|| <= {fmt_up(max(err_fit, err_W1))}, "
            f"|W_fit-1| <= {fmt_up(w_err, 3)}, |L'_0.97-L'_1| <= {fmt_up(err_097, 3)}",
            flush=True,
        )

    out_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
    out_path = os.path.join(out_dir, "paper15_summary.json")
    payload = {
        "schema_notes": {
            "certified_interval_fields": [
                "cert_h_err_upper",
                "max_cert_h_err_upper",
            ],
            "numerical_ode_diagnostic_fields": [
                "Lprime_approx",
                "err_W1_upper",
                "err_fit_upper",
                "W_minus_1_upper",
                "t097_upper",
                "max_err_certified_h1",
                "max_err_all",
                "max_W_minus_1",
                "max_t097",
                "kernel_err_g0_upper",
                "kernel_err_h1_upper",
            ],
            "benchmark_selection": (
                "27 selected benchmark fields with conductors q <= 6679 (q not dividing D_K) "
                "across the four base complex cubic fields D_K in {-23, -31, -44, -59}."
            ),
        },
        "precision_schedule": {
            "certified_analytic_bits": 384,
            "certified_contour_poles_through": -221,
            "certified_tail_k": 25,
            "ode_target_bits": 260,
            "ode_eval_bits": 330,
            "ode_precomp_bits": 350,
            "kernel_err_g0_upper": err_g0_up,
            "kernel_err_h1_upper": err_h1_up,
        },
        "num_certified_h1": len(CERTIFIED_H1_CASES),
        "num_higher": len(HIGHER_CASES),
        "max_cert_h_err_upper": max_cert_h_err,
        "max_err_certified_h1": max_err_h1,
        "max_err_all": max_err_all,
        "max_W_minus_1": max_w_err,
        "max_t097": max_t097_err,
        "cases": results,
    }

    expected_bytes = (json.dumps(payload, indent=2, allow_nan=False) + "\n").encode("utf-8")
    if args.write_results:
        os.makedirs(out_dir, exist_ok=True)
        Path(out_path).write_bytes(expected_bytes)
        print(f"\nWrote full certified summary ({len(results)} fields) to {out_path}")
    elif args.check:
        stored_bytes = Path(out_path).read_bytes()
        if stored_bytes != expected_bytes:
            raise AssertionError(
                f"Published summary {out_path} differs from canonical recomputed JSON bytes!"
            )
        stored = json.loads(stored_bytes.decode("utf-8"))
        assert len(stored["cases"]) == 27
        for r_row in stored["cases"]:
            for bound_key in ("cert_h_err_upper", "err_W1_upper", "err_fit_upper", "W_minus_1_upper", "t097_upper"):
                bv = r_row[bound_key]
                assert isinstance(bv, float) and math.isfinite(bv) and bv >= 0.0
            assert r_row["cert_h_err_upper"] < 1e-3
            assert max(r_row["err_W1_upper"], r_row["err_fit_upper"]) < 2.0 ** (-260)
        print(f"\nCHECK MODE PASS: canonical JSON bytes (all 27 cases, error bounds, and metadata) match {out_path} identically!")

    print(
        f"ALL {len(results)} CERTIFIED CLASS-NUMBER + 260-BIT HECKE CHECKS PASSED IN {time.monotonic() - t0:.2f}s! "
        f"(max cert |h_ball - h| <= {fmt_up(max_cert_h_err, 3)}, max ODE err <= {fmt_up(max_err_all)})"
    )


if __name__ == "__main__":
    main()
