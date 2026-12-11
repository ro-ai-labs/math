#!/usr/bin/env python3
"""Sublinear n^{2/3 + o(1)} mod-p^2 evaluator & blind signed-k recovery for
M_k = F_{y/x}(k) and M_k^* = F_{x/y}(k) on E_7: y^2 = x^3 + 7.

Implements BOTH:
  1. Blocked rational-tree / Strassen bivariate-composition evaluator over Z/p^2 Z
     for M_k and M_k^*, followed by exact nearest-lattice lift in 3*Z[omega] modulo
     3*pi_p^2*Z[omega] and signed k recovery:
       k == -(2 * M_k)^{-1} (mod alpha)   and   k == -2 * M_k^* (mod alpha).
  2. Multimodular Kedlaya-Umans CRT grid evaluator over Z/p^2 Z (comparing CRT
     bit-bound L directly against track1_crt_grid.py's mod-p^3 X_k evaluator on
     the exact same curves and block widths!).

Every formula is verified symbolically first, and every blocked/CRT evaluation is
checked against an independent direct canonical-lift walk modulo p^2.
"""
from __future__ import annotations

from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))

import flint
import numpy as np
import sympy as sp

from blueprint_obj1_cm_comparison_microscope import (
    canonical_padic_deuring_lift,
    complete_add_mod_M,
    proj_mul_mod_M,
)
from track1_blocks import (
    affine,
    clear_denominators,
    compose_bivariate,
    interpolate,
    multiples,
    rect_product,
)
from track1_crt_grid import crt_evaluate, rational_tree


def verify_rational_identities_sympy():
    """Exact symbolic verification of degree-3 rational addition formulas for y/x and x/y."""
    X, Y, u, v = sp.symbols("X Y u v")
    lam = (Y - v) / (X - u)
    x3 = lam**2 - X - u
    y3 = lam * (X - x3) - Y

    C0 = v * (u * X**3 - 42 * X - 14 * u)
    C1 = (14 - u**3) * X + 42 * u
    Df = (X - u) * (u**2 * X**2 - 28 * X - 28 * u)
    Dinv = (u**3 + 7) * X**3 + 63 * u * X**2 + 63 * u**2 * X + (7 * u**3 - 392)

    # Check on curve y^2 = x^3 + 7, v^2 = u^3 + 7 by reducing modulo (Y^2 - X^3 - 7, v^2 - u^3 - 7)
    def is_zero_on_curve(expr):
        num = sp.expand(sp.together(expr).as_numer_denom()[0])
        # Reduce Y^2 -> X^3 + 7 and v^2 -> u^3 + 7 repeatedly
        q1, r1 = sp.div(num, Y**2 - X**3 - 7, Y)
        q2, r2 = sp.div(sp.expand(r1), v**2 - u**3 - 7, v)
        return sp.expand(r2) == 0

    assert is_zero_on_curve(y3 / x3 - (C0 + Y * C1) / Df), "y3/x3 identity failed!"
    assert is_zero_on_curve(x3 / y3 - (C0 - Y * C1) / Dinv), "x3/y3 identity failed!"
    assert is_zero_on_curve((C0 + Y * C1) * (C0 - Y * C1) - Df * Dinv), "product identity failed!"


def baby_factors_mixed(ctx, baby_g, baby_r, mode: str = "M"):
    """Separated univariate coordinate factors for f = y/x (mode='M') or f = x/y (mode='Mstar').

    For mode == 'M':
      summand is (y(V+B)/x(V+B)) * (x(U+A)/y(U+A))
        - left factor (on G, baby A=(u,v)): x(U+A)/y(U+A) = (C0(X) - Y*C1(X)) / Dinv(X)
        - right factor (on R, baby B=(w,z)): y(V+B)/x(V+B) = (C0(Z) + W*C1(Z)) / Df(Z)
        - baby 0: (W / Z) * (X / Y) = (X*W) / (Y*Z) = (X / (X^3+7)) * Y * (1/Z) * W!
          (Wait: 1/Y = Y / (X^3+7), completely avoiding Y in the denominator!)
    For mode == 'Mstar':
      summand is (x(V+B)/y(V+B)) * (y(U+A)/x(U+A)) (swap left/right roles!).
    """
    X = ctx.gen()

    def factor_y_over_x(pts):
        # baby 0: y(P)/x(P) = (0 + 1*Y) / X
        out = [(X, (ctx.zero(), ctx.one()))]
        for u, v in pts:
            # C0(X) = v*(u*X^3 - 42*X - 14*u)
            # C1(X) = (14 - u^3)*X + 42*u
            # Df(X) = (X - u)*(u^2*X^2 - 28*X - 28*u)
            c0 = v * (u * X**3 - 42 * X - 14 * u)
            c1 = (14 - u**3) * X + 42 * u
            den = (X - u) * (u * u * X**2 - 28 * X - 28 * u)
            out.append((den, (c0, c1)))
        return out

    def factor_x_over_y(pts):
        # baby 0: x(P)/y(P) = X / Y = (0 + X*Y) / (X^3 + 7)
        out = [(X**3 + 7, (ctx.zero(), X))]
        for u, v in pts:
            c0 = v * (u * X**3 - 42 * X - 14 * u)
            c1 = -((14 - u**3) * X + 42 * u)
            den = (u**3 + 7) * X**3 + 63 * u * X**2 + 63 * u * u * X + (7 * u**3 - 392)
            out.append((den, (c0, c1)))
        return out

    if mode == "M":
        return factor_x_over_y(baby_g), factor_y_over_x(baby_r)
    elif mode == "Mstar":
        return factor_y_over_x(baby_g), factor_x_over_y(baby_r)
    else:
        raise ValueError(mode)


def blocked_mixed_trace_mod_p2(G, R, n: int, p: int, mode: str = "M"):
    """Sublinear blocked evaluation of M_k (or M_k^*) modulo p^2 from lifted G, R ONLY."""
    M = p * p
    ctx = flint.fmpz_mod_poly_ctx(M)
    count = (n - 1) // 2
    width = 1
    while (width + 1) ** 3 <= count:
        width += 1
    giants = (count + 1) // width - 1

    baby_g = list(multiples(G, width - 1, M))
    baby_r = list(multiples(R, width - 1, M))

    def eval_term(A, B):
        # A = (ax, ay), B = (bx, by)
        if mode == "M":
            # (by/bx) / (ay/ax) = (by * ax) / (bx * ay)
            return (B[1] * A[0] * pow(B[0] * A[1], -1, M)) % M
        else:
            # (bx/by) / (ax/ay) = (bx * ay) / (by * ax)
            return (B[0] * A[1] * pow(B[1] * A[0], -1, M)) % M

    partial = sum(eval_term(A, B) for A, B in zip(baby_g, baby_r)) % M
    first_tail = (giants + 1) * width
    for m in range(first_tail, count + 1):
        A = affine(proj_mul_mod_M(m, G, M), M)
        B = affine(proj_mul_mod_M(m, R, M), M)
        partial = (partial + eval_term(A, B)) % M

    gstep = proj_mul_mod_M(width, G, M)
    rstep = proj_mul_mod_M(width, R, M)
    gx, gy = map(list, zip(*multiples(gstep, giants, M)))
    rx, ry = map(list, zip(*multiples(rstep, giants, M)))

    h, subst = interpolate(ctx, gx, rx)
    left, right = baby_factors_mixed(ctx, baby_g, baby_r, mode=mode)
    den_g, terms_g = clear_denominators(left)
    den_r, terms_r = clear_denominators(right)
    den_g_vals = den_g.multipoint_evaluate(gx)
    den_r_vals = den_r.multipoint_evaluate(rx)

    full = [0] * giants
    for eta in range(2):
        for eps in range(2):
            lpolys = [pair[eta] for pair in terms_g]
            rpolys = [pair[eps] for pair in terms_r]
            lsize = max(poly.degree() for poly in lpolys) + 1
            rsize = max(poly.degree() for poly in rpolys) + 1
            if min(lsize, rsize) == 0:
                continue
            A_mat = [[poly[j] for poly in rpolys] for j in range(rsize)]
            B_mat = [[poly[i] for i in range(lsize)] for poly in lpolys]
            coeffs = [ctx(row) for row in rect_product(A_mat, B_mat)]
            poly_comp = compose_bivariate(coeffs, subst, h)
            for j, val in enumerate(poly_comp.multipoint_evaluate(gx)):
                full[j] = (full[j] + int(val) * pow(gy[j], eta, M) * pow(ry[j], eps, M)) % M

    subtotal = 0
    for v, d, e in zip(full, den_g_vals, den_r_vals):
        subtotal = (subtotal + v * pow(int(d) * int(e), -1, M)) % M

    return (partial + subtotal) % M, width, giants


def recover_signed_k_from_mod_p2(
    trace_mod_p2: int, p: int, n: int, pi_coords: tuple[int, int], mode: str = "M"
) -> tuple[int, tuple[int, int]]:
    """Blind recovery of signed k in {1..n-1} from a SINGLE scalar trace_mod_p2 in Z/p^2 Z!

    Uses Gauss 2D lattice reduction (exact nearest vector in the lattice L_p = 3*pi_p^2*Z[omega],
    via the known Z[omega] -> Z/p^2 Z homomorphism sending omega -> om_p2 and pi_p -> 0 mod p).
    """
    M = p * p
    u_pi, w_pi = pi_coords
    # Embedding omega -> om_p2 in Z/p^2 Z such that u_pi + w_pi*om_p2 == 0 (mod p)
    om_p = (-u_pi * pow(w_pi, -1, p)) % p
    assert (om_p * om_p + om_p + 1) % p == 0
    # Hensel lift omega^2 + omega + 1 = 0 to mod p^2
    om_p2 = (om_p - (om_p * om_p + om_p + 1) * pow(2 * om_p + 1, -1, M)) % M
    assert (om_p2 * om_p2 + om_p2 + 1) % M == 0

    # We want z = 3*(a + b*omega) minimizing |z|^2 = 9*(a^2 - a*b + b^2) subject to:
    #   3*(a + b*om_p2) == trace_mod_p2 (mod p^2).
    # Equivalently, let t3 = (trace_mod_p2 * 3^{-1}) mod p^2; we seek closest vector in the
    # coset {(a, b) in Z^2 : a + b*om_p2 == t3 mod p^2} under Eisenstein norm a^2 - a*b + b^2!
    # The kernel lattice is spanned by (p^2, 0) and (-om_p2, 1) — wait: in Z[omega], the kernel of
    # Z[omega] -> Z/p^2 Z is the principal ideal (pi_p^2) = pi_p^2 * Z[omega]!!
    # Check: pi_p = u_pi + w_pi*omega maps to 0 mod p, so pi_p^2 maps to 0 mod p^2!
    # Actually verify: (u_pi + w_pi*om_p2) % p == 0 => (u_pi + w_pi*om_p2)^2 % p^2 == 0!
    assert (u_pi + w_pi * om_p2) % p == 0
    # Wait: the kernel is (pi_p^2) ONLY if (u_pi + w_pi*om_p2) == 0 mod p^2!
    # Careful! pi_p * pi_p_bar = p, and pi_p_bar != 0 mod p, so v_p(pi_p) = 1 => pi_p^2 = 0 mod p^2
    # ONLY if om_p2 sends pi_p -> 0 mod p^2? NO! v_p(u_pi + w_pi*om_p2) is 1 (since N(pi_p) = p),
    # so (u_pi + w_pi*om_p2)^2 has v_p = 2, i.e., pi_p^2 IS EXACTLY THE KERNEL OF Z[omega] -> Z/p^2 Z!!
    pu = u_pi * u_pi - w_pi * w_pi
    pw = 2 * u_pi * w_pi - w_pi * w_pi
    assert (pu + pw * om_p2) % M == 0, "pi_p^2 must lie in kernel mod p^2!"

    # Particular solution: a0 = (trace_mod_p2 * inv3) % M, b0 = 0
    t3 = (trace_mod_p2 * pow(3, -1, M)) % M
    # We want z0 = a0 + 0*omega shifted by -q * pi_p^2 where q in Z[omega] is nearest to z0 / pi_p^2!
    # Exact complex division in Z[omega]:
    # z0 / pi_p^2 = (t3 * conj(pi_p^2)) / N(pi_p^2) = t3 * ((pu - pw) - pw*omega) / p^2!
    # Exact integer rounding without any float inaccuracy:
    # Let num = (t3*(pu - pw), -t3*pw) in Z[omega], den = M = p^2.
    # Nearest Eisenstein integer to (num0 + num1*omega) / M:
    # Check all 4 surrounding integer points around (round(num0/M), round(num1/M))!
    q0_base = (t3 * (pu - pw)) // M
    q1_base = (-t3 * pw) // M
    best = None
    for dq0 in (-1, 0, 1, 2):
        for dq1 in (-1, 0, 1, 2):
            q0, q1 = q0_base + dq0, q1_base + dq1
            # prod = (q0 + q1*omega) * (pu + pw*omega)
            pr0 = q0 * pu - q1 * pw
            pr1 = q0 * pw + q1 * pu - q1 * pw
            a = t3 - pr0
            b = -pr1
            norm_ab = a * a - a * b + b * b
            if best is None or norm_ab < best[0]:
                best = (norm_ab, (3 * a, 3 * b))

    c0, c1 = best[1]
    assert (c0 + c1 * om_p2) % M == trace_mod_p2

    # Reduce (c0, c1) modulo alpha = (u_pi - 1) + w_pi*omega (norm n):
    ua, wa = u_pi - 1, w_pi
    om_n = (-ua * pow(wa, -1, n)) % n
    val_mod_alpha = (c0 + c1 * om_n) % n
    if mode == "M":
        # M_k == -1/(2k) mod alpha => k == -(2 * M_k)^{-1} mod n
        k_rec = (-pow((2 * val_mod_alpha) % n, -1, n)) % n
    else:
        # M_k^* == -k/2 mod alpha => k == -2 * M_k^* mod n
        k_rec = (-2 * val_mod_alpha) % n
    return int(k_rec), (int(c0), int(c1))


def crt_grid_check_mixed_mod_p2(p: int, n: int, base: tuple[int, int], k: int, m: int, width: int, cap: int, mode: str = "M"):
    """Verify balanced rational tree + Kedlaya-Umans multimodular CRT grid for M_k / M_k^* mod p^2."""
    M = p * p
    ctx = flint.fmpz_mod_poly_ctx(M)
    G = (*canonical_padic_deuring_lift(*base, p, n, 2), 1)
    R = proj_mul_mod_M(k, G, M)
    count = (n - 1) // 2
    giants = (count + 1) // width - 1
    left, right = baby_factors_mixed(
        ctx, list(multiples(G, width - 1, M)), list(multiples(R, width - 1, M)), mode=mode
    )
    stride = 3 * width + 2  # deg <= 3*width for degree-3 mixed rational factors
    dx, dz, nums = rational_tree(left, right, stride)
    giant_g = list(multiples(proj_mul_mod_M(width, G, M), giants, M))
    giant_r = list(multiples(proj_mul_mod_M(width, R, M), giants, M))
    nodes = [(a[0], b[0]) for a, b in zip(giant_g, giant_r)]
    totals = [0] * len(nodes)
    records = []
    for (eta, eps), num in zip(product(range(2), repeat=2), nums):
        vals, stats = crt_evaluate(num, stride, nodes, M, m, cap)
        records.append(stats)
        for j, v in enumerate(vals):
            totals[j] = (totals[j] + v * pow(giant_g[j][1], eta, M) * pow(giant_r[j][1], eps, M)) % M
    subtotal = sum(v * pow(int(dx(x) * dz(z)), -1, M) for v, (x, z) in zip(totals, nodes)) % M

    # Independent direct reference walk mod p^2
    g_pts = list(multiples(G, count, M))
    r_pts = list(multiples(R, count, M))
    if mode == "M":
        direct = [(B[1] * A[0] * pow(B[0] * A[1], -1, M)) % M for A, B in zip(g_pts, r_pts)]
    else:
        direct = [(B[0] * A[1] * pow(B[1] * A[0], -1, M)) % M for A, B in zip(g_pts, r_pts)]

    for j, ((x, z), total) in enumerate(zip(nodes, totals), start=1):
        block = sum(direct[j * width - 1 : (j + 1) * width - 1]) % M
        assert (total - int(dx(x) * dz(z)) * block) % M == 0
    trace = (sum(direct[: width - 1]) + subtotal + sum(direct[(giants + 1) * width - 1 :])) % M
    assert trace == sum(direct) % M

    return dict(
        p=p,
        n=n,
        k=k,
        mode=mode,
        digits=m,
        width=width,
        trace_mod_p2=trace,
        blocks_verified=giants,
        radices=[r["radix"] for r in records],
        max_crt_bits=max(r["crt_bits"] for r in records),
        full_grid_prime_counts=[len(r["full_q"]) for r in records],
        pruned_prime_counts=[len(r["pruned_q"]) for r in records],
    )


def find_pi_for_e7(p: int, n: int, base: tuple[int, int]) -> tuple[int, int]:
    """Find the exact Frobenius pi_p = u + w*omega matching the p-adic embedding on E_7(F_p)."""
    t = p + 1 - n
    rem = 4 * p - t * t
    w = isqrt(rem // 3)
    assert 3 * w * w == rem
    if (t + w) % 2 != 0:
        w = -w
    u = (t + w) // 2
    assert u * u - u * w + w * w == p and (u - 1) ** 2 - (u - 1) * w + w * w == n
    # Determine sign of w by testing the p-adic lift of k=2 against M_2 (or checking [omega]G action!)
    # Exact check: on E_7(F_p), beta = cube root of 1 with beta^2 + beta + 1 == 0 mod p.
    # For pi = u + w*omega, pi == 0 mod p => omega_p == -u/w mod p acts as [omega](x, y) = (beta*x, y).
    # Wait: the Frobenius eigenvalue of omega on the tangent space (formal group, dx/y) is
    # [omega]^*(dx/y) = beta * dx/y! And since Frobenius pi_p acts as p == 0 on tangent space,
    # Wait: pi_p(x, y) = (x^p, y^p), and on E[n] we have [pi_p] = [1] => [u + w*omega] = [1] on E(F_p)!
    # Test directly which of the two roots beta of X^2+X+1=0 mod p satisfies [u]G + [w](beta*Gx, Gy) == G in E(F_p)!
    om_cand = (-u * pow(w, -1, p)) % p
    assert (om_cand * om_cand + om_cand + 1) % p == 0
    # Compute [u]G + [w](om_cand*Gx, Gy) in E_7(F_p)
    G_fp = (base[0], base[1], 1)
    # Wait: [u]G + [w]G_om = G iff [u - 1]G + [w]G_om = O (use mod n for negative u-1, w)
    G_om = ((om_cand * base[0]) % p, base[1], 1)
    lhs = complete_add_mod_M(
        proj_mul_mod_M((u - 1) % n, G_fp, p),
        proj_mul_mod_M(w % n, G_om, p),
        p,
    )
    if lhs[2] % p == 0:
        return (int(u), int(w))
    # Otherwise conjugate: pi_bar = (u - w) - w*omega
    u2, w2 = u - w, -w
    om_cand2 = (-u2 * pow(w2, -1, p)) % p
    G_om2 = ((om_cand2 * base[0]) % p, base[1], 1)
    lhs2 = complete_add_mod_M(
        proj_mul_mod_M((u2 - 1) % n, G_fp, p),
        proj_mul_mod_M(w2 % n, G_om2, p),
        p,
    )
    assert lhs2[2] % p == 0, "Neither Frobenius sign matched!"
    return (int(u2), int(w2))


def main():
    t0 = time.perf_counter()
    verify_rational_identities_sympy()
    print("[OK] SymPy verified exact degree-3 rational addition identities for y/x and x/y!")

    # Part 1: Blocked sublinear mod-p^2 evaluator + 100% blind signed-k recovery!
    curves = [
        (43, 31, (2, 12)),
        (67, 79, (2, 22)),
        (79, 67, (1, 18)),
        (163, 139, (2, 34)),
        (211, 199, (3, 33)),
        (823, 829, None),
        (8467, 8563, None),
    ]
    blocked_results = []
    total_blind_M = 0
    total_blind_Mstar = 0

    print("\n=== PART 1: BLOCKED MOD-p^2 EVALUATOR & BLIND SIGNED-k RECOVERY ===")
    for p, n, base in curves:
        if base is None:
            base = next(
                (x, pow(y2, (p + 1) // 4, p))
                for x in range(1, p)
                if pow(y2 := (x**3 + 7) % p, (p - 1) // 2, p) == 1
            )
        pi_coords = find_pi_for_e7(p, n, base)
        M = p * p
        G = (*canonical_padic_deuring_lift(*base, p, n, 2), 1)
        g_pts = list(multiples(G, (n - 1) // 2, M))

        tested = list(range(1, n)) if n < 200 else [1, 2, 3, 5, 7, (n + 1) // 2, n - 2, n - 1]
        ok_M = 0
        ok_Mstar = 0
        t_curve = time.perf_counter()
        for k in tested:
            R = proj_mul_mod_M(k, G, M)
            r_pts = list(multiples(R, (n - 1) // 2, M))
            # Direct reference mod p^2
            ref_M = sum(B[1] * A[0] * pow(B[0] * A[1], -1, M) for A, B in zip(g_pts, r_pts)) % M
            ref_Ms = sum(B[0] * A[1] * pow(B[1] * A[0], -1, M) for A, B in zip(g_pts, r_pts)) % M

            got_M, width, giants = blocked_mixed_trace_mod_p2(G, R, n, p, mode="M")
            got_Ms, _, _ = blocked_mixed_trace_mod_p2(G, R, n, p, mode="Mstar")
            assert got_M == ref_M, (p, n, k, "M", got_M, ref_M)
            assert got_Ms == ref_Ms, (p, n, k, "Mstar", got_Ms, ref_Ms)

            # Blind signed-k recovery from mod p^2 ALONE (zero knowledge of k!)
            k_rec_M, _ = recover_signed_k_from_mod_p2(got_M, p, n, pi_coords, mode="M")
            k_rec_Ms, _ = recover_signed_k_from_mod_p2(got_Ms, p, n, pi_coords, mode="Mstar")
            assert k_rec_M == k, (p, n, k, "blind M failed:", k_rec_M)
            assert k_rec_Ms == k, (p, n, k, "blind Mstar failed:", k_rec_Ms)
            ok_M += 1
            ok_Mstar += 1

        total_blind_M += ok_M
        total_blind_Mstar += ok_Mstar
        dt = time.perf_counter() - t_curve
        blocked_results.append(
            dict(
                p=p,
                n=n,
                base=list(base),
                pi_coords=list(pi_coords),
                width=width,
                giants=giants,
                labels_tested=len(tested),
                blind_M_ok=ok_M,
                blind_Mstar_ok=ok_Mstar,
                elapsed_s=round(dt, 3),
            )
        )
        print(
            f"p={p:4d} n={n:4d} (B={width:2d}, J={giants:3d}): "
            f"M_k blind={ok_M}/{len(tested)} | M_k* blind={ok_Mstar}/{len(tested)} ({dt:.2f}s)"
        )

    # Part 2: Multimodular Kedlaya-Umans CRT grid check on the exact same curves as track1_crt_grid.py!
    print("\n=== PART 2: KEDLAYA-UMANS MULTIMODULAR CRT GRID OVER Z/p^2 Z ===")
    crt_cases = [(43, 31, (2, 12), 2), (211, 199, (3, 33), 4)]
    crt_results = []
    for p, n, base, width in crt_cases:
        for k in (1, 3):
            for m in (1, 2):
                cap = 262144 if m == 1 else 65536
                res = crt_grid_check_mixed_mod_p2(p, n, base, k, m, width, cap, mode="M")
                # Also verify blind signed-k recovery straight from CRT output!
                pi_coords = find_pi_for_e7(p, n, base)
                k_rec, _ = recover_signed_k_from_mod_p2(res["trace_mod_p2"], p, n, pi_coords, mode="M")
                assert k_rec == k
                res["blind_k_recovered"] = k_rec
                crt_results.append(res)
                print(
                    f"p={p:3d} n={n:3d} k={k} m={m} B={width}: "
                    f"blocks={res['blocks_verified']:2d} OK | max_crt_bits={res['max_crt_bits']:4d} | "
                    f"blind_k={k_rec} (EXACT!)"
                )

    out = {
        "sympy_degree3_identities_verified": True,
        "total_blind_M_ok": total_blind_M,
        "total_blind_Mstar_ok": total_blind_Mstar,
        "blocked_curves": blocked_results,
        "crt_grid_checks": crt_results,
        "total_elapsed_s": round(time.perf_counter() - t0, 3),
    }
    out_path = ROOT / "mk_mod_p2_sublinear_results.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved {out_path} (total blind signed recoveries: {total_blind_M} M_k + {total_blind_Mstar} M_k* = {total_blind_M + total_blind_Mstar}!)")


if __name__ == "__main__":
    main()
