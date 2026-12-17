#!/usr/bin/env python3
"""
EXPLORATORY CANDIDATE DISCOVERY SCRIPT (floating-point root/regulator screening; NOT part of
exact certification — all exact zero-float certifications are performed independently in
`verify_paper17.py`).

10-second search for non-Galois S_4 totally real quartic fields K matching the MIRACLE level
Gamma_{1,1,2}(2) [idx=105, eps(g) = (-1)^{g_{10}}] at p = 3:
  1. Totally real, Gal(K_bar/Q) = S_4 (irreducible mod 3 => 3 is INERT in K, O_K/3O_K = F_81!).
  2. 2 has a ramified degree-1 prime p_2 with p_2^2 | 2 (O_K / p_2^2 = F_2[pi]/(pi^2)),
     so multiplication by u in O_K^{x,+} lands in Gamma_{1,1,2}(2) with eps(G_u) = chi_{p_2^2}(u)!
  3. On fundamental units of O_K^x, chi_{p_2^2}(u) == sgn(N(u))? Wait: for a degree-8 CM ray class field
     H_{p_2^2 * infty} / K to exist, we need chi_{p_2^2}(u) == prod_{i=1}^4 sgn(sigma_i(u)) = sgn(N(u))!
     Wait: if N(u) = -1, we need u == 1 + pi (mod p_2^2), and if N(u) = +1 (for ALL totally positive units?
     No, if u is NOT totally positive, sgn_inf(u) = prod sgn(sigma_i(u)) = sgn(N(u))!!
     Wait: check! For totally odd chi_inf = (-1,-1,-1,-1), chi_inf(u) = prod_{i=1}^4 sgn(sigma_i(u)) = sgn(N(u))!!
     WAIT A SECOND! What if u has signature (+,+,-,-)? Then sgn(N(u)) = +1!
     So chi_{p_2^2 * infty}(u) = chi_{p_2^2}(u) * sgn(N(u)) MUST BE +1 on ALL units u in O_K^x!
     That means:
       - If N(u) = +1 -> chi_{p_2^2}(u) = +1 (i.e. u == 1 mod p_2^2)
       - If N(u) = -1 -> chi_{p_2^2}(u) = -1 (i.e. u == 1 + pi mod p_2^2)!
     WAIT A SECOND! Even simpler: for K(sqrt(delta)) to be a TOTALLY IMAGINARY quadratic extension of K
     ramified ONLY at p_2 (and infty!), delta in O_K must be TOTALLY NEGATIVE and (delta) = p_2^e * I^2
     (or unit * square, with delta not a square mod p_2^2 -> wait: conductor p_2^2 has (delta) = square of ideal,
      delta == 1 + pi^2 ? No, in local field Q_2(sqrt(2)) or K_{p_2}, let's check directly with exact arithmetic!).
  4. Construct the EXACT CM field H = K(sqrt(delta)) unramified outside p_2 * infty, check that 3 splits in H/K,
     and extract exact pure 3-units u_GS in H^x with palindromic degree-8 minimal polynomials!
"""
import itertools
import math
import time
import numpy as np
from fractions import Fraction


def poly_disc_deg4(c):
    # c = [1, b, c, d, e] -> x^4 + b x^3 + c x^2 + d x + e
    _, b, c2, d, e = c
    return (
        256*e**3 - 192*b*d*e**2 - 128*c2**2*e**2 + 144*c2*d**2*e - 27*d**4
        + 144*b**2*c2*e**2 - 6*b**2*d**2*e - 80*b*c2**2*d*e + 18*b*c2*d**3
        + 16*c2**4*e - 4*c2**3*d**2 - 27*b**4*e**2 + 18*b**3*c2*d*e
        - 4*b**3*d**3 - 4*b**2*c2**3*e + b**2*c2**2*d**2
    )


def poly_mod_p_irred_deg4(c, p):
    # Check if x^4 + c1 x^3 + c2 x^2 + c3 x + c4 is irreducible mod p!
    c1, c2, c3, c4 = [x % p for x in c[1:]]
    # 1. No root mod p
    for x in range(p):
        if (x**4 + c1*x**3 + c2*x**2 + c3*x + c4) % p == 0:
            return False
    # 2. No quadratic factor x^2 + a x + b mod p
    for a in range(p):
        for b in range(p):
            # Divide c by (x^2 + a x + b) mod p
            # x^4 + c1 x^3 + ... = (x^2 + a x + b)(x^2 + q1 x + q0)
            q1 = (c1 - a) % p
            q0 = (c2 - b - a * q1) % p
            if (a * q0 + b * q1 - c3) % p == 0 and (b * q0 - c4) % p == 0:
                return False
    return True


def poly_mod2_type(c):
    """Factor c mod 2 to see if it has a repeated linear factor (x - r)^2 * q(x) (ramified deg-1 prime above 2!)."""
    # Evaluate mod 2:
    vals = [sum(c[4 - k] * (x**k) for k in range(5)) % 2 for x in (0, 1)]
    # Derivative mod 2: c1 x^2 + c3
    dvals = [(c[1] * x * x + c[3]) % 2 for x in (0, 1)]
    double_roots = [x for x in (0, 1) if vals[x] == 0 and dvals[x] == 0]
    return double_roots


def is_s4_quartic(c, D):
    # Cubic resolvent of x^4 + b x^3 + c x^2 + d x + e:
    # y^3 - c y^2 + (b d - 4 e) y - (b^2 e - 4 c e + d^2) = 0
    _, b, c2, d, e = c
    r2 = -c2
    r1 = b * d - 4 * e
    r0 = -(b * b * e - 4 * c2 * e + d * d)
    # Check cubic resolvent has no integer root (irreducible over Q) AND D is not a square -> Gal = S_4!
    sd = math.isqrt(abs(D))
    if sd * sd == D:
        return False
    # Check rational roots dividing r0 (if r0 == 0, root 0 exists!)
    if r0 == 0:
        return False
    ar0 = abs(r0)
    for div in range(1, min(ar0 + 1, 5000)):
        if ar0 % div == 0:
            for s in (div, -div):
                if s**3 + r2*s**2 + r1*s + r0 == 0:
                    return False
            d2 = ar0 // div
            if d2 != div:
                for s in (d2, -d2):
                    if s**3 + r2*s**2 + r1*s + r0 == 0:
                        return False
    return True


def main():
    t0 = time.time()
    cands = []
    # Scan small monic polynomials x^4 + b x^3 + c x^2 + d x + e
    # Normalize b in {-2, -1, 0} by x -> -x and x -> x + k!
    for b in (-2, -1, 0):
        for c2 in range(-10, 4):
            for d in range(-12, 13):
                for e in range(-12, 13):
                    if e == 0: continue
                    poly = [1, b, c2, d, e]
                    # 1. 3 must be INERT (irreducible mod 3)!
                    if not poly_mod_p_irred_deg4(poly, 3):
                        continue
                    # 2. Must have a double root mod 2 (candidate for p_2^2 | 2)!
                    drs = poly_mod2_type(poly)
                    if not drs:
                        continue
                    D = poly_disc_deg4(poly)
                    if D <= 0 or D > 15000:
                        continue
                    # 3. Must be totally real (4 real roots!)
                    roots = np.roots(poly)
                    if np.max(np.abs(roots.imag)) > 1e-8:
                        continue
                    # 4. Must have Galois group S_4!
                    if not is_s4_quartic(poly, D):
                        continue
                    # 5. Quick check: D divisible by 4 (actually 4 | D when p_2^2 | 2, wait: for e=2, v_2(D) >= 2!
                    #    In fact for conductor p_2^2 to have nontrivial unit group (O_K/p_2^2)^x = Z/2Z,
                    #    we just need 2-maximal order to have a prime p_2 with e(p_2|2) >= 2 and f(p_2|2) = 1!)
                    #    Even simpler: check if poly is 2-Eisenstein locally around r (i.e. f(r) == 2 mod 4 -> guaranteed 2-maximal and p_2^2 | 2!)
                    #    Wait: for f(x) = (x - r)^2 * q(x) + 2*h(x), if f(r) == 2 mod 4 (v_2(f(r)) == 1), then
                    #    by Dedekind's criterion, Z[x]/(f) is 2-maximal at p_2 = (2, x - r) AND p_2^2 || (2, x - r)^2 = (2) locally!
                    ok_r = None
                    for r in drs:
                        fr = 1*r**4 + b*r**3 + c2*r**2 + d*r + e
                        if fr % 4 == 2:
                            # Check q(r) is odd (so exact e = 2, f = 1)!
                            # f(x+r) = c0 + c1 y + c2 y^2 + c3 y^3 + y^4 -> c2 = 6r^2 + 3br + c2 must be ODD!
                            if (6*r*r + 3*b*r + c2) % 2 == 1:
                                ok_r = r
                                break
                    if ok_r is not None:
                        cands.append((D, poly, ok_r))

    # Deduplicate by D (keep smallest coeff norm per D)
    by_D = {}
    for D, poly, r in cands:
        key = D
        nrm = sum(x*x for x in poly)
        if key not in by_D or nrm < by_D[key][0]:
            by_D[key] = (nrm, poly, r)

    print(f"Found {len(by_D)} distinct discriminants D <= 15000 with S_4, 3-inert, 2-maximal p_2^2 | 2 ({time.time()-t0:.2f}s)!", flush=True)
    for D in sorted(by_D.keys())[:25]:
        _, poly, r = by_D[D]
        print(f"  D={D:5d} (v2={((D & -D).bit_length()-1)}, D/2^v={D >> ((D & -D).bit_length()-1):4d}): poly={poly}, p_2=(2, x-{r})", flush=True)


if __name__ == "__main__":
    main()
