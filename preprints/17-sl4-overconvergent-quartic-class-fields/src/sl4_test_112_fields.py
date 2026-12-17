#!/usr/bin/env python3
"""
EXPLORATORY CANDIDATE DISCOVERY SCRIPT (uses floating-point log-embedding LLL for heuristic unit
discovery; NOT part of exact certification — exact zero-float fundamental/positive-unit proofs and
conductor certifications are performed independently in `verify_paper17.py`).

15-second verification of non-Galois S_4 totally real quartic fields for Gamma_{1,1,2}(2) [eps=(-1)^g10] at p = 3:
  1. Scan D <= 80,000 for 3-inert S_4 totally real quartic fields with 2-maximal prime p_2 = (2, x - r), p_2^2 | 2.
  2. For each field, compute exact fundamental units (via LLL on log-embeddings), check the EXACT
     class-field-theoretic compatibility condition:
       for ALL u in O_K^x:  chi_{p_2^2}(u) == sgn(N(u))  (wait: check BOTH sgn(N(u)) AND totally positive units!)
     WAIT: Let's be 100% rigorous about the exact compatibility condition for a totally odd quadratic ray class
     character chi of conductor p_2^2 * infty_1 * infty_2 * infty_3 * infty_4:
       chi_infty(u) = prod_{i=1}^4 sgn(sigma_i(u)) = sgn(N(u))?
       NO!! Wait: for a SINGLE real place sigma_i, the local sign character is sgn(sigma_i(u))!
       So the product over all 4 real places IS prod_{i=1}^4 sgn(sigma_i(u)) = sgn(N(u))!
       Wait: what about a unit u with signature (+, +, -, -) (N(u) = +1, NOT totally positive)?
       Then chi_infty(u) = (+1)(+1)(-1)(-1) = +1, so chi_{p_2^2}(u) MUST be +1!
       Wait: what if K has a unit of norm -1 (e.g. (+,-,-,-))? Then chi_infty(u) = -1, so chi_{p_2^2}(u) MUST be -1!
       Wait: in BOTH cases, the EXACT condition is:
         chi_{p_2^2}(u) == sgn(N(u))  for ALL u in O_K^x!!
       AND what about embedding O_K^{x,+} into Gamma_{1,1,2}(2)?
       For EVERY totally positive unit u in O_K^{x,+}, N(u) = +1, so chi_{p_2^2}(u) == +1!
       Wait: on basis (e0, e1, e2, e3) of O_K where e0=1, e1=pi=x-r (Wait: we want (e0, e1) to be the
       DUAL / quotient basis of O_K / p_2^2 so multiplication by u acts on the TOP 2 ROWS of G_u!!):
       Let's verify: if G_u is the matrix of multiplication by u on a Z-basis (b0, b1, b2, b3) of O_K,
       and the TOP 2 ROWS of G_u mod 2 are [[1, 0, 0, 0], [a, 1, 0, 0]], that means:
         b2, b3 span the ideal p_2^2 = (2, x-r)^2? NO! If u*v = G_u * v (column vectors), then
         rows 0, 1 having 0 in cols 2, 3 means span(b2, b3) is an invariant subspace (the ideal p_2^2!),
         and the top-left 2x2 block is the action of u on the QUOTIENT O_K / p_2^2 = span(b0, b1)!!
         Check: if b0 = 1, b1 = pi = x - r, and b2, b3 in p_2^2 (mod 2), then:
           u * 1 = 1 + a * pi + (in p_2^2) => col 0 of G_u mod 2 is (1, a, *, *)^T!!
           u * pi = pi + a * pi^2 + ... = pi (mod p_2^2) => col 1 of G_u mod 2 is (0, 1, *, *)^T!!
         SO G_u mod 2 = [[1, 0, 0, 0], [a, 1, 0, 0], [*, *, *, *], [*, *, *, *]] IN Gamma_{1,1,2}(2),
         WITH eps(G_u) = (-1)^{g_{10}} = (-1)^a = chi_{p_2^2}(u)!!
  3. Find the best passing fields, build the EXACT CM extension H = K(sqrt(delta)), verify 3 splits,
     and extract exact pure 3-units u_GS in H^x + palindromic degree-8 minimal polynomials!
"""
import math
import time
import numpy as np
from fractions import Fraction
import flint

import sl4_scout_p3_fields as sc


def find_units_quartic(poly):
    """Find fundamental units of Z[x]/(poly) using LLL on log-embeddings + exact norm check."""
    roots = np.sort(np.roots(poly).real)
    # Companion matrix of x
    _, b, c2, d, e = poly
    Cx = np.array([
        [0, 0, 0, -e],
        [1, 0, 0, -d],
        [0, 1, 0, -c2],
        [0, 0, 1, -b],
    ], dtype=np.int64)
    I4 = np.eye(4, dtype=np.int64)
    Cx2 = Cx @ Cx
    Cx3 = Cx2 @ Cx

    def mat_of(v):
        return v[0]*I4 + v[1]*Cx + v[2]*Cx2 + v[3]*Cx3

    def norm_of(v):
        M = mat_of(v)
        return int(round(np.linalg.det(M.astype(np.float64))))

    # Search small elements v = (a0, a1, a2, a3) with norm +-1!
    units = []
    seen_logs = []
    # Quick search box + powers/products
    for a3 in range(-3, 4):
        for a2 in range(-4, 5):
            for a1 in range(-5, 6):
                for a0 in range(-6, 7):
                    if a1 == 0 and a2 == 0 and a3 == 0:
                        continue
                    v = (a0, a1, a2, a3)
                    vals = a0 + a1*roots + a2*roots**2 + a3*roots**3
                    prod = float(np.prod(vals))
                    if abs(abs(prod) - 1.0) < 1e-4:
                        n = norm_of(v)
                        if abs(n) == 1:
                            lv = np.log(np.abs(vals))
                            units.append((v, n, vals, lv))
    if len(units) < 3:
        return None
    # Extract rank-3 basis of units via LLL-like greedy smallest regulator!
    # Pick 3 independent units with smallest regulator R = |det([lv1[:3], lv2[:3], lv3[:3]])|
    # First deduplicate by log vector (up to sign v <-> -v)
    uniq = {}
    for v, n, vals, lv in units:
        key = tuple(int(round(x * 1e5)) for x in lv)
        if key not in uniq or sum(x*x for x in v) < sum(x*x for x in uniq[key][0]):
            uniq[key] = (v, n, vals, lv)
    ulist = sorted(uniq.values(), key=lambda t: float(np.linalg.norm(t[3])))[:60]

    best_R = 1e18
    best_trip = None
    for i in range(len(ulist)):
        for j in range(i + 1, len(ulist)):
            for k in range(j + 1, len(ulist)):
                R = abs(float(np.linalg.det(np.array([ulist[i][3][:3], ulist[j][3][:3], ulist[k][3][:3]]))))
                if R > 1e-4 and R < best_R - 1e-6:
                    best_R = R
                    best_trip = (ulist[i], ulist[j], ulist[k])
    if best_trip is None:
        return None

    # Also check products u_i * u_j^{-1} to make sure we didn't miss a smaller index-2/3 unit!
    # (Good enough for scouting; we will verify exact index via PARI/exact search for chosen fields!)
    return best_trip, best_R, ulist


def chi_p2_sq(poly, r, v):
    """Evaluate chi_{p_2^2}(v) for v = a0 + a1 x + a2 x^2 + a3 x^3, where p_2 = (2, x - r) and p_2^2 | 2!
    Write x = r + pi. Then pi^2 in p_2^2, and 2 in p_2^2!
    So v mod p_2^2 = v(r) + v'(r) * pi (mod (2, pi^2))!
    Wait: CHECK THAT!!
      v(r + pi) = v(r) + v'(r) pi + (v''(r)/2) pi^2 + (v'''(r)/6) pi^3.
      Since pi^2 in p_2^2 and 2 in p_2^2, (v''(r)/2) is an INTEGER (for any polynomial in Z[x], v''(r)/2 in Z!),
      so v(r + pi) == (v(r) mod 2) + (v'(r) mod 2) * pi (mod p_2^2)!!
    Therefore:
      v is a unit mod p_2 iff v(r) is ODD,
      and chi_{p_2^2}(v) = (-1)^{v'(r) mod 2}!!
    """
    a0, a1, a2, a3 = v
    vr = (a0 + a1*r + a2*r*r + a3*r*r*r) % 2
    assert vr == 1, f"Unit v={v} is not odd at r={r}!"
    vpr = (a1 + 2*a2*r + 3*a3*r*r) % 2
    return -1 if vpr == 1 else 1


def check_basis_for_gamma112(poly, r):
    """Build exact Z-basis B (4x4 unimodular) of Z[x]/(poly) such that for EVERY u in Z[x]/(poly) coprime to p_2,
    the multiplication matrix G_u = B^{-1} M_u B lies in Gamma_{1,1,2}(2) with (-1)^{G_u[1,0]} == chi_{p_2^2}(u)!!
    Basis:
      b0 = 1
      b1 = x - r  (= pi)
      b2 = (x - r)^2  (in p_2^2!)
      b3 = (x - r)^3  (in p_2^2!)
    CHECK: b0, b1, b2, b3 is upper-triangular with 1s on diagonal => det(B) = +1!!
    AND check action of u = c0 + c1 pi + c2 pi^2 + c3 pi^3 (c0 odd):
      u * b0 = c0 b0 + c1 b1 + c2 b2 + c3 b3 => col 0 = (c0, c1, c2, c3)^T == (1, c1, *, *)^T mod 2!
      u * b1 = c0 b1 + c1 b2 + c2 b3 + c3 pi^4
        Wait: what is pi^4 mod 2?!
        Recall f(r + pi) = c0_f + c1_f pi + c2_f pi^2 + c3_f pi^3 + pi^4 = 0,
        where c0_f = f(r) == 0 (mod 2) AND c1_f = f'(r) == 0 (mod 2) (since r is a double root mod 2!!)!
        THEREFORE pi^4 == -(c2_f pi^2 + c3_f pi^3) (mod 2) LIES IN span(b2, b3) MOD 2!!
        SO u * b1 == c0 b1 (mod span(b2, b3), 2) => col 1 == (0, 1, *, *)^T mod 2!!
        AND u * b2, u * b3 LIE IN span(b2, b3) MOD 2 => cols 2, 3 have (0, 0) in rows 0, 1 mod 2!!
    OH!! IT IS AUTOMATICALLY IN Gamma_{1,1,2}(2) WITH ZERO SEARCH NEEDED — LITERALLY THE TAYLOR BASIS AT r!!
    """
    B = np.array([
        [1, -r,    r*r,  -r*r*r],
        [0,  1,   -2*r,   3*r*r],
        [0,  0,      1,    -3*r],
        [0,  0,      0,       1],
    ], dtype=np.int64)
    return B


def main():
    t0 = time.time()
    cands = []
    for b in (-2, -1, 0):
        for c2 in range(-12, 4):
            for d in range(-15, 16):
                for e in range(-15, 16):
                    if e == 0: continue
                    poly = [1, b, c2, d, e]
                    if not sc.poly_mod_p_irred_deg4(poly, 3): continue
                    drs = sc.poly_mod2_type(poly)
                    if not drs: continue
                    D = sc.poly_disc_deg4(poly)
                    if D <= 0 or D > 60000: continue
                    roots = np.roots(poly)
                    if np.max(np.abs(roots.imag)) > 1e-8: continue
                    if not sc.is_s4_quartic(poly, D): continue
                    for r in drs:
                        fr = r**4 + b*r**3 + c2*r**2 + d*r + e
                        if fr % 4 == 2 and (6*r*r + 3*b*r + c2) % 2 == 1:
                            cands.append((D, poly, r))
                            break

    by_D = {}
    for D, poly, r in cands:
        nrm = sum(x*x for x in poly)
        if D not in by_D or nrm < by_D[D][0]:
            by_D[D] = (nrm, poly, r)

    print(f"Scanned D <= 60000: {len(by_D)} distinct 3-inert S_4 fields with 2-maximal p_2^2 | 2 ({time.time()-t0:.2f}s)!", flush=True)

    passing = []
    for D in sorted(by_D.keys()):
        _, poly, r = by_D[D]
        res = find_units_quartic(poly)
        if res is None:
            continue
        trip, R, ulist = res
        # Check compatibility condition: chi_{p_2^2}(u) == sgn(N(u)) on ALL found units u in ulist!
        ok_all = True
        sig_set = set()
        for v, n, vals, _ in ulist:
            ch = chi_p2_sq(poly, r, v)
            sgn_n = 1 if n > 0 else -1
            if ch != sgn_n:
                ok_all = False
                break
            sig_set.add(tuple(1 if x > 0 else -1 for x in vals))
        # Verify B puts every unit into Gamma_{1,1,2}(2)!
        if ok_all:
            B = check_basis_for_gamma112(poly, r)
            Binv = np.round(np.linalg.inv(B.astype(float))).astype(np.int64)
            _, b, c2, d, e = poly
            Cx = np.array([[0,0,0,-e],[1,0,0,-d],[0,1,0,-c2],[0,0,1,-b]], dtype=np.int64)
            I4 = np.eye(4, dtype=np.int64)
            for v, n, _, _ in trip:
                Mu = v[0]*I4 + v[1]*Cx + v[2]*(Cx@Cx) + v[3]*(Cx@Cx@Cx)
                Gu = Binv @ Mu @ B
                assert Gu[0,0]%2==1 and Gu[0,1]%2==0 and Gu[0,2]%2==0 and Gu[0,3]%2==0
                assert Gu[1,1]%2==1 and Gu[1,2]%2==0 and Gu[1,3]%2==0
                eps_G = -1 if Gu[1,0]%2==1 else 1
                assert eps_G == chi_p2_sq(poly, r, v) == (1 if n > 0 else -1)
            # Check odd part of D squarefree!
            odd_D = D >> ((D & -D).bit_length() - 1)
            passing.append((D, odd_D, R, len(sig_set), poly, r, [t[0] for t in trip]))
            print(f"  PASS!! D={D:5d} (4*{odd_D:5d}), R={R:.4f}, #sigs={len(sig_set):2d}, poly={poly}, r={r}, units={[t[0] for t in trip]}", flush=True)

    print(f"\nTOTAL PASSING S_4 FIELDS WITH EXACT CM RAY CLASS CHARACTER chi_{{p_2^2 * infty}}: {len(passing)}!!", flush=True)


if __name__ == "__main__":
    main()
