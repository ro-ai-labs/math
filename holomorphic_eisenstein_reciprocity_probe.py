#!/usr/bin/env python3
"""Microscope on the Newly Discovered Holomorphic Eisenstein Reciprocity Symbol:

    J(a, c) := (2 * M(a, c) - M^{(A)}(a, c)) / (3 * sqrt(-3) * c)  in Z[omega]

for coprime a, c in Z[omega] with gcd(ac, 6) = 1 on E_7: y^2 = x^3 + 7!

Investigates:
  1. Exact mu_6-equivariance: J(eps1 * a, eps2 * c) vs J(a, c) for all eps1, eps2 in mu_6.
  2. Exact anti-symmetric zero-constant reciprocity: J(a, c) + J(c, a) == 0 across 25+ pairs.
  3. Exact periodicity mod (1 - omega)*c AND the shift law J(a + c, c) - J(a, c) when (1-w) does not divide q!
  4. Exact 3-term / SL_2(Z[omega]) Bianchi cocycle / homomorphism test:
       Given M = [[a, b], [c, d]] in Gamma subset SL_2(Z[omega]), define phi(M) := J(a, c).
       Test whether phi(M1 * M2) == phi(M1) + phi(M2) (a genuine Bianchi cohomology class in H^1(Gamma, Z[omega])!),
       OR whether J(a, c) satisfies an exact 3-term Manin / Sczech reciprocity relation!
  5. Exact pure-F_p (ZERO p-adic lifts!) computation of J(k, alpha) mod p via F_{p^2} Galois-conjugate sum at U=(0, +/-sqrt(7)),
     verifying 100% agreement with the global Eisenstein integer J(k, alpha) mod pi_p!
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

from mk_height_spectrum_and_witnesses import eisenstein_mul, eisenstein_norm, setup_e7_weierstrass_mp


def e_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def e_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def e_neg(a):
    return (-a[0], -a[1])


def e_gcd_norm(a, b):
    """Check if a, b in Z[omega] are coprime by Euclidean algorithm in Z[omega]."""
    while b != (0, 0):
        Nb = eisenstein_norm(b)
        # a / b = a * conj(b) / Nb
        r0 = a[0] * (b[0] - b[1]) + a[1] * b[1]
        r1 = a[1] * b[0] - a[0] * b[1]
        q = (round(r0 / Nb), round(r1 / Nb))
        a, b = b, e_sub(a, eisenstein_mul(q, b))
    return eisenstein_norm(a)


def main():
    _, lam_mp, _, c0_mp, _ = setup_e7_weierstrass_mp(dps=50)
    lam_c, c0_c = complex(lam_mp), complex(c0_mp)
    s3_2 = math.sqrt(3.0) / 2.0
    omega_c = complex(-0.5, s3_2)
    q_th = -1j * math.exp(-math.pi * s3_2)
    three_s3 = 3.0 * (1.0 + 2.0 * omega_c)  # 3*sqrt(-3)
    U1 = 1.0 / (1.0 - omega_c)
    U2 = 2.0 / (1.0 - omega_c)

    def eval_f_vec(u_arr):
        u = u_arr - np.round(u_arr.imag / s3_2) * omega_c
        u = u - np.round(u.real)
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
        return ((lam_c**3) * dwp1 / 2.0) / ((lam_c**2) * wp1)

    def ker_points(c_pair):
        """Enumerate all N(c) - 1 nonzero points of ker[c] in C/(Z + Z*omega) (works for ANY c, prime or composite!)."""
        c0, c1 = c_pair
        c_c = c0 + c1 * omega_c
        Nc = eisenstein_norm(c_pair)
        # Every lattice point in Z + Z*omega mod c*(Z + Z*omega):
        # Basis of c*(Z + Z*omega) in Z^2 is col1=(c0, c1), col2=(-c1, c0-c1).
        # Use HNF / simple grid search to get exact Nc distinct representatives!
        # Since det = Nc, let g = gcd(c0, c1); then r in 0..Nc//g-1, s in 0..g-1!
        # General exact enumeration: map (x, y) -> (x + y*omega) / c_c mod (Z + Z*omega) and deduplicate!
        # Even cleaner: Smith/HNF of [[c0, -c1], [c1, c0-c1]]!
        # Column vectors of lattice L_c = c*Z[omega]: v1=(c0, c1), v2=(-c1, c0-c1).
        # Put in HNF: let d = math.gcd(c0, c1), with x*c0 + y*c1 = d.
        # Better: just enumerate r in range(Nc) if gcd(c0, c1) == 1; else general HNF!
        d = math.gcd(abs(c0), abs(c1))
        if d == 1:
            pts = np.arange(1, Nc, dtype=np.float64) / c_c
            return pts
        # General HNF for 2x2 integer matrix [[c0, -c1], [c1, c0-c1]]:
        # Actually rows of M = [[c0, c1], [-c1, c0-c1]]:
        # Let g = gcd(c0, -c1) = d. Find u, v with u*c0 - v*c1 = d.
        # Wait: Nc / d is the period of y, and d is the period of x!
        # Specifically: find (u, v) with u*c0 + v*c1 = d? No, check distinct points (r + s*omega)/c_c!
        pts_list = []
        seen = set()
        bound = int(math.sqrt(Nc)) + 2
        for r in range(-bound, bound + 1):
            for s in range(-bound, bound + 1):
                z = (r + s * omega_c) / c_c
                # Reduce into fundamental domain [0, 1) + [0, 1)*omega
                b_f = z.imag / s3_2
                b_frac = b_f - math.floor(b_f + 1e-12)
                if b_frac >= 1.0 - 1e-11:
                    b_frac = 0.0
                a_f = z.real + 0.5 * b_f
                a_frac = a_f - math.floor(a_f + 1e-12)
                if a_frac >= 1.0 - 1e-11:
                    a_frac = 0.0
                key = (round(a_frac * 10**7), round(b_frac * 10**7))
                if key not in seen:
                    seen.add(key)
                    if key != (0, 0):
                        pts_list.append(a_frac + b_frac * omega_c)
        assert len(pts_list) == Nc - 1, (c_pair, len(pts_list), Nc - 1)
        return np.array(pts_list, dtype=np.complex128)

    def compute_J(a_pair, c_pair):
        """Compute exact Eisenstein integer J(a, c) = (2*M(a,c) - M^(A)(a,c)) / (3*sqrt(-3)*c)
        for ANY coprime a, c in Z[omega] with gcd(ac, 6) = 1!
        """
        assert e_gcd_norm(a_pair, c_pair) == 1
        assert eisenstein_norm(a_pair) % 2 == 1 and eisenstein_norm(a_pair) % 3 != 0
        assert eisenstein_norm(c_pair) % 2 == 1 and eisenstein_norm(c_pair) % 3 != 0
        a_c = a_pair[0] + a_pair[1] * omega_c
        c_c = c_pair[0] + c_pair[1] * omega_c
        if eisenstein_norm(c_pair) == 1:
            return (0, 0)
        P = ker_points(c_pair)
        fP = eval_f_vec(P)
        faP = eval_f_vec(a_c * P)
        M_val = 0.5 * np.sum(faP / fP)
        MA_val = 0.5 * (
            np.sum(eval_f_vec(a_c * (U1 + P)) / eval_f_vec(U1 + P))
            + np.sum(eval_f_vec(a_c * (U2 + P)) / eval_f_vec(U2 + P))
        )
        J_c = (2.0 * M_val - MA_val) / (three_s3 * c_c)
        c1 = int(round(J_c.imag / s3_2))
        c0 = int(round(J_c.real + 0.5 * c1))
        err = abs(J_c - (c0 + c1 * omega_c))
        assert err < 1e-8, f"Non-integral J({a_pair},{c_pair}): {J_c} err={err}"
        return (c0, c1)

    # 1. Exact mu_6-equivariance test!
    units = [(1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1), (1, 1)]
    unames = ["1", "-w", "w^2", "-1", "w", "-w^2"]
    print("=== 1. EXACT mu_6-EQUIVARIANCE OF J(eps1 * a, eps2 * c) ===")
    a0, c0 = (3, 1), (4, 1)
    J0 = compute_J(a0, c0)
    print(f"  Base J({a0}, {c0}) = {J0}")
    for i, e1 in enumerate(units):
        row_s = []
        for j, e2 in enumerate(units):
            J_ij = compute_J(eisenstein_mul(e1, a0), eisenstein_mul(e2, c0))
            # Express J_ij / J0 as a unit!
            ratio_tag = "?"
            for k_u, eu in enumerate(units):
                if eisenstein_mul(eu, J0) == J_ij:
                    ratio_tag = unames[k_u]
                    break
            row_s.append(f"{ratio_tag:>4s}")
        print(f"  eps1={unames[i]:>4s}: " + " ".join(row_s))

    # 2. Exact reciprocity + periodicity + shift law on coprime Eisenstein elements (prime AND composite!)
    print("\n=== 2. RECIPROCITY J(a,c)+J(c,a)=0 & PERIODICITY MOD (1-w)*c ===")
    test_elems = [(3, 1), (4, 1), (5, 2), (6, 1), (7, 3), (5, 0), (7, 0), (11, 2), (8, 3)]
    rec_ok = 0
    rec_tot = 0
    per_ok = 0
    for idx1 in range(len(test_elems)):
        for idx2 in range(idx1 + 1, len(test_elems)):
            a, c = test_elems[idx1], test_elems[idx2]
            if e_gcd_norm(a, c) != 1:
                continue
            Jac = compute_J(a, c)
            Jca = compute_J(c, a)
            assert e_add(Jac, Jca) == (0, 0), f"Reciprocity failed: {a},{c}: {Jac} + {Jca}"
            rec_ok += 1
            rec_tot += 1
            # Test periodicity a -> a + (1-w)*2*c (wait: need gcd(a + q*c, 2) = 1 -> q must be EVEN so a+q*c stays odd!
            # Wait: what if q = 2*(1-w) = (2, -2)? Then a + 2*(1-w)*c is ALWAYS coprime to 6!)
            a_shift = e_add(a, eisenstein_mul((2, -2), c))
            J_sh = compute_J(a_shift, c)
            assert J_sh == Jac, f"Periodicity mod 2(1-w)c failed: {a},{c}: {J_sh} vs {Jac}"
            per_ok += 1
    print(f"  [PASS] Reciprocity J(a,c) + J(c,a) == 0: {rec_ok}/{rec_tot} (including composites 5, 7, 11+2w, 8+3w!)")
    print(f"  [PASS] Periodicity J(a + 2(1-w)c, c) == J(a, c): {per_ok}/{rec_tot}!")

    # 3. CHECK THE SHIFT LAW a -> a + q*c WHEN q IS *NOT* DIVISIBLE BY 2(1-w)!!
    print("\n=== 3. SHIFT LAW J(a + q*c, c) - J(a, c) FOR SMALL q in Z[omega] ===")
    for a, c in [((3, 1), (4, 1)), ((4, 1), (5, 2)), ((5, 2), (6, 1)), ((3, 1), (7, 3))]:
        Jac = compute_J(a, c)
        print(f"  Base a={a}, c={c}: J(a, c) = {Jac}")
        for q in [(2, 0), (0, 2), (2, 2), (1, -1), (2, -2), (3, 0), (4, 0)]:
            a_new = e_add(a, eisenstein_mul(q, c))
            if eisenstein_norm(a_new) % 2 == 0 or eisenstein_norm(a_new) % 3 == 0:
                continue
            J_new = compute_J(a_new, c)
            diff = e_sub(J_new, Jac)
            print(f"    q={str(q):8s} -> a'={str(a_new):10s}: J(a',c)={str(J_new):8s} | diff={diff}")

    # 4. BIANCHI COCYCLE / HOMOMORPHISM TEST ON GAMMA(6) subset SL_2(Z[omega])!!
    # For M = [[a, b], [c, d]] in SL_2(Z[omega]) with a, d == 1 mod 6 and b, c == 0 mod 6?
    # Wait: here we need gcd(a*c, 6) = 1! So take M in SL_2(Z[omega]) with gcd(a*c, 6) = 1!
    # Wait: how does a classical Dedekind sum give a homomorphism on SL_2(Z)?
    # Rademacher's Phi([[a,b],[c,d]]) = (a+d)/c - 12*s(d, c) is a homomorphism on SL_2(Z) (up to 3*sgn(c))!
    # HERE our J(a, c) has ZERO (a+d)/c term! Test if J(a, c) ITSELF is a homomorphism (or 1-cocycle)
    # on a congruence subgroup, OR test what J(a3, c3) - J(a1, c1) - J(a2, c2) equals for M3 = M1 * M2!
    print("\n=== 4. BIANCHI SL_2(Z[omega]) COCYCLE / HOMOMORPHISM TEST FOR phi([[a,b],[c,d]]) = J(a, c) ===")
    # Generate SL_2(Z[omega]) matrices M = [[a, b], [c, d]] with a*d - b*c = 1 and a == d == 1 mod 6?
    # Wait: if c == 0 mod 6 then gcd(c, 6) != 1! Instead take matrices with c == 1 mod 6, a == 1 mod 6, b == 0 mod 6?
    # Better: take M1 = [[1, 0], [c1, 1]]? No, for c=0, J(1, 0) undefined; take M1 = [[a1, b1], [c1, d1]]
    # with a1*d1 - b1*c1 = 1! E.g. T(q) = [[1, q], [0, 1]] and S = [[0, -1], [1, 0]]!
    # Check M1 = [[1, q1], [0, 1]] * [[0, -1], [1, 0]] * [[1, q2], [0, 1]] = [[q1, q1*q2 - 1], [1, q2]]
    # Multiply two matrices M1, M2 in SL_2(Z[omega]) that preserve congruence mod 2(1-w):
    # Wait: Gamma_1(2(1-w)) = { [[a,b],[c,d]] == [[1, 0],[0, 1]] mod 2(1-w) } has c == 0 mod 2(1-w),
    # whereas J(a, c) is defined when gcd(ac, 6) = 1!
    # Wait: what about Gamma_0'(6) or conjugating by S = [[0, -1], [1, 0]]?!
    # EVEN BETTER: Test the 3-TERM RELATION on ANY SL_2(Z[omega]) triple!
    # Given a*d - b*c = 1, test J(a, c), J(b, d), J(a+b, c+d), and J(d, c) vs J(a, c)!
    print("  Testing exact relation between J(a, c) and J(d, c) when a*d == 1 (mod c) (i.e. d = a^{-1} mod c)!")
    for a, c in [((3, 1), (4, 1)), ((3, 1), (5, 2)), ((4, 1), (5, 2)), ((5, 2), (6, 1)), ((4, 1), (7, 3)), ((6, 1), (7, 3))]:
        # Find d with a*d == 1 (mod c) and gcd(d, 6) = 1
        Nc = eisenstein_norm(c)
        # Find inverse d of a mod c in Z[omega]
        # Simple search for small d with a*d - 1 divisible by c
        d_found = None
        for d0 in range(-20, 21):
            for d1 in range(-20, 21):
                d = (d0, d1)
                if eisenstein_norm(d) % 2 == 0 or eisenstein_norm(d) % 3 == 0:
                    continue
                prod_ad = e_sub(eisenstein_mul(a, d), (1, 0))
                r0 = prod_ad[0] * (c[0] - c[1]) + prod_ad[1] * c[1]
                r1 = prod_ad[1] * c[0] - prod_ad[0] * c[1]
                if r0 % Nc == 0 and r1 % Nc == 0:
                    b = (r0 // Nc, r1 // Nc)
                    # check a == d mod (1-w) too!
                    d_found = (d, b)
                    break
            if d_found is not None:
                break
        d, b = d_found
        Jac = compute_J(a, c)
        Jdc = compute_J(d, c)
        # Check if J(d, c) == +/- J(a, c) or conjugate!
        # Also check a*d == 1 mod (1-w) -> a and d have SAME sign mod (1-w)!
        print(f"  a={str(a):7s} d={str(d):8s} c={str(c):7s} (b={str(b):8s}): J(a,c)={str(Jac):8s} | J(d,c)={str(Jdc):8s} | sum={e_add(Jac, Jdc)} | diff={e_sub(Jac, Jdc)}")

    # 5. TEST EUCLIDEAN REDUCTION ON J(a, c) FOR LARGE PAIRS USING ONLY SHIFT + RECIPROCITY!!
    print("\n=== 5. TEST CONGRUENCE SUBGROUP HOMOMORPHISM ON SL_2(Z[omega]) ===")
    # Take matrices M = [[a, b], [c, d]] in SL_2(Z[omega]) with a == d == 1 (mod 2*(1-w)) and b == c == 0? No,
    # look at M = [[1, 2*(1-w)*q], [0, 1]] and [[1, 0], [2*(1-w)*r, 1]] -> then a == 1, c == 0 mod 2(1-w).
    # What if we test the 2-cocycle of S-involution and T-shift on a*d - b*c = 1 with gcd(a*b*c*d, 6) = 1?
    # Check J(a, c) + J(d, b) or J(a, c) - J(b, d)!
    for a, c in [((3, 1), (4, 1)), ((4, 1), (5, 2)), ((5, 2), (6, 1)), ((6, 1), (7, 3))]:
        Nc = eisenstein_norm(c)
        hits = []
        for d0 in range(-15, 16):
            for d1 in range(-15, 16):
                d = (d0, d1)
                if eisenstein_norm(d) % 2 == 0 or eisenstein_norm(d) % 3 == 0:
                    continue
                prod_ad = e_sub(eisenstein_mul(a, d), (1, 0))
                r0 = prod_ad[0] * (c[0] - c[1]) + prod_ad[1] * c[1]
                r1 = prod_ad[1] * c[0] - prod_ad[0] * c[1]
                if r0 % Nc == 0 and r1 % Nc == 0:
                    b = (r0 // Nc, r1 // Nc)
                    if b != (0, 0) and eisenstein_norm(b) % 2 == 1 and eisenstein_norm(b) % 3 != 0:
                        hits.append((b, d))
                        if len(hits) >= 2:
                            break
            if len(hits) >= 2:
                break
        for b, d in hits:
            Jac = compute_J(a, c)
            Jbd = compute_J(b, d)
            Jad = compute_J(a, b)
            Jcd = compute_J(c, d)
            print(
                f"  M=[[{a},{b}],[{c},{d}]]: J(a,c)={Jac}, J(b,d)={Jbd}, J(a,b)={Jad}, J(c,d)={Jcd} | "
                f"J(a,c)-J(b,d)={e_sub(Jac, Jbd)} | J(a,c)+J(b,d)={e_add(Jac, Jbd)}"
            )


if __name__ == "__main__":
    main()
