#!/usr/bin/env python3
"""Brand-New PGL_4(F_p)-LLL 5-Point Quadric-Intersection Xedni in P^3 (r=5, rank<=3!).

Climbs projective dimension beyond Silverman's P^2 plane-cubic Xedni (r=4, coeff p^(5/6)):
  1. Embeds E_7: y^2 = x^3 + 7 into P^3 via L(4O): [X0:X1:X2:X3] = [1 : x : y : x^2],
     cut out by the two quadrics Q_A = X0*X3 - X1^2 = 0 and Q_B = X2^2 - X1*X3 - 7*X0^2 = 0.
  2. For ANY 5 points P1..P5 on E_7(F_p) in general position in P^3, constructs the exact unique
     projective transformation N in PGL_4(F_p) mapping the 5 tiny O(1) frame points
       F0=[1:0:0:0], F1=[0:1:0:0], F2=[0:0:1:0], F3=[0:0:0:1], F4=[1:1:1:1] -> P1..P5!
  3. Pulls back Q_A, Q_B under N to two zero-diagonal quadrics (6 cross terms X_i*X_j summing to 0 ->
     exact 5-dimensional linear subspace!).
  4. Runs 5-dimensional FLINT LLL on the codimension-3 lattice span_{F_p}(Q_A', Q_B') mod p (det = p^3!)
     to obtain TWO SHORTEST INTEGER QUADRICS Q1~, Q2~ of coefficient size ONLY O(p^(3/5) = p^0.60)!!
  5. Because X0^2 is absent from BOTH Q1~ and Q2~, X0 enters linearly:
       Q1~ = X0*L1(X1,X2,X3) + M1(X1,X2,X3) = 0
       Q2~ = X0*L2(X1,X2,X3) + M2(X1,X2,X3) = 0
     Eliminating X0 in one determinant yields the exact projected plane cubic C_proj = L1*M2 - L2*M1 = 0
     passing through the 4 tiny points [1:0:0], [0:1:0], [0:0:1], [1:1:1] PLUS the 5th point P0* = L1 x L2!
  6. Converts C_proj via exact Nagell-to-Weierstrass (putting F4=[1:1:1] at the origin O so we get
     FOUR nontrivial rational points R1..R4 in E~(Q), needing ONLY rank(E~(Q)) <= 3!), screens for
     4-point linear dependences m1*R1 + m2*R2 + m3*R3 + m4*R4 = O (|m_i| <= 2) mod 3 good primes +
     exact Q-arithmetic certification + exact blind mod-p dlog verification!
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import flint
import sympy as sp

from bridge2_xedni_rank_suppression import (
    ec_disc_int,
    ec_disc_mod,
    gw_add_Q,
    gw_add_mod,
    gw_mul_Q,
    gw_neg_mod,
    mestre_nagao_score,
)
from holy_grail_pgl3_lll_cubic_xedni import (
    clear_weierstrass_denominators,
    ec_add7,
)


# ---------------------------------------------------------------------------
# Exact PGL_4(F_p) 5-Point Frame & Quadric Pullback
# ---------------------------------------------------------------------------
def build_pgl4_frame_inv(pts5: list[tuple[int, int]], p: int) -> list[list[int]] | None:
    """Return 4x4 matrix N over F_p mapping:
       [1,0,0,0] -> emb(P0), [0,1,0,0] -> emb(P1), [0,0,1,0] -> emb(P2),
       [0,0,0,1] -> emb(P3), [1,1,1,1] -> emb(P4)
    where emb(x, y) = [1, x, y, x^2] in P^3!
    """
    vs = [[1, x % p, y % p, (x * x) % p] for (x, y) in pts5]
    # Solve [v0, v1, v2, v3] * [l0, l1, l2, l3]^T = v4 mod p using FLINT nmod_mat!
    A = flint.nmod_mat([[vs[c][r] for c in range(4)] for r in range(4)], p)
    if A.rank() < 4:
        return None
    b = flint.nmod_mat([[vs[4][r]] for r in range(4)], p)
    sol = A.solve(b)
    ls = [int(sol[c, 0]) for c in range(4)]
    if any(l == 0 for l in ls):
        return None
    # Column c of N is ls[c] * vs[c]
    N = [[(ls[c] * vs[c][r]) % p for c in range(4)] for r in range(4)]
    return N


# Ordered 6 cross-monomials of zero-diagonal quadric in P^3:
# (0,1), (0,2), (0,3), (1,2), (1,3), (2,3)  with exact sum = 0!
PAIRS6 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def pullback_quadrics_e7(N: list[list[int]], p: int) -> tuple[list[int], list[int]]:
    """Pull back Q_A = X0*X3 - X1^2 and Q_B = X2^2 - X1*X3 - 7*X0^2 under X = N * u mod p.
    Returns (qA_6, qB_6) indexed by PAIRS6 (verifying all 4 diagonals == 0 and sum == 0 mod p!).
    """
    def pb_sym_bilinear(M_quad: list[list[int]]) -> list[int]:
        # Compute N^T * M_quad * N mod p (symmetric 4x4)
        # First T = M_quad * N
        T = [[sum(M_quad[i][k] * N[k][j] for k in range(4)) % p for j in range(4)] for i in range(4)]
        R = [[sum(N[k][i] * T[k][j] for k in range(4)) % p for j in range(4)] for i in range(4)]
        for i in range(4):
            assert R[i][i] % p == 0
        out = [(R[i][j] + R[j][i]) % p for (i, j) in PAIRS6]
        assert sum(out) % p == 0
        return out

    # Q_A = X0*X3 - X1^2  -> matrix with (0,3)=1/2, (3,0)=1/2, (1,1)=-1; multiply by 2 -> (0,3)=1,(3,0)=1,(1,1)=-2
    MA = [
        [0, 0, 0, 1],
        [0, (-2) % p, 0, 0],
        [0, 0, 0, 0],
        [1, 0, 0, 0],
    ]
    # 2*Q_B = 2*X2^2 - 2*X1*X3 - 14*X0^2 -> (0,0)=-14, (1,3)=-1, (3,1)=-1, (2,2)=2
    MB = [
        [(-14) % p, 0, 0, 0],
        [0, 0, 0, (-1) % p],
        [0, 0, 2, 0],
        [0, (-1) % p, 0, 0],
    ]
    return pb_sym_bilinear(MA), pb_sym_bilinear(MB)


def lll_lift_quadric_pencil_5d(qA: list[int], qB: list[int], p: int) -> list[list[int]] | None:
    """Run exact 5D FLINT LLL on the lattice of zero-sum integer 6-vectors lying in
    span_{F_p}(qA, qB) (mod p). Lattice has rank 5, det = p^3 -> shortest 2 vectors have norm O(p^(3/5))!
    """
    # Row-reduce [qA[:5]; qB[:5]] over F_p to get 2 pivots (p1, p2) in {0..4}
    M = flint.nmod_mat([qA[:5], qB[:5]], p)
    rk = M.rref()[1]
    if rk < 2:
        return None
    R = M.rref()[0]
    r0 = [int(R[0, c]) for c in range(5)]
    r1 = [int(R[1, c]) for c in range(5)]
    piv0 = next(c for c in range(5) if r0[c] != 0)
    piv1 = next(c for c in range(5) if r1[c] != 0)

    def complete6(v5: list[int]) -> list[int]:
        return v5 + [-sum(v5)]

    rows = [complete6(r0), complete6(r1)]
    for j in range(5):
        if j in (piv0, piv1):
            continue
        v = [0] * 6
        v[j] = p
        v[5] = -p
        rows.append(v)

    L = flint.fmpz_mat(rows).lll()
    basis = [[int(L[r, c]) for c in range(6)] for r in range(5)]
    # Pick first 2 vectors linearly independent mod p
    chosen = []
    for v in basis:
        if all(x % p == 0 for x in v):
            continue
        if not chosen:
            chosen.append(v)
        else:
            # Check independence mod p
            M2 = flint.nmod_mat([[x % p for x in chosen[0][:5]], [x % p for x in v[:5]]], p)
            if M2.rank() == 2:
                chosen.append(v)
                break
    return chosen if len(chosen) == 2 else None


# ---------------------------------------------------------------------------
# Project {Q1 = Q2 = 0} from F0=[1:0:0:0] -> Plane Cubic -> Exact Weierstrass
# ---------------------------------------------------------------------------
def project_p3_quadrics_to_weierstrass(
    Q1: list[int], Q2: list[int], p: int
) -> tuple[tuple[int, int, int], list[tuple[Fraction, Fraction]], list[int]] | None:
    """Given Q1, Q2 in PAIRS6 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] with sum==0:
      Q_k = X0*(a_k*X1 + b_k*X2 + c_k*X3) + (d_k*X1*X2 + e_k*X1*X3 + f_k*X2*X3) = 0
    Eliminating X0 yields the projected plane cubic in P^2 (coords [X1:X2:X3]):
      C(X1, X2, X3) = L1*M2 - L2*M1 = 0
    which passes through the 5 projected points:
      F1 -> [1:0:0], F2 -> [0:1:0], F3 -> [0:0:1], F4 -> [1:1:1], and F0 -> L1 x L2!
    Shift affine chart so F4 = [1:1:1] moves to (0, 0) via [X1:X2:X3] = [1+x : 1+y : 1],
    then apply our exact shear-Nagell-to-Weierstrass map sending F4 -> O and F0, F1, F2, F3 -> R0..R3!
    (Wait: F1=[1:0:0], F2=[0:1:0] are at infinity on X3=1! Better: put F3=[0:0:1] at (0,0) on X3=1,
     WAIT: even cleaner! Choose affine chart Z_new = X1 + X2 + X3 so ALL FIVE points F0,F1,F2,F3,F4
     are FINITE affine points, and shift F4=[1:1:1] to origin (0,0)!)
    """
    a1, b1, c1, d1, e1, f1 = (Fraction(v) for v in Q1)
    a2, b2, c2, d2, e2, f2 = (Fraction(v) for v in Q2)

    # 5 projected points in [X1:X2:X3]:
    # F0* = L1 x L2 = [b1*c2 - c1*b2 : c1*a2 - a1*c2 : a1*b2 - b1*a2]
    F0_p = (b1 * c2 - c1 * b2, c1 * a2 - a1 * c2, a1 * b2 - b1 * a2)
    if F0_p == (0, 0, 0):
        return None
    proj_pts = [
        F0_p,
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
    ]  # F4 = (1, 1, 1) will be our origin O!

    # Choose invertible linear change [X1, X2, X3] -> affine (x, y) sending F4=(1,1,1) to (0,0)
    # and keeping ALL 4 remaining points finite (denominator s_aff != 0)!
    # Use Z_aff = X1 + 2*X2 + 3*X3 (on F4=(1,1,1): Z_aff=6; on F1,F2,F3: 1, 2, 3 != 0!):
    #   x = X1 / Z_aff - 1/6,  y = X2 / Z_aff - 1/6
    # Even simpler integer matrix T sending (0,0,1) -> (1,1,1) and keeping F1,F2,F3 finite:
    # Let X1 = x + z, X2 = y + z, X3 = -x - 2*y + z? Wait: invert [1,0,1; 0,1,1; -1,-2,1]:
    #   Z_aff = (X1 + 2*X2 + X3) / 4 -> on F1,F2,F3,F4: Z_aff = 1, 2, 1, 4 (all nonzero!).
    # Check F0*: Z_aff(F0*) = F0_p[0] + 2*F0_p[1] + F0_p[2]. Pick weights (w1, w2, w3) in small set if 0!
    w_choice = None
    for (w1, w2, w3) in [(1, 2, 1), (1, 1, 2), (2, 1, 1), (1, 3, 2)]:
        if w1 * F0_p[0] + w2 * F0_p[1] + w3 * F0_p[2] != 0:
            w_choice = (Fraction(w1), Fraction(w2), Fraction(w3))
            break
    if w_choice is None:
        return None
    w1, w2, w3 = w_choice
    W_tot = w1 + w2 + w3
    # Map [x, y, z] -> [X1, X2, X3]:
    #   X1 = x + z,  X2 = y + z,  X3 = (-w1*x - w2*y)/w3 + z
    # Verify: w1*X1 + w2*X2 + w3*X3 = W_tot * z!
    # So for any [X1:X2:X3] with Z_aff = w1*X1 + w2*X2 + w3*X3 != 0:
    #   z = Z_aff / W_tot  =>  x/z = W_tot*X1/Z_aff - 1,  y/z = W_tot*X2/Z_aff - 1!
    # And for F4 = (1, 1, 1): x/z = 0, y/z = 0!
    aff_pts = []
    for (X1p, X2p, X3p) in proj_pts:
        za = w1 * X1p + w2 * X2p + w3 * X3p
        if za == 0:
            return None
        aff_pts.append((W_tot * X1p / za - 1, W_tot * X2p / za - 1))

    # Expand C_aff(x, y) = L1(X)*M2(X) - L2(X)*M1(X) at z = 1 directly into degree 1,2,3 coefficients!
    # X1 = 1 + x, X2 = 1 + y, X3 = 1 + alpha*x + beta*y  where alpha = -w1/w3, beta = -w2/w3
    al_x, be_y = -w1 / w3, -w2 / w3
    # Helper to multiply two 2D polys dict[(ix, iy)] -> Fraction
    def pmul(P, Q):
        out = {}
        for (i1, j1), v1 in P.items():
            for (i2, j2), v2 in Q.items():
                k = (i1 + i2, j1 + j2)
                out[k] = out.get(k, Fraction(0)) + v1 * v2
        return out

    def padd(P, Q, sgn=1):
        out = dict(P)
        for k, v in Q.items():
            out[k] = out.get(k, Fraction(0)) + sgn * v
        return out

    def pscale(P, sc):
        return {k: v * sc for k, v in P.items()}

    pX1 = {(0, 0): Fraction(1), (1, 0): Fraction(1)}
    pX2 = {(0, 0): Fraction(1), (0, 1): Fraction(1)}
    pX3 = {(0, 0): Fraction(1), (1, 0): al_x, (0, 1): be_y}
    pX12, pX13, pX23 = pmul(pX1, pX2), pmul(pX1, pX3), pmul(pX2, pX3)

    pL1 = padd(padd(pscale(pX1, a1), pscale(pX2, b1)), pscale(pX3, c1))
    pL2 = padd(padd(pscale(pX1, a2), pscale(pX2, b2)), pscale(pX3, c2))
    pM1 = padd(padd(pscale(pX12, d1), pscale(pX13, e1)), pscale(pX23, f1))
    pM2 = padd(padd(pscale(pX12, d2), pscale(pX13, e2)), pscale(pX23, f2))

    C_poly = padd(pmul(pL1, pM2), pmul(pL2, pM1), sgn=-1)
    assert C_poly.get((0, 0), 0) == 0, 'Origin F4 failed to vanish on C_proj!'

    c10 = C_poly.get((1, 0), Fraction(0))
    c01 = C_poly.get((0, 1), Fraction(0))
    c20 = C_poly.get((2, 0), Fraction(0))
    c11 = C_poly.get((1, 1), Fraction(0))
    c02 = C_poly.get((0, 2), Fraction(0))
    c30 = C_poly.get((3, 0), Fraction(0))
    c21 = C_poly.get((2, 1), Fraction(0))
    c12 = C_poly.get((1, 2), Fraction(0))
    c03 = C_poly.get((0, 3), Fraction(0))
    if c10 == 0 and c01 == 0:
        return None

    # Shear u = x + k_sh*y, v = c10*x + c01*y ensuring det != 0 and u != 0, v != 0 on all 4 aff_pts!
    k_sh = None
    for cand_k in (0, 1, 2, -1, 3, -2, 4, 5, -3):
        det = c01 - cand_k * c10
        if det == 0:
            continue
        if all((xp + cand_k * yp) != 0 and (c10 * xp + c01 * yp) != 0 for (xp, yp) in aff_pts):
            k_sh = Fraction(cand_k)
            break
    if k_sh is None:
        return None

    det = c01 - k_sh * c10
    ax, bx = c01 / det, -k_sh / det
    ay, by = -c10 / det, Fraction(1) / det

    q2 = c20 * ax * ax + c11 * ax * ay + c02 * ay * ay
    q1 = 2 * c20 * ax * bx + c11 * (ax * by + bx * ay) + 2 * c02 * ay * by
    q0 = c20 * bx * bx + c11 * bx * by + c02 * by * by
    r3 = c30 * ax**3 + c21 * ax*ax*ay + c12 * ax*ay*ay + c03 * ay**3
    r2 = 3*c30*ax*ax*bx + c21*(ax*ax*by + 2*ax*bx*ay) + c12*(2*ax*ay*by + bx*ay*ay) + 3*c03*ay*ay*by
    r1 = 3*c30*ax*bx*bx + c21*(bx*bx*ay + 2*ax*bx*by) + c12*(2*bx*ay*by + ax*by*by) + 3*c03*ay*by*by
    r0 = c30 * bx**3 + c21 * bx*bx*by + c12 * bx*by*by + c03 * by**3
    if q2 == 0:
        return None

    e, d_c = q2, 2 * q2 * q1 - 4 * r3
    c_c = q1 * q1 + 2 * q2 * q0 - 4 * r2
    b_c = 2 * q1 * q0 - 4 * r1
    a_c = q0 * q0 - 4 * r0

    a2_f = c_c
    a4_f = b_c * d_c - 4 * a_c * e * e
    a6_f = a_c * d_c * d_c + b_c * b_c * e * e - 4 * a_c * c_c * e * e

    mapped = []
    for (xp, yp) in aff_pts:
        u = xp + k_sh * yp
        v = c10 * xp + c01 * yp
        s = v / u
        A_s = r3 + r2 * s + r1 * s * s + r0 * (s ** 3)
        B_s = q2 + q1 * s + q0 * s * s
        w = 2 * A_s * u + B_s
        X = (2 * e * (w + e) + d_c * s) / (s * s)
        Y = (2 * (X * X - 4 * e * e * a_c) * s - (2 * d_c * X + 4 * e * e * b_c)) / (4 * e)
        assert Y * Y == X ** 3 + a2_f * X * X + a4_f * X + a6_f
        mapped.append((X, Y))

    cleared = clear_weierstrass_denominators(a2_f, a4_f, a6_f, mapped, p)
    if cleared is None:
        return None
    (a2, a4, a6), R_pts, _ = cleared
    disc = ec_disc_int(0, a2, 0, a4, a6)
    if disc == 0 or disc % p == 0:
        return None
    return (a2, a4, a6), R_pts, [disc]


def detect_4point_dependence(
    R_pts: list[tuple[Fraction, Fraction]],
    a2: int, a4: int, a6: int,
    max_m: int = 2,
    screen_primes: tuple[int, ...] = (101, 103, 107, 109, 113, 127, 131),
) -> tuple[int, int, int, int] | None:
    """Exact 4-point linear dependence m1*R0 + m2*R1 + m3*R2 + m4*R3 = O (|m_i| <= max_m,
    needing ONLY rank(E~(Q)) <= 3!) screened via 2+2 MITM mod 3 good primes + exact Q verification!
    """
    pt_dens = 1
    for X, Y in R_pts:
        pt_dens = math.lcm(pt_dens, X.denominator, Y.denominator)
    good_qs = []
    for q in screen_primes:
        if pt_dens % q == 0: continue
        if ec_disc_mod(0, a2 % q, 0, a4 % q, a6 % q, q) != 0:
            good_qs.append(q)
            if len(good_qs) == 3: break
    if len(good_qs) < 2:
        return None

    def red(P, q):
        return ((P[0].numerator * pow(P[0].denominator, -1, q)) % q,
                (P[1].numerator * pow(P[1].denominator, -1, q)) % q)

    def mtab(Pq, r2, r4, q):
        t = {0: None}; cur = None
        for m in range(1, max_m + 1):
            cur = gw_add_mod(cur, Pq, 0, r2, 0, r4, q)
            t[m] = cur; t[-m] = gw_neg_mod(cur, 0, 0, q)
        return t

    q0 = good_qs[0]
    r2_0, r4_0 = a2 % q0, a4 % q0
    ts0 = [mtab(red(P, q0), r2_0, r4_0, q0) for P in R_pts]

    # Left half: m0*R0 + m1*R1; Right half: -(m2*R2 + m3*R3)
    right_map: dict = {}
    for m2 in range(-max_m, max_m + 1):
        for m3 in range(-max_m, max_m + 1):
            pt = gw_add_mod(ts0[2][-m2], ts0[3][-m3], 0, r2_0, 0, r4_0, q0)
            right_map.setdefault(pt, []).append((m2, m3))

    cands = []
    for m0 in range(0, max_m + 1):
        for m1 in range(-max_m, max_m + 1):
            if m0 == 0 and m1 < 0: continue
            pt_l = gw_add_mod(ts0[0][m0], ts0[1][m1], 0, r2_0, 0, r4_0, q0)
            if pt_l in right_map:
                for m2, m3 in right_map[pt_l]:
                    if m0 == 0 and m1 == 0 and (m2 < 0 or (m2 == 0 and m3 <= 0)):
                        continue
                    g = math.gcd(math.gcd(m0, abs(m1)), math.gcd(abs(m2), abs(m3)))
                    if g == 1:
                        cands.append((m0, m1, m2, m3))
    if not cands:
        return None

    for q in good_qs[1:]:
        r2, r4 = a2 % q, a4 % q
        ts = [mtab(red(P, q), r2, r4, q) for P in R_pts]
        nxt = []
        for (m0, m1, m2, m3) in cands:
            s1 = gw_add_mod(ts[0][m0], ts[1][m1], 0, r2, 0, r4, q)
            s2 = gw_add_mod(ts[2][m2], ts[3][m3], 0, r2, 0, r4, q)
            if gw_add_mod(s1, s2, 0, r2, 0, r4, q) is None:
                nxt.append((m0, m1, m2, m3))
        cands = nxt
        if not cands:
            return None

    fa2, fa4, z0 = Fraction(a2), Fraction(a4), Fraction(0)
    cands.sort(key=lambda t: sum(abs(x) for x in t))
    for (m0, m1, m2, m3) in cands:
        S = None
        for idx, m in enumerate((m0, m1, m2, m3)):
            if m != 0:
                S = gw_add_Q(S, gw_mul_Q(R_pts[idx], m, z0, fa2, z0, fa4), z0, fa2, z0, fa4)
        if S is None:
            return (m0, m1, m2, m3)
    return None


def main():
    print('=== BRAND-NEW PGL_4(F_p)-LLL 5-POINT QUADRIC-INTERSECTION XEDNI IN P^3 (r=5, rank<=3) ===', flush=True)
    ladder = [(43, 31), (67, 79), (127, 127), (211, 199), (547, 547), (1051, 1093)]
    results = []

    for p, n in ladder:
        G = next(
            (x, pow((x ** 3 + 7) % p, (p + 1) // 4, p))
            for x in range(1, p) if pow((x ** 3 + 7) % p, (p - 1) // 2, p) == 1
        )
        pts = []
        dlog_v = {}
        cur = None
        for k in range(1, n):
            cur = ec_add7(cur, G, p)
            pts.append(cur)
            dlog_v[cur] = k
        assert ec_add7(cur, G, p) is None

        rng = random.Random(55000 + p)
        n_trials = 600 if p <= 211 else 500
        recs = []
        cat_2v2, cat_2v11, cat_genuine = 0, 0, 0
        pat_counts: dict[str, int] = {}
        pat_q1_max: dict[str, list[float]] = {}
        genuine_rels = []
        t0 = time.perf_counter()
        attempts = 0
        while len(recs) < n_trials and attempts < n_trials * 10:
            attempts += 1
            pts5 = rng.sample(pts, 5)
            N4 = build_pgl4_frame_inv(pts5, p)
            if N4 is None: continue
            qA, qB = pullback_quadrics_e7(N4, p)
            pencil = lll_lift_quadric_pencil_5d(qA, qB, p)
            if pencil is None: continue
            Q1, Q2 = pencil
            proj = project_p3_quadrics_to_weierstrass(Q1, Q2, p)
            if proj is None: continue
            (a2, a4, a6), R_pts, [disc] = proj
            smn, _ = mestre_nagao_score(0, a2, 0, a4, a6, skip_p=p)
            rel = detect_4point_dependence(R_pts, a2, a4, a6, max_m=2)
            k_ok = False
            q1_norm = 0.5 * math.log2(sum(x * x for x in Q1))
            q2_norm = 0.5 * math.log2(sum(x * x for x in Q2))
            q_norm = max(q1_norm, q2_norm)
            is_genuine = False
            if rel is not None:
                m0, m1, m2, m3 = rel
                m4 = -(m0 + m1 + m2 + m3)
                d = [dlog_v[q] for q in pts5]
                lhs = (m0 * d[0] + m1 * d[1] + m2 * d[2] + m3 * d[3] + m4 * d[4]) % n
                k_ok = (lhs == 0)
                assert k_ok, f'Certified P^3 4-point Q-dependence failed mod-p dlog check! {rel}'
                sig = tuple(sorted(abs(x) for x in (m0, m1, m2, m3, m4)))
                sig_s = str(sig)
                pat_counts[sig_s] = pat_counts.get(sig_s, 0) + 1
                pat_q1_max.setdefault(sig_s, []).append(q1_norm)
                if sig == (0, 1, 1, 1, 1):
                    cat_2v2 += 1
                elif sig == (0, 0, 1, 1, 2):
                    cat_2v11 += 1
                else:
                    cat_genuine += 1
                    is_genuine = True
                    if len(genuine_rels) < 5:
                        genuine_rels.append((m0, m1, m2, m3, m4))
            recs.append({
                'q1_norm': q1_norm, 'q2_norm': q2_norm, 'q_norm': q_norm,
                'log_disc': math.log2(abs(disc)), 'smn': smn,
                'dep': rel is not None, 'genuine': is_genuine, 'k_ok': k_ok,
            })

        n_tot = len(recs)
        deps = [r for r in recs if r['dep']]
        smn_s = sorted(recs, key=lambda r: r['smn'])
        cut = max(1, n_tot // 5)
        top_d = sum(1 for r in smn_s[-cut:] if r['dep'])
        bot_d = sum(1 for r in smn_s[:cut] if r['dep'])
        top_g = sum(1 for r in smn_s[-cut:] if r['genuine'])
        bot_g = sum(1 for r in smn_s[:cut:] if r['genuine'])
        mean_q1 = sum(r['q1_norm'] for r in recs) / n_tot
        mean_q2 = sum(r['q2_norm'] for r in recs) / n_tot
        mean_ld = sum(r['log_disc'] for r in recs) / n_tot
        pat_summary = {
            k: {'cnt': v, 'mean_q1_bits': round(sum(pat_q1_max[k]) / len(pat_q1_max[k]), 2)}
            for k, v in sorted(pat_counts.items(), key=lambda kv: -kv[1])
        }
        dt = time.perf_counter() - t0
        row = {
            'p': p, 'n': n, 'trials': n_tot,
            'dep_tot': len(deps), 'P_dep': round(len(deps) / n_tot, 6),
            'cat_2v2': cat_2v2, 'cat_2v11': cat_2v11, 'cat_genuine': cat_genuine,
            'P_genuine': round(cat_genuine / n_tot, 6),
            'k_ok': sum(1 for r in deps if r['k_ok']),
            'q1_exp': round(mean_q1 / math.log2(p), 3),
            'q2_exp': round(mean_q2 / math.log2(p), 3),
            'mean_log2_disc': round(mean_ld, 1),
            'MN_all_top20_bot20': f'{top_d}/{bot_d}',
            'MN_gen_top20_bot20': f'{top_g}/{bot_g}',
            'patterns': pat_summary,
            'genuine_rels': genuine_rels,
            'elapsed_sec': round(dt, 2),
        }
        results.append(row)
        print(
            f"  P^3 p={p:4d} (n={n:4d}, N={n_tot:3d}): dep={len(deps):3d} (2v2={cat_2v2:3d}, 2v11={cat_2v11:2d}, GEN={cat_genuine:3d}, P_gen={cat_genuine/n_tot:.5f}, k_ok={row['k_ok']}) | "
            f"||Q1,Q2||=p^{row['q1_exp']:.2f},p^{row['q2_exp']:.2f} (ld={mean_ld:5.1f}) | MN={top_d}/{bot_d} (gen {top_g}/{bot_g}) ({dt:.1f}s)",
            flush=True,
        )
        print(f"      patterns={pat_summary} | gen_rels={genuine_rels[:3]}", flush=True)

    out = ROOT / 'holy_grail_pgl4_quadric_xedni_results.json'
    out.write_text(json.dumps({'results': results}, indent=2))
    print(f'\nSaved {out}', flush=True)


if __name__ == '__main__':
    main()
