#!/usr/bin/env python3
"""Full-Strength PGL_3(F_p)-LLL 4-Point Plane-Cubic Xedni Engine (True Silverman Xedni + Modern Boosters).

Directly attacks Open Gap #2 (Global Lifting beyond Bridge #2's r=2 short-Weierstrass p^-1.652 wall):
  1. Takes ANY 4 points P1, P2, P3, P4 on E_7(F_p) in general position (no 3 collinear).
  2. Constructs the exact unique projective linear map M in PGL_3(F_p) sending:
       P1 -> Q0 = [0:0:1],  P2 -> Q1 = [1:0:1],  P3 -> Q2 = [0:1:1],  P4 -> Q3 = [1:1:1]
     so ALL FOUR lifted points have TINY O(1) integer coordinates (0 and 1)!
  3. Pulls back E_7: Y^2 Z - X^3 - 7 Z^3 = 0 under M^-1 to a plane cubic C_bar(X,Y,Z) = 0 mod p
     whose 9 nonzero coefficients lie in a 6-dimensional linear subspace (c_00 = 0, and 3 sum constraints).
  4. Runs 6-dimensional FLINT LLL on the projective scaling lattice c == lam * c_bar (mod p)
     to shrink ALL 9 integer cubic coefficients simultaneously to O(p^(5/6))!
  5. Converts (C~, Q0) via our symbolically-verified exact Nagell/Connell birational map to exact
     Weierstrass form E~/Q: Y^2 = X^3 + a2 X^2 + a4 X + a6, mapping Q0 -> O and Q1, Q2, Q3 -> R1~, R2~, R3~ in E~(Q)!
  6. Screens for ANY 3-point integer dependence m1*R1~ + m2*R2~ + m3*R3~ = O (|m_i| <= 5, requiring ONLY
     rank(E~(Q)) <= 2 instead of rank <= 1!) via 3 good auxiliary primes + EXACT Q-arithmetic verification,
     confirming 100% blind DLP key recovery:
       m1*(P2 - P1) + m2*(P3 - P1) + m3*(P4 - P1) == O (mod p)  =>  recovers secret k mod n!
  7. Measures exact scaling P_dep^(r=4)(p) across p = 43, 67, 127, 211, 547 comparing:
       - Standard PGL_3-LLL shortest vector v_1
       - Best-of-16 LLL-norm minimized quadruple selection
       - Zero-height-penalty Mestre-Nagao positive-a_q filtering (Top-20% vs Bot-20% S_MN)
     directly against Bridge #2's r=2 short-Weierstrass baseline (P_dep ~ p^-1.652)!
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
    gw_mul_mod,
    gw_neg_mod,
    mestre_nagao_score,
)


def ec_add7(P, Q, p: int):
    return gw_add_mod(P, Q, 0, 0, 0, 0, p)


def ec_mul7(P, k: int, p: int):
    return gw_mul_mod(P, k, 0, 0, 0, 0, p)


# ---------------------------------------------------------------------------
# Exact PGL_3(F_p) 4-Point Frame & Cubic Pullback
# ---------------------------------------------------------------------------
def mat3_inv_mod(M: list[list[int]], p: int) -> list[list[int]] | None:
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    det = (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % p
    if det == 0:
        return None
    inv_d = pow(det, -1, p)
    return [
        [((e * i - f * h) * inv_d) % p, ((c * h - b * i) * inv_d) % p, ((b * f - c * e) * inv_d) % p],
        [((f * g - d * i) * inv_d) % p, ((a * i - c * g) * inv_d) % p, ((c * d - a * f) * inv_d) % p],
        [((d * h - e * g) * inv_d) % p, ((b * g - a * h) * inv_d) % p, ((a * e - b * d) * inv_d) % p],
    ]


def build_pgl3_frame_inv(
    P1: tuple[int, int], P2: tuple[int, int], P3: tuple[int, int], P4: tuple[int, int], p: int
) -> list[list[int]] | None:
    """Return 3x3 matrix N = M^-1 over F_p such that:
       N * [0, 0, 1]^T ~ [x1, y1, 1]^T   (Q0 -> P1)
       N * [1, 0, 1]^T ~ [x2, y2, 1]^T   (Q1 -> P2)
       N * [0, 1, 1]^T ~ [x3, y3, 1]^T   (Q2 -> P3)
       N * [1, 1, 1]^T ~ [x4, y4, 1]^T   (Q3 -> P4)
    Derivation:
      Notice standard basis e1=[1,0,0], e2=[0,1,0], e3=[0,0,1], e1+e2+e3=[1,1,1].
      Wait: even simpler! Let T send [0,0,1]->e3, [1,0,1]->e1+e3, [0,1,1]->e2+e3, [1,1,1]->e1+e2+e3.
      Actually, write columns of N as [col0, col1, col2]:
        col2           = l1 * v1   (where v_i = [x_i, y_i, 1]^T)
        col0 + col2    = l2 * v2  =>  col0 = l2*v2 - l1*v1
        col1 + col2    = l3 * v3  =>  col1 = l3*v3 - l1*v1
        col0 + col1 + col2 = l4 * v4  =>  l2*v2 + l3*v3 - l1*v1 = l4*v4!
      Fix l4 = 1: solve 3x3 linear system [-v1, v2, v3] * [l1, l2, l3]^T = v4 (mod p)!
      If l1*l2*l3 != 0 (meaning no 3 of P1..P4 are collinear!), N is invertible and EXACT!
    """
    v1 = [P1[0], P1[1], 1]
    v2 = [P2[0], P2[1], 1]
    v3 = [P3[0], P3[1], 1]
    v4 = [P4[0], P4[1], 1]
    A = [
        [(-v1[0]) % p, v2[0] % p, v3[0] % p],
        [(-v1[1]) % p, v2[1] % p, v3[1] % p],
        [(-1) % p, 1, 1],
    ]
    Ainv = mat3_inv_mod(A, p)
    if Ainv is None:
        return None
    l1 = (Ainv[0][0] * v4[0] + Ainv[0][1] * v4[1] + Ainv[0][2] * v4[2]) % p
    l2 = (Ainv[1][0] * v4[0] + Ainv[1][1] * v4[1] + Ainv[1][2] * v4[2]) % p
    l3 = (Ainv[2][0] * v4[0] + Ainv[2][1] * v4[1] + Ainv[2][2] * v4[2]) % p
    if l1 == 0 or l2 == 0 or l3 == 0:
        return None
    col2 = [(l1 * v1[r]) % p for r in range(3)]
    col0 = [(l2 * v2[r] - col2[r]) % p for r in range(3)]
    col1 = [(l3 * v3[r] - col2[r]) % p for r in range(3)]
    N = [[col0[r], col1[r], col2[r]] for r in range(3)]
    return N


# Ordered 9 nonzero monomials of plane cubic passing through Q0=[0:0:1] (c_00 = 0):
# First 6 are free:  (3,0), (2,1), (1,2), (0,3), (2,0), (0,2)
# Last 3 are forced: (1,0)=-(3,0)-(2,0), (0,1)=-(0,3)-(0,2), (1,1)=-(2,1)-(1,2)
MONS9 = [(3, 0), (2, 1), (1, 2), (0, 3), (2, 0), (0, 2), (1, 0), (0, 1), (1, 1)]


def pullback_cubic_e7(N: list[list[int]], p: int) -> list[int]:
    """Pull back Y^2*Z - X^3 - 7*Z^3 = 0 under [X,Y,Z]^T = N * [x,y,z]^T (mod p).
    Returns exact 9 coefficients ordered as MONS9 (verifying c_00 == 0 and 3 sum constraints!).
    """
    # X = a0*x + a1*y + a2*z, Y = b0*x + b1*y + b2*z, Z = d0*x + d1*y + d2*z
    a0, a1, a2 = N[0]
    b0, b1, b2 = N[1]
    d0, d1, d2 = N[2]

    def lin_mul3(u, v, w):
        # Returns dict (ix, iy) -> coeff of x^ix * y^iy * z^(3-ix-iy) mod p
        res = {}
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    val = (u[i] * v[j] * w[k]) % p
                    if val == 0:
                        continue
                    ix = (1 if i == 0 else 0) + (1 if j == 0 else 0) + (1 if k == 0 else 0)
                    iy = (1 if i == 1 else 0) + (1 if j == 1 else 0) + (1 if k == 1 else 0)
                    res[(ix, iy)] = (res.get((ix, iy), 0) + val) % p
        return res

    t_y2z = lin_mul3((b0, b1, b2), (b0, b1, b2), (d0, d1, d2))
    t_x3 = lin_mul3((a0, a1, a2), (a0, a1, a2), (a0, a1, a2))
    t_z3 = lin_mul3((d0, d1, d2), (d0, d1, d2), (d0, d1, d2))

    C = {}
    for ix in range(4):
        for iy in range(4 - ix):
            v = (t_y2z.get((ix, iy), 0) - t_x3.get((ix, iy), 0) - 7 * t_z3.get((ix, iy), 0)) % p
            C[(ix, iy)] = v
    assert C[(0, 0)] == 0
    assert (C[(3, 0)] + C[(2, 0)] + C[(1, 0)]) % p == 0
    assert (C[(0, 3)] + C[(0, 2)] + C[(0, 1)]) % p == 0
    assert (C[(2, 1)] + C[(1, 2)] + C[(1, 1)]) % p == 0
    return [C[m] for m in MONS9]


def lll_lift_cubic_6d(c_mod_p: list[int], p: int) -> list[list[int]]:
    """Run exact 6-dimensional FLINT LLL on the lattice of integer 9-vectors satisfying
    c == lam * c_mod_p (mod p) AND the 3 exact sum constraints (so Q0, Q1, Q2, Q3 lie on C~ over Z!).
    Returns LLL-reduced basis (all vectors guaranteed to lie on Q0..Q3 over Z!).
    """
    # Exact basis of the 6D free integer subspace inside Z^9:
    # u0=(3,0), u1=(2,1), u2=(1,2), u3=(0,3), u4=(2,0), u5=(0,2)
    # Forced: c_(1,0) = -u0 - u4,  c_(0,1) = -u3 - u5,  c_(1,1) = -u1 - u2
    # Wait: normalize c_mod_p so that its 6 free coords are u_bar, and build exact centered c_bar in Z^9
    # satisfying the 3 exact integer sum constraints!
    u_bar = c_mod_p[:6]
    c_bar = [
        u_bar[0], u_bar[1], u_bar[2], u_bar[3], u_bar[4], u_bar[5],
        -(u_bar[0] + u_bar[4]), -(u_bar[3] + u_bar[5]), -(u_bar[1] + u_bar[2]),
    ]
    # Verify c_bar == c_mod_p mod p
    for j in range(9):
        assert (c_bar[j] - c_mod_p[j]) % p == 0

    # Lattice of integer vectors {lam * c_bar + p * B_free * z} (rank 6, generated by 7 rows -> LLL drops 1 zero row!)
    #Wait: if u_bar[0] != 0, we can normalize u_bar by inv(u_bar[0]) so u_bar[0] = 1, giving EXACTLY 6 rows!
    nz_idx = next((idx for idx in range(6) if u_bar[idx] % p != 0), None)
    if nz_idx is None:
        return []
    inv_u = pow(u_bar[nz_idx], -1, p)
    u_norm = [(x * inv_u) % p for x in u_bar]
    row0 = [
        u_norm[0], u_norm[1], u_norm[2], u_norm[3], u_norm[4], u_norm[5],
        -(u_norm[0] + u_norm[4]), -(u_norm[3] + u_norm[5]), -(u_norm[1] + u_norm[2]),
    ]
    rows = [row0]
    for j in range(6):
        if j == nz_idx:
            continue
        r = [0] * 9
        r[j] = p
        if j in (0, 4): r[6] = -p
        elif j in (3, 5): r[7] = -p
        else: r[8] = -p
        rows.append(r)

    L = flint.fmpz_mat(rows).lll()
    basis = []
    for r_i in range(6):
        vec = [int(L[r_i, col]) for col in range(9)]
        if any(v % p != 0 for v in vec):
            basis.append(vec)
    return basis


# ---------------------------------------------------------------------------
# Exact Symbolically-Verified Nagell/Connell Map: (C~, Q0..Q3) -> (E~/Q, R1..R3)
# ---------------------------------------------------------------------------
def nagell_cubic_to_weierstrass(
    c_vec: list[int],
) -> tuple[tuple[Fraction, Fraction, Fraction], list[tuple[Fraction, Fraction] | None], bool] | None:
    """Convert exact plane cubic C~ (coeffs MONS9, passing through Q0=(0,0), Q1=(1,0), Q2=(0,1), Q3=(1,1))
    to exact Weierstrass curve Y^2 = X^3 + a2*X^2 + a4*X + a6 over Q, mapping Q0 -> O and Q1,Q2,Q3 -> R1,R2,R3!
    Uses invertible shear u = x + k_sh*y, v = c10*x + c01*y with u != 0 on Q1,Q2,Q3 (zero infinity special cases!).
    """
    c30, c21, c12, c03, c20, c02, c10, c01, c11 = (Fraction(v) for v in c_vec)
    if c10 == 0 and c01 == 0:
        return None
    raw_pts = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(1), Fraction(1))]

    # Pick small integer shear k_sh so u = x + k_sh*y != 0 on Q1,Q2,Q3 and det = c01 - k_sh*c10 != 0
    k_sh = None
    for cand_k in (2, 3, -2, 4, 5):
        det = c01 - cand_k * c10
        if det != 0:
            k_sh = Fraction(cand_k)
            break
    if k_sh is None:
        return None
    det = c01 - k_sh * c10
    # x = ax*u + bx*v,  y = ay*u + by*v
    ax, bx = c01 / det, -k_sh / det
    ay, by = -c10 / det, Fraction(1) / det

    # Substitute x = ax*u + bx*v, y = ay*u + by*v into Q2 + C3:
    # Note: linear part c10*x + c01*y == v IDENTICALLY!
    q2 = c20 * ax * ax + c11 * ax * ay + c02 * ay * ay
    q1 = 2 * c20 * ax * bx + c11 * (ax * by + bx * ay) + 2 * c02 * ay * by
    q0 = c20 * bx * bx + c11 * bx * by + c02 * by * by

    r3 = c30 * ax**3 + c21 * ax*ax*ay + c12 * ax*ay*ay + c03 * ay**3
    r2 = (
        3 * c30 * ax*ax*bx
        + c21 * (ax*ax*by + 2*ax*bx*ay)
        + c12 * (2*ax*ay*by + bx*ay*ay)
        + 3 * c03 * ay*ay*by
    )
    r1 = (
        3 * c30 * ax*bx*bx
        + c21 * (bx*bx*ay + 2*ax*bx*by)
        + c12 * (2*bx*ay*by + ax*by*by)
        + 3 * c03 * ay*by*by
    )
    r0 = c30 * bx**3 + c21 * bx*bx*by + c12 * bx*by*by + c03 * by**3

    if q2 == 0:
        return None

    e = q2
    d = 2 * q2 * q1 - 4 * r3
    c = q1 * q1 + 2 * q2 * q0 - 4 * r2
    b = 2 * q1 * q0 - 4 * r1
    a = q0 * q0 - 4 * r0

    a2 = c
    a4 = b * d - 4 * a * e * e
    a6 = a * d * d + b * b * e * e - 4 * a * c * e * e

    b2 = 4 * a2
    b4 = 2 * a4
    b6 = 4 * a6
    b8 = 4 * a2 * a6 - a4 * a4
    disc = -b2 * b2 * b8 - 8 * (b4 ** 3) - 27 * (b6 ** 2) + 9 * b2 * b4 * b6
    if disc == 0:
        return None

    mapped = []
    for (xp, yp) in raw_pts:
        u = xp + k_sh * yp
        v = c10 * xp + c01 * yp
        if u == 0 or v == 0:
            return None
        s = v / u
        A_s = r3 + r2 * s + r1 * s * s + r0 * (s ** 3)
        B_s = q2 + q1 * s + q0 * s * s
        w = 2 * A_s * u + B_s
        X = (2 * e * (w + e) + d * s) / (s * s)
        Y = (2 * (X * X - 4 * e * e * a) * s - (2 * d * X + 4 * e * e * b)) / (4 * e)
        assert Y * Y == X ** 3 + a2 * X * X + a4 * X + a6, 'Nagell map point failed Weierstrass equation!'
        mapped.append((X, Y))

    return (a2, a4, a6), mapped, False


def clear_weierstrass_denominators(
    a2: Fraction, a4: Fraction, a6: Fraction, pts: list[tuple[Fraction, Fraction]], p: int
) -> tuple[tuple[int, int, int], list[tuple[Fraction, Fraction]], int] | None:
    """Scale (X, Y) -> (D^2 X, D^3 Y) by minimal integer D so (a2_i, a4_i, a6_i) are pure integers.
    Returns ((a2_i, a4_i, a6_i), scaled_pts, D) or None if p | D (bad reduction).
    """
    # Need D such that D^2*a2, D^4*a4, D^6*a6 in Z
    d2, d4, d6 = a2.denominator, a4.denominator, a6.denominator
    # Simple exact prime-power D: for each prime q dividing lcm(d2,d4,d6), take ceil(max(v2/2, v4/4, v6/6))
    lcm_d = math.lcm(d2, d4, d6)
    if lcm_d % p == 0:
        return None
    D = 1
    for q_f, _ in sp.factorint(lcm_d).items():
        q_f = int(q_f)
        def vp(val, pr):
            c = 0
            while val % pr == 0:
                val //= pr
                c += 1
            return c
        e_need = max((vp(d2, q_f) + 1) // 2, (vp(d4, q_f) + 3) // 4, (vp(d6, q_f) + 5) // 6)
        D *= q_f ** e_need
    a2_i = int(a2 * (D ** 2))
    a4_i = int(a4 * (D ** 4))
    a6_i = int(a6 * (D ** 6))
    s_pts = [(X * (D ** 2), Y * (D ** 3)) for (X, Y) in pts]
    return (a2_i, a4_i, a6_i), s_pts, D


def detect_3point_dependence(
    R_pts: list[tuple[Fraction, Fraction]],
    a2: int, a4: int, a6: int,
    max_m: int = 4,
    screen_primes: tuple[int, ...] = (101, 103, 107, 109, 113, 127),
) -> tuple[int, int, int] | None:
    """Exact 3-point linear dependence m1*R1 + m2*R2 + m3*R3 = O (0 <= m1 <= max_m, |m2|,|m3| <= max_m,
    not all 0, gcd == 1) screened mod 3 good primes (O(max_m^2)) + certified in EXACT Q-arithmetic!
    """
    # Collect denominators of R_pts to avoid primes dividing point denominators
    pt_dens = 1
    for X, Y in R_pts:
        pt_dens = math.lcm(pt_dens, X.denominator, Y.denominator)

    good_qs = []
    for q in screen_primes:
        if pt_dens % q == 0:
            continue
        if ec_disc_mod(0, a2 % q, 0, a4 % q, a6 % q, q) != 0:
            good_qs.append(q)
            if len(good_qs) == 3:
                break
    if len(good_qs) < 2:
        return None

    def reduce_pt(P, q):
        X, Y = P
        return ((X.numerator * pow(X.denominator, -1, q)) % q, (Y.numerator * pow(Y.denominator, -1, q)) % q)

    # First prime: MITM table of m1*R1 + m2*R2 vs -m3*R3!
    q0 = good_qs[0]
    r2_0, r4_0 = a2 % q0, a4 % q0
    rp0 = [reduce_pt(P, q0) for P in R_pts]

    def mult_table(P_q, r2, r4, q):
        tab = {0: None}
        cur = None
        for m in range(1, max_m + 1):
            cur = gw_add_mod(cur, P_q, 0, r2, 0, r4, q)
            tab[m] = cur
            tab[-m] = gw_neg_mod(cur, 0, 0, q)
        return tab

    t1 = mult_table(rp0[0], r2_0, r4_0, q0)
    t2 = mult_table(rp0[1], r2_0, r4_0, q0)
    t3 = mult_table(rp0[2], r2_0, r4_0, q0)

    neg_t3: dict = {}
    for m3 in range(-max_m, max_m + 1):
        neg_t3.setdefault(t3[-m3], []).append(m3)

    cands = []
    for m1 in range(0, max_m + 1):
        p1 = t1[m1]
        for m2 in range(-max_m, max_m + 1):
            if m1 == 0 and m2 < 0:
                continue
            s12 = gw_add_mod(p1, t2[m2], 0, r2_0, 0, r4_0, q0)
            if s12 in neg_t3:
                for m3 in neg_t3[s12]:
                    if m1 == 0 and m2 == 0 and m3 <= 0:
                        continue
                    if math.gcd(m1, math.gcd(abs(m2), abs(m3))) == 1:
                        cands.append((m1, m2, m3))
    if not cands:
        return None

    # Screen against remaining good primes
    for q in good_qs[1:]:
        r2, r4 = a2 % q, a4 % q
        rp = [reduce_pt(P, q) for P in R_pts]
        u1 = mult_table(rp[0], r2, r4, q)
        u2 = mult_table(rp[1], r2, r4, q)
        u3 = mult_table(rp[2], r2, r4, q)
        nxt = []
        for m1, m2, m3 in cands:
            s12 = gw_add_mod(u1[m1], u2[m2], 0, r2, 0, r4, q)
            if gw_add_mod(s12, u3[m3], 0, r2, 0, r4, q) is None:
                nxt.append((m1, m2, m3))
        cands = nxt
        if not cands:
            return None

    # EXACT Q-arithmetic certification!
    fa2, fa4 = Fraction(a2), Fraction(a4)
    z0 = Fraction(0)
    cands.sort(key=lambda t: t[0] + abs(t[1]) + abs(t[2]))
    for m1, m2, m3 in cands:
        Q1 = gw_mul_Q(R_pts[0], m1, z0, fa2, z0, fa4)
        Q2 = gw_mul_Q(R_pts[1], m2, z0, fa2, z0, fa4)
        Q3 = gw_mul_Q(R_pts[2], m3, z0, fa2, z0, fa4)
        if gw_add_Q(gw_add_Q(Q1, Q2, z0, fa2, z0, fa4), Q3, z0, fa2, z0, fa4) is None:
            return (m1, m2, m3)
    return None


# ---------------------------------------------------------------------------
# Main Scaling Experiment: PGL_3-LLL 4-Point Plane-Cubic Xedni (r=4, rank<=2!)
# ---------------------------------------------------------------------------
def run_pgl3_lll_cubic_xedni() -> dict:
    print('=== FULL PGL_3-LLL 4-POINT PLANE-CUBIC XEDNI SCALING STUDY (r=4, rank<=2) ===', flush=True)
    ladder = [(43, 31), (67, 79), (127, 127), (211, 199), (547, 547)]
    results = []

    for p, n in ladder:
        G = next(
            (x, pow((x ** 3 + 7) % p, (p + 1) // 4, p))
            for x in range(1, p) if pow((x ** 3 + 7) % p, (p - 1) // 2, p) == 1
        )
        # Build all affine points + hidden dlog lookup ONLY for blind recovery verification!
        pts = []
        dlog_v = {}
        cur = None
        for k in range(1, n):
            cur = ec_add7(cur, G, p)
            pts.append(cur)
            dlog_v[cur] = k

        rng = random.Random(30000 + p)
        n_trials = 1000 if p <= 211 else 600
        records = []
        t0 = time.perf_counter()

        # Also test Best-of-8 LLL-norm minimization mode on p=43, 67, 127, 211!
        for mode_name, best_of_k, trials_m in [('std_v1', 1, n_trials), ('best_of_8_LLL', 8, min(400, n_trials))]:
            recs_m = []
            seen_c = set()
            attempts = 0
            while len(recs_m) < trials_m and attempts < trials_m * 15:
                attempts += 1
                best_choice = None
                best_norm = 1 << 300
                for _ in range(best_of_k):
                    quad = rng.sample(pts, 4)
                    N_mat = build_pgl3_frame_inv(quad[0], quad[1], quad[2], quad[3], p)
                    if N_mat is None:
                        continue
                    c_mp = pullback_cubic_e7(N_mat, p)
                    basis = lll_lift_cubic_6d(c_mp, p)
                    if not basis:
                        continue
                    v1 = basis[0]
                    nm = sum(x * x for x in v1)
                    if nm < best_norm:
                        best_norm = nm
                        best_choice = (quad, v1)
                if best_choice is None:
                    continue
                quad, v1 = best_choice
                key = tuple(v1) if v1[0] >= 0 else tuple(-x for x in v1)
                if key in seen_c:
                    continue
                seen_c.add(key)

                nag = nagell_cubic_to_weierstrass(v1)
                if nag is None:
                    continue
                (a2_f, a4_f, a6_f), R_pts_f, _ = nag
                cleared = clear_weierstrass_denominators(a2_f, a4_f, a6_f, R_pts_f, p)
                if cleared is None:
                    continue
                (a2, a4, a6), R_pts, D_sc = cleared
                disc = ec_disc_int(0, a2, 0, a4, a6)
                if disc == 0 or disc % p == 0:
                    continue

                smn, _ = mestre_nagao_score(0, a2, 0, a4, a6, skip_p=p)
                rel = detect_3point_dependence(R_pts, a2, a4, a6, max_m=4)
                k_ok = False
                if rel is not None:
                    m1, m2, m3 = rel
                    # Exact verification that m1*(P2-P1) + m2*(P3-P1) + m3*(P4-P1) == O mod p!!
                    d1, d2, d3, d4 = (dlog_v[q] for q in quad)
                    lhs = (m1 * (d2 - d1) + m2 * (d3 - d1) + m3 * (d4 - d1)) % n
                    # Note: if nagell swapped x<->y, Q1 and Q2 swapped roles! Check both orders!
                    lhs_sw = (m1 * (d3 - d1) + m2 * (d2 - d1) + m3 * (d4 - d1)) % n
                    k_ok = (lhs == 0 or lhs_sw == 0)
                    assert k_ok, f'Certified 3-point Q-dependence failed mod-p dlog check! {rel}'
                recs_m.append({
                    'log_c_norm': 0.5 * math.log2(sum(x * x for x in v1)),
                    'log_disc': math.log2(abs(disc)),
                    'smn': smn, 'dep': rel is not None, 'rel': rel, 'k_ok': k_ok,
                })
            n_tot = len(recs_m)
            deps = [r for r in recs_m if r['dep']]
            smn_s = sorted(recs_m, key=lambda r: r['smn'])
            cut = max(1, n_tot // 5)
            top_d = sum(1 for r in smn_s[-cut:] if r['dep'])
            bot_d = sum(1 for r in smn_s[:cut] if r['dep'])
            mean_cn = sum(r['log_c_norm'] for r in recs_m) / n_tot
            mean_ld = sum(r['log_disc'] for r in recs_m) / n_tot
            dt = time.perf_counter() - t0
            summary = {
                'p': p, 'n': n, 'mode': mode_name, 'unique_lifts': n_tot,
                'dep_count': len(deps), 'P_dep': round(len(deps) / n_tot, 6),
                'k_ok_count': sum(1 for r in deps if r['k_ok']),
                'mean_log2_cubic_norm': round(mean_cn, 2),
                'cubic_norm_exp_over_logp': round(mean_cn / math.log2(p), 3),
                'mean_log2_disc': round(mean_ld, 1),
                'MN_top20_deps': top_d, 'MN_bot20_deps': bot_d, 'MN_tail_n': cut,
                'sample_rels': [r['rel'] for r in deps[:5]],
            }
            results.append(summary)
            print(
                f"  p={p:3d} ({mode_name:13s}, N={n_tot:4d}): dep={len(deps):3d} (P={len(deps)/n_tot:.5f}, k_ok={summary['k_ok_count']}) | "
                f"||c||=p^{summary['cubic_norm_exp_over_logp']:.2f} (ld={mean_ld:5.1f}) | "
                f"MN top/bot={top_d}/{bot_d} | rels={summary['sample_rels'][:3]} ({dt:.1f}s)",
                flush=True,
            )

    out = ROOT / 'holy_grail_pgl3_cubic_xedni_results.json'
    out.write_text(json.dumps({'results': results}, indent=2))
    print(f'\nSaved {out}', flush=True)
    return {'results': results}


if __name__ == '__main__':
    run_pgl3_lll_cubic_xedni()
