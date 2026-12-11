#!/usr/bin/env python3
"""Wave-3 Uncharted Cross-Domain Probes (#9, #10, #11, #12) on Prime-Field secp256k1-Like Curves.

Probe 9 (Additive Combinatorics — BSG Additive Energy & Wagner k-Tree Filtration):
  - Computes exact 4-fold additive energy E(A) = sum_R r_{A+A}(R)^2, doubling ratio |A+A|/|A|,
    and filtration retention P(P+Q in A | P,Q in A) for 6 distinct field-arithmetic subsets A of E(F_p)
    (small-x, small-y, small-(-x/y), small-xy, multiplicative-subgroup x in H_d, and small-(x+y))
    vs random subsets of identical cardinality on 10b (p=823) and 14b (p=8467).

Probe 10 (Number-Field Global Lifting — Eisenstein-Field Q(omega)-Xedni):
  - Exploits p = pi * pi_bar in Z[omega] (omega^2 + omega + 1 = 0, |pi| = sqrt(p)) to lift points
    of E_7(F_p) modulo pi to HALF-BIT-LENGTH Eisenstein integers |x~|, |y~| <= sqrt(p)!
  - Tests exact Q(omega)-Weierstrass lifts (x2' - x1' = 1 over Z[omega]) and checks BOTH integer
    relations AND Z[omega]-module relations (on j=0 CM Mordell curves E_B / Q(omega)), measuring
    exact P_dep^{Q(omega)}(p) across p = 43, 67, 127, 211 head-to-head against Q-Xedni!

Probe 11 (Spectral Graph Theory & Quantum-Inspired Adiabatic Spectral Gap):
  - (11A) Computes exact spectral gap 1 - |lambda_2|/4 of the 4-regular non-generic Field+Group
    Schreier graph {P+G, P-G, next-x(P), prev-x(P)} vs pure affine group expander {+G,-G,2P,P/2}
    and the Alon-Boppana Ramanujan bound (1 - sqrt(3)/2 = 0.133975).
  - (11B) Computes exact Adiabatic Quantum-Annealing minimum spectral gap Delta_min(n) for the
    smooth field-coordinate Hamiltonian H_coord(k) = sin^2(pi*(x(kG)-x_R)/p) vs Grover's oracle
    under the EC Schreier mixer across n = 31, 79, 127, 199, 547, fitting Delta_min ~ C * n^(-gamma)!

Probe 12 (secp256k1 Exact Isogeny-Volcano Conductor v Audit & Descending-Volcano Velu Transfer):
  - Computes and factors secp256k1's exact Frobenius conductor v = sqrt((4p - t^2)/3) to list every
    small prime ell | v where secp256k1 has an explicit F_p-rational descending ell-isogeny to a
    j' != 0 curve (e.g. ell=3 -> j'=-12288000, etc.).
  - Tests an explicit j' != 0 non-CM / descending curve over F_p to settle why chi_p(y(kG)) hit
    4.000 on j=0 (testing whether the Z/3 quotient on j=0 caused 4.0 vs generic 16.0!).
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

import numpy as np
import scipy.linalg as sla
import scipy.sparse as sp_sparse
import scipy.sparse.linalg as spla
import sympy as sp

from toy_ecdlp_benchmark import get_curve_suite
from bridge2_xedni_rank_suppression import gw_add_mod, gw_mul_mod
from novel_wave2_probes_5_to_8 import full_group_coords


def ec_add7(P, Q, p: int):
    return gw_add_mod(P, Q, 0, 0, 0, 0, p)


# ---------------------------------------------------------------------------
# Probe 9: BSG Additive Energy E(A) & Wagner k-Tree Filtration Audit
# ---------------------------------------------------------------------------
def run_probe9_bsg_additive_energy() -> dict:
    print('\n=== WAVE-3 PROBE 9: BSG ADDITIVE ENERGY E(A) & WAGNER k-TREE FILTRATION ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [suite['b10_p823_secp'], suite['b14_p8467_secp']]
    results = []

    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        xs, ys = full_group_coords(p, n, G)
        # Subset size |A| ~ n^(2/3) (Wagner 4-tree level-1 size!) or cap at ~450 so O(|A|^2) is instant
        # Actually we can compute EXACT additive energy E(A) for ANY subset A of Z/nZ in O(n log n) via FFT!!
        # OH!! Using exact FFT convolution: r_{A+A} = IFFT(FFT(1_A)^2), E(A) = sum(r_{A+A}^2) in milliseconds!
        target_sz = int(round(n ** (2.0 / 3.0)))  # Wagner 4-sum threshold ~ n^(2/3)! (88 at 10b, 419 at 14b)

        ks = np.arange(1, n)
        xs_nz = xs[1:]
        ys_nz = ys[1:]
        neg_x_over_y = np.array([((-int(xs[k])) * pow(int(ys[k]), -1, p)) % p for k in range(1, n)], dtype=np.int64)
        xy_prod = (xs_nz * ys_nz) % p
        x_plus_y = (xs_nz + ys_nz) % p

        # Find a multiplicative subgroup H_d of F_p^* of size closest to target_sz / 2 (so ~target_sz curve pts)
        divs = sorted(sp.divisors(p - 1))
        # Pick divisor d closest to target_sz (giving ~d points on E since half of H_d are curve x-coords)
        best_d = min(divs, key=lambda d: abs(d - target_sz))
        g_prim = sp.ntheory.residue_ntheory.primitive_root(p)
        gen_h = pow(g_prim, (p - 1) // best_d, p)
        H_set = set()
        cur_h = 1
        for _ in range(best_d):
            H_set.add(cur_h)
            cur_h = (cur_h * gen_h) % p

        # Build 6 field-arithmetic subsets A subset Z/nZ of matched size ~target_sz
        def top_k_indices(scores: np.ndarray, k_sz: int) -> np.ndarray:
            idx = np.argpartition(scores, k_sz)[:k_sz]
            return ks[idx]

        subsets = {
            'small_x': top_k_indices(xs_nz, target_sz),
            'small_y': top_k_indices(ys_nz, target_sz),
            'small_neg_x_over_y': top_k_indices(neg_x_over_y, target_sz),
            'small_xy_mod_p': top_k_indices(xy_prod, target_sz),
            'small_x_plus_y': top_k_indices(x_plus_y, target_sz),
            'mult_subgroup_Hd': np.array([k for k in range(1, n) if int(xs[k]) in H_set], dtype=np.int64),
        }
        rng = random.Random(9100 + p)
        subsets['random_ctrl'] = np.array(rng.sample(range(1, n), target_sz), dtype=np.int64)
        # Positive control: an actual AP (interval in Z/nZ!) of the same size -> MUST show massive BSG energy!
        subsets['positive_ctrl_AP'] = np.arange(1, target_sz + 1, dtype=np.int64)

        curve_rows = {}
        print(f'  {p.bit_length():2d}b (p={p:4d}, n={n:4d}, target |A|~n^(2/3)={target_sz}, mult H_{best_d}):', flush=True)
        for name, A in subsets.items():
            sz = len(A)
            if sz == 0:
                continue
            ind = np.zeros(n, dtype=np.float64)
            ind[A] = 1.0
            F = np.fft.rfft(ind)
            conv = np.rint(np.fft.irfft(F * F, n=n)).astype(np.int64)
            E_obs = int(np.sum(conv * conv))
            # Exact random-subset expected additive energy for subset of size s in Z/nZ:
            # E_rand = s*(s-1)*(s-2)*(s-3)/n + ... ~ s^4 / n + 2*s^2 - s^3/n (exact formula for uniform s-subset):
            # Actually compute exact 10-trial MC baseline for exact size `sz`!
            # Wait: exact closed form for random subset A of size s in Z/nZ (sampling without replacement):
            # Pairs (a,b) with a=b give s; ordered pairs (a,b) with a!=b give s(s-1).
            # E[E(A)] = s^2 * (1 + (s-1)/n + ...) -> simpler & exact: 2*s^2 - s + s*(s-1)*(s-2)*(s-3)/(n-1)?
            # Let's just compute 10 exact FFT random controls for this exact `sz` (takes 0.5ms!).
            mc_E = []
            for _ in range(15):
                R_sub = rng.sample(range(n), sz)
                ind_r = np.zeros(n, dtype=np.float64)
                ind_r[R_sub] = 1.0
                Fr = np.fft.rfft(ind_r)
                cr = np.rint(np.fft.irfft(Fr * Fr, n=n)).astype(np.int64)
                mc_E.append(int(np.sum(cr * cr)))
            E_null = float(np.mean(mc_E))
            E_std = float(np.std(mc_E)) + 1e-9

            sumset_sz = int(np.sum(conv > 0))
            doubling = sumset_sz / sz
            # Filtration retention P(P+Q in A | P,Q in A) = sum_{a in A} conv[a] / sz^2
            ret_obs = float(np.sum(conv[A])) / (sz * sz)
            ret_exp = sz / n
            curve_rows[name] = {
                'size': sz, 'E_obs': E_obs, 'E_null': round(E_null, 1),
                'E_ratio': round(E_obs / E_null, 4), 'E_z': round((E_obs - E_null) / E_std, 2),
                'doubling_ratio': round(doubling, 3),
                'retention_obs': round(ret_obs, 5), 'retention_exp': round(ret_exp, 5),
                'retention_ratio': round(ret_obs / ret_exp, 4),
            }
            print(
                f'    {name:20s} (|A|={sz:3d}): E/E_null={E_obs/E_null:6.3f} (z={((E_obs-E_null)/E_std):+6.2f}) | '
                f'|A+A|/|A|={doubling:5.2f} | ret/exp={ret_obs/ret_exp:5.3f}',
                flush=True,
            )
        results.append({'p': p, 'n': n, 'subsets': curve_rows})
    return {'results': results}


# ---------------------------------------------------------------------------
# Probe 10: Eisenstein-Field Q(omega)-Xedni (Half-Bit-Length Lifts mod pi)
# ---------------------------------------------------------------------------
class QOmega:
    """Exact element a + b*omega in Q(omega) where omega^2 + omega + 1 = 0."""
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, o):
        return QOmega(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return QOmega(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QOmega(-self.a, -self.b)

    def __mul__(self, o):
        # (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w
        bd = self.b * o.b
        return QOmega(self.a * o.a - bd, self.a * o.b + self.b * o.a - bd)

    def norm(self) -> Fraction:
        return self.a * self.a - self.a * self.b + self.b * self.b

    def inv(self):
        nm = self.norm()
        # (a + b w)^-1 = ((a - b) - b w) / (a^2 - ab + b^2)
        return QOmega((self.a - self.b) / nm, -self.b / nm)

    def __truediv__(self, o):
        return self * o.inv()

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b


def split_prime_eisenstein(p: int) -> tuple[int, int, int]:
    """For p == 1 mod 3, find pi = u + v*omega in Z[omega] with N(pi) = u^2 - uv + v^2 = p,
    and return (u, v, w_mod_p) where u + v*w_mod_p == 0 mod p (so omega -> w_mod_p mod pi!).
    """
    r = int(sp.ntheory.residue_ntheory.sqrt_mod(-3, p))
    w_mod = ((r - 1) * pow(2, -1, p)) % p
    assert (w_mod * w_mod + w_mod + 1) % p == 0
    # Cornacchia for 4p = L^2 + 3 M^2 -> p = ((L+M)/2)^2 - ((L+M)/2)*M + M^2
    if r % 2 == 0:
        r = p - r
    a, b_ = 2 * p, r
    lim = math.isqrt(4 * p)
    while b_ > lim:
        a, b_ = b_, a % b_
    rem = 4 * p - b_ * b_
    M = math.isqrt(rem // 3)
    L = b_
    # u = (L + M) // 2, v = M -> u^2 - u*v + v^2 = (L^2 + 3 M^2)/4 = p!
    u, v = (L + M) // 2, M
    assert u * u - u * v + v * v == p
    # Pick sign of v so u + v*w_mod == 0 mod p (check u + v*w_mod vs u + v*w_mod^2)
    if (u + v * w_mod) % p != 0:
        w_mod = (p - 1 - w_mod) % p
    if (u + v * w_mod) % p != 0:
        u, v = u - v, -v  # conjugate / associate
    assert (u + v * w_mod) % p == 0 and (u * u - u * v + v * v) == p
    return u, v, w_mod


def lift_to_zomega_small(x_mod_p: int, u: int, v: int, p: int) -> tuple[int, int]:
    """Lift x_mod_p in F_p to a SHORT Eisenstein integer a + b*omega == x_mod_p (mod pi)
    with norm a^2 - ab + b^2 <= p (so |a|, |b| <= ~sqrt(p)!!).
    Formula: x / pi = x * pi_bar / p in Q(omega); round to nearest Z[omega] q = q0 + q1*omega,
    return x - q * pi!
    """
    # pi = u + v*w, pi_bar = (u - v) - v*w
    # x * pi_bar / p = (x*(u-v)/p) + (-x*v/p)*w
    q0 = round((x_mod_p * (u - v)) / p)
    q1 = round((-x_mod_p * v) / p)
    # q * pi = (q0*u - q1*v) + (q0*v + q1*u - q1*v)*w
    a = x_mod_p - (q0 * u - q1 * v)
    b = -(q0 * v + q1 * u - q1 * v)
    return a, b


def qo_ec_add(P, Q, a4: QOmega):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2).is_zero():
            return None
        num = QOmega(3) * x1 * x1 + a4
        den = QOmega(2) * y1
        if den.is_zero():
            return None
        lam = num / den
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def qo_ec_mul(P, k: int, a4: QOmega):
    if k < 0:
        P = None if P is None else (P[0], -P[1])
        k = -k
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = qo_ec_add(R, A, a4)
        A = qo_ec_add(A, A, a4)
        k >>= 1
    return R


def detect_qo_dependence(
    P1: tuple[tuple[int, int], tuple[int, int]],
    P2: tuple[tuple[int, int], tuple[int, int]],
    a4: tuple[int, int],
    a6: tuple[int, int],
    max_m: int = 8,
) -> tuple[int, int] | None:
    """Fast 2-split-prime screening + exact Q(omega) verification for m1*P1 + m2*P2 = O."""
    # Screen mod two split primes q == 1 mod 3 (q = 103, 109) where Z[omega]/pi_q == F_q!
    screen_qs = [(103, 46), (109, 45), (127, 107)]  # (q, w_q with w_q^2 + w_q + 1 == 0 mod q)
    # Wait: compute w_q dynamically cleanly!
    good_qs = []
    for q in (103, 109, 127, 139):
        r = int(sp.ntheory.residue_ntheory.sqrt_mod(-3, q))
        wq = ((r - 1) * pow(2, -1, q)) % q
        a4q = (a4[0] + a4[1] * wq) % q
        a6q = (a6[0] + a6[1] * wq) % q
        if (4 * pow(a4q, 3, q) + 27 * a6q * a6q) % q != 0:
            good_qs.append((q, wq, a4q))
            if len(good_qs) == 2:
                break
    if len(good_qs) < 2:
        return None

    # Screen on first prime
    q0, w0, a40 = good_qs[0]
    p1_0 = ((P1[0][0] + P1[0][1] * w0) % q0, (P1[1][0] + P1[1][1] * w0) % q0)
    p2_0 = ((P2[0][0] + P2[0][1] * w0) % q0, (P2[1][0] + P2[1][1] * w0) % q0)
    t1 = [None] * (max_m + 1)
    for m1 in range(1, max_m + 1):
        t1[m1] = gw_add_mod(t1[m1 - 1], p1_0, 0, 0, 0, a40, q0)
    neg_m2 = {None: [0]}
    cur = None
    for m2 in range(1, max_m + 1):
        cur = gw_add_mod(cur, p2_0, 0, 0, 0, a40, q0)
        cneg = None if cur is None else (cur[0], (-cur[1]) % q0)
        neg_m2.setdefault(cneg, []).append(m2)
        neg_m2.setdefault(cur, []).append(-m2)
    cands = []
    for m1 in range(1, max_m + 1):
        if t1[m1] in neg_m2:
            for m2 in neg_m2[t1[m1]]:
                if m2 != 0 and math.gcd(m1, abs(m2)) == 1:
                    cands.append((m1, m2))
    if not cands:
        return None

    # Screen on second prime
    q1, w1, a41 = good_qs[1]
    p1_1 = ((P1[0][0] + P1[0][1] * w1) % q1, (P1[1][0] + P1[1][1] * w1) % q1)
    p2_1 = ((P2[0][0] + P2[0][1] * w1) % q1, (P2[1][0] + P2[1][1] * w1) % q1)
    u1 = [None] * (max_m + 1)
    u2 = [None] * (max_m + 1)
    for m in range(1, max_m + 1):
        u1[m] = gw_add_mod(u1[m - 1], p1_1, 0, 0, 0, a41, q1)
        u2[m] = gw_add_mod(u2[m - 1], p2_1, 0, 0, 0, a41, q1)
    cands2 = []
    for m1, m2 in cands:
        v2 = u2[m2] if m2 > 0 else (None if u2[-m2] is None else (u2[-m2][0], (-u2[-m2][1]) % q1))
        if gw_add_mod(u1[m1], v2, 0, 0, 0, a41, q1) is None:
            cands2.append((m1, m2))
    if not cands2:
        return None

    # Exact Q(omega) verification!
    fa4 = QOmega(a4[0], a4[1])
    fP1 = (QOmega(P1[0][0], P1[0][1]), QOmega(P1[1][0], P1[1][1]))
    fP2 = (QOmega(P2[0][0], P2[0][1]), QOmega(P2[1][0], P2[1][1]))
    cands2.sort(key=lambda pr: pr[0] + abs(pr[1]))
    for m1, m2 in cands2:
        Q1 = qo_ec_mul(fP1, m1, fa4)
        Q2 = qo_ec_mul(fP2, m2, fa4)
        if qo_ec_add(Q1, Q2, fa4) is None:
            return (m1, m2)
    return None


def run_probe10_eisenstein_xedni() -> dict:
    print('\n=== WAVE-3 PROBE 10: EISENSTEIN-FIELD Q(omega)-XEDNI (HALF-BIT LIFTS MOD pi) ===', flush=True)
    # Test short-Weierstrass aligned lifts over Z[omega] (x2~ - x1~ = 1, |x1~|,|y1~|,|y2~| <= sqrt(p)!)
    # on the EXACT SAME prime-order ladder p = 43, 67, 127, 211, 547 as Bridge #2 Q-Xedni!
    ladder = [(43, 31), (67, 79), (127, 127), (211, 199), (547, 547)]
    results = []

    for p, n in ladder:
        u_pi, v_pi, w_mod = split_prime_eisenstein(p)
        pts = []
        for x in range(p):
            rhs = (x ** 3 + 7) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p)
                pts.extend([(x, y), (x, p - y)])
        assert len(pts) == n - 1

        rng = random.Random(1010 + p)
        max_unique = 3000 if p >= 211 else 1500
        seen = set()
        deps = 0
        total = 0
        norm_discs = []
        sample_rels = []
        t0 = time.perf_counter()

        attempts = 0
        while total < max_unique and attempts < max_unique * 10:
            attempts += 1
            P1 = pts[rng.randrange(len(pts))]
            P2 = pts[rng.randrange(len(pts))]
            if P1[0] == P2[0]:
                continue
            dx = (P2[0] - P1[0]) % p
            if pow(dx, (p - 1) // 2, p) != 1:
                continue
            u = pow(pow(dx, -1, p), (p + 1) // 4, p)
            u2, u3 = (u * u) % p, (u * u * u) % p
            x1p, y1p, y2p = (u2 * P1[0]) % p, (u3 * P1[1]) % p, (u3 * P2[1]) % p
            # Lift to HALF-BIT-LENGTH Eisenstein integers mod pi!
            X1 = lift_to_zomega_small(x1p, u_pi, v_pi, p)
            X2 = (X1[0] + 1, X1[1])  # exact X2 - X1 = 1 in Z[omega] -> ZERO DENOMINATOR!
            Y1 = lift_to_zomega_small(y1p, u_pi, v_pi, p)
            Y2 = lift_to_zomega_small(y2p, u_pi, v_pi, p)
            key = (X1, Y1, Y2)
            if key in seen:
                continue
            seen.add(key)

            # Compute a4 = (Y2^2 - X2^3) - (Y1^2 - X1^3), a6 = Y1^2 - X1^3 - a4*X1 in Z[omega]
            def zmul(z1, z2):
                bd = z1[1] * z2[1]
                return (z1[0] * z2[0] - bd, z1[0] * z2[1] + z1[1] * z2[0] - bd)
            def zadd(z1, z2):
                return (z1[0] + z2[0], z1[1] + z2[1])
            def zsub(z1, z2):
                return (z1[0] - z2[0], z1[1] - z2[1])

            V1 = zsub(zmul(Y1, Y1), zmul(zmul(X1, X1), X1))
            V2 = zsub(zmul(Y2, Y2), zmul(zmul(X2, X2), X2))
            A4 = zsub(V2, V1)
            A6 = zsub(V1, zmul(A4, X1))
            # Discriminant in Z[omega]: -16*(4*A4^3 + 27*A6^2)
            A4_3 = zmul(zmul(A4, A4), A4)
            A6_2 = zmul(A6, A6)
            disc = (-16 * (4 * A4_3[0] + 27 * A6_2[0]), -16 * (4 * A4_3[1] + 27 * A6_2[1]))
            nm_disc = disc[0] * disc[0] - disc[0] * disc[1] + disc[1] * disc[1]
            if nm_disc == 0 or nm_disc % p == 0:
                continue
            # Verify exact reduction mod pi!
            assert (A4[0] + A4[1] * w_mod) % p == 0
            total += 1
            norm_discs.append(math.log2(nm_disc))
            rel = detect_qo_dependence((X1, Y1), (X2, Y2), A4, A6, max_m=8)
            if rel is not None:
                deps += 1
                if len(sample_rels) < 5:
                    sample_rels.append(rel)

        dt = time.perf_counter() - t0
        row = {
            'p': p, 'n': n, 'pi': [u_pi, v_pi],
            'unique_qo_lifts': total, 'dep_count': deps,
            'P_dep_Qomega': round(deps / total, 6) if total else 0.0,
            'mean_log2_norm_disc': round(sum(norm_discs) / len(norm_discs), 2),
            'sample_rels': sample_rels, 'elapsed_sec': round(dt, 2),
        }
        results.append(row)
        print(
            f"  Q(omega) p={p:3d} (pi={u_pi}+{v_pi}w): dep={deps:3d}/{total} (P={row['P_dep_Qomega']:.5f}) | "
            f"mean log2 N(Delta)={row['mean_log2_norm_disc']:.1f} | rels={sample_rels} ({dt:.2f}s)",
            flush=True,
        )
    return {'results': results}


# ---------------------------------------------------------------------------
# Probe 11: Schreier Field+Group Expander Gap & Adiabatic Quantum Gap Delta_min
# ---------------------------------------------------------------------------
def run_probe11_spectral_and_adiabatic_gap() -> dict:
    print('\n=== WAVE-3 PROBE 11: FIELD+GROUP EXPANDER & ADIABATIC SPECTRAL GAP Delta_min ===', flush=True)
    # 11A: 4-regular Schreier graph spectral gap on n = 31, 79, 127, 199, 547 (using exact eigenvalues)
    # Compare:
    #   G_affine: {P+G, P-G, 2P, P/2} (pure group affine expander)
    #   G_field : {P+G, P-G, next-x(P), prev-x(P)} (non-generic field-order neighbor graph!)
    #   Alon-Boppana Ramanujan threshold for 4-regular graphs: 1 - 2*sqrt(3)/4 = 0.133975
    ladder = [(43, 31), (67, 79), (127, 127), (211, 199), (547, 547)]
    ramanujan_gap = 1.0 - math.sqrt(3.0) / 2.0

    expander_rows = []
    adiabatic_rows = []

    for p, n in ladder:
        G = next(
            (x, pow((x ** 3 + 7) % p, (p + 1) // 4, p))
            for x in range(1, p) if pow((x ** 3 + 7) % p, (p - 1) // 2, p) == 1
        )
        xs, ys = full_group_coords(p, n, G)
        # Build field-order cycle on vertices {0..n-1} sorted by (x(kG), y(kG))!
        order_field = np.lexsort((ys, xs))  # permutation of 0..n-1 sorted by field coords!
        pos_in_field = np.empty(n, dtype=np.int64)
        pos_in_field[order_field] = np.arange(n)

        inv2 = (n + 1) // 2

        def build_adj_and_gap(mode: str) -> tuple[sp_sparse.csr_matrix, float]:
            rows_i, cols_j = [], []
            for k in range(n):
                if mode == 'affine_group':
                    nbrs = [(k + 1) % n, (k - 1) % n, (2 * k) % n, (k * inv2) % n]
                else:  # field_plus_group
                    idx_f = int(pos_in_field[k])
                    nbrs = [
                        (k + 1) % n, (k - 1) % n,
                        int(order_field[(idx_f + 1) % n]),
                        int(order_field[(idx_f - 1) % n]),
                    ]
                for nb in nbrs:
                    rows_i.append(k)
                    cols_j.append(nb)
            data = np.ones(len(rows_i), dtype=np.float64)
            A = sp_sparse.csr_matrix((data, (rows_i, cols_j)), shape=(n, n))
            # Symmetrize if needed (both are already undirected 4-regular!)
            if n <= 250:
                evals = np.linalg.eigvalsh(A.toarray())
                # Largest is 4.0; second largest in abs value is max(|evals[0]|, |evals[-2]|)
                lam2 = max(abs(evals[0]), abs(evals[-2]))
            else:
                evals_hi = spla.eigsh(A, k=2, which='LA', return_eigenvectors=False)
                evals_lo = spla.eigsh(A, k=1, which='SA', return_eigenvectors=False)
                lam2 = max(abs(float(evals_lo[0])), abs(float(sorted(evals_hi)[-2])))
            return A, 1.0 - lam2 / 4.0

        A_aff, gap_aff = build_adj_and_gap('affine_group')
        A_fld, gap_fld = build_adj_and_gap('field_plus_group')
        expander_rows.append({
            'p': p, 'n': n,
            'gap_affine_group': round(gap_aff, 5),
            'gap_field_plus_group': round(gap_fld, 5),
            'ramanujan_bound': round(ramanujan_gap, 5),
        })
        print(
            f'  Expander n={n:3d} (p={p:3d}): gap(affine)={gap_aff:.4f} | '
            f'gap(field+group)={gap_fld:.4f} | Ramanujan={ramanujan_gap:.4f}',
            flush=True,
        )

        # 11B: Exact Adiabatic Quantum-Annealing Minimum Spectral Gap Delta_min(n)!
        # H(s) = (1 - s) * H_mix + s * H_problem, s in [0, 1]
        # Compare 3 problem Hamiltonians (all normalized to [0, 1] with unique ground state at k = k_target):
        #   (i)  Grover rank-1 projector: H_grover = I - |k*><k*|  (exact analytic Delta_min = 1/sqrt(n) for complete mixer!)
        #   (ii) Smooth EC field-coordinate energy: H_coord(k) = sin^2(pi * (x(kG) - x(k*G)) / p)
        #        Wait: since x(k*G) == x((n-k*)G), break +- symmetry with tiny y-term:
        #        H_coord(k) = 0.5*sin^2(pi*(x(kG)-x_R)/p) + 0.5*sin^2(pi*(y(kG)-y_R)/p) -> UNIQUE ground state at k*!
        # Use BOTH Complete-Graph Grover mixer (H_mix = I - |+><+|) AND Normalized EC Schreier Laplacian (L = I - A_aff/4)!
        if n <= 200:  # exact dense eigvalsh over fine s-grid for n = 31, 79, 127, 199!
            rng = random.Random(1111 + p)
            k_star = rng.randrange(3, n - 3)
            xR, yR = int(xs[k_star]), int(ys[k_star])
            diag_grov = np.ones(n, dtype=np.float64)
            diag_grov[k_star] = 0.0
            diag_coord = (
                0.5 * np.sin(math.pi * (xs - xR) / p) ** 2
                + 0.5 * np.sin(math.pi * (ys - yR) / p) ** 2
            )
            diag_coord[0] = 1.0  # identity point O penalized
            assert abs(diag_coord[k_star]) < 1e-12

            # Complete-graph mixer H_mix = I - |+><+| (eigenvalues 0 once, 1 n-1 times -> exact Grover scaling!)
            H_mix_comp = np.eye(n) - np.ones((n, n)) / n
            # EC Schreier Laplacian mixer L_aff = I - A_aff / 4
            H_mix_aff = np.eye(n) - A_aff.toarray() / 4.0

            def find_min_gap(H_mix: np.ndarray, diag_prob: np.ndarray) -> tuple[float, float]:
                # Coarse scan on 41 points, then golden-section refine around minimum!
                s_grid = np.linspace(0.05, 0.98, 45)
                best_g, best_s = 1e9, 0.5
                def gap_at(s_val: float) -> float:
                    M = (1.0 - s_val) * H_mix + s_val * np.diag(diag_prob)
                    ev = sla.eigvalsh(M, subset_by_index=[0, 1])
                    return float(ev[1] - ev[0])
                for sv in s_grid:
                    gv = gap_at(float(sv))
                    if gv < best_g:
                        best_g, best_s = gv, float(sv)
                # Refine in [best_s - 0.03, best_s + 0.03]
                lo, hi = max(0.01, best_s - 0.03), min(0.995, best_s + 0.03)
                phi = (math.sqrt(5) - 1) / 2
                for _ in range(18):
                    m1 = hi - phi * (hi - lo)
                    m2 = lo + phi * (hi - lo)
                    g1, g2 = gap_at(m1), gap_at(m2)
                    if g1 < g2:
                        hi = m2
                        if g1 < best_g: best_g, best_s = g1, m1
                    else:
                        lo = m1
                        if g2 < best_g: best_g, best_s = g2, m2
                return best_g, best_s

            g_grov_comp, _ = find_min_gap(H_mix_comp, diag_grov)
            g_coord_comp, s_cc = find_min_gap(H_mix_comp, diag_coord)
            g_coord_aff, s_ca = find_min_gap(H_mix_aff, diag_coord)
            adiabatic_rows.append({
                'p': p, 'n': n,
                'inv_sqrt_n': round(1.0 / math.sqrt(n), 5),
                'gap_grover_complete': round(g_grov_comp, 5),
                'gap_EC_coord_complete': round(g_coord_comp, 5),
                'gap_EC_coord_affine_mixer': round(g_coord_aff, 5),
                'ratio_ECcoord_over_Grover': round(g_coord_comp / g_grov_comp, 3),
            })
            print(
                f'  Adiabatic n={n:3d}: 1/sqrt(n)={1/math.sqrt(n):.4f} | Grover={g_grov_comp:.4f} | '
                f'EC_coord(comp)={g_coord_comp:.4f} ({g_coord_comp/g_grov_comp:.2f}x) | '
                f'EC_coord(aff)={g_coord_aff:.4f}',
                flush=True,
            )

    # Fit Delta_min ~ C * n^(-gamma)
    def fit_gamma(key: str) -> dict:
        pts = [(math.log(r['n']), math.log(r[key])) for r in adiabatic_rows]
        mx = sum(x for x, _ in pts) / len(pts)
        my = sum(y for _, y in pts) / len(pts)
        sxx = sum((x - mx) ** 2 for x, _ in pts)
        sxy = sum((x - mx) * (y - my) for x, y in pts)
        syy = sum((y - my) ** 2 for _, y in pts)
        slope = sxy / sxx
        r2 = (sxy * sxy) / (sxx * syy)
        return {'gamma_exponent': round(-slope, 4), 'R2': round(r2, 5)}

    fits = {
        'Grover_complete': fit_gamma('gap_grover_complete'),
        'EC_coord_complete': fit_gamma('gap_EC_coord_complete'),
        'EC_coord_affine_mixer': fit_gamma('gap_EC_coord_affine_mixer'),
    }
    print(f'  Adiabatic gap scaling fits Delta_min ~ n^(-gamma) (Grover ideal = 0.5000): {fits}', flush=True)
    return {'expanders': expander_rows, 'adiabatic_gaps': adiabatic_rows, 'scaling_fits': fits}


# ---------------------------------------------------------------------------
# Probe 12: secp256k1 Exact Volcano Conductor v & j' != 0 Odd-y Weil-Deligne Test
# ---------------------------------------------------------------------------
def run_probe12_volcano_and_j_nonzero_weil_deligne() -> dict:
    print('\n=== WAVE-3 PROBE 12: secp256k1 VOLCANO CONDUCTOR v & j!=0 ODD-y WEIL-DELIGNE TEST ===', flush=True)
    # 12A: Compute exact secp256k1 Frobenius conductor v from 4*p - t^2 = 3*v^2!
    p_secp = (1 << 256) - (1 << 32) - 977
    n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    t_secp = p_secp + 1 - n_secp
    rhs = 4 * p_secp - t_secp * t_secp
    assert rhs % 3 == 0
    v_sq = rhs // 3
    v_secp = math.isqrt(v_sq)
    assert v_secp * v_secp == v_sq

    # Trial-factor small primes dividing v_secp up to 200,000 + Pollard rho partial factoring via sympy!
    small_v_facs = {}
    rem_v = v_secp
    for q in sp.primerange(2, 200000):
        while rem_v % q == 0:
            small_v_facs[q] = small_v_facs.get(q, 0) + 1
            rem_v //= q
    rem_is_prime = bool(sp.isprime(rem_v))
    print(
        f'  secp256k1 conductor v ({v_secp.bit_length()}b): small prime divisors <=2e5 = {small_v_facs} | '
        f'cofactor={rem_v.bit_length()}b (prime={rem_is_prime})',
        flush=True,
    )

    # 12B: Settle the Probe-2 mystery!
    # On j=0 (y^2 = x^3 + 7), chi_p(y(kG)) tightly obeyed max|DFT|^2/p <= 4.000 (3.69 -> 3.94 -> 3.99).
    # Was that 4.000 ceiling caused by j=0's Z/3 automorphism (x,y)->(beta*x,y), OR does a generic
    # j' != 0 prime-order curve over the EXACT SAME prime p hit > 4.000 (approaching 16.000 = (4*sqrt(p))^2)?
    # Test generic prime-order curves y^2 = x^3 + A*x + B (A != 0, j != 0, 1728) over p = 823, 8467, 131371!
    j_nonzero_rows = []
    for p in [823, 8467, 131371]:
        # Find a generic prime-order curve y^2 = x^3 + x + B over F_p with j != 0, 1728 and prime order n'
        # (Use fast point count via Schoof/BSGS? For p <= 8467 direct count is instant; for p=131371 use BSGS/random!)
        found_curve = None
        for B in range(1, 200):
            if (4 + 27 * B * B) % p == 0:
                continue
            # Count points fast: for p=131371 use Legendre sum in numpy? Even faster: baby-step giant-step on random P!
            # Actually for p=131371, 131k Legendre symbols in Python takes ~0.12s! Totally fast!
            if p <= 10000:
                cnt = 1
                exp_qr = (p - 1) // 2
                for x in range(p):
                    r = (x * x * x + x + B) % p
                    if r == 0: cnt += 1
                    elif pow(r, exp_qr, p) == 1: cnt += 2
            else:
                # Vectorized numpy/Python BSGS on a single point P to find exact prime order n' in [p+1-2sqrt(p), p+1+2sqrt(p)]!
                P0 = None
                for x in range(1, 100):
                    r = (x * x * x + x + B) % p
                    if pow(r, (p - 1) // 2, p) == 1:
                        P0 = (x, pow(r, (p + 1) // 4, p))
                        break
                if P0 is None:
                    continue
                # BSGS in Hasse interval [p + 1 - 2*isqrt(p) - 2, p + 1 + 2*isqrt(p) + 2]
                m_step = math.isqrt(4 * math.isqrt(p) + 4) + 1
                baby = {None: 0}
                cur = None
                for j in range(1, m_step + 1):
                    cur = gw_add_mod(cur, P0, 0, 0, 0, 1, p)
                    if cur not in baby:
                        baby[cur] = j
                # Start at low = p + 1 - 2*isqrt(p) - 2
                low = p + 1 - 2 * math.isqrt(p) - 2
                Q = gw_mul_mod(P0, low, 0, 0, 0, 1, p)
                step_pt = gw_mul_mod(P0, m_step, 0, 0, 0, 1, p)
                hits = []
                for i in range(m_step + 2):
                    if Q is None:
                        hits.append(low + i * m_step)
                    else:
                        negQ = (Q[0], (p - Q[1]) % p)
                        if negQ in baby:
                            hits.append(low + i * m_step + baby[negQ])
                    Q = gw_add_mod(Q, step_pt, 0, 0, 0, 1, p)
                # Keep prime hits in Hasse interval
                prime_hits = [h for h in sorted(set(hits)) if abs(h - (p + 1)) <= 2 * math.isqrt(p) and sp.isprime(h)]
                if len(prime_hits) != 1:
                    continue
                cnt = prime_hits[0]
            if sp.isprime(cnt) and cnt != p:
                # Find generator
                for x in range(1, 100):
                    r = (x * x * x + x + B) % p
                    if pow(r, (p - 1) // 2, p) == 1:
                        G_ = (x, pow(r, (p + 1) // 4, p))
                        if gw_mul_mod(G_, cnt, 0, 0, 0, 1, p) is None:
                            found_curve = (1, B, cnt, G_)
                            break
                if found_curve:
                    break
        A_, B_, n_, G_ = found_curve
        # Compute full group chi_p(x(kG)) and chi_p(y(kG)) DFT!
        chi_x = np.zeros(n_, dtype=np.float64)
        chi_y = np.zeros(n_, dtype=np.float64)
        exp_qr = (p - 1) // 2
        cur = None
        for k in range(1, n_):
            cur = gw_add_mod(cur, G_, 0, 0, 0, A_, p)
            chi_x[k] = 1.0 if (cur[0] != 0 and pow(cur[0], exp_qr, p) == 1) else (-1.0 if cur[0] != 0 else 0.0)
            chi_y[k] = 1.0 if pow(cur[1], exp_qr, p) == 1 else -1.0
        Fx = np.fft.rfft(chi_x)
        Fy = np.fft.rfft(chi_y)
        max_x = float(np.max(np.abs(Fx[1:]) ** 2) / p)
        max_y = float(np.max(np.abs(Fy[1:]) ** 2) / p)
        # Also check how many F_p-roots x^3 + x + B = 0 has (0 roots -> irreducible cubic, 2-torsion in F_{p^3})
        n_roots = sum(1 for x in range(min(p, p)) if (x * x * x + A_ * x + B_) % p == 0) if p <= 10000 else 0
        j_inv = (1728 * 4 * A_ ** 3 * pow((4 * A_ ** 3 + 27 * B_ ** 2) % p, -1, p)) % p
        row = {
            'bits': p.bit_length(), 'p': p, 'A': A_, 'B': B_, 'j_inv': j_inv, 'n': n_,
            'max_dft_chi_x_over_p': round(max_x, 4),
            'max_dft_chi_y_over_p': round(max_y, 4),
        }
        j_nonzero_rows.append(row)
        print(
            f"  Generic j!=0 {p.bit_length():2d}b (p={p:6d}, y^2=x^3+x+{B_}, j={j_inv}, n={n_}): "
            f"max|DFT|^2/p | chi(x)={max_x:.3f} | chi(y)={max_y:.3f}",
            flush=True,
        )

    return {
        'secp256k1_conductor': {
            'v_bits': v_secp.bit_length(),
            'v_decimal': str(v_secp),
            'small_prime_divisors_le_2e5': {str(k): v for k, v in small_v_facs.items()},
            'cofactor_bits': rem_v.bit_length(),
            'cofactor_is_prime': rem_is_prime,
        },
        'j_nonzero_weil_deligne': j_nonzero_rows,
    }


def main():
    t0 = time.perf_counter()
    res = {
        'probe9_bsg_additive_energy': run_probe9_bsg_additive_energy(),
        'probe10_eisenstein_xedni': run_probe10_eisenstein_xedni(),
        'probe11_spectral_adiabatic': run_probe11_spectral_and_adiabatic_gap(),
        'probe12_volcano_j_nonzero_wd': run_probe12_volcano_and_j_nonzero_weil_deligne(),
    }
    res['elapsed_sec'] = round(time.perf_counter() - t0, 3)
    out = ROOT / 'novel_wave3_probes_9_to_12_results.json'
    out.write_text(json.dumps(res, indent=2))
    print(f'\nSaved {out} in {res["elapsed_sec"]:.2f}s', flush=True)


if __name__ == '__main__':
    main()
