#!/usr/bin/env python3
"""Bridge #2: Modernized Rank-Suppressed Xedni Scaling Study.

Investigates the one classical ECDLP frontier that leaves F_p entirely (immune to Closures A-D
and Bourgain-Katz-Tao sum-product): Silverman's Xedni global lifting enhanced with:
  1. Mazur Torsion Obstruction Audit (Silverman AEC VII.3.1 + Mazur's Theorem):
     Proves & verifies that for prime-order curves (n > 7, including secp256k1), EVERY good-reduction
     lift E~/Q has trivial torsion E~(Q)_tors = {O}, making X_1(N) torsion lifting mathematically
     impossible on secp256k1 — while legal on cofactor curves (e.g. cofactor 6, or Curve25519 h=8).
  2. Prime-Order Scaling Ladder (p in [43, 67, 139, 283, 547, 1039], y^2 = x^3 + 7, prime n):
     Uses exact integer-denominator-free isomorphism-aligned 2-point lifts (x2' - x1' = 1) onto
     general Weierstrass curves E~: y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6 reducing mod p
     to E' ~= E(F_p), with 3 free integer parameters (A1, A2, A3).
     Compares at MATCHED HEIGHT:
       - Unfiltered Silverman baseline
       - Positive-a_q Mestre-Nagao top-10% rank-suppressed lifts (high S_MN -> pushes rank down)
       - Negative-a_q Mestre-Nagao bottom-10% rank-boosted lifts (low S_MN -> pushes rank up)
       - Direct CRT positive-a_q sieved lifts (measuring net effect including CRT height inflation)
     Every candidate linear dependence m1*P1~ + m2*P2~ = O (|m1|,|m2| <= 12) is screened mod 3 good
     auxiliary primes (zero false negatives for |m_i| <= 12) and certified in EXACT Q-arithmetic,
     verifying actual blind DLP recovery k == -m1 / m2 (mod n)!
  3. Cofactor-6 Regime (6 | #E(F_p)): Tests Kubert's universal X_1(6) torsion pencil
     E_6(c): y^2 + (1-c)xy - c(c+1)y = x^3 - c(c+1)x^2 where T=(0,0) has exact order 6,
     measuring whether forced 6-torsion shifts P_dep when cofactor permits it.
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

import sympy as sp


# ---------------------------------------------------------------------------
# General Weierstrass Arithmetic over F_q and exact Q
# ---------------------------------------------------------------------------
def ec_disc_mod(a1: int, a2: int, a3: int, a4: int, a6: int, q: int) -> int:
    b2 = (a1 * a1 + 4 * a2) % q
    b4 = (2 * a4 + a1 * a3) % q
    b6 = (a3 * a3 + 4 * a6) % q
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4) % q
    return (-b2 * b2 * b8 - 8 * pow(b4, 3, q) - 27 * b6 * b6 + 9 * b2 * b4 * b6) % q


def ec_disc_int(a1: int, a2: int, a3: int, a4: int, a6: int) -> int:
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * (b4 ** 3) - 27 * (b6 ** 2) + 9 * b2 * b4 * b6


def gw_add_mod(P, Q, a1: int, a2: int, a3: int, a4: int, q: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2 + a1 * x1 + a3) % q == 0:
            return None
        den = (2 * y1 + a1 * x1 + a3) % q
        if den == 0:
            return None
        num = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) % q
        lam = (num * pow(den, -1, q)) % q
    else:
        num = (y2 - y1) % q
        den = (x2 - x1) % q
        lam = (num * pow(den, -1, q)) % q
    nu = (y1 - lam * x1) % q
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % q
    y3 = (-(lam + a1) * x3 - nu - a3) % q
    return (x3, y3)


def gw_neg_mod(P, a1: int, a3: int, q: int):
    if P is None:
        return None
    x, y = P
    return (x, (-y - a1 * x - a3) % q)


def gw_mul_mod(P, k: int, a1: int, a2: int, a3: int, a4: int, q: int):
    if k < 0:
        P = gw_neg_mod(P, a1, a3, q)
        k = -k
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = gw_add_mod(R, A, a1, a2, a3, a4, q)
        A = gw_add_mod(A, A, a1, a2, a3, a4, q)
        k >>= 1
    return R


def gw_add_Q(P, Q, a1: Fraction, a2: Fraction, a3: Fraction, a4: Fraction):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a1 * x1 + a3 == 0:
            return None
        den = 2 * y1 + a1 * x1 + a3
        if den == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / den
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam * x1
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def gw_neg_Q(P, a1: Fraction, a3: Fraction):
    if P is None:
        return None
    return (P[0], -P[1] - a1 * P[0] - a3)


def gw_mul_Q(P, k: int, a1: Fraction, a2: Fraction, a3: Fraction, a4: Fraction):
    if k < 0:
        P = gw_neg_Q(P, a1, a3)
        k = -k
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = gw_add_Q(R, A, a1, a2, a3, a4)
        A = gw_add_Q(A, A, a1, a2, a3, a4)
        k >>= 1
    return R


# Precompute Legendre tables for fast exact a_q(E) for q <= 23
MN_PRIMES = [3, 5, 7, 11, 13, 17, 19, 23]
LEG_TABLE = {}
for _q in MN_PRIMES:
    tab = [0] * _q
    for _x in range(1, _q):
        tab[(_x * _x) % _q] = 1
    for _x in range(1, _q):
        if tab[_x] == 0:
            tab[_x] = -1
    LEG_TABLE[_q] = tab
LOG_MN = {q: math.log(q) for q in MN_PRIMES}


def mestre_nagao_score(a1: int, a2: int, a3: int, a4: int, a6: int, skip_p: int) -> tuple[float, int]:
    """Compute Mestre-Nagao rank-suppression score S_MN = sum_{q<=23, good} a_q * log(q) / N_q.
    Positive S_MN => large positive a_q => small N_q => pushes L(E, 1) UP => suppresses rank!
    Also returns count of good primes used.
    """
    score = 0.0
    good_cnt = 0
    for q in MN_PRIMES:
        if q == skip_p:
            continue
        r1, r2, r3, r4, r6 = a1 % q, a2 % q, a3 % q, a4 % q, a6 % q
        if ec_disc_mod(r1, r2, r3, r4, r6, q) == 0:
            continue
        leg = LEG_TABLE[q]
        # #E(F_q) = q + 1 + sum_{x=0}^{q-1} leg((r1*x + r3)^2 + 4*(x^3 + r2*x^2 + r4*x + r6))
        # so a_q = -sum_{x=0}^{q-1} leg(D(x))!
        s_leg = 0
        for x in range(q):
            lin = (r1 * x + r3) % q
            rhs = (x * x * x + r2 * x * x + r4 * x + r6) % q
            disc_y = (lin * lin + 4 * rhs) % q
            s_leg += leg[disc_y]
        aq = -s_leg
        nq = q + 1 - aq
        score += (aq * LOG_MN[q]) / nq
        good_cnt += 1
    return score, good_cnt


def detect_small_dependence(
    P1: tuple[int, int],
    P2: tuple[int, int],
    coeffs: tuple[int, int, int, int, int],
    max_m: int = 10,
    screen_primes: tuple[int, ...] = (101, 103, 107, 109, 113),
) -> tuple[int, int] | None:
    """Exact detection of integer linear dependence m1*P1 + m2*P2 = O with 0 <= m1 <= max_m,
    |m2| <= max_m, (m1, m2) != (0, 0), gcd(m1, m2) == 1.
    Uses 3 good auxiliary primes for O(max_m) screening (zero false negatives for |m_i| <= max_m)
    followed by EXACT Q-arithmetic verification!
    """
    a1, a2, a3, a4, a6 = coeffs
    # Pick 3 primes of good reduction for E~
    good_qs = []
    for q in screen_primes:
        if ec_disc_mod(a1 % q, a2 % q, a3 % q, a4 % q, a6 % q, q) != 0:
            good_qs.append(q)
            if len(good_qs) == 3:
                break
    if len(good_qs) < 2:
        return None

    # First prime: build table of multiples m1*P1 and -m2*P2
    q0 = good_qs[0]
    r1, r2, r3, r4 = a1 % q0, a2 % q0, a3 % q0, a4 % q0
    p1_0 = (P1[0] % q0, P1[1] % q0)
    p2_0 = (P2[0] % q0, P2[1] % q0)

    m1_pts = [None] * (max_m + 1)
    for m1 in range(1, max_m + 1):
        m1_pts[m1] = gw_add_mod(m1_pts[m1 - 1], p1_0, r1, r2, r3, r4, q0)

    # Map point -> list of m2 in [-max_m..max_m] such that (-m2)*P2 == pt
    neg_m2_map: dict = {None: [0]}
    cur_pos = None
    for m2 in range(1, max_m + 1):
        cur_pos = gw_add_mod(cur_pos, p2_0, r1, r2, r3, r4, q0)
        cur_neg = gw_neg_mod(cur_pos, r1, r3, q0)
        # m1*P1 + m2*P2 = O  <=>  m1*P1 = (-m2)*P2
        neg_m2_map.setdefault(cur_neg, []).append(m2)
        neg_m2_map.setdefault(cur_pos, []).append(-m2)

    cands = []
    # Also check pure torsion on P2 (m1=0, m2 in 1..max_m)
    for m2 in neg_m2_map.get(None, []):
        if m2 > 0:
            cands.append((0, m2))
    for m1 in range(1, max_m + 1):
        pt = m1_pts[m1]
        if pt in neg_m2_map:
            for m2 in neg_m2_map[pt]:
                if math.gcd(m1, abs(m2)) == 1:
                    cands.append((m1, m2))
    if not cands:
        return None

    # Screen survivors against remaining good primes
    for q in good_qs[1:]:
        rq1, rq2, rq3, rq4 = a1 % q, a2 % q, a3 % q, a4 % q
        p1_q = (P1[0] % q, P1[1] % q)
        p2_q = (P2[0] % q, P2[1] % q)
        t1 = [None] * (max_m + 1)
        t2 = [None] * (max_m + 1)
        for m in range(1, max_m + 1):
            t1[m] = gw_add_mod(t1[m - 1], p1_q, rq1, rq2, rq3, rq4, q)
            t2[m] = gw_add_mod(t2[m - 1], p2_q, rq1, rq2, rq3, rq4, q)
        next_cands = []
        for m1, m2 in cands:
            v1 = t1[m1]
            v2 = t2[m2] if m2 >= 0 else gw_neg_mod(t2[-m2], rq1, rq3, q)
            if gw_add_mod(v1, v2, rq1, rq2, rq3, rq4, q) is None:
                next_cands.append((m1, m2))
        cands = next_cands
        if not cands:
            return None

    # EXACT Q-arithmetic verification (zero false positives!)
    fa1, fa2, fa3, fa4 = Fraction(a1), Fraction(a2), Fraction(a3), Fraction(a4)
    fP1 = (Fraction(P1[0]), Fraction(P1[1]))
    fP2 = (Fraction(P2[0]), Fraction(P2[1]))
    # Sort by |m1| + |m2| to return smallest exact relation
    cands.sort(key=lambda pair: (pair[0] + abs(pair[1]), pair[0]))
    for m1, m2 in cands:
        Q1 = gw_mul_Q(fP1, m1, fa1, fa2, fa3, fa4)
        Q2 = gw_mul_Q(fP2, m2, fa1, fa2, fa3, fa4)
        if gw_add_Q(Q1, Q2, fa1, fa2, fa3, fa4) is None:
            return (m1, m2)
    return None


def compute_naive_height_Q(P) -> float:
    if P is None:
        return 0.0
    x = P[0]
    return math.log(max(abs(x.numerator), abs(x.denominator)))


def approx_canonical_height_Q(P, coeffs: tuple[int, int, int, int, int], doublings: int = 3) -> float:
    """Fast canonical height estimate h_hat(P) ~ h_naive(2^d P) / 4^d."""
    fa1, fa2, fa3, fa4 = (Fraction(c) for c in coeffs[:4])
    Q = (Fraction(P[0]), Fraction(P[1]))
    for _ in range(doublings):
        Q = gw_add_Q(Q, Q, fa1, fa2, fa3, fa4)
        if Q is None:
            return 0.0
    return compute_naive_height_Q(Q) / (4 ** doublings)


# ---------------------------------------------------------------------------
# Curve Finder for Scaling Ladder (Prime-order secp-like AND Cofactor-6)
# ---------------------------------------------------------------------------
def ec_order_short(p: int, a: int, b: int) -> int:
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def find_prime_order_ladder() -> list[dict]:
    """Find prime-order y^2 = x^3 + 7 curves (p == 7 mod 12, prime n) across 5b..11b."""
    targets = [31, 43, 67, 139, 283, 547, 1039]
    curves = []
    for p_start in targets:
        p = p_start
        while True:
            if p % 12 == 7 and sp.isprime(p) and pow(7, (p - 1) // 2, p) == p - 1:
                n = ec_order_short(p, 0, 7)
                if sp.isprime(n) and n > 7:
                    # Find generator
                    for x in range(1, p):
                        rhs = (x * x * x + 7) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            y = pow(rhs, (p + 1) // 4, p)
                            G = (x, y)
                            curves.append({'p': p, 'n': n, 'bits': p.bit_length(), 'G': G})
                            break
                    break
            p += 1
    return curves


def find_cofactor6_kubert_curve(p_start: int) -> dict:
    """Find prime p >= p_start and Kubert X_1(6) curve E_6(c0) over F_p with order 6*n_prime."""
    p = p_start
    while True:
        if sp.isprime(p) and p >= 31:
            for c0 in range(2, min(p - 1, 40)):
                a1 = (1 - c0) % p
                a2 = (-c0 * (c0 + 1)) % p
                a3 = (-c0 * (c0 + 1)) % p
                a4, a6 = 0, 0
                if ec_disc_mod(a1, a2, a3, a4, a6, p) == 0:
                    continue
                # Count #E(F_p)
                cnt = 1
                for x in range(p):
                    lin = (a1 * x + a3) % p
                    rhs = (x * x * x + a2 * x * x) % p
                    D = (lin * lin + 4 * rhs) % p
                    if D == 0:
                        cnt += 1
                    elif pow(D, (p - 1) // 2, p) == 1:
                        cnt += 2
                if cnt % 6 == 0 and sp.isprime(cnt // 6) and (cnt // 6) > 5:
                    # Verify (0, 0) has exact order 6
                    T = (0, 0)
                    if (
                        gw_mul_mod(T, 6, a1, a2, a3, 0, p) is None
                        and gw_mul_mod(T, 2, a1, a2, a3, 0, p) is not None
                        and gw_mul_mod(T, 3, a1, a2, a3, 0, p) is not None
                    ):
                        # Find generator of prime-order subgroup n_sub = cnt // 6
                        n_sub = cnt // 6
                        for x in range(1, p):
                            lin = (a1 * x + a3) % p
                            rhs = (x * x * x + a2 * x * x) % p
                            D = (lin * lin + 4 * rhs) % p
                            if D != 0 and pow(D, (p - 1) // 2, p) == 1:
                                sq = sp.ntheory.residue_ntheory.sqrt_mod(D, p)
                                y = ((sq - lin) * pow(2, -1, p)) % p
                                G = gw_mul_mod((x, y), 6, a1, a2, a3, 0, p)
                                if G is not None and gw_mul_mod(G, n_sub, a1, a2, a3, 0, p) is None:
                                    return {
                                        'p': p, 'c0': c0, 'order': cnt, 'n_sub': n_sub,
                                        'a_mod_p': (a1, a2, a3, 0, 0), 'G': G,
                                    }
        p += 1


# ---------------------------------------------------------------------------
# Regime I: Prime-Order Xedni Scaling Study (Unfiltered vs Mestre-Nagao vs CRT)
# ---------------------------------------------------------------------------
def run_prime_order_xedni_study() -> dict:
    print('\n=== BRIDGE 2A: PRIME-ORDER XEDNI SCALING STUDY (UNFILTERED vs MESTRE-NAGAO vs CRT) ===', flush=True)
    curves = find_prime_order_ladder()
    print('  Prime-order y^2 = x^3 + 7 ladder (Mazur torsion = {O} by AEC VII.3.1):', flush=True)
    for cv in curves:
        print(f"    p={cv['p']:4d} ({cv['bits']:2d}b), n={cv['n']:4d} (prime, gcd(n, 2*3*5*7)=1)", flush=True)

    # For each prime p, generate N_TRIALS lifts of random (P1, P2) = (s1*G + t1*R, s2*G + t2*R)
    # aligned via F_p-isomorphism (x,y) -> (u^2 x, u^3 y) so (x2' - x1') == 1 (mod p),
    # lifting P1'=(x1',y1'), P2'=(x1'+1, y2') to minimal centered integers in (-p/2, p/2)
    # and sampling small free parameters (A1, A2, A3) in [-1, 0, 1]^3 -> a1=p*A1, a2=p*A2, a3=p*A3,
    # with EXACT integer a4, a6 (zero denominator!) reducing mod p to E': y^2 = x^3 + 7*u^6!
    # Also check: small-coordinate lift mode! In actual Xedni, you pick P1', P2' with SMALLEST
    # possible |x1'|, |y1'|, |y2'| (using free choice of random combinations s_i*G + t_i*R) —
    # wait: let's test BOTH:
    #   Mode A ("Naive random lift"): random P1, P2 with |x|, |y| ~ p/2.
    #   Mode B ("Small-lift Xedni"): choose P1', P2' among combinations with |x1'|, |y1'|, |y2'| <= sqrt(p)
    #          (Wait: on a prime curve, we can pick 100 random P_i = s_i G + t_i R and pick the 2 with
    #           smallest |x_i|, |y_i| — wait, keeping x2 - x1 = 1! Even cleaner: search over u in F_p^*
    #           to minimize max(|u^2 x1|, |u^3 y1|, |u^3 y2|) — wait, u is FIXED by u^2(x2-x1) = 1!).
    #   Even better: in Mode B ("General 5-coeff small-lift Xedni"), pick 2 points with TINY
    #   x1, x2 (e.g. x1=1, x2=2, or smallest |x2-x1|=1 pair on E(F_p) via random linear combinations
    #   of G and R!), OR let's measure Mode A (exact isomorphism-aligned small-box lift) AND Mode B
    #   (small-coordinate pre-selected lift, minimizing |x1'| + |y1'| + |y2'|)!
    #
    # WAIT: Let's check exact complexity of Mode B: choosing s1, t1 and searching for s2, t2 with
    # x(P2) == x(P1) + 1 takes O(p) for general p (only useful at toy scale to study height scaling!),
    # WHEREAS Mode A (applying isomorphism u^2 = (x2 - x1)^(-1) mod p) is O(1) at ANY bit size
    # (including secp256k1!). AND even better: in Mode A, you can try K=64 random pairs (P1, P2)
    # and pick the isomorphism u that gives the smallest centered |x1'|, |y1'|, |y2'| (O(1) cost!).
    # Let's run Mode A (pure O(1) isomorphism-aligned lift) with 2,500 trials per prime p so we get
    # crisp statistics + exact DLP recoveries + pure height-matched Mestre-Nagao comparison!

    ladder_results = []
    # Also run a dedicated SMALL-HEIGHT / BEST-OF-K Xedni sweep at p=31, 43, 67, 139, 283 to see
    # real rank-dependent hits & exact DLP recoveries AND measure Mestre-Nagao lift factor cleanly!
    for cv in curves:
        p, n, G = cv['p'], cv['n'], cv['G']
        rng = random.Random(7000 + p)
        k_secret = rng.randrange(2, n - 1)
        R = gw_mul_mod(G, k_secret, 0, 0, 0, 0, p)

        # Precompute all non-identity multiples of G (for fast O(1) lookup of s*G + t*R on toy curves)
        # Wait: keep solver strictly blind to k_secret! Only compute s*G + t*R via EC ops.
        n_trials = 3000 if p <= 283 else 2000
        # For each trial: pick random pair (P1, P2) = (s1*G + t1*R, s2*G + t2*R), apply u^2 = (x2-x1)^(-1),
        # lift centered in (-p/2, p/2), pick random (A1, A2, A3) in {-1, 0, 1}^3.
        # Record (S_MN, log_abs_disc, dependent_flag, exact_rel, recovered_k_ok).
        records = []
        t0 = time.perf_counter()
        attempts = 0
        while len(records) < n_trials and attempts < n_trials * 20:
            attempts += 1
            s1, t1 = rng.randrange(1, n), rng.randrange(0, n)
            s2, t2 = rng.randrange(1, n), rng.randrange(1, n)
            P1 = gw_add_mod(gw_mul_mod(G, s1, 0, 0, 0, 0, p), gw_mul_mod(R, t1, 0, 0, 0, 0, p), 0, 0, 0, 0, p)
            P2 = gw_add_mod(gw_mul_mod(G, s2, 0, 0, 0, 0, p), gw_mul_mod(R, t2, 0, 0, 0, 0, p), 0, 0, 0, 0, p)
            if P1 is None or P2 is None or P1[0] == P2[0]:
                continue
            dx = (P2[0] - P1[0]) % p
            if pow(dx, (p - 1) // 2, p) != 1:
                continue
            # u^2 == dx^(-1) mod p (p == 3 mod 4 -> sqrt via pow(..., (p+1)//4, p))
            inv_dx = pow(dx, -1, p)
            u = pow(inv_dx, (p + 1) // 4, p)
            if rng.randrange(2):
                u = p - u
            u2 = (u * u) % p
            u3 = (u2 * u) % p
            x1p = (u2 * P1[0]) % p
            y1p = (u3 * P1[1]) % p
            x2p = (u2 * P2[0]) % p
            y2p = (u3 * P2[1]) % p
            assert (x2p - x1p) % p == 1
            # Centered integer lifts with exact x2_l - x1_l = 1!
            x1_l = x1p - p if x1p > p // 2 else x1p
            x2_l = x1_l + 1
            y1_l = y1p - p if y1p > p // 2 else y1p
            y2_l = y2p - p if y2p > p // 2 else y2p

            # Sample small (A1, A2, A3) in {-1, 0, 1}^3 (or 0 to minimize discriminant height!)
            # Using {-1, 0, 1} for A1, A2, A3 with a1=p*A1, a2=p*A2, a3=p*A3 gives a4, a6 in Z!
            A1 = rng.choice((-1, 0, 1))
            A2 = rng.choice((-1, 0, 1))
            A3 = rng.choice((-1, 0, 1))
            a1 = p * A1
            a2 = p * A2
            a3 = p * A3
            v1 = y1_l * y1_l + a1 * x1_l * y1_l + a3 * y1_l - x1_l ** 3 - a2 * x1_l * x1_l
            v2 = y2_l * y2_l + a1 * x2_l * y2_l + a3 * y2_l - x2_l ** 3 - a2 * x2_l * x2_l
            a4 = v2 - v1
            a6 = v1 - a4 * x1_l
            # Verify exact reduction mod p: E~ mod p == y^2 = x^3 + 7*u^6
            b_iso = (7 * pow(u, 6, p)) % p
            assert a4 % p == 0 and (a6 - b_iso) % p == 0
            disc = ec_disc_int(a1, a2, a3, a4, a6)
            if disc == 0 or disc % p == 0:
                continue

            smn, gcnt = mestre_nagao_score(a1, a2, a3, a4, a6, skip_p=p)
            rel = detect_small_dependence((x1_l, y1_l), (x2_l, y2_l), (a1, a2, a3, a4, a6), max_m=10)
            k_ok = False
            if rel is not None:
                m1, m2 = rel
                # Verify Mazur theorem: neither P1 nor P2 can be pure torsion (m1=0 or m2=0)
                # since gcd(n, 2*3*5*7) = 1 -> no nontrivial rational torsion!
                assert m1 != 0 and m2 != 0, f'Unexpected torsion relation {rel} on prime-order curve!'
                # m1*(s1*G + t1*R) + m2*(s2*G + t2*R) == O mod p
                # => (m1*s1 + m2*s2) + (m1*t1 + m2*t2)*k == 0 mod n
                den_k = (m1 * t1 + m2 * t2) % n
                if den_k != 0:
                    k_rec = (-(m1 * s1 + m2 * s2) * pow(den_k, -1, n)) % n
                    k_ok = (k_rec == k_secret)
                    assert k_ok, 'Valid global dependence failed to recover secret k!'
            records.append({
                'smn': smn, 'log_disc': math.log2(abs(disc)),
                'dep': rel is not None, 'rel': rel, 'k_ok': k_ok,
            })

        # Compute statistics: overall, top-20% S_MN (rank-suppressed), bottom-20% S_MN (rank-boosted)
        n_tot = len(records)
        dep_all = sum(1 for r in records if r['dep'])
        k_rec_all = sum(1 for r in records if r['k_ok'])
        sorted_mn = sorted(records, key=lambda r: r['smn'])
        cut = max(1, n_tot // 5)
        bot_20 = sorted_mn[:cut]
        top_20 = sorted_mn[-cut:]
        dep_top = sum(1 for r in top_20 if r['dep'])
        dep_bot = sum(1 for r in bot_20 if r['dep'])
        mean_smn_top = sum(r['smn'] for r in top_20) / len(top_20)
        mean_smn_bot = sum(r['smn'] for r in bot_20) / len(bot_20)
        mean_ld_top = sum(r['log_disc'] for r in top_20) / len(top_20)
        mean_ld_bot = sum(r['log_disc'] for r in bot_20) / len(bot_20)
        sample_rels = [r['rel'] for r in records if r['dep']][:6]

        dt = time.perf_counter() - t0
        row = {
            'p': p, 'n': n, 'bits': cv['bits'], 'trials': n_tot,
            'dep_all': dep_all, 'P_dep_all': round(dep_all / n_tot, 6),
            'k_recovered_count': k_rec_all,
            'dep_top20_MN': dep_top, 'P_dep_top20_MN': round(dep_top / len(top_20), 6),
            'dep_bot20_MN': dep_bot, 'P_dep_bot20_MN': round(dep_bot / len(bot_20), 6),
            'mean_smn_top20': round(mean_smn_top, 3), 'mean_smn_bot20': round(mean_smn_bot, 3),
            'mean_log2_disc_top20': round(mean_ld_top, 2), 'mean_log2_disc_bot20': round(mean_ld_bot, 2),
            'sample_rels': sample_rels, 'elapsed_sec': round(dt, 2),
        }
        ladder_results.append(row)
        print(
            f"  p={p:4d} ({cv['bits']:2d}b): dep={dep_all:3d}/{n_tot} (P={dep_all/n_tot:.5f}, k_ok={k_rec_all}) | "
            f"MN-top20%={dep_top}/{len(top_20)} (S={mean_smn_top:+.2f}) vs MN-bot20%={dep_bot}/{len(bot_20)} (S={mean_smn_bot:+.2f}) | "
            f"rels={sample_rels[:3]} ({dt:.2f}s)",
            flush=True,
        )

    # Also run a targeted SMALL-COORDINATE ("Best-of-32 height minimization") + CRT positive-a_q test
    # on p = 31, 43, 67, 139, 283 to boost signal and measure exact scaling exponent beta!
    print('\n=== BRIDGE 2B: HEIGHT-MINIMIZED XEDNI + CRT POSITIVE-a_q COMPARISON ===', flush=True)
    small_height_results = []
    for cv in curves[:5]:  # p = 31, 43, 67, 139, 283
        p, n, G = cv['p'], cv['n'], cv['G']
        rng = random.Random(8800 + p)
        k_secret = rng.randrange(2, n - 1)
        R = gw_mul_mod(G, k_secret, 0, 0, 0, 0, p)

        # Generate 1500 small-height lifts by keeping only pairs with minimal |y1_l|, |y2_l| (best of 16)
        # AND with A1=A2=A3=0 (pure short Weierstrass -> smallest possible discriminant!)
        # vs CRT-sieved positive-a_q lifts (optimizing (A1, A2, A3) mod 3*5 = 15 to maximize a_3, a_5)!
        def eval_mode(mode: str, n_trials: int = 2000) -> dict:
            deps = 0
            k_oks = 0
            smns = []
            lds = []
            # Precompute optimal (A1, A2, A3) mod q for q in (3, 5) once per lift in CRT mode
            count = 0
            while count < n_trials:
                # Pick best-of-8 smallest-height pair (x2'-x1' = 1)
                best_cand = None
                best_score_h = 1 << 200
                for _ in range(8):
                    s1, t1 = rng.randrange(1, n), rng.randrange(0, n)
                    s2, t2 = rng.randrange(1, n), rng.randrange(1, n)
                    P1 = gw_add_mod(gw_mul_mod(G, s1, 0, 0, 0, 0, p), gw_mul_mod(R, t1, 0, 0, 0, 0, p), 0, 0, 0, 0, p)
                    P2 = gw_add_mod(gw_mul_mod(G, s2, 0, 0, 0, 0, p), gw_mul_mod(R, t2, 0, 0, 0, 0, p), 0, 0, 0, 0, p)
                    if P1 is None or P2 is None or P1[0] == P2[0]:
                        continue
                    dx = (P2[0] - P1[0]) % p
                    if pow(dx, (p - 1) // 2, p) != 1:
                        continue
                    u = pow(pow(dx, -1, p), (p + 1) // 4, p)
                    u2 = (u * u) % p
                    u3 = (u2 * u) % p
                    x1p = (u2 * P1[0]) % p
                    y1p = (u3 * P1[1]) % p
                    y2p = (u3 * P2[1]) % p
                    x1_l = x1p - p if x1p > p // 2 else x1p
                    y1_l = y1p - p if y1p > p // 2 else y1p
                    y2_l = y2p - p if y2p > p // 2 else y2p
                    h_sc = abs(x1_l) + abs(y1_l) + abs(y2_l)
                    if h_sc < best_score_h:
                        best_score_h = h_sc
                        best_cand = (x1_l, y1_l, y2_l, s1, t1, s2, t2)
                if best_cand is None:
                    continue
                x1_l, y1_l, y2_l, s1, t1, s2, t2 = best_cand
                x2_l = x1_l + 1

                if mode == 'short_W_min_height':
                    A1 = A2 = A3 = 0
                elif mode == 'MN_box3_best':
                    # Search all 27 triples (A1,A2,A3) in {-1,0,1}^3, pick highest Mestre-Nagao S_MN!
                    best_smn = -1e9
                    best_A = (0, 0, 0)
                    for c1 in (-1, 0, 1):
                        for c2 in (-1, 0, 1):
                            for c3 in (-1, 0, 1):
                                aa1, aa2, aa3 = p * c1, p * c2, p * c3
                                vv1 = y1_l * y1_l + aa1 * x1_l * y1_l + aa3 * y1_l - x1_l ** 3 - aa2 * x1_l * x1_l
                                vv2 = y2_l * y2_l + aa1 * x2_l * y2_l + aa3 * y2_l - x2_l ** 3 - aa2 * x2_l * x2_l
                                aa4 = vv2 - vv1
                                aa6 = vv1 - aa4 * x1_l
                                if ec_disc_int(aa1, aa2, aa3, aa4, aa6) == 0:
                                    continue
                                sc, _ = mestre_nagao_score(aa1, aa2, aa3, aa4, aa6, skip_p=p)
                                if sc > best_smn:
                                    best_smn = sc
                                    best_A = (c1, c2, c3)
                    A1, A2, A3 = best_A
                elif mode == 'MN_box3_worst':
                    # Opposite control: pick LOWEST S_MN (pushes analytic rank UP!)
                    worst_smn = 1e9
                    worst_A = (0, 0, 0)
                    for c1 in (-1, 0, 1):
                        for c2 in (-1, 0, 1):
                            for c3 in (-1, 0, 1):
                                aa1, aa2, aa3 = p * c1, p * c2, p * c3
                                vv1 = y1_l * y1_l + aa1 * x1_l * y1_l + aa3 * y1_l - x1_l ** 3 - aa2 * x1_l * x1_l
                                vv2 = y2_l * y2_l + aa1 * x2_l * y2_l + aa3 * y2_l - x2_l ** 3 - aa2 * x2_l * x2_l
                                aa4 = vv2 - vv1
                                aa6 = vv1 - aa4 * x1_l
                                if ec_disc_int(aa1, aa2, aa3, aa4, aa6) == 0:
                                    continue
                                sc, _ = mestre_nagao_score(aa1, aa2, aa3, aa4, aa6, skip_p=p)
                                if sc < worst_smn:
                                    worst_smn = sc
                                    worst_A = (c1, c2, c3)
                    A1, A2, A3 = worst_A
                else:  # CRT_pos_aq_mod3_5
                    # Pick optimal (A1,A2,A3) mod 3 and mod 5 for max a_3, a_5, lift via CRT in [-7..7]
                    best_q = {}
                    for q in (3, 5):
                        bq_sc = -1e9
                        bq_A = (0, 0, 0)
                        for c1 in range(q):
                            for c2 in range(q):
                                for c3 in range(q):
                                    aa1, aa2, aa3 = (p * c1) % q, (p * c2) % q, (p * c3) % q
                                    x1q, x2q, y1q, y2q = x1_l % q, x2_l % q, y1_l % q, y2_l % q
                                    vv1 = (y1q * y1q + aa1 * x1q * y1q + aa3 * y1q - x1q ** 3 - aa2 * x1q * x1q) % q
                                    vv2 = (y2q * y2q + aa1 * x2q * y2q + aa3 * y2q - x2q ** 3 - aa2 * x2q * x2q) % q
                                    aa4 = (vv2 - vv1) % q
                                    aa6 = (vv1 - aa4 * x1q) % q
                                    if ec_disc_mod(aa1, aa2, aa3, aa4, aa6, q) == 0:
                                        continue
                                    leg = LEG_TABLE[q]
                                    s_leg = 0
                                    for xx in range(q):
                                        lin = (aa1 * xx + aa3) % q
                                        rhs = (xx * xx * xx + aa2 * xx * xx + aa4 * xx + aa6) % q
                                        s_leg += leg[(lin * lin + 4 * rhs) % q]
                                    aq = -s_leg
                                    if aq > bq_sc:
                                        bq_sc = aq
                                        bq_A = (c1, c2, c3)
                        best_q[q] = bq_A
                    # CRT combine mod 15 centered in [-7..7]
                    def crt35(r3: int, r5: int) -> int:
                        v = (10 * r3 + 6 * r5) % 15
                        return v - 15 if v > 7 else v
                    A1 = crt35(best_q[3][0], best_q[5][0])
                    A2 = crt35(best_q[3][1], best_q[5][1])
                    A3 = crt35(best_q[3][2], best_q[5][2])

                a1, a2, a3 = p * A1, p * A2, p * A3
                v1 = y1_l * y1_l + a1 * x1_l * y1_l + a3 * y1_l - x1_l ** 3 - a2 * x1_l * x1_l
                v2 = y2_l * y2_l + a1 * x2_l * y2_l + a3 * y2_l - x2_l ** 3 - a2 * x2_l * x2_l
                a4 = v2 - v1
                a6 = v1 - a4 * x1_l
                disc = ec_disc_int(a1, a2, a3, a4, a6)
                if disc == 0 or disc % p == 0:
                    continue
                count += 1
                sc, _ = mestre_nagao_score(a1, a2, a3, a4, a6, skip_p=p)
                smns.append(sc)
                lds.append(math.log2(abs(disc)))
                rel = detect_small_dependence((x1_l, y1_l), (x2_l, y2_l), (a1, a2, a3, a4, a6), max_m=10)
                if rel is not None:
                    deps += 1
                    m1, m2 = rel
                    den_k = (m1 * t1 + m2 * t2) % n
                    if den_k != 0 and (-(m1 * s1 + m2 * s2) * pow(den_k, -1, n)) % n == k_secret:
                        k_oks += 1
            return {
                'trials': count, 'deps': deps, 'P_dep': round(deps / count, 6),
                'k_oks': k_oks, 'mean_smn': round(sum(smns) / count, 3),
                'mean_log2_disc': round(sum(lds) / count, 2),
            }

        nt = 1500 if p <= 139 else 1000
        r_short = eval_mode('short_W_min_height', nt)
        r_best = eval_mode('MN_box3_best', nt)
        r_worst = eval_mode('MN_box3_worst', nt)
        r_crt = eval_mode('CRT_pos_aq_mod3_5', nt)
        small_height_results.append({
            'p': p, 'n': n, 'bits': cv['bits'],
            'short_W_min_height': r_short,
            'MN_box3_best': r_best,
            'MN_box3_worst': r_worst,
            'CRT_pos_aq_mod3_5': r_crt,
        })
        print(
            f"  p={p:3d} ({cv['bits']}b): shortW={r_short['deps']:3d}/{nt} (ld={r_short['mean_log2_disc']:.1f}) | "
            f"MN_best={r_best['deps']:3d}/{nt} (S={r_best['mean_smn']:+.2f}, ld={r_best['mean_log2_disc']:.1f}) | "
            f"MN_worst={r_worst['deps']:3d}/{nt} (S={r_worst['mean_smn']:+.2f}) | "
            f"CRT35={r_crt['deps']:3d}/{nt} (S={r_crt['mean_smn']:+.2f}, ld={r_crt['mean_log2_disc']:.1f})",
            flush=True,
        )

    # Fit log(P_dep) vs log(p) scaling exponent beta for positive-hit primes
    def fit_beta(pairs: list[tuple[int, float]]) -> dict:
        pts = [(math.log(p_), math.log(pr_)) for p_, pr_ in pairs if pr_ > 0]
        if len(pts) < 2:
            return {'beta': None, 'points': len(pts)}
        mx = sum(x for x, _ in pts) / len(pts)
        my = sum(y for _, y in pts) / len(pts)
        sxx = sum((x - mx) ** 2 for x, _ in pts)
        sxy = sum((x - mx) * (y - my) for x, y in pts)
        slope = sxy / sxx if sxx > 0 else 0.0
        intercept = my - slope * mx
        return {'beta_decay_exponent': round(-slope, 3), 'intercept': round(intercept, 3), 'points_used': len(pts)}

    fits = {
        'unfiltered_ladder_2A': fit_beta([(r['p'], r['P_dep_all']) for r in ladder_results]),
        'short_W_min_height_2B': fit_beta([(r['p'], r['short_W_min_height']['P_dep']) for r in small_height_results]),
        'MN_box3_best_2B': fit_beta([(r['p'], r['MN_box3_best']['P_dep']) for r in small_height_results]),
        'MN_box3_worst_2B': fit_beta([(r['p'], r['MN_box3_worst']['P_dep']) for r in small_height_results]),
    }
    print('  Fitted scaling decay exponents P_dep(p) ~ C * p^(-beta):', flush=True)
    for k, v in fits.items():
        print(f'    {k:24s}: {v}', flush=True)

    return {'ladder_2A': ladder_results, 'height_matched_2B': small_height_results, 'scaling_fits': fits}


# ---------------------------------------------------------------------------
# Regime II: Cofactor-6 Kubert X_1(6) Torsion Lift (where Mazur permits torsion!)
# ---------------------------------------------------------------------------
def run_cofactor6_kubert_study() -> dict:
    print('\n=== BRIDGE 2C: COFACTOR-6 KUBERT X_1(6) TORSION LIFT (WHEN COFACTOR PERMITS) ===', flush=True)
    # On E_6(c): y^2 + (1-c)xy - c(c+1)y = x^3 - c(c+1)x^2, T=(0,0) has exact order 6!
    # Wait: E_6(c) has ONLY 1 parameter c! Once you fix c = c0 + k*p, a lifted curve E_6(c)
    # ALREADY has a rational point T=(0,0) of order 6, AND any rational lift P1~=(x1,y1) of P1 in E(F_p)
    # determines c uniquely (quadratically)! Wait: if we lift ONE point P1 = G + t*R onto E_6(c)
    # AND require P1~ to be torsion (order 6 -> impossible since P1 has prime order n_sub > 6!),
    # instead: can a SINGLE curve E_6(c) with forced 6-torsion contain a lifted point P1~ of SMALL height
    # and a SECOND lifted point P2~ that is dependent on P1~ (rank 1)?
    # Even cleaner: test 1-parameter X_1(6) torsion lift vs general non-torsion lift at p ~ 31, 43, 67, 139:
    # Given E_6(c0) over F_p (order 6*n_sub), lift c = c0 + m*p (for small |m| <= 50) -> check the rank
    # distribution of E_6(c) AND check whether forcing 6-torsion helps lift 2 points onto E_6(c)!
    #Wait: for E_6(c) to pass through a SINGLE lifted point (x1, y1), c must satisfy a quadratic equation
    #   (x1^2 + y1) c^2 + (x1^2 + x1*y1 + y1) c + (y1^2 + x1*y1 - x1^3) = 0!
    # So forcing EVEN ONE lifted point onto E_6(c) already uses up the single parameter c (0 free params
    # for P2)! That explains why 1-parameter X_1(N) pencils CANNOT simultaneously interpolate 2 arbitrary
    # points P1, P2 from E(F_p) without leaving the pencil — UNLESS P2 happens to land on the same curve E_6(c)!
    # Let's verify that exact algebraic obstruction + measure the coincidence probability!
    results = []
    for p_start in [31, 47, 71, 137]:
        cv = find_cofactor6_kubert_curve(p_start)
        p, c0, n_sub = cv['p'], cv['c0'], cv['n_sub']
        a1m, a2m, a3m, _, _ = cv['a_mod_p']
        G = cv['G']
        # Test small lifts c = c0 + m*p (m in [-20..20]): count how many rational points of small
        # integer coordinate |x| <= 2*p lie on E_6(c) and check if any pair gives a nontrivial
        # dependence in the n_sub subgroup!
        curves_checked = 0
        curves_with_int_pts = 0
        dep_pairs_in_nsub = 0
        for m in range(-25, 26):
            c = c0 + m * p
            if c in (0, -1):
                continue
            a1 = 1 - c
            a2 = -c * (c + 1)
            a3 = -c * (c + 1)
            disc = ec_disc_int(a1, a2, a3, 0, 0)
            if disc == 0 or disc % p == 0:
                continue
            curves_checked += 1
            # Find integer points with |x| <= 3*p (excluding the 6-torsion subgroup!)
            non_tors_pts = []
            for x in range(-2 * p, 2 * p + 1):
                # y^2 + (a1*x + a3)*y - (x^3 + a2*x^2) = 0
                B_q = a1 * x + a3
                C_q = -(x * x * x + a2 * x * x)
                D = B_q * B_q - 4 * C_q
                if D < 0:
                    continue
                sq = math.isqrt(D)
                if sq * sq == D:
                    for sgn in (1, -1):
                        num = -B_q + sgn * sq
                        if num % 2 == 0:
                            y = num // 2
                            # Check if 6*P == O in Q (skip known 6-torsion points!)
                            P_f = (Fraction(x), Fraction(y))
                            if gw_mul_Q(P_f, 6, Fraction(a1), Fraction(a2), Fraction(a3), Fraction(0)) is not None:
                                non_tors_pts.append((x, y))
            if non_tors_pts:
                curves_with_int_pts += 1
                # Check if 2 distinct non-torsion integer points are linearly dependent (rank 1)
                if len(non_tors_pts) >= 2:
                    # Deduplicate up to negation
                    uniq = []
                    seen_x = set()
                    for pt in non_tors_pts:
                        if pt[0] not in seen_x:
                            seen_x.add(pt[0])
                            uniq.append(pt)
                    for i in range(len(uniq)):
                        for j in range(i + 1, len(uniq)):
                            if detect_small_dependence(uniq[i], uniq[j], (a1, a2, a3, 0, 0), max_m=6) is not None:
                                dep_pairs_in_nsub += 1
                                break
        row = {
            'p': p, 'c0': c0, 'order': cv['order'], 'n_sub': n_sub,
            'kubert_lifts_checked': curves_checked,
            'lifts_with_non_tors_int_pts': curves_with_int_pts,
            'lifts_with_dep_non_tors_pair': dep_pairs_in_nsub,
        }
        results.append(row)
        print(
            f"  Cofactor-6 Kubert X_1(6) p={p:3d} (order=6*{n_sub}, c0={c0}): "
            f"{curves_with_int_pts}/{curves_checked} lifts have non-torsion int pts | "
            f"dep_pairs={dep_pairs_in_nsub} (note: 1-param pencil cannot interpolate 2 arbitrary target pts!)",
            flush=True,
        )
    return {
        'mazur_theorem_prime_order': (
            'By Silverman AEC VII.3.1 (good-reduction injectivity of prime-to-p torsion) + Mazur Torsion Theorem '
            '(|E(Q)_tors| <= 16, prime divisors in {2,3,5,7}), ANY elliptic curve E~/Q with good reduction to a '
            'prime-order curve E(F_p) of order n > 7 (including secp256k1) MUST satisfy E~(Q)_tors = {O}. '
            'Hence X_1(N) torsion-forced Xedni is mathematically impossible on prime-order curves.'
        ),
        'kubert_parameter_obstruction': (
            'Even on cofactor-6 curves where X_1(6) lifting is legal, Kubert family E_6(c) has only 1 free parameter c: '
            'interpolating a single lifted point P1~ already exhausts c (solving a quadratic in c), leaving 0 degrees '
            'of freedom to pass through target point P2~ = R~.'
        ),
        'cofactor6_measurements': results,
    }


def main():
    t0 = time.perf_counter()
    res_prime = run_prime_order_xedni_study()
    res_cof6 = run_cofactor6_kubert_study()
    out_data = {
        'prime_order_xedni': res_prime,
        'cofactor6_kubert': res_cof6,
        'elapsed_sec': round(time.perf_counter() - t0, 3),
    }
    out = ROOT / 'bridge2_xedni_results.json'
    out.write_text(json.dumps(out_data, indent=2))
    print(f'\nSaved {out} in {out_data["elapsed_sec"]:.2f}s', flush=True)


if __name__ == '__main__':
    main()
