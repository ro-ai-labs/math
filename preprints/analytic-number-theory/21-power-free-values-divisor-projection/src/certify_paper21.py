#!/usr/bin/env python3
"""
Exact integer/rational certification engine for Paper 21:
  Power-Free Values of Polynomials and Binary Forms via Balanced Polarization
  and Reciprocal Projection (Integers, Primes, and Distinct Represented Values)

Zero floating-point arithmetic, zero true float division (`/`), and zero bare
`assert` statements are used anywhere in this file: the finite algebraic checks,
endpoint analytic constants for d >= 512 (paired with mathematical monotonicity
arguments in Section 5), the quartic degree-4 endpoints (2,4,2) and (1,4,4),
the uniform range check for 5 <= d <= 511, and the full 1,598-case small-k record
table (k = 2..20) are certified in exact Python `int` and `fractions.Fraction`.

Produces: results/paper21_certificates.json
"""

from __future__ import annotations

import hashlib
import json
import math
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Dict, List, Optional, Tuple


SCALE = 10**10

# (k, d_2(k) binary, d_1(k) univariate or None)
SMALL_K_TABLE: Tuple[Tuple[int, int, Optional[int]], ...] = (
    (2, 5, None),
    (3, 10, None),
    (4, 16, 6),
    (5, 22, 9),
    (6, 28, 12),
    (7, 34, 16),
    (8, 41, 19),
    (9, 48, 22),
    (10, 55, 25),
    (11, 62, 28),
    (12, 69, 32),
    (13, 76, 35),
    (14, 83, 38),
    (15, 90, 42),
    (16, 97, 45),
    (17, 105, 48),
    (18, 112, 52),
    (19, 119, 55),
    (20, 127, 59),
)


def must(cond: bool, detail: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER 21 CERTIFICATION FAILURE: {detail}")


def fmt_scaled(n: int, scale: int = SCALE) -> str:
    whole, frac = divmod(n, scale)
    digits = len(str(scale)) - 1
    return f"{whole}.{frac:0{digits}d}"


def frac_to_dec_up(x: Fraction, digits: int = 6) -> str:
    """Exact upward-rounded (toward +infinity) decimal string from Fraction (zero float)."""
    sc = pow(10, digits)
    # Ceiling of x * sc = -((-x.numerator * sc) // x.denominator)
    scaled = -((-x.numerator * sc) // x.denominator)
    if scaled < 0:
        whole, frac = divmod(-scaled, sc)
        return f"-{whole}.{frac:0{digits}d}"
    whole, frac = divmod(scaled, sc)
    return f"{whole}.{frac:0{digits}d}"


def frac_mul(a: Fraction, b: Fraction) -> Fraction:
    return a * b


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    must(b != 0, "division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def verify_exp_gt(U: Fraction, target: Fraction, terms: int = 45) -> None:
    """Certify exp(U) > target (i.e. log(target) < U) by exact rational Taylor partial sums."""
    must(U > 0 and target > 0, "verify_exp_gt domain")
    partial = Fraction(1)
    term = Fraction(1)
    for j in range(1, terms + 1):
        term = frac_div(term * U, Fraction(j))
        partial += term
        if partial > target:
            return
    raise RuntimeError(f"Failed to certify exp({U}) > {target}")


def verify_exp_lt(U: Fraction, target: Fraction, terms: int = 55) -> None:
    """Certify exp(U) < target (i.e. log(target) > U) using exact Taylor remainder bound."""
    must(U > 0 and target > 0, "verify_exp_lt domain")
    partial = Fraction(1)
    term = Fraction(1)
    for j in range(1, terms + 1):
        term = frac_div(term * U, Fraction(j))
        partial += term
    # For j_max = terms with U < terms + 1, tail <= term * (U / (terms + 1 - U))
    must(U < Fraction(terms), "terms too small for remainder")
    tail = frac_div(term * U, Fraction(terms + 1) - U)
    must(partial + tail < target, f"Failed to certify exp({U}) < {target}")


# ---------------------------------------------------------------------------
# 1. Exact Multidegree & Degree Criterion Engine
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def vandermonde_coeffs(h: int) -> Tuple[int, int]:
    """Verify Vandermonde identities for proper finite/ruled and ambient sums."""
    finite = sum(math.comb(h, i) * math.comb(h - 1, i - 1) for i in range(1, h + 1))
    ruled = sum(math.comb(h, i) * math.comb(h - 1, i) for i in range(0, h))
    ambient = sum(math.comb(h, i) * math.comb(h - 2, i - 1) for i in range(1, h))
    must(finite == ruled == math.comb(2 * h - 1, h), f"proper Vandermonde h={h}")
    must(ambient == math.comb(2 * h - 2, h - 1), f"ambient Vandermonde h={h}")
    return finite, ambient


@lru_cache(maxsize=None)
def ruled_sum(d: int, h: int) -> int:
    """Reciprocal spanning degree sum R_{d,h}."""
    return h + sum(
        math.comb(h, j + 1) * max(math.comb(h - 1, j), d - 1 - j)
        for j in range(1, h)
    )


def balanced_degree_lb(d: int, k: int, h: int) -> int:
    """Proved lower bound D_h on D(A) = (k H_1 + H_2)^h . A (d >= 4, k >= 2)."""
    if h == 1:
        return 2 * k - 1 if d == 4 else 2 * k
    finite, ambient = vandermonde_coeffs(h)
    if h == d:
        return pow(k, d - 1) * ambient
    return pow(k, h - 1) * min(k * finite, ruled_sum(d, h))


@lru_cache(maxsize=None)
def enclose_delta(D: int, h: int, r: int) -> int:
    """Least integer a >= 0 with (a / SCALE)^h >= ((h + r - 1) / h)^h / D."""
    rhs = pow((h + r - 1) * SCALE, h)
    lhs = D * pow(h, h)
    lo, hi = 0, 2 * SCALE
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if lhs * pow(mid, h) >= rhs:
            hi = mid
        else:
            lo = mid
    must(lhs * pow(lo, h) < rhs <= lhs * pow(hi, h), f"enclose_delta bracket D={D}, h={h}, r={r}")
    return hi


def enclose_L(d: int, k: int, r: int) -> int:
    """Exact upper enclosure of L_r(d, k) * SCALE (overestimate < d)."""
    must(d >= 4 and k >= 2 and r in (1, 2), f"enclose_L domain d={d}, k={k}, r={r}")
    total = 0
    peak = 0
    for h in range(d, 0, -1):
        val = enclose_delta(balanced_degree_lb(d, k, h), h, r)
        if val > peak:
            peak = val
        total += peak
    return total


# ---------------------------------------------------------------------------
# 2. Stage 1: Exact Algebraic & Analytic Identities (d >= 512)
# ---------------------------------------------------------------------------

def certify_stage1() -> Dict[str, object]:
    # 1a. Vandermonde & R_{d,h} structural inequalities for 2 <= h < d <= 60
    for d in range(5, 61):
        for h in range(2, d):
            ch, _ = vandermonde_coeffs(h)
            rdh = ruled_sum(d, h)
            must(rdh >= ch, f"R_{{d,h}} >= C_h at d={d}, h={h}")
            must(rdh >= (d - h) * (pow(2, h) - 1 - h), f"R_{{d,h}} linear lower bound d={d}, h={h}")
    # 1b. Curve degree bound ceil(1 + d(k-1)/2) >= 2k for 5 <= d <= 50, 2 <= k <= 50
    for d in range(5, 51):
        for k in range(2, 51):
            must(2 + d * (k - 1) >= 4 * k - 1, f"curve bound d={d}, k={k}")
    # 1c. Central binomial lower bound C_h >= 4^h / (3.6 * sqrt(h)) for 9 <= h <= 600
    #     <=> 324 * h * C_h^2 >= 25 * 16^h (exact integer inequality!)
    for h in range(9, 601):
        ch = math.comb(2 * h - 1, h)
        must(324 * h * ch * ch >= 25 * pow(16, h), f"central binom bound h={h}")

    # 1d. Exact rational certification of every analytic constant for d >= 512!
    # Certify 6.238 < log(512) < 6.239 (hence L > 6.2 and u = log(2L) > 2.51!)
    L_lo = Fraction(6238, 1000)
    L_hi = Fraction(6239, 1000)
    verify_exp_lt(L_lo, Fraction(512))
    verify_exp_gt(L_hi, Fraction(512))
    must(L_lo > Fraction(62, 10), "L > 6.2")

    # Certify u = log(2 * L) > 2.51 at d = 512 (i.e. exp(2.51) < 2 * 6.238 = 12.476)
    u_lo = Fraction(251, 100)
    verify_exp_lt(u_lo, Fraction(2) * L_lo)
    # Certify u < 2.53 at d = 512 (i.e. exp(2.53) > 2 * 6.239 = 12.478)
    u_hi = Fraction(253, 100)
    verify_exp_gt(u_hi, Fraction(2) * L_hi)

    # Certify K <= 0.28 * d / r at d = 512: (512 + (5/4)*L_hi^2 + 6) / 4 <= 0.28 * 512
    K_r1_hi = frac_div(Fraction(512) + Fraction(5, 4) * L_hi * L_hi + Fraction(6), Fraction(4))
    must(K_r1_hi <= Fraction(28, 100) * Fraction(512), "K <= 0.28 d/r at d=512")

    # Certify log(3.6 * 0.28 / r) + r - 1 < 0.32 for r = 1, 2
    # r = 1: log(1.008) < 0.32  <=> exp(0.32) > 1.008
    verify_exp_gt(Fraction(32, 100), Fraction(1008, 1000))
    # r = 2: log(0.504) + 1 < 0.32 <=> log(1 / 0.504) > 0.68 <=> exp(0.68) < 1000 / 504
    verify_exp_lt(Fraction(68, 100), Fraction(1000, 504))

    # Certify first four suffix maxima sum: 4 + 6/sqrt(3) + (16/3)/10^{1/3} + 5/35^{1/4} < 12.1
    # Exact rational upper bounds via power inequalities:
    # 6/sqrt(3) = 2*sqrt(3) < 3465/1000  (since 3465^2 = 12006225 > 12000000 = 12 * 1000^2)
    t2_up = Fraction(3465, 1000)
    must(t2_up * t2_up > Fraction(12), "t2 upper")
    # (16/3)/10^{1/3} < 2476/1000 (since 2476^3 * 10 * 27 > 16^3 * 1000^3)
    t3_up = Fraction(2476, 1000)
    must((t3_up ** 3) * Fraction(10) > Fraction(16, 3) ** 3, "t3 upper")
    # 5/35^{1/4} < 2056/1000 (since 2056^4 * 35 > 5^4 * 1000^4)
    t4_up = Fraction(2056, 1000)
    must((t4_up ** 4) * Fraction(35) > Fraction(5) ** 4, "t4 upper")
    s4_up = Fraction(4) + t2_up + t3_up + t4_up
    must(s4_up < Fraction(121, 10), f"s4 < 12.1 failed: {s4_up}")

    # Certify T/H <= 0.63 and T/L <= 1.26 at d = 512 (both decrease for L >= 6.2)
    T_hi = L_hi + Fraction(32, 100) + frac_div(u_hi, Fraction(2))
    H_lo = Fraction(2) * L_lo
    must(frac_div(T_hi, H_lo) <= Fraction(63, 100), "T/H <= 0.63")
    must(frac_div(T_hi, L_lo) <= Fraction(126, 100), "T/L <= 1.26")

    # Certify endpoint correction e^{x(512)} * (2^{1/512} - 1) < 0.75 / 512
    # x(512) < (1.5 * L_hi + 0.32) / 512 < 19/1000; exp(19/1000) < 102/100;
    # 2^{1/512} < 1 + 70/51200 verified exactly by binary exponentiation below (since exp(0.7) > 2)
    x512_up = frac_div(Fraction(3, 2) * L_hi + Fraction(32, 100), Fraction(512))
    must(x512_up < Fraction(19, 1000), "x(512) < 0.019")
    verify_exp_lt(Fraction(19, 1000), Fraction(102, 100))
    # Verify (1 + 70/51200)^512 > 2 by binary exponentiation (exact Fraction!)
    base_2 = Fraction(51270, 51200)
    p512 = base_2
    for _ in range(9):
        p512 = p512 * p512
    must(p512 > Fraction(2), "2^{1/512} upper bound")
    end_corr = Fraction(102, 100) * Fraction(70, 51200)
    must(end_corr * Fraction(512) < Fraction(75, 100), "endpoint correction < 0.75/d")

    # Certify quadratic Taylor bound: exp(x) - 1 <= x + 0.64 * x^2 for 0 <= x <= 2/3
    # Sufficient: exp(2/3) - 1 - 2/3 <= 0.64 * (2/3)^2  <=>  exp(2/3) <= 1 + 2/3 + 0.64 * 4/9 = 1 + 2/3 + 64/225 = 439/225
    verify_exp_lt(Fraction(2, 3), Fraction(439, 225))

    # Certify final remainder at d = 512 using certified bounds L <= 6.239 and u >= 2.51:
    # 4.85 + (2.91 - u) * L - 0.32 * u - u^2 / 4 < 5
    rem_up = (
        Fraction(485, 100)
        + (Fraction(291, 100) - u_lo) * L_hi
        - Fraction(32, 100) * u_lo
        - frac_div(u_lo * u_lo, Fraction(4))
    )
    must(rem_up < Fraction(5), f"final remainder < 5 failed: {rem_up}")

    # Certify internal quartic (d = 4) endpoints: (r=2, d=4, k=2) and (r=1, d=4, k=4)
    # with D_1(4, k) = 2k - 1 and (D_2, D_3, D_4) = (4k, 10k^2, 20k^3)
    must([balanced_degree_lb(4, 2, h) for h in (1, 2, 3, 4)] == [3, 8, 40, 160], "quartic bin D_h")
    must([balanced_degree_lb(4, 4, h) for h in (1, 2, 3, 4)] == [7, 16, 160, 1280], "quartic uni D_h")
    q_bin = enclose_L(4, 2, 2)
    q_uni = enclose_L(4, 4, 1)
    must(q_bin < 2 * SCALE, f"quartic binary (4,2) failed: {q_bin}")
    must(q_uni < 1 * SCALE, f"quartic univariate (4,4) failed: {q_uni}")

    return {
        "vandermonde_and_Rdh_checked_d_up_to": 60,
        "curve_bound_checked_up_to": [50, 50],
        "central_binom_bound_checked_h_9_to": 600,
        "log_512_certified_interval": ["6.238", "6.239"],
        "s4_upper_bound": frac_to_dec_up(s4_up, 6),
        "d512_final_remainder_upper_bound": frac_to_dec_up(rem_up, 6),
        "d512_final_remainder_target": "5.000000",
        "quartic_d4_binary_k2_upper_bound": fmt_scaled(q_bin),
        "quartic_d4_univariate_k4_upper_bound": fmt_scaled(q_uni),
    }


# ---------------------------------------------------------------------------
# 3. Stage 2: Exact Integer Verification of Uniform Threshold (5 <= d <= 511)
# ---------------------------------------------------------------------------

def certify_stage2_uniform() -> Dict[str, object]:
    """Certify 4 r k >= d + (5/4)(log d)^2 + 6 implies L_r(d, k) < r for ALL 5 <= d <= 511."""
    results: Dict[str, object] = {}
    for r in (1, 2):
        worst_val = 0
        worst_d = 0
        for d in range(5, 512):
            m = d.bit_length() - 1
            q = 1 << m
            # Certified lower bound on 1000 * log(d):
            # log(2) > 693/1000 (verified via exp(0.693) < 2 below)
            low = 693 * m + (2000 * (d - q)) // (d + q)
            low += (2000 * pow(d - q, 3)) // (3 * pow(d + q, 3))
            numer = 4_000_000 * (d + 6) + 5 * low * low
            den = 16_000_000 * r
            k = (numer + den - 1) // den
            peak = 0
            total = 0
            for h in range(d, 0, -1):
                if h <= 32:
                    u = 4 * k * enclose_delta(balanced_degree_lb(d, k, h), h, r)
                else:
                    v = pow(4 * k, 2) * h * (4 if h == d else 1)
                    a = 7 * (v - 1).bit_length() + 20 * (r - 1)
                    b = 20 * h
                    must(2 * a <= b, f"exp range r={r}, d={d}, h={h}")
                    n_up = SCALE * (3 * b * b + 3 * a * b + 2 * a * a)
                    u = (n_up + 3 * b * b - 1) // (3 * b * b)
                if u > peak:
                    peak = u
                total += peak
            must(total < 4 * k * r * SCALE, f"uniform fail r={r}, d={d}, k={k}")
            bound_scaled = (total + 4 * k - 1) // (4 * k)
            if bound_scaled > worst_val:
                worst_val = bound_scaled
                worst_d = d
        key = "univariate_r1" if r == 1 else "binary_r2"
        results[key] = {
            "range": [5, 511],
            "max_L_upper_bound": fmt_scaled(worst_val),
            "target_strict_lt": f"{r}.0000000000",
            "attained_at_d": worst_d,
        }
    # Certify log(2) > 0.693 and log(2) < 0.7 used in Stage 2
    verify_exp_lt(Fraction(693, 1000), Fraction(2))
    verify_exp_gt(Fraction(7, 10), Fraction(2))
    return results


# ---------------------------------------------------------------------------
# 4. Stage 3: Full 1,598-Case Small-k Record Table (k = 2..20)
# ---------------------------------------------------------------------------

def certify_stage3_table() -> Dict[str, object]:
    bin_rows: List[Dict[str, object]] = []
    uni_rows: List[Dict[str, object]] = []
    total_cases = 0
    total_excluded_populated = 0
    total_excluded_dashed = 0

    for k, d_bin, d_uni in SMALL_K_TABLE:
        # Binary (r = 2): certify EVERY 5 <= d <= d_bin and EVERY excluded d_bin < d <= 8k
        worst_b = 0
        for d in range(5, d_bin + 1):
            val = enclose_L(d, k, 2)
            must(val < 2 * SCALE, f"binary k={k}, d={d} failed: {val}")
            if val > worst_b:
                worst_b = val
            total_cases += 1
        nxt_b = d_bin + 1
        val_nxt_b = enclose_L(nxt_b, k, 2)
        for d in range(nxt_b, 8 * k + 1):
            val_ex = enclose_L(d, k, 2)
            must(val_ex - d >= 2 * SCALE, f"binary exclusion k={k}, d={d} failed")
            total_excluded_populated += 1
        # Supplied historical benchmark formulas (Xiao/Hooley/Greaves) for reference only
        prev_bin = max((18 * k - 1) // 7, 2 * k + 2 if k <= 3 else (18 * k - 1) // 7)
        bin_rows.append({
            "k": k,
            "d_max": d_bin,
            "supplied_benchmark_max_d": prev_bin,
            "gain_over_benchmark": d_bin - prev_bin,
            "max_L2_upper_bound": fmt_scaled(worst_b),
            "next_d_lower_bound": fmt_scaled(val_nxt_b - nxt_b),
        })

        # Univariate (r = 1): certify EVERY 5 <= d <= d_uni and EVERY excluded d_uni < d <= 4k
        if d_uni is not None:
            worst_u = 0
            for d in range(5, d_uni + 1):
                val = enclose_L(d, k, 1)
                must(val < 1 * SCALE, f"univariate k={k}, d={d} failed: {val}")
                if val > worst_u:
                    worst_u = val
                total_cases += 1
            nxt_u = d_uni + 1
            val_nxt_u = enclose_L(nxt_u, k, 1)
            for d in range(nxt_u, 4 * k + 1):
                val_ex = enclose_L(d, k, 1)
                must(val_ex - d >= 1 * SCALE, f"univariate exclusion k={k}, d={d} failed")
                total_excluded_populated += 1
            # Supplied historical benchmark formulas (Browning/Lapkova-Xiao/OpenAI) for reference only
            browning_max = (4 * k - 1) // 3
            prev_uni = max(browning_max, k + 2 if k <= 6 else browning_max)
            uni_rows.append({
                "k": k,
                "d_max": d_uni,
                "supplied_benchmark_max_d": prev_uni,
                "gain_over_benchmark": d_uni - prev_uni,
                "max_L1_upper_bound": fmt_scaled(worst_u),
                "next_d_lower_bound": fmt_scaled(val_nxt_u - nxt_u),
            })
        else:
            for d in range(5, 4 * k + 1):
                val_ex = enclose_L(d, k, 1)
                must(val_ex - d >= 1 * SCALE, f"univariate dashed exclusion k={k}, d={d} failed")
                total_excluded_dashed += 1

    must(total_cases == 1598, f"expected 1598 table cases, got {total_cases}")
    must(total_excluded_populated == 746, f"expected 746 excluded populated cases, got {total_excluded_populated}")
    must(total_excluded_dashed == 12, f"expected 12 excluded dashed cases, got {total_excluded_dashed}")
    return {
        "total_cases_certified": total_cases,
        "total_excluded_populated_certified": total_excluded_populated,
        "total_excluded_dashed_certified": total_excluded_dashed,
        "binary_table": bin_rows,
        "univariate_table": uni_rows,
    }


# ---------------------------------------------------------------------------
# 5. Stage 4: Empirical Sanity Checks on Breakthrough Examples Beyond Prior Art
# ---------------------------------------------------------------------------

def sieve_primes(limit: int) -> List[int]:
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i :: i] = bytearray(len(is_p[i * i :: i]))
    return [i for i, v in enumerate(is_p) if v]


def is_kfree_up_to_primes(val: int, k: int, primes: List[int]) -> bool:
    """Finite prime-cutoff sieve helper (checks p^k | val only for supplied primes)."""
    v = abs(val)
    if v == 0:
        return False
    for p in primes:
        pk = pow(p, k)
        if pk > v:
            break
        if v % pk == 0:
            return False
    return True


def certify_stage4_empirical() -> Dict[str, object]:
    small_p = sieve_primes(400)

    # 1. Binary cubefree d=10: F(s, t) = s^10 + 2*t^10 (finite sieve p <= 400)
    W_bin = 50
    bin_tot = 0
    bin_ok = 0
    for s in range(1, W_bin + 1):
        s10 = pow(s, 10)
        for t in range(1, W_bin + 1):
            bin_tot += 1
            if is_kfree_up_to_primes(s10 + 2 * pow(t, 10), 3, small_p):
                bin_ok += 1

    # 2. Univariate 5-free d=9: f(n) = n^9 + 2 (finite sieve p <= 400)
    W_uni = 2000
    uni_ok = sum(1 for n in range(1, W_uni + 1) if is_kfree_up_to_primes(pow(n, 9) + 2, 5, small_p))

    # 3. Prime arguments 5-free d=9: f(q) = q^9 + 2 for primes q <= 25000 (finite sieve p <= 400)
    primes_25k = sieve_primes(25000)
    prime_uni_ok = sum(1 for q in primes_25k if is_kfree_up_to_primes(pow(q, 9) + 2, 5, small_p))

    # 4. Prime pairs cubefree d=10: F(q1, q2) = q1^10 + 2*q2^10 for primes q1, q2 <= 400 (finite sieve p <= 400)
    primes_400 = sieve_primes(400)
    pp_tot = 0
    pp_ok = 0
    for q1 in primes_400:
        q1_10 = pow(q1, 10)
        for q2 in primes_400:
            pp_tot += 1
            if is_kfree_up_to_primes(q1_10 + 2 * pow(q2, 10), 3, small_p):
                pp_ok += 1

    must(bin_ok > 1400 and uni_ok > 1900 and prime_uni_ok > 2600 and pp_ok > 5000,
         f"empirical counts too low: bin={bin_ok}, uni={uni_ok}, p_uni={prime_uni_ok}, pp={pp_ok}")
    return {
        "binary_s10_plus_2t10_cubefree_box50": {
            "total": bin_tot,
            "kfree_count": bin_ok,
            "ratio_dec": frac_to_dec_up(Fraction(bin_ok, bin_tot), 5),
        },
        "univariate_n9_plus_2_5free_2000": {
            "total": W_uni,
            "kfree_count": uni_ok,
            "ratio_dec": frac_to_dec_up(Fraction(uni_ok, W_uni), 5),
        },
        "prime_arg_q9_plus_2_5free_25000": {
            "total_primes": len(primes_25k),
            "kfree_count": prime_uni_ok,
            "ratio_dec": frac_to_dec_up(Fraction(prime_uni_ok, len(primes_25k)), 5),
        },
        "prime_pair_q1_10_plus_2q2_10_cubefree_400": {
            "total_prime_pairs": pp_tot,
            "kfree_count": pp_ok,
            "ratio_dec": frac_to_dec_up(Fraction(pp_ok, pp_tot), 5),
        },
    }


def main() -> None:
    print("Stage 1: Exact algebraic identities & d >= 512 analytic inequalities...")
    s1 = certify_stage1()
    print(f"  OK: s4 <= {s1['s4_upper_bound']} < 12.1; d=512 remainder <= {s1['d512_final_remainder_upper_bound']} < 5")

    print("Stage 2: Exact integer uniform range check (5 <= d <= 511, r = 1, 2)...")
    s2 = certify_stage2_uniform()
    print(f"  OK: r=1 max <= {s2['univariate_r1']['max_L_upper_bound']} < 1; "
          f"r=2 max <= {s2['binary_r2']['max_L_upper_bound']} < 2")

    print("Stage 3: Exact integer 1,598-case small-k record table (k = 2..20)...")
    s3 = certify_stage3_table()
    print(f"  OK: {s3['total_cases_certified']} cases certified (binary up to d=127, univariate up to d=59)")

    print("Stage 4: Concrete empirical breakthrough checks (integers, primes, prime pairs)...")
    s4 = certify_stage4_empirical()
    print(f"  OK: {s4}")

    out = {
        "schema_version": "2.0.0",
        "paper": (
            "Paper 21: Power-Free Values of Polynomials and Binary Forms via "
            "Balanced Polarization and Reciprocal Projection"
        ),
        "stage1_identities_and_d512_analytic": s1,
        "stage2_uniform_5_to_511": s2,
        "stage3_small_k_record_table": s3,
        "stage4_empirical_sanity_checks": s4,
    }

    out_path = Path(__file__).resolve().parent.parent.joinpath("results", "paper21_certificates.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(out, indent=2, sort_keys=True) + "\n"
    out_path.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"Wrote {out_path} (SHA-256: {digest})")


if __name__ == "__main__":
    main()
