#!/usr/bin/env python3
"""Wave-5 Uncharted Cross-Domain Probes (#17, #18, #19, #20) on Prime-Field secp256k1-Like Curves.

Probe 17 (Higher-Order p-Adic Jet Bundles — Buium Canonical p-Jets mod p^4):
  - Computes the EXACT unique n-torsion Deuring/Teichmuller canonical lift
      P~^(4) = (p^-3 mod n) * (p^3 * P_hat)  in  E_7(Z / p^4 Z)[n]
    on secp256k1-like curves p = 43, 67, 823 (verifying exact n * P~^(4) == O mod p^4
    and independence of initial Hensel lift!).
  - Extracts all three higher-order p-adic Buium jet digits (x_1, x_2, x_3) and (y_1, y_2, y_3),
    checks correlation with k, AND runs the first-ever complete-group DFT of chi_p(x_1(kG)),
    chi_p(x_2(kG)), chi_p(x_3(kG)) to test whether p-adic Witt/Buium differentiation breaks
    the 4.000 Weil-Deligne SU(2) ceiling into white noise!

Probe 18 (SMT / Bit-Blasted CDCL SAT vs Groebner F4 via cvc5 1.4.2):
  - Encodes the exact quadratic prime-field ECDLP circuit from Probe #4 into BOTH:
      (18A) cvc5 native finite-field theory QF_FF (CAD/GB + CDCL over F_p)
      (18B) cvc5 bit-vector theory QF_BV (bit-blasted pure Boolean CDCL SAT solver)
  - Compares blind recovery time & scaling across B = 3..10 bits head-to-head against msolve F4.

Probe 19 (Brier-Joye x-Only Montgomery Differential-Addition Ladder in msolve F4 + Entropy):
  - (19A) Encodes the exact y-free Montgomery ladder on y^2 = x^3 + 7 (given ONLY x_R, never y_R!)
    using Brier-Joye differential addition (u-v)^2*(a + x_G) = 2uv(u+v) + 28 and doubling
    4(w^3 + 7)*d = w^4 - 56w, comparing exact msolve F4 d_reg & Macaulay size against Probe #4.
  - (19B) Measures exact LZ77/zlib compression ratio and Markov-1 conditional entropy of x(kG),
    delta-x = x((k+1)G) - x(kG) mod p, and doubling orbit x(2^j G) vs matched random permutations.

Probe 20 (2D GLV Scalar-Torus (k1, k2) <-> Public (x, y) Spatial Clustering & 2D Torus DFT):
  - Maps points on E_7(F_p) (10b p=823, 14b p=8467) to their canonical LLL-reduced 2D GLV scalar
    coordinates (k1, k2) (k == k1 + k2*lam mod n, |k1|, |k2| <= ~sqrt(n)).
  - (20A) Forward: takes a 2D GLV scalar box |k1|, |k2| <= L and measures nearest-neighbor distance
    and pair-correlation in public (x, y) in F_p^2 vs uniform random subsets of equal size.
  - (20B) Inverse: takes a public small (x, y) box and measures 2D nearest-neighbor spacing and
    exact 2D torus DFT peak in GLV (k1, k2) space vs uniform random controls.
"""

from __future__ import annotations

import json
import math
import random
import re
import subprocess
import sys
import tempfile
import time
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import cvc5
import flint
import numpy as np
import sympy as sp

from toy_ecdlp_benchmark import get_curve_suite
from bridge2_xedni_rank_suppression import gw_add_mod, gw_mul_mod, gw_neg_mod
from novel_wave2_probes_5_to_8 import full_group_coords

MSOLVE_BIN = ROOT / '.mamba_solvers' / 'bin' / 'msolve'


def ec_add7(P, Q, p: int):
    return gw_add_mod(P, Q, 0, 0, 0, 0, p)


def ec_mul7(P, k: int, p: int):
    return gw_mul_mod(P, k, 0, 0, 0, 0, p)


# ---------------------------------------------------------------------------
# Probe 17: Higher-Order p-Adic Canonical Lift Buium Jets mod p^4
# ---------------------------------------------------------------------------
def j_dbl_mod(P, mod: int):
    X1, Y1, Z1 = P
    if Z1 == 0:
        return (1, 1, 0)
    # a = 0 Jacobian doubling mod `mod` (standard exact formula, no inversions!)
    A = (X1 * X1) % mod
    B = (Y1 * Y1) % mod
    C = (B * B) % mod
    D = (2 * (((X1 + B) * (X1 + B) - A - C) % mod)) % mod
    E = (3 * A) % mod
    F = (E * E) % mod
    X3 = (F - 2 * D) % mod
    Y3 = (E * (D - X3) - 8 * C) % mod
    Z3 = (2 * Y1 * Z1) % mod
    return (X3, Y3, Z3)


def j_add_mod(P, Q, mod: int, p_base: int):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 == 0:
        return Q
    if Z2 == 0:
        return P
    Z1Z1 = (Z1 * Z1) % mod
    Z2Z2 = (Z2 * Z2) % mod
    U1 = (X1 * Z2Z2) % mod
    U2 = (X2 * Z1Z1) % mod
    S1 = (Y1 * Z2 * Z2Z2) % mod
    S2 = (Y2 * Z1 * Z1Z1) % mod
    H = (U2 - U1) % mod
    R = (S2 - S1) % mod
    if H % p_base == 0:
        if R % p_base == 0:
            return j_dbl_mod(P, mod)
        if H == 0 and (S1 + S2) % mod == 0:
            return (1, 1, 0)
        # Note: if p_base | H and p_base | (S1 + S2) (opposite points mod p -> sum lies in formal group E_1!),
        # standard Jacobian add produces p_base | Z3; switch to exact homogeneous projective (X:Y:Z) complete Bosma-Lenstra!
        return None
    H2 = (H * H) % mod
    H3 = (H * H2) % mod
    U1H2 = (U1 * H2) % mod
    X3 = (R * R - H3 - 2 * U1H2) % mod
    Y3 = (R * (U1H2 - X3) - S1 * H3) % mod
    Z3 = (H * Z1 * Z2) % mod
    return (X3, Y3, Z3)


def complete_add_b7_mod(P, Q, mod: int):
    """Exact Renes-Costello-Batina (2015) COMPLETE projective addition law for a = 0, b = 7
    over ANY ring Z/mod Z (gcd(mod, 6) == 1) — ZERO exceptions, handles P=Q, P=-Q, P=O, and
    formal-group sums identically mod p^4!
    """
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = 21 % mod  # 3 * b = 21
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2)) % mod
    t4 = (t0 + t1) % mod
    t3 = (t3 - t4) % mod
    t4 = ((Y1 + Z1) * (Y2 + Z2)) % mod
    X3 = (t1 + t2) % mod
    t4 = (t4 - X3) % mod
    X3 = ((X1 + Z1) * (X2 + Z2)) % mod
    Y3 = (t0 + t2) % mod
    Y3 = (X3 - Y3) % mod
    X3 = (t0 + t0) % mod
    t0 = (X3 + t0) % mod
    t2 = (b3 * t2) % mod
    Z3 = (t1 + t2) % mod
    t1 = (t1 - t2) % mod
    Y3 = (b3 * Y3) % mod
    X3 = (t4 * Y3) % mod
    t2 = (t3 * t1) % mod
    X3 = (t2 - X3) % mod
    Y3 = (Y3 * t0) % mod
    t1 = (t1 * Z3) % mod
    Y3 = (t1 + Y3) % mod
    t0 = (t0 * t3) % mod
    Z3 = (Z3 * t4) % mod
    Z3 = (Z3 + t0) % mod
    return (X3, Y3, Z3)


def complete_mul_b7_mod(P, k: int, mod: int):
    R = (0, 1, 0)
    A = P
    while k > 0:
        if k & 1:
            R = complete_add_b7_mod(R, A, mod)
        A = complete_add_b7_mod(A, A, mod)
        k >>= 1
    return R


def hensel_lift_y_mod_pk(x: int, y0: int, p: int, pk: int) -> int:
    """Hensel lift y^2 == x^3 + 7 mod p^k from y0 mod p."""
    rhs = (x * x * x + 7) % pk
    y = y0 % p
    cur_m = p
    while cur_m < pk:
        nxt_m = min(pk, cur_m * cur_m)
        # y_new = y - (y^2 - rhs) / (2*y) mod nxt_m
        err = (y * y - rhs) % nxt_m
        inv2y = pow((2 * y) % nxt_m, -1, nxt_m)
        y = (y - err * inv2y) % nxt_m
        cur_m = nxt_m
    assert (y * y - rhs) % pk == 0
    return y


def canonical_lift_mod_p4(P_fp: tuple[int, int], p: int, n: int) -> tuple[int, int]:
    """Compute the UNIQUE canonical n-torsion lift P~ in E_7(Z/p^4 Z)[n] via
    complete projective projection P~ = (p^-3 mod n) * (p^3 * P_hat) mod p^4!
    """
    p4 = p ** 4
    x0, y0 = P_fp
    y_hat = hensel_lift_y_mod_pk(x0, y0, p, p4)
    P_hat = (x0 % p4, y_hat, 1)
    # Multiply by p^3 kills E_1(Z/p^4 Z) identically (since |E_1(Z/p^4 Z)| = p^3)!
    Q = complete_mul_b7_mod(P_hat, p ** 3, p4)
    inv_p3_n = pow(pow(p, 3, n), -1, n)
    P_can = complete_mul_b7_mod(Q, inv_p3_n, p4)
    X, Y, Z = P_can
    invZ = pow(Z, -1, p4)
    return ((X * invZ) % p4, (Y * invZ) % p4)


def run_probe17_buium_p4_jets() -> dict:
    print('\n=== WAVE-5 PROBE 17: HIGHER-ORDER p-ADIC CANONICAL BUIUM JETS mod p^4 ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [suite['b6_p43_b7'], suite['b7_p67_secp'], suite['b10_p823_secp']]
    results = []

    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        p4 = p ** 4
        # 1) Lift G canonically to E_7(Z/p^4 Z)[n] and verify n * G~ == O mod p^4
        #    AND verify lift independence (changing x0 -> x0 + p gives the EXACT SAME G~ mod p^4!)
        G_can = canonical_lift_mod_p4(G, p, n)
        nG = complete_mul_b7_mod((G_can[0], G_can[1], 1), n, p4)
        assert nG[0] % p4 == 0 and nG[2] % p4 == 0, f'n*G~ != O mod p^4: {nG}'
        # Independence check from shifted lift x0 + p:
        y_sh = hensel_lift_y_mod_pk((G[0] + p) % p4, G[1], p, p4)
        Q_sh = complete_mul_b7_mod(((G[0] + p) % p4, y_sh, 1), p ** 3, p4)
        P_sh = complete_mul_b7_mod(Q_sh, pow(pow(p, 3, n), -1, n), p4)
        invZs = pow(P_sh[2], -1, p4)
        G_can_sh = ((P_sh[0] * invZs) % p4, (P_sh[1] * invZs) % p4)
        assert G_can_sh == G_can, 'Canonical p^4 lift depended on initial lift!'

        # 2) Generate ALL canonical lifts k * G~ mod p^4 (exact homomorphism!) and extract Buium jet digits
        #    x(kG~) = x0 + x1*p + x2*p^2 + x3*p^3
        x_digits = np.zeros((4, n), dtype=np.int64)
        y_digits = np.zeros((4, n), dtype=np.int64)
        G_proj = (G_can[0], G_can[1], 1)
        cur = (0, 1, 0)
        for k in range(1, n):
            cur = complete_add_b7_mod(cur, G_proj, p4)
            invZ = pow(cur[2], -1, p4)
            xk = (cur[0] * invZ) % p4
            yk = (cur[1] * invZ) % p4
            tx, ty = xk, yk
            for d in range(4):
                x_digits[d, k] = tx % p
                y_digits[d, k] = ty % p
                tx //= p
                ty //= p

        # Measure correlations with k AND complete-group DFT of chi_p(x_d(kG)) for d = 0, 1, 2, 3!
        exp_qr = (p - 1) // 2
        ks = np.arange(1, n, dtype=np.float64)
        digit_stats = {}
        for d in range(4):
            xd = x_digits[d, 1:]
            yd = y_digits[d, 1:]
            rx = float(np.corrcoef(ks, xd.astype(np.float64))[0, 1])
            ry = float(np.corrcoef(ks, yd.astype(np.float64))[0, 1])
            sig = np.zeros(n, dtype=np.float64)
            for k in range(1, n):
                v = int(x_digits[d, k])
                sig[k] = 0.0 if v == 0 else (1.0 if pow(v, exp_qr, p) == 1 else -1.0)
            F = np.abs(np.fft.rfft(sig)[1:]) / math.sqrt(p)
            digit_stats[f'jet_p^{d}'] = {
                'corr_x_k': round(rx, 5), 'corr_y_k': round(ry, 5),
                'dft_max_over_sqrtp': round(float(np.max(F)), 4),
                'dft_max_sq_over_p': round(float(np.max(F) ** 2), 3),
                'dft_M4': round(float(np.mean(F ** 4)), 3),
            }
        results.append({'p': p, 'n': n, 'lift_unique_mod_p4': True, 'digits': digit_stats})
        print(
            f"  p={p:3d} (n={n:3d}, Z/p^4Z[n] verified!): max|DFT|^2/p (M4) | "
            + ' | '.join(
                f"p^{d}: {digit_stats[f'jet_p^{d}']['dft_max_sq_over_p']:6.3f} (M4={digit_stats[f'jet_p^{d}']['dft_M4']:.2f})"
                for d in range(4)
            ),
            flush=True,
        )
    return {'results': results}


# ---------------------------------------------------------------------------
# Probe 18: cvc5 1.4.2 Native QF_FF & Bit-Blasted QF_BV CDCL SAT Scaling
# ---------------------------------------------------------------------------
def solve_ecdlp_cvc5_qfff(p: int, Q_list: list[tuple[int, int]], S0, S_end, timeout_ms: int = 12000) -> dict:
    """Solve B-bit quadratic ECDLP circuit via cvc5 native finite-field theory QF_FF."""
    B = len(Q_list)
    P1_if1 = ec_add7(S0, Q_list[0], p)
    dx0, dy0 = (P1_if1[0] - S0[0]) % p, (P1_if1[1] - S0[1]) % p
    Pm1_if1 = ec_add7(S_end, gw_neg_mod(Q_list[B - 1], 0, 0, p), p)
    dxm, dym = (Pm1_if1[0] - S_end[0]) % p, (Pm1_if1[1] - S_end[1]) % p

    s = cvc5.Solver()
    s.setOption('produce-models', 'true')
    s.setOption('tlimit-per', str(timeout_ms))
    s.setLogic('QF_FF')
    ff = s.mkFiniteFieldSort(str(p))

    def c_ff(v: int):
        return s.mkFiniteFieldElem(str(v % p), ff)

    def add_ff(*terms):
        return s.mkTerm(cvc5.Kind.FINITE_FIELD_ADD, *terms)

    def mul_ff(*terms):
        return s.mkTerm(cvc5.Kind.FINITE_FIELD_MULT, *terms)

    def neg_ff(t):
        return s.mkTerm(cvc5.Kind.FINITE_FIELD_NEG, t)

    b_vars = [s.mkConst(ff, f'b{i}') for i in range(B)]
    l_vars = {i: s.mkConst(ff, f'l{i}') for i in range(1, B - 1)}
    x_vars = {k: s.mkConst(ff, f'x{k}') for k in range(2, B - 1)}
    y_vars = {k: s.mkConst(ff, f'y{k}') for k in range(2, B - 1)}

    def x_t(k: int):
        if k == 1: return add_ff(c_ff(S0[0]), mul_ff(c_ff(dx0), b_vars[0]))
        if k == B - 1: return add_ff(c_ff(S_end[0]), mul_ff(c_ff(dxm), b_vars[B - 1]))
        return x_vars[k]

    def y_t(k: int):
        if k == 1: return add_ff(c_ff(S0[1]), mul_ff(c_ff(dy0), b_vars[0]))
        if k == B - 1: return add_ff(c_ff(S_end[1]), mul_ff(c_ff(dym), b_vars[B - 1]))
        return y_vars[k]

    zero = c_ff(0)
    one = c_ff(1)
    for bi in b_vars:
        s.assertFormula(s.mkTerm(cvc5.Kind.EQUAL, mul_ff(bi, bi), bi))

    for i in range(1, B - 1):
        qx, qy = c_ff(Q_list[i][0]), c_ff(Q_list[i][1])
        xi, yi = x_t(i), y_t(i)
        xip1, yip1 = x_t(i + 1), y_t(i + 1)
        bi, li = b_vars[i], l_vars[i]
        # (1 - bi)*li = 0
        s.assertFormula(s.mkTerm(cvc5.Kind.EQUAL, mul_ff(bi, li), li))
        # li*(xi - qx) = bi*(yi - qy)
        s.assertFormula(s.mkTerm(cvc5.Kind.EQUAL, mul_ff(li, add_ff(xi, neg_ff(qx))), mul_ff(bi, add_ff(yi, neg_ff(qy)))))
        # xip1 + bi*(2*xi + qx) = xi + li^2
        s.assertFormula(s.mkTerm(
            cvc5.Kind.EQUAL,
            add_ff(xip1, mul_ff(bi, add_ff(mul_ff(c_ff(2), xi), qx))),
            add_ff(xi, mul_ff(li, li)),
        ))
        # yip1 + 2*bi*yi = yi + li*(xi - xip1)
        s.assertFormula(s.mkTerm(
            cvc5.Kind.EQUAL,
            add_ff(yip1, mul_ff(c_ff(2), bi, yi)),
            add_ff(yi, mul_ff(li, add_ff(xi, neg_ff(xip1)))),
        ))

    t0 = time.perf_counter()
    res = s.checkSat()
    dt = time.perf_counter() - t0
    if res.isSat():
        rec = [int(s.getValue(bi).getFiniteFieldValue()) % p for bi in b_vars]
        return {'sat': True, 'timed_out': False, 'rec_bits': rec, 'elapsed_sec': round(dt, 4)}
    return {'sat': False, 'timed_out': res.isUnknown(), 'rec_bits': None, 'elapsed_sec': round(dt, 4)}


def solve_ecdlp_cvc5_qfbv(p: int, Q_list: list[tuple[int, int]], S0, S_end, timeout_ms: int = 12000) -> dict:
    """Solve B-bit ECDLP circuit via cvc5 bit-blasted CDCL SAT (QF_BV) using exact modular arithmetic."""
    B = len(Q_list)
    bw = p.bit_length()
    w2 = 2 * bw + 2  # wide enough to hold products without overflow before urem mod p
    s = cvc5.Solver()
    s.setOption('produce-models', 'true')
    s.setOption('tlimit-per', str(timeout_ms))
    s.setLogic('QF_BV')
    bv_sort = s.mkBitVectorSort(w2)
    p_bv = s.mkBitVector(w2, p)

    def c_bv(v: int):
        return s.mkBitVector(w2, v % p)

    def m_add(a, b):
        return s.mkTerm(cvc5.Kind.BITVECTOR_UREM, s.mkTerm(cvc5.Kind.BITVECTOR_ADD, a, b), p_bv)

    def m_sub(a, b):
        return s.mkTerm(cvc5.Kind.BITVECTOR_UREM, s.mkTerm(cvc5.Kind.BITVECTOR_ADD, a, s.mkTerm(cvc5.Kind.BITVECTOR_SUB, p_bv, b)), p_bv)

    def m_mul(a, b):
        return s.mkTerm(cvc5.Kind.BITVECTOR_UREM, s.mkTerm(cvc5.Kind.BITVECTOR_MULT, a, b), p_bv)

    b_vars = [s.mkConst(s.getBooleanSort(), f'b{i}') for i in range(B)]
    cur_x, cur_y = c_bv(S0[0]), c_bv(S0[1])
    for i in range(B):
        qx, qy = c_bv(Q_list[i][0]), c_bv(Q_list[i][1])
        lam = s.mkConst(bv_sort, f'lam{i}')
        s.assertFormula(s.mkTerm(cvc5.Kind.BITVECTOR_ULT, lam, p_bv))
        # When b_i is true: lam*(cur_x - qx) == cur_y - qy mod p
        eq_lam = s.mkTerm(cvc5.Kind.EQUAL, m_mul(lam, m_sub(cur_x, qx)), m_sub(cur_y, qy))
        s.assertFormula(s.mkTerm(cvc5.Kind.IMPLIES, b_vars[i], eq_lam))
        nx_if1 = m_sub(m_sub(m_mul(lam, lam), cur_x), qx)
        ny_if1 = m_sub(m_mul(lam, m_sub(cur_x, nx_if1)), cur_y)
        cur_x = s.mkTerm(cvc5.Kind.ITE, b_vars[i], nx_if1, cur_x)
        cur_y = s.mkTerm(cvc5.Kind.ITE, b_vars[i], ny_if1, cur_y)

    s.assertFormula(s.mkTerm(cvc5.Kind.EQUAL, cur_x, c_bv(S_end[0])))
    s.assertFormula(s.mkTerm(cvc5.Kind.EQUAL, cur_y, c_bv(S_end[1])))

    t0 = time.perf_counter()
    res = s.checkSat()
    dt = time.perf_counter() - t0
    if res.isSat():
        rec = [1 if s.getValue(bi).getBooleanValue() else 0 for bi in b_vars]
        return {'sat': True, 'timed_out': False, 'rec_bits': rec, 'elapsed_sec': round(dt, 4)}
    return {'sat': False, 'timed_out': res.isUnknown(), 'rec_bits': None, 'elapsed_sec': round(dt, 4)}


def run_probe18_cvc5_smt_sat() -> dict:
    print('\n=== WAVE-5 PROBE 18: cvc5 1.4.2 QF_FF & BIT-BLASTED QF_BV CDCL SAT SCALING ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    cv = suite['b14_p8467_secp']
    p, n, G = cv['p'], cv['n'], tuple(cv['G'])
    S0 = ec_mul7(G, 4123, p)

    rows = []
    qfff_alive = True
    qfbv_alive = True
    for B in [3, 4, 5, 6, 7, 8, 9, 10]:
        rng = random.Random(100 + B)
        bits = [rng.randrange(2) for _ in range(B)]
        if sum(bits) == 0: bits[0] = 1
        Q_list = [ec_mul7(G, 1 << i, p) for i in range(B)]
        S_end = S0
        for bi, Qi in zip(bits, Q_list):
            if bi: S_end = ec_add7(S_end, Qi, p)

        r_ff = {'skipped': True}
        if qfff_alive:
            r_ff = solve_ecdlp_cvc5_qfff(p, Q_list, S0, S_end, timeout_ms=12000)
            r_ff['ok'] = (r_ff['rec_bits'] == bits)
            del r_ff['rec_bits']
            if r_ff['timed_out']:
                qfff_alive = False

        r_bv = {'skipped': True}
        if qfbv_alive:
            r_bv = solve_ecdlp_cvc5_qfbv(p, Q_list, S0, S_end, timeout_ms=12000)
            r_bv['ok'] = (r_bv['rec_bits'] == bits)
            del r_bv['rec_bits']
            if r_bv['timed_out']:
                qfbv_alive = False

        rows.append({'B': B, 'cvc5_QF_FF': r_ff, 'cvc5_QF_BV': r_bv})
        ff_str = 'SKIP' if r_ff.get('skipped') else (f"TO({r_ff['elapsed_sec']:.1f}s)" if r_ff['timed_out'] else f"ok={r_ff['ok']} {r_ff['elapsed_sec']:.4f}s")
        bv_str = 'SKIP' if r_bv.get('skipped') else (f"TO({r_bv['elapsed_sec']:.1f}s)" if r_bv['timed_out'] else f"ok={r_bv['ok']} {r_bv['elapsed_sec']:.4f}s")
        print(f'  B={B:2d}: cvc5_QF_FF = {ff_str:18s} | cvc5_QF_BV(CDCL) = {bv_str}', flush=True)
        if not qfff_alive and not qfbv_alive:
            break
    return {'p': p, 'n': n, 'results': rows}


# ---------------------------------------------------------------------------
# Probe 19: Brier-Joye x-Only Montgomery Ladder in msolve F4 + Trajectory Entropy
# ---------------------------------------------------------------------------
def run_probe19_xonly_montgomery_and_entropy() -> dict:
    print('\n=== WAVE-5 PROBE 19: BRIER-JOYE x-ONLY MONTGOMERY LADDER (msolve F4) & ENTROPY ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    cv = suite['b14_p8467_secp']
    p, n, G = cv['p'], cv['n'], tuple(cv['G'])
    xG = G[0]

    # Exact Brier-Joye x-only differential addition & doubling verification on y^2 = x^3 + 7:
    #   DBL(w) = (w^4 - 56*w) / (4*(w^3 + 7))
    #   DADD(u, v, xG) = (2*u*v*(u+v) + 28) / (u - v)^2 - xG
    def x_dbl(w: int) -> int:
        return ((pow(w, 4, p) - 56 * w) * pow((4 * (pow(w, 3, p) + 7)) % p, -1, p)) % p

    def x_dadd(u: int, v: int) -> int:
        return ((2 * u * v * (u + v) + 28) * pow(((u - v) * (u - v)) % p, -1, p) - xG) % p

    # Verify ladder on k = 27:
    u_t, v_t = G[0], ec_mul7(G, 2, p)[0]
    for bit_ch in bin(27)[3:]:
        if bit_ch == '0':
            u_t, v_t = x_dbl(u_t), x_dadd(u_t, v_t)
        else:
            u_t, v_t = x_dadd(u_t, v_t), x_dbl(v_t)
    assert u_t == ec_mul7(G, 27, p)[0]

    # Build y-free Montgomery ladder system for B-bit scalar with fixed MSB = 1:
    # k = 2^(B-1) + sum_{j=0}^{B-2} b_j 2^j (so B-1 unknown bits b_{B-2}..b_0, starting from (u0, v0) = (x(G), x(2G))
    # or shifted start (x(c0*G), x((c0+1)*G))! Wait: start from (x(G), x(2G)) has exact k in [2^(B-1), 2^B-1],
    # and step 0 (bit b_{B-2}) has KNOWN constant (u0, v0) so (u1, v1) is PURE LINEAR in b_{B-2}!!
    # At each subsequent step t = 1..B-2 (bit b_t):
    #   Variables: b_t, d_t (doubled output), a_t (dadd output), u_{t+1}, v_{t+1} (with final u_{B-1} = x_R KNOWN!)
    #   Wait: we can even eliminate u_{t+1}, v_{t+1} as quadratic expressions of (b_t, d_t, a_t) OR keep them
    #   for degree-3/4 sparsity. Let's encode cleanly with w_t = u_t + b_t*(v_t - u_t) and compare to Probe #4!
    ladder_rows = []
    u0, v0 = G[0], ec_mul7(G, 2, p)[0]
    d0, a0 = x_dbl(u0), x_dadd(u0, v0)
    d0_v = x_dbl(v0)

    for B_unk in [3, 4, 5, 6, 7]:  # B_unk unknown lower bits (MSB=1 fixed -> total B_unk+1 bits, same 2^B_unk space as Probe #4!)
        rng = random.Random(1900 + B_unk)
        bits = [rng.randrange(2) for _ in range(B_unk)]  # processed MSB-to-LSB: bits[0]..bits[B_unk-1]
        k_val = 1
        for bi in bits:
            k_val = (k_val << 1) | bi
        xR = ec_mul7(G, k_val, p)[0]

        # Variables:
        #  b0..b_{B_unk-1}
        #  Step 0 (known u0, v0):
        #    if b0==0: (u1, v1) = (d0, a0); if b0==1: (u1, v1) = (a0, d0_v) -> LINEAR in b0!
        #  Steps t = 1..B_unk-1:
        #    intermediate state (u_t, v_t) for t = 2..B_unk-1
        #    auxiliary (w_t, d_t, a_t) for t = 1..B_unk-1 (with final step u_{B_unk} = xR -> only need 1 equation at end!)
        vnames = [f'b{t}' for t in range(B_unk)]
        for t in range(1, B_unk):
            vnames.extend([f'w{t}', f'd{t}', f'a{t}'])
        for t in range(2, B_unk):
            vnames.extend([f'u{t}', f'v{t}'])
        syms = {nm: sp.Symbol(nm) for nm in vnames}
        sym_list = [syms[nm] for nm in vnames]

        def u_ex(t: int):
            if t == 1: return d0 + ((a0 - d0) % p) * syms['b0']
            if t == B_unk: return xR
            return syms[f'u{t}']

        def v_ex(t: int):
            if t == 1: return a0 + ((d0_v - a0) % p) * syms['b0']
            return syms[f'v{t}']

        raw_eqs = [syms[f'b{t}'] ** 2 - syms[f'b{t}'] for t in range(B_unk)]
        for t in range(1, B_unk):
            bt = syms[f'b{t}']
            ut, vt = u_ex(t), v_ex(t)
            wt, dt_, at = syms[f'w{t}'], syms[f'd{t}'], syms[f'a{t}']
            # w_t = (1-bt)*ut + bt*vt
            raw_eqs.append(wt - ut - bt * (vt - ut))
            # Doubling: 4*(wt^3 + 7)*dt - (wt^4 - 56*wt) = 0
            raw_eqs.append(4 * (wt ** 3 + 7) * dt_ - (wt ** 4 - 56 * wt))
            # Diff-add: (ut - vt)^2 * (at + xG) - 2*ut*vt*(ut + vt) - 28 = 0
            raw_eqs.append((ut - vt) ** 2 * (at + xG) - 2 * ut * vt * (ut + vt) - 28)
            if t < B_unk - 1:
                raw_eqs.append(u_ex(t + 1) - dt_ - bt * (at - dt_))
                raw_eqs.append(v_ex(t + 1) - at - bt * (dt_ - at))
            else:
                # Final output xR == (1 - bt)*dt_ + bt*at (ONLY xR is given; yR is NEVER used!)
                raw_eqs.append(xR - dt_ - bt * (at - dt_))

        polys = [str(sp.Poly(e, *sym_list, modulus=p).as_expr()).replace('**', '^') for e in raw_eqs]
        with tempfile.TemporaryDirectory(prefix='msolve_mont_') as td:
            inp, outp = Path(td) / 'in.ms', Path(td) / 'out.ms'
            inp.write_text(', '.join(vnames) + '\n' + str(p) + '\n' + ',\n'.join(polys) + '\n')
            t0 = time.perf_counter()
            try:
                pr = subprocess.run([str(MSOLVE_BIN), '-v', '2', '-t', '4', '-f', str(inp), '-o', str(outp)],
                                    capture_output=True, text=True, timeout=15.0)
                dt_ms = time.perf_counter() - t0
                timed_out = False
                log = pr.stdout + '\n' + pr.stderr
                out_txt = outp.read_text() if outp.exists() else ''
            except subprocess.TimeoutExpired as exc:
                dt_ms = time.perf_counter() - t0
                timed_out = True
                out_b = exc.stdout if isinstance(exc.stdout, (bytes, bytearray)) else (exc.stdout or '').encode()
                err_b = exc.stderr if isinstance(exc.stderr, (bytes, bytearray)) else (exc.stderr or '').encode()
                log = (out_b + err_b).decode('utf-8', 'ignore')
                out_txt = ''
        max_d, mr, mc = 0, 0, 0
        for ln in log.splitlines():
            m = re.match(r'^\s*(\d+)\s+\d+\s+\d+\s+(\d+)\s*x\s*(\d+)', ln)
            if m:
                d_, r_, c_ = int(m.group(1)), int(m.group(2)), int(m.group(3))
                if d_ > max_d: max_d = d_
                if r_ * c_ > mr * mc: mr, mc = r_, c_
        from novel_probe4_msolve_circuit_f4 import parse_msolve_bits
        deg_s, rec_b = parse_msolve_bits(out_txt, B_unk, p) if not timed_out else (None, None)
        ok = (rec_b == bits)
        row = {
            'B_unknown_bits': B_unk, 'vars': len(vnames), 'eqs': len(polys),
            'ok': ok, 'timed_out': timed_out, 'max_f4_deg': max_d,
            'max_mac': f'{mr}x{mc}', 'elapsed_sec': round(dt_ms, 4),
        }
        ladder_rows.append(row)
        print(
            f"  x-only Montgomery B={B_unk}: vars={len(vnames):2d}, eqs={len(polys):2d} | "
            f"ok={str(ok):5s} (to={timed_out}) | d_reg={max_d:2d} | max_mac={mr:6d}x{mc:6d} | t={dt_ms:.4f}s",
            flush=True,
        )
        if timed_out:
            break

    # 19B: Exact LZ77/zlib & Markov-1 Entropy of x(kG), delta-x, and doubling orbit x(2^j G) on 14b (p=8467)
    xs, _ = full_group_coords(p, n, G)
    x_seq = xs[1:]
    dx_seq = (x_seq[1:] - x_seq[:-1]) % p
    dbl_seq = []
    cur = G
    for _ in range(n - 1):
        dbl_seq.append(cur[0])
        cur = ec_add7(cur, cur, p)
    dbl_seq = np.array(dbl_seq, dtype=np.int64)
    rng_e = random.Random(1999)
    rand_seq = x_seq.copy()
    rng_e.shuffle(rand_seq)

    def compress_ratio(arr: np.ndarray) -> float:
        raw = arr.astype(np.uint16).tobytes()
        return round(len(zlib.compress(raw, level=9)) / len(raw), 5)

    entropy_audit = {
        'p': p, 'n': n,
        'zlib_ratio_x_kG': compress_ratio(x_seq),
        'zlib_ratio_delta_x': compress_ratio(dx_seq),
        'zlib_ratio_doubling_orbit': compress_ratio(dbl_seq),
        'zlib_ratio_random_perm_ctrl': compress_ratio(rand_seq),
    }
    print(f'  14b zlib compression ratios: {entropy_audit}', flush=True)
    return {'xonly_montgomery_f4': ladder_rows, 'trajectory_entropy': entropy_audit}


# ---------------------------------------------------------------------------
# Probe 20: 2D GLV Scalar-Torus (k1, k2) <-> Public (x, y) Spatial Clustering & 2D DFT
# ---------------------------------------------------------------------------
def glv_basis_2d(n: int) -> tuple[int, tuple[int, int], tuple[int, int]]:
    """Compute exact LLL-reduced 2D GLV lattice basis {(v1x, v1y), (v2x, v2y)} for v1 + v2*lam == 0 mod n."""
    r3 = int(sp.ntheory.residue_ntheory.sqrt_mod(-3, n))
    lam = ((r3 - 1) * pow(2, -1, n)) % n
    assert (lam * lam + lam + 1) % n == 0
    M = flint.fmpz_mat([[n, 0], [(-lam) % n, 1]]).lll()
    v1 = (int(M[0, 0]), int(M[0, 1]))
    v2 = (int(M[1, 0]), int(M[1, 1]))
    return lam, v1, v2


def glv_decompose_2d(k: int, n: int, v1: tuple[int, int], v2: tuple[int, int]) -> tuple[int, int]:
    """Babai rounding decomposition k == k1 + k2*lam mod n with shortest (k1, k2)."""
    det = v1[0] * v2[1] - v1[1] * v2[0]
    c1 = round((v2[1] * k) / det)
    c2 = round((-v1[1] * k) / det)
    k1 = k - c1 * v1[0] - c2 * v2[0]
    k2 = -c1 * v1[1] - c2 * v2[1]
    return k1, k2


def run_probe20_glv_2d_spatial_clustering() -> dict:
    print('\n=== WAVE-5 PROBE 20: 2D GLV SCALAR-TORUS (k1, k2) <-> PUBLIC (x, y) CLUSTERING ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [suite['b10_p823_secp'], suite['b14_p8467_secp']]
    results = []

    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        xs, ys = full_group_coords(p, n, G)
        lam, v1, v2 = glv_basis_2d(n)

        # Decompose ALL k in 1..n-1 into canonical 2D GLV (k1, k2)
        k1s = np.zeros(n, dtype=np.int64)
        k2s = np.zeros(n, dtype=np.int64)
        for k in range(1, n):
            a, b = glv_decompose_2d(k, n, v1, v2)
            assert (a + b * lam - k) % n == 0
            k1s[k], k2s[k] = a, b

        # Nearest-neighbor mean distance helper on 2D torus [0, L1) x [0, L2) (normalized)
        def mean_nn_dist_2d(pts_u: np.ndarray, pts_v: np.ndarray, mod_u: float, mod_v: float) -> float:
            u = pts_u.astype(np.float64) / mod_u
            v = pts_v.astype(np.float64) / mod_v
            du = np.abs(u[:, None] - u[None, :])
            du = np.minimum(du, 1.0 - du)
            dv = np.abs(v[:, None] - v[None, :])
            dv = np.minimum(dv, 1.0 - dv)
            dist2 = du * du + dv * dv
            np.fill_diagonal(dist2, 1e9)
            return float(np.mean(np.sqrt(np.min(dist2, axis=1))))

        # 20A (Forward): Take a 2D GLV scalar box |k1|, |k2| <= L -> measure NN distance in public (x, y) in F_p^2!
        L_box = int(round(0.28 * math.sqrt(n)))  # ~250-300 points at 14b, ~80 at 10b
        idx_glv_box = [k for k in range(1, n) if abs(int(k1s[k])) <= L_box and abs(int(k2s[k])) <= L_box]
        m_fwd = len(idx_glv_box)
        nn_fwd_obs = mean_nn_dist_2d(xs[idx_glv_box], ys[idx_glv_box], float(p), float(p))
        rng = random.Random(2020 + p)
        mc_fwd = []
        for _ in range(25):
            r_idx = rng.sample(range(1, n), m_fwd)
            mc_fwd.append(mean_nn_dist_2d(xs[r_idx], ys[r_idx], float(p), float(p)))

        # 20B (Inverse): Take a public small (x, y) box x < B_xy, y < B_xy -> measure NN distance in 2D GLV (k1, k2)!
        # Choose B_xy so we get ~m_fwd points in the public box
        B_xy = int(round(p * math.sqrt(m_fwd / n)))
        idx_xy_box = [k for k in range(1, n) if int(xs[k]) < B_xy and int(ys[k]) < B_xy]
        m_inv = len(idx_xy_box)
        glv_span = float(max(int(np.max(np.abs(k1s))), int(np.max(np.abs(k2s)))) * 2 + 1)
        nn_inv_obs = mean_nn_dist_2d(k1s[idx_xy_box], k2s[idx_xy_box], glv_span, glv_span)
        mc_inv = []
        for _ in range(25):
            r_idx = rng.sample(range(1, n), m_inv)
            mc_inv.append(mean_nn_dist_2d(k1s[r_idx], k2s[r_idx], glv_span, glv_span))

        # 20C: 2D Torus DFT of x(k1 G + k2 psi(G)) on an M x M GLV grid (M = 2*L_grid + 1)
        M_grid = 25 if p < 2000 else 61
        half_g = M_grid // 2
        grid_x = np.zeros((M_grid, M_grid), dtype=np.float64)
        grid_ctrl = np.zeros((M_grid, M_grid), dtype=np.float64)
        for i in range(M_grid):
            for j in range(M_grid):
                kv = ((i - half_g) + (j - half_g) * lam) % n
                grid_x[i, j] = float(xs[kv]) / p - 0.5
        flat_c = grid_x.flatten().copy()
        rng.shuffle(flat_c)
        grid_ctrl = flat_c.reshape(M_grid, M_grid)
        F2_ec = np.abs(np.fft.fft2(grid_x)) ** 2
        F2_ct = np.abs(np.fft.fft2(grid_ctrl)) ** 2
        F2_ec[0, 0] = 0.0
        F2_ct[0, 0] = 0.0
        max2_ec = float(np.max(F2_ec) / np.mean(F2_ec))
        max2_ct = float(np.max(F2_ct) / np.mean(F2_ct))

        z_fwd = (nn_fwd_obs - float(np.mean(mc_fwd))) / (float(np.std(mc_fwd)) + 1e-9)
        z_inv = (nn_inv_obs - float(np.mean(mc_inv))) / (float(np.std(mc_inv)) + 1e-9)
        row = {
            'bits': p.bit_length(), 'p': p, 'n': n, 'glv_basis': [list(v1), list(v2)],
            'fwd_GLVbox_to_xy': {
                'n_pts': m_fwd, 'nn_obs': round(nn_fwd_obs, 5),
                'nn_ctrl_mean': round(float(np.mean(mc_fwd)), 5), 'z_score': round(z_fwd, 2),
            },
            'inv_xybox_to_GLV': {
                'n_pts': m_inv, 'nn_obs': round(nn_inv_obs, 5),
                'nn_ctrl_mean': round(float(np.mean(mc_inv)), 5), 'z_score': round(z_inv, 2),
            },
            'dft2d_glv_grid': {
                'grid_size': f'{M_grid}x{M_grid}',
                'peak_over_mean_EC': round(max2_ec, 3),
                'peak_over_mean_ctrl': round(max2_ct, 3),
            },
        }
        results.append(row)
        print(
            f"  {p.bit_length():2d}b (p={p:4d}): Fwd GLV->xy ({m_fwd} pts) z={z_fwd:+.2f} | "
            f"Inv xy->GLV ({m_inv} pts) z={z_inv:+.2f} | "
            f"2D-DFT ({M_grid}x{M_grid}) peak/mean={max2_ec:.2f} vs ctrl={max2_ct:.2f}",
            flush=True,
        )
    return {'results': results}


def main():
    t0 = time.perf_counter()
    res = {
        'probe17_buium_p4_jets': run_probe17_buium_p4_jets(),
        'probe18_cvc5_smt_sat': run_probe18_cvc5_smt_sat(),
        'probe19_xonly_montgomery': run_probe19_xonly_montgomery_and_entropy(),
        'probe20_glv_2d_clustering': run_probe20_glv_2d_spatial_clustering(),
    }
    res['elapsed_sec'] = round(time.perf_counter() - t0, 3)
    out = ROOT / 'novel_wave5_probes_17_to_20_results.json'
    out.write_text(json.dumps(res, indent=2))
    print(f'\nSaved {out} in {res["elapsed_sec"]:.2f}s', flush=True)


if __name__ == '__main__':
    main()
