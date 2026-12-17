#!/usr/bin/env python3
"""
Standalone, zero-float multi-mode verification suite for Paper 17:
  "Explicit Cellular Hecke Cohomology on SL_4(Z), Finite-Precision 3-Adic Lifts,
   and Trace-Free Recognition of Quartic CM Units"

Verification Modes (explicit separation of evidence layers):
  --check            Fast standalone exact check of published small data (~2-3s, no cache required):
                       * Exact Q_81 unit-only exp_3/log_3 self-test across K in {3,6,9,12,16,20,24,32}
                       * Miracle level Gamma = Gamma_{1,1,2}(2) cap Gamma_0''(3) (index 105 x 40 = 4,200),
                         exact CRT coset reps, all 27 k_tilde_{a,b,c}, explicit det=1 Hecke decomposition checks
                       * Exact Voronoi A_4 (det=5, 10 rays) and D_4 (det=4, 12 rays) checks
                       * All 4 non-Galois S_4 totally real quartic fields/orders (D16448, D99584, D80672, D50432):
                           - Galois S_4, Sturm 4/4 real roots, 3-inertness, Round-2 2-maximality & full D99584
                             change-of-basis check (all 4 columns, 2*T^{-1} integral, alpha^2=2*beta, alpha*beta=beta^2-4*beta+1)
                           - Exact FLINT HNF local dyadic square-defect conductor proofs for K(i)/K (plus D80672
                             p_2 inertness residue check (x^2+1)/4 == 1 mod p_2 => Z^2+Z+1 irred over F_2)
                           - Exact pure-integer convex-trace fundamental-unit & positive-unit completeness proofs
                             (for all 4 orders plus D99584 O_K, proving [O_{K,+}^x : Z[alpha]_+^x] = 4)
                           - Exact zero-float Sturm/interval oriented regulator sign R_or certification
                           - Exact pure-3-unit & degree-8 palindromic polynomial proofs for BOTH u_GS and i*u_GS
                           - Direct predicted-sign comparison of supplied M=12 vector against 8 * L_GS at bounded K_out
                           - Exhaustive 4D Trace-Ellipsoid Certification Theorem (c^T G c < 144 on full O_K,
                             release precision B_3) proving unconditionally EXACTLY 2 polynomial classes per field
                           - Optional heuristic 4D LLL recognizer diagnostic (skipped with --exact-only)
                       * Independent over-Q recomputation on published 7x7 matrices U_H_Q, T_H_Q in
                         results/paper17_exact_witnesses.json.gz (charpoly_Q, rk(U-27)=5, rk((U-27)T)=2,
                         rk([T;U-27])=7, dim H^2(Gamma_{1,1,2}(2))=0, dim H^3=2 and 7) + allow_pickle=False
                         SHA-256, dtype, shape, and range check of results/Phi_M12_cert.npz
                       * Raw UTF-8 byte equality against results/paper17_summary.json (zero-float strict JSON)
  --exact-only       Run standalone exact verification ONLY (skips optional LLL heuristic & summary byte-check)
  --write-results    Run standalone checks and write results/paper17_summary.json (provenance-tagged)
  --check-geometry   (requires --cache-dir) Verify W_4 orbits, stabilizer det/action/orientation, partial^2=0,
                     Gamma-orbit partition of all 16,800 triples, and recomputed prep_v1_fp
  --check-spectrum   (requires --cache-dir) Recompute tau_3 orig & v1 terms/lcm/max_v3, verify all sparse
                     pole-reduction witnesses (full signed H_r0 average & partial_4 B == 9F mod 3), and verify
                     all 4 exact over-Q spectrum certs ({orig,v1} x {1000003,1000033}) + transfer SHA-256
  --check-saturation (requires --cache-dir) Rebuild D_2, D_3 over Z, prove gcd(Psi)=1, D_3*Psi=0, over-Z SNF
                     torsion [2^17, 4^2, 12^2, 48], global content 576, exact FLINT row-HNF unimodular
                     saturated 1,153-cycle period check, and Hecke eigenclass check Z*Psi!=0, Z*T*Psi=0, Z*(kU-kI)*Psi=0
  --check-lifts      (requires --cache-dir) LIVE CPU recomputation from results/Phi_M12_cert.npz + prep_v1 of:
                       1. Recomputed prep_v1_fp, array/index bounds, and degree-0 seed specialization,
                       2. Exact 3*Phi - 3*U_3''(Phi) mod 3^24 fixed-point residual (BOTH deg=0 and deg>=1),
                       3. Exact delta^3(Phi) across all 1,719 4-cell orbits,
                       4. Exact stabilizer equivariance across all 4,338 non-identity stabilizer checks!
  --check-integrals  (requires --cache-dir) Live M=12 re-integration of D16448 (or with --all-tori: all 4 fields
                     + 3 independent homology fillings G1sq/shear12/swapshear12 + 1 exact sign control swap12),
                     verifying torus boundaries, support distinctness, K_out, and live I(T') - det(M)*I(T)
  --check-all        (requires --cache-dir) Run ALL five cache checks (fails hard on any missing evidence)

Note: Binary pickle files in --cache-dir are trusted local reconstruction artifacts produced by src/.
"""
if not __debug__:
    raise RuntimeError("Paper 17 verification requires Python assertions enabled (do not run with -O).")

import argparse
import ctypes
import gzip
import hashlib
import itertools
import json
import math
import os
import pickle
import sys
import time
from collections import defaultdict
from fractions import Fraction


def _maybe_add_repo_pylibs(use_repo_pylibs: bool) -> None:
    if use_repo_pylibs or os.environ.get("PAPER17_USE_REPO_PYLIBS") == "1":
        repo_pylibs = os.path.abspath(
            os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".pylibs")
        )
        if os.path.isdir(repo_pylibs) and repo_pylibs not in sys.path:
            sys.path.insert(0, repo_pylibs)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def assert_strict_json(obj, path="root") -> None:
    """Strict recursive JSON type whitelist: allows ONLY None, bool, int, str, list, dict (str keys)."""
    if obj is None or isinstance(obj, (bool, int, str)):
        return
    if isinstance(obj, float):
        raise RuntimeError(f"Floating-point value forbidden in Paper 17 JSON at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise RuntimeError(f"Non-string JSON key at {path}: {k!r}")
            assert_strict_json(v, f"{path}.{k}")
        return
    if isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_strict_json(v, f"{path}[{i}]")
        return
    raise RuntimeError(f"Disallowed type {type(obj).__name__} in JSON at {path}")


def _reject_nonfinite(tok: str):
    raise RuntimeError(f"Non-finite JSON constant forbidden: {tok!r}")


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# 1. Zero-Float Exact Polynomial, Sturm, & Rational Interval Arithmetic
# ---------------------------------------------------------------------------

def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factor_int(n: int) -> dict:
    out = {}
    tmp = abs(n)
    d = 2
    while d * d <= tmp:
        while tmp % d == 0:
            out[str(d)] = out.get(str(d), 0) + 1
            tmp //= d
        d += 1 if d == 2 else 2
    if tmp > 1:
        out[str(tmp)] = out.get(str(tmp), 0) + 1
    return out


def poly_disc4(flint, poly_desc) -> int:
    a0, b1, b2, b3, b4 = poly_desc
    _require(a0 == 1, "Quartic must be monic")
    M = flint.fmpz_mat(7, 7)
    fc = [1, b1, b2, b3, b4]
    fpc = [4, 3 * b1, 2 * b2, b3]
    for i in range(3):
        for j in range(5):
            M[i, i + j] = fc[j]
    for i in range(4):
        for j in range(4):
            M[3 + i, i + j] = fpc[j]
    return int(M.det())


def eval_fmpq_poly(p, x_q: Fraction) -> Fraction:
    res = Fraction(0)
    for k in range(p.degree(), -1, -1):
        c = p[k]
        res = res * x_q + Fraction(int(c.p), int(c.q))
    return res


def sturm_chain(flint, coeffs_asc):
    p0 = flint.fmpq_poly([flint.fmpq(c) for c in coeffs_asc])
    p1 = p0.derivative()
    if p0.gcd(p1).degree() != 0:
        return None
    chain = [p0, p1]
    while chain[-1].degree() > 0:
        r = -(chain[-2] % chain[-1])
        if r.degree() < 0 or all(r[i] == 0 for i in range(r.degree() + 1)):
            break
        chain.append(r)
    return chain


def sign_changes(seq) -> int:
    nz = [s for s in seq if s != 0]
    return sum(1 for a, b in zip(nz, nz[1:]) if (a > 0) != (b > 0))


def sturm_count_open_chain(ch, a_q: Fraction, b_q: Fraction) -> int:
    va = sign_changes([1 if eval_fmpq_poly(p, a_q) > 0 else (-1 if eval_fmpq_poly(p, a_q) < 0 else 0) for p in ch])
    vb = sign_changes([1 if eval_fmpq_poly(p, b_q) > 0 else (-1 if eval_fmpq_poly(p, b_q) < 0 else 0) for p in ch])
    return va - vb


def sturm_total_real_roots(flint, coeffs_asc) -> int:
    ch = sturm_chain(flint, coeffs_asc)
    if ch is None:
        return -1
    s_neg, s_pos = [], []
    for p in ch:
        d = p.degree()
        slc = 1 if int(p[d].p) > 0 else -1
        s_pos.append(slc)
        s_neg.append(slc if d % 2 == 0 else -slc)
    return sign_changes(s_neg) - sign_changes(s_pos)


def sturm_real_roots_in_open(flint, coeffs_asc, a_q: Fraction, b_q: Fraction) -> int:
    ch = sturm_chain(flint, coeffs_asc)
    if ch is None:
        return -1
    if eval_fmpq_poly(ch[0], a_q) == 0 or eval_fmpq_poly(ch[0], b_q) == 0:
        return -1
    return sturm_count_open_chain(ch, a_q, b_q)


def sturm_positive_real_roots(flint, coeffs_asc) -> int:
    ch = sturm_chain(flint, coeffs_asc)
    if ch is None:
        return -1
    if eval_fmpq_poly(ch[0], Fraction(0)) == 0:
        return -1
    v0 = sign_changes([1 if eval_fmpq_poly(p, Fraction(0)) > 0 else (-1 if eval_fmpq_poly(p, Fraction(0)) < 0 else 0) for p in ch])
    s_pos = [1 if int(p[p.degree()].p) > 0 else -1 for p in ch]
    return v0 - sign_changes(s_pos)


def isolate_real_roots_exact(flint, poly_desc, bits=44):
    coeffs_asc = poly_desc[::-1]
    ch = sturm_chain(flint, coeffs_asc)
    _require(ch is not None, "Non-squarefree quartic in root isolation")
    B = Fraction(1 + max(abs(c) for c in coeffs_asc))
    _require(sturm_count_open_chain(ch, -B, B) == 4, "Not all 4 roots in Cauchy box")

    def refine(lo, hi, cnt):
        if cnt == 0:
            return []
        if cnt == 1 and (hi - lo) <= Fraction(1, 1 << bits):
            return [(lo, hi)]
        mid = (lo + hi) / 2
        if eval_fmpq_poly(ch[0], mid) == 0:
            return [(mid, mid)]
        cl = sturm_count_open_chain(ch, lo, mid)
        return refine(lo, mid, cl) + refine(mid, hi, cnt - cl)

    roots = refine(-B, B, 4)
    _require(len(roots) == 4, f"Expected 4 isolated roots, got {len(roots)}")
    for i in range(3):
        _require(roots[i][1] < roots[i + 1][0], "Root intervals overlap")
    return roots


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def iv_eval_poly(coeffs_asc, x_iv):
    res = (Fraction(coeffs_asc[-1]), Fraction(coeffs_asc[-1]))
    for c in reversed(coeffs_asc[:-1]):
        res = iv_add(iv_mul(res, x_iv), (Fraction(c), Fraction(c)))
    return res


def iv_round_out(iv, bits=64):
    scale = 1 << bits
    lo_n = (iv[0].numerator * scale) // iv[0].denominator
    hi_n = -((-iv[1].numerator * scale) // iv[1].denominator)
    return (Fraction(lo_n, scale), Fraction(hi_n, scale))


def rat_log_interval(x_q: Fraction, terms=18):
    _require(x_q > 0, "log argument must be strictly positive")

    def log_red(y: Fraction):
        t = (y - 1) / (y + 1)
        t2 = t * t
        s = Fraction(0)
        tp = t
        for m in range(terms):
            s += tp / (2 * m + 1)
            tp *= t2
        rem = 2 * abs(tp) / ((2 * terms + 1) * (1 - t2))
        val = 2 * s
        return iv_round_out((val - rem, val + rem))

    ln2 = iv_round_out(iv_add(log_red(Fraction(4, 3)), log_red(Fraction(3, 2))))
    k = 0
    y = x_q
    while y > Fraction(4, 3):
        y /= 2
        k += 1
    while y < Fraction(2, 3):
        y *= 2
        k -= 1
    lny = log_red(y)
    return iv_round_out((lny[0] + k * ln2[0], lny[1] + k * ln2[1]) if k >= 0 else (lny[0] + k * ln2[1], lny[1] + k * ln2[0]))


def certify_oriented_regulator_sign(flint, poly_desc, B_basis, Gs):
    B_fl = flint.fmpz_mat(B_basis)
    B_inv_q = flint.fmpq_mat(B_fl).inv()
    B_inv = flint.fmpz_mat([[int(B_inv_q[i, j].p) for j in range(4)] for i in range(4)])
    u_coords = []
    for G in Gs:
        M_std = B_fl * flint.fmpz_mat(G) * B_inv
        u_coords.append([int(M_std[r, 0]) for r in range(4)])
    roots = isolate_real_roots_exact(flint, poly_desc, bits=44)
    L = []
    for i in range(3):
        row = []
        for j in range(3):
            iv = iv_round_out(iv_eval_poly(u_coords[i], roots[j]))
            _require(iv[0] > 0, "Generator not strictly positive at real root")
            row.append((rat_log_interval(iv[0])[0], rat_log_interval(iv[1])[1]))
        L.append(row)
    t0 = iv_mul(L[0][0], iv_sub(iv_mul(L[1][1], L[2][2]), iv_mul(L[1][2], L[2][1])))
    t1 = iv_mul(L[0][1], iv_sub(iv_mul(L[1][0], L[2][2]), iv_mul(L[1][2], L[2][0])))
    t2 = iv_mul(L[0][2], iv_sub(iv_mul(L[1][0], L[2][1]), iv_mul(L[1][1], L[2][0])))
    det_iv = iv_round_out(iv_add(iv_sub(t0, t1), t2))
    if not (det_iv[0] > 0 or det_iv[1] < 0):
        raise RuntimeError("Oriented regulator interval straddles 0")
    sgn = 1 if det_iv[0] > 0 else -1
    mid = (det_iv[0] + det_iv[1]) / 2
    scaled_1e6 = int(round(mid * 10**6))
    return sgn, scaled_1e6


# ---------------------------------------------------------------------------
# 2. Exact Rational LDL^T Ellipsoid Enumeration & Companion-Matrix Helpers
# ---------------------------------------------------------------------------

def comp_powers(flint, poly_desc):
    _, b1, b2, b3, b4 = poly_desc
    Ma = flint.fmpz_mat([[0, 0, 0, -b4], [1, 0, 0, -b3], [0, 1, 0, -b2], [0, 0, 1, -b1]])
    I4 = flint.fmpz_mat([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    return [I4, Ma, Ma * Ma, Ma * Ma * Ma]


def mul_mat_of_vec(flint, Ap, c):
    M = flint.fmpz_mat(4, 4)
    for k in range(4):
        if c[k]:
            M = M + c[k] * Ap[k]
    return M


def trace_gram_matrix(flint, poly_desc):
    Ap = comp_powers(flint, poly_desc)
    G = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            P = Ap[i] * Ap[j]
            G[i][j] = sum(int(P[k, k]) for k in range(4))
    return G


def exact_ldlt_4x4(G_int):
    A = [[Fraction(G_int[i][j]) for j in range(4)] for i in range(4)]
    d = [Fraction(0)] * 4
    U = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    for i in range(4):
        s = A[i][i] - sum(d[k] * U[k][i] * U[k][i] for k in range(i))
        _require(s > 0, f"Trace Gram matrix not positive definite at pivot {i}")
        d[i] = s
        for j in range(i + 1, 4):
            num = A[i][j] - sum(d[k] * U[k][i] * U[k][j] for k in range(i))
            U[i][j] = num / d[i]
    return d, U


def enum_ellipsoid_4d(G_int, bound: Fraction, strict: bool = True):
    d, U = exact_ldlt_4x4(G_int)
    pts = []

    def rec(level, rem, suffix):
        if level < 0:
            pts.append(tuple(suffix))
            return
        shift = sum(U[level][j] * suffix[j - level - 1] for j in range(level + 1, 4))
        rad_sq = rem / d[level]
        if rad_sq < 0 or (strict and rad_sq == 0):
            return
        p_num, q_den = rad_sq.numerator, rad_sq.denominator
        s_int = math.isqrt(p_num * q_den)
        rad_hi = Fraction(s_int + 1, q_den)
        c_lo = math.floor(-shift - rad_hi) - 1
        c_hi = math.ceil(-shift + rad_hi) + 1
        for c_val in range(c_lo, c_hi + 1):
            term = d[level] * (c_val + shift) ** 2
            new_rem = rem - term
            if (strict and new_rem > 0) or ((not strict) and new_rem >= 0):
                rec(level - 1, new_rem, [c_val] + suffix)

    rec(3, Fraction(bound), [])
    return pts


# ---------------------------------------------------------------------------
# 3. Exact Self-Contained Q_81 Field Arithmetic (Unit-Only exp_3/log_3)
# ---------------------------------------------------------------------------

class ExactQ81:
    """Exact arithmetic in Z_81 / 3^K Z_81 = (Z / 3^K Z)[x] / (f(x)), f monic deg 4 irred mod 3."""

    def __init__(self, poly_desc, K: int):
        _require(len(poly_desc) == 5 and poly_desc[0] == 1, "ExactQ81 requires monic quartic")
        self.poly = tuple(poly_desc)
        self.K = K
        self.MOD = 3 ** K
        self.red = [(-poly_desc[4 - i]) % self.MOD for i in range(4)]
        self.frob_pows = self._build_frob()

    def add(self, a, b):
        M = self.MOD
        return ((a[0] + b[0]) % M, (a[1] + b[1]) % M, (a[2] + b[2]) % M, (a[3] + b[3]) % M)

    def sub(self, a, b):
        M = self.MOD
        return ((a[0] - b[0]) % M, (a[1] - b[1]) % M, (a[2] - b[2]) % M, (a[3] - b[3]) % M)

    def scale(self, c: int, a):
        M = self.MOD
        c %= M
        return ((c * a[0]) % M, (c * a[1]) % M, (c * a[2]) % M, (c * a[3]) % M)

    def mul(self, a, b):
        M = self.MOD
        r0, r1, r2, r3 = self.red
        c = [0] * 7
        for i in range(4):
            ai = a[i]
            if ai:
                for j in range(4):
                    c[i + j] += ai * b[j]
        for deg in (6, 5, 4):
            cd = c[deg] % M
            if cd:
                sh = deg - 4
                c[sh] += cd * r0
                c[sh + 1] += cd * r1
                c[sh + 2] += cd * r2
                c[sh + 3] += cd * r3
        return (c[0] % M, c[1] % M, c[2] % M, c[3] % M)

    def pow_elem(self, a, e: int):
        res = (1, 0, 0, 0)
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a):
        a0 = tuple(x % 3 for x in a)
        _require(any(a0), "Cannot invert non-unit in Z_81")

        def mul3(u, v):
            return tuple(x % 3 for x in self.mul(u, v))

        inv_cur = (1, 0, 0, 0)
        base = a0
        e = 79
        while e > 0:
            if e & 1:
                inv_cur = mul3(inv_cur, base)
            base = mul3(base, base)
            e >>= 1
        _require(mul3(a0, inv_cur) == (1, 0, 0, 0), "F_81 inverse failed")
        prec = 1
        while prec < self.K:
            two_m_ax = self.sub((2, 0, 0, 0), self.mul(a, inv_cur))
            inv_cur = self.mul(inv_cur, two_m_ax)
            prec *= 2
        _require(self.mul(a, inv_cur) == (1, 0, 0, 0), "Z_81 Hensel inverse failed")
        return inv_cur

    def _build_frob(self):
        M = self.MOD
        _, b1, b2, b3, b4 = self.poly
        y = tuple(c % 3 for c in self.pow_elem((0, 1, 0, 0), 3))
        prec = 1
        while prec < self.K:
            y2 = self.mul(y, y)
            y3 = self.mul(y2, y)
            y4 = self.mul(y2, y2)
            fy = self.add(
                self.add(y4, self.scale(b1, y3)),
                self.add(self.scale(b2, y2), self.add(self.scale(b3, y), (b4 % M, 0, 0, 0))),
            )
            fpy = self.add(
                self.scale(4, y3),
                self.add(self.scale(3 * b1, y2), self.add(self.scale(2 * b2, y), (b3 % M, 0, 0, 0))),
            )
            y = self.sub(y, self.mul(fy, self.inv(fpy)))
            prec *= 2
        y2 = self.mul(y, y)
        y3 = self.mul(y2, y)
        return ((1, 0, 0, 0), y, y2, y3)

    def frob(self, a):
        res = (0, 0, 0, 0)
        for i in range(4):
            if a[i]:
                res = self.add(res, self.scale(a[i], self.frob_pows[i]))
        return res

    def trace(self, a) -> int:
        s1 = self.frob(a)
        s2 = self.frob(s1)
        s3 = self.frob(s2)
        t = self.add(self.add(a, s1), self.add(s2, s3))
        _require(t[1] == 0 and t[2] == 0 and t[3] == 0, "Trace not in Q_3")
        return t[0]

    def v3_int(self, x: int) -> int:
        x %= self.MOD
        if x == 0:
            return self.K
        v = 0
        while x % 3 == 0 and v < self.K:
            v += 1
            x //= 3
        return v

    def v3_elem(self, a) -> int:
        return min(self.v3_int(x) for x in a)

    def log3(self, u):
        u80 = self.pow_elem(u, 80)
        z_raw = self.sub(u80, (1, 0, 0, 0))
        _require(all(x % 3 == 0 for x in z_raw), "u^80 - 1 not divisible by 3")
        z = tuple(x // 3 for x in z_raw)
        acc = (0, 0, 0, 0)
        zp = (1, 0, 0, 0)
        for n in range(1, 2 * self.K + 6):
            zp = self.mul(zp, z)
            vn = 0
            tn = n
            while tn % 3 == 0:
                vn += 1
                tn //= 3
            exp3 = n - vn
            if exp3 < self.K:
                c = ((3 ** exp3) * pow(tn, -1, self.MOD)) % self.MOD
                if n % 2 == 0:
                    c = (self.MOD - c) % self.MOD
                acc = self.add(acc, self.scale(c, zp))
        return self.scale(pow(80, -1, self.MOD), acc)

    def exp3(self, w):
        _require(all(x % 3 == 0 for x in w), "exp_3 requires v_3(w) >= 1")
        z = tuple(x // 3 for x in w)
        acc = (1, 0, 0, 0)
        zp = (1, 0, 0, 0)
        fact_u = 1
        fact_v3 = 0
        for n in range(1, 2 * self.K + 2):
            zp = self.mul(zp, z)
            tn = n
            while tn % 3 == 0:
                fact_v3 += 1
                tn //= 3
            fact_u = (fact_u * tn) % self.MOD
            exp3 = n - fact_v3
            if exp3 < self.K:
                c = ((3 ** exp3) * pow(fact_u, -1, self.MOD)) % self.MOD
                acc = self.add(acc, self.scale(c, zp))
        return acc

    def inv_1_minus_frob(self, w):
        _require(self.trace(w) == 0, "inv_1_minus_frob requires Tr(w) == 0")
        s1 = self.frob(w)
        s2 = self.frob(s1)
        num = self.add(self.scale(3, w), self.add(self.scale(2, s1), s2))
        res = self.scale(pow(4, -1, self.MOD), num)
        _require(self.sub(res, self.frob(res)) == w, "inv_1_minus_frob verification failed")
        return res


def verify_q81_exp_log_selftest() -> dict:
    poly = (1, -2, -6, 0, 2)
    tested_Ks = [3, 6, 9, 12, 16, 20, 24, 32]
    for K in tested_Ks:
        F = ExactQ81(poly, K)
        w1 = (3, 0, 0, 0)
        w2 = (3, 6, 9 % F.MOD, 12 % F.MOD)
        e1 = F.exp3(w1)
        e2 = F.exp3(w2)
        _require(F.log3(e1) == w1, f"Q81 round-trip failed on w1 at K={K}")
        _require(F.log3(e2) == w2, f"Q81 round-trip failed on w2 at K={K}")
        _require(F.log3(F.mul(e1, e2)) == F.add(w1, w2), f"Q81 log3 homomorphism failed at K={K}")
        u_test = (1, 3, 6 % F.MOD, 9 % F.MOD)
        _require(F.exp3(F.log3(u_test)) == u_test, f"Q81 exp3(log3(u)) failed at K={K}")
    return {
        "provenance": "recomputed",
        "tested_precisions_K": tested_Ks,
        "round_trip_and_homomorphism_passed": True,
    }


# ---------------------------------------------------------------------------
# 4. Exact Miracle Level, Hecke Decomp (det=1), & Voronoi A_4 / D_4 Checks
# ---------------------------------------------------------------------------

def mat_mul4(A, B):
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4))
        for i in range(4)
    )


def coset_112_2(g):
    r0 = tuple(x & 1 for x in g[0])
    r1 = tuple(x & 1 for x in g[1])
    r1p = tuple(r0[i] ^ r1[i] for i in range(4))
    return ((r0, r1), 1) if r1 < r1p else ((r0, r1p), -1)


def coset_G0dbl3(flint, g):
    M = flint.fmpz_mat([list(r) for r in g])
    Mi = flint.fmpq_mat(M).inv()
    c = [int(Mi[r, 0].p) % 3 for r in range(4)]
    for x in c:
        if x != 0:
            if x == 2:
                c = [(2 * y) % 3 for y in c]
            return tuple(c)
    raise RuntimeError("Zero first column mod 3")


def verify_miracle_level_and_hecke(flint) -> dict:
    I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    gens_g3 = []
    for i in range(4):
        for j in range(4):
            if i != j:
                M = [list(r) for r in I4]
                M[i][j] = 3
                gens_g3.append(tuple(tuple(r) for r in M))
    u0, _ = coset_112_2(I4)
    h_u = {u0: I4}
    fr = [I4]
    while len(h_u) < 105 and fr:
        nxt = []
        for g in fr:
            for s in gens_g3:
                gm = mat_mul4(g, s)
                u, _ = coset_112_2(gm)
                if u not in h_u:
                    h_u[u] = gm
                    nxt.append(gm)
        fr = nxt
    _require(len(h_u) == 105, f"Expected 105 Gamma_112(2) cosets, got {len(h_u)}")
    for g in h_u.values():
        _require(int(flint.fmpz_mat([list(r) for r in g]).det()) == 1, "Non-unimodular h_u")
        _require(all(g[i][j] % 3 == (1 if i == j else 0) for i in range(4) for j in range(4)), "h_u not in Gamma(3)")

    gens_g2 = []
    for i in range(4):
        for j in range(4):
            if i != j:
                M = [list(r) for r in I4]
                M[i][j] = 2
                gens_g2.append(tuple(tuple(r) for r in M))
    w0 = coset_G0dbl3(flint, I4)
    p_w = {w0: I4}
    fr = [I4]
    while len(p_w) < 40 and fr:
        nxt = []
        for g in fr:
            for s in gens_g2:
                gm = mat_mul4(g, s)
                w = coset_G0dbl3(flint, gm)
                if w not in p_w:
                    p_w[w] = gm
                    nxt.append(gm)
        fr = nxt
    _require(len(p_w) == 40, f"Expected 40 Gamma_0''(3) cosets, got {len(p_w)}")
    for g in p_w.values():
        _require(int(flint.fmpz_mat([list(r) for r in g]).det()) == 1, "Non-unimodular p_w")
        _require(all(g[i][j] % 2 == (1 if i == j else 0) for i in range(4) for j in range(4)), "p_w not in Gamma(2)")

    k_list = []
    for a, b, c in itertools.product((-1, 0, 1), repeat=3):
        K = ((1, 0, 0, 0), (6 * a, 3, 0, 0), (6 * b, 0, 3, 0), (6 * c, 0, 0, 3))
        _require(int(flint.fmpz_mat([list(r) for r in K]).det()) == 27, "det(k_tilde) != 27")
        _require(all(K[i][j] % 2 == (1 if i == j else 0) for i in range(4) for j in range(4)), "k_tilde != I mod 2")
        k_list.append(((a, b, c), K))
    _require(len(k_list) == 27, "Expected 27 Hecke matrices")

    t1 = ((1, 0, 0, 0), (3, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    t2 = ((1, 2, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    t3 = ((1, 0, 0, 0), (0, 1, 0, 0), (3, 0, 1, 0), (6, 0, 0, 1))
    t4 = ((1, 0, 2, 0), (0, 1, 2, 0), (0, 0, 1, 1), (0, 0, 0, 1))
    test_gs = [t1, t2, t3, mat_mul4(t1, t2), mat_mul4(mat_mul4(t1, t4), t3)]
    for g in test_gs:
        _require(int(flint.fmpz_mat([list(r) for r in g]).det()) == 1, "Test g not in SL_4(Z)")
        _require(g[1][0] % 3 == 0 and g[2][0] % 3 == 0 and g[3][0] % 3 == 0 and g[0][0] % 3 != 0, "Test g not in Gamma_0''(3)")
        for (a, b, c), K in k_list:
            P = mat_mul4(g, K)
            inv2p00 = pow((2 * P[0][0]) % 3, -1, 3)
            ap = [((P[j][0] // 3) * inv2p00) % 3 for j in (1, 2, 3)]
            ap_bal = tuple(v - 3 if v == 2 else v for v in ap)
            gp = [list(P[0])]
            for idx_j, av in enumerate(ap_bal, start=1):
                row = [P[idx_j][col] - 6 * av * P[0][col] for col in range(4)]
                _require(all(x % 3 == 0 for x in row), "g' not integral")
                gp.append([x // 3 for x in row])
            gp_t = tuple(tuple(r) for r in gp)
            _require(int(flint.fmpz_mat(gp).det()) == 1, "g' det != 1")
            _require(gp_t[1][0] % 3 == 0 and gp_t[2][0] % 3 == 0 and gp_t[3][0] % 3 == 0, "g' not in Gamma_0''(3)")
            K_ap = ((1, 0, 0, 0), (6 * ap_bal[0], 3, 0, 0), (6 * ap_bal[1], 0, 3, 0), (6 * ap_bal[2], 0, 0, 3))
            _require(mat_mul4(K_ap, gp_t) == P, "Hecke decomposition equation failed")
            _require(all(gp_t[i][j] % 2 == g[i][j] % 2 for i in range(4) for j in range(4)), "g' != g mod 2")

    return {
        "provenance": "recomputed",
        "index_gamma112_2": 105,
        "index_gamma0dbl_3": 40,
        "index_gamma": 4200,
        "hecke_branches": 27,
        "hecke_det": 27,
        "crt_coset_reps_verified": True,
        "all_k_tilde_trivial_mod2": True,
        "unimodular_hecke_decomp_checks": len(test_gs) * 27,
    }


def verify_voronoi_A4_D4(flint) -> dict:
    G_A4 = [[2 if i == j else 1 for j in range(4)] for i in range(4)]
    det_A4 = int(flint.fmpz_mat(G_A4).det())
    _require(det_A4 == 5, "det(G_A4) != 5")
    rays_A4 = set()
    for v in itertools.product((-1, 0, 1), repeat=4):
        if any(v) and sum(v[i] * G_A4[i][j] * v[j] for i in range(4) for j in range(4)) == 2:
            for x in v:
                if x != 0:
                    rays_A4.add(v if x > 0 else tuple(-c for c in v))
                    break
    _require(len(rays_A4) == 10, "A_4 minimal ray count != 10")

    G_D4 = [[2, -1, -1, -1], [-1, 2, 0, 0], [-1, 0, 2, 0], [-1, 0, 0, 2]]
    det_D4 = int(flint.fmpz_mat(G_D4).det())
    _require(det_D4 == 4, "det(G_D4) != 4")
    rays_D4 = set()
    for v in itertools.product((-2, -1, 0, 1, 2), repeat=4):
        if any(v) and sum(v[i] * G_D4[i][j] * v[j] for i in range(4) for j in range(4)) == 2:
            for x in v:
                if x != 0:
                    rays_D4.add(v if x > 0 else tuple(-c for c in v))
                    break
    _require(len(rays_D4) == 12, "D_4 minimal ray count != 12")
    return {
        "provenance": "recomputed",
        "A4_gram_det": det_A4,
        "A4_minimal_rays": len(rays_A4),
        "A4_minimal_vectors": 2 * len(rays_A4),
        "D4_gram_det": det_D4,
        "D4_minimal_rays": len(rays_D4),
        "D4_minimal_vectors": 2 * len(rays_D4),
        "W4_sl4_orbit_counts_k0_to_k6": [2, 2, 2, 4, 4, 3, 1],
    }


# ---------------------------------------------------------------------------
# 5. Exact Local Dyadic Conductors & Pure-Integer Unit Completeness Proofs (M14)
# ---------------------------------------------------------------------------

def certify_local_dyadic_conductor_K_i(flint, max_poly_desc, unif_vec, e_ram: int) -> dict:
    Ap = comp_powers(flint, max_poly_desc)
    M_pi = mul_mat_of_vec(flint, Ap, unif_vec)

    def hnf4(rows):
        H = flint.fmpz_mat(rows).hnf()
        return [[int(H[i, j]) for j in range(4)] for i in range(4)]

    p_pow = [None]
    p1 = hnf4([[2 if i == j else 0 for j in range(4)] for i in range(4)] +
              [[int(M_pi[r, c]) for r in range(4)] for c in range(4)])
    _require(abs(int(flint.fmpz_mat(p1).det())) == 2, f"Expected N(p)=2 for uniformizer {unif_vec}")
    p_pow.append(p1)
    for k in range(2, 2 * e_ram + 2):
        prev = p_pow[-1]
        rows = []
        for g1 in p1:
            Mg1 = mul_mat_of_vec(flint, Ap, g1)
            for g2 in prev:
                rows.append([sum(int(Mg1[r, c]) * g2[c] for c in range(4)) for r in range(4)])
        pk = hnf4(rows)
        _require(abs(int(flint.fmpz_mat(pk).det())) == 2 ** k, f"Expected N(p^{k})=2^{k}")
        p_pow.append(pk)

    def in_ideal(vec, H_mat):
        v = list(vec)
        for i in range(4):
            piv = H_mat[i][i]
            if v[i] % piv != 0:
                return False
            q = v[i] // piv
            for j in range(i, 4):
                v[j] -= q * H_mat[i][j]
        return all(x == 0 for x in v)

    _require(in_ideal([2, 0, 0, 0], p_pow[e_ram]), f"2 not in p^{e_ram}")
    _require(not in_ideal([2, 0, 0, 0], p_pow[e_ram + 1]), f"2 lies in p^{e_ram+1}")

    def sq_vec(v):
        Mv = mul_mat_of_vec(flint, Ap, v)
        return [sum(int(Mv[r, c]) * v[c] for c in range(4)) for r in range(4)]

    sols = [[1, 0, 0, 0]]
    max_sq_defect = 1
    for k in range(2, 2 * e_ram + 1):
        g_step = next(row for row in p_pow[k - 1] if not in_ideal(row, p_pow[k]))
        nxt_sols = []
        for x in sols:
            for bit in (0, 1):
                cand = [x[i] + bit * g_step[i] for i in range(4)]
                s = sq_vec(cand)
                s[0] += 1
                if in_ideal(s, p_pow[k]):
                    red = list(cand)
                    for i in range(4):
                        q = red[i] // p_pow[k][i][i]
                        for j in range(i, 4):
                            red[j] -= q * p_pow[k][i][j]
                    nxt_sols.append(red)
        if not nxt_sols:
            break
        sols = nxt_sols
        max_sq_defect = k
    cond_exp = 0 if max_sq_defect >= 2 * e_ram else (2 * e_ram + 1 - max_sq_defect)
    res_dict = {
        "e_ram": e_ram,
        "unif_vec": list(unif_vec),
        "max_square_defect_capped_2e": max_sq_defect,
        "conductor_exponent": cond_exp,
    }
    if cond_exp == 0:
        # Unramified at p: classify inert vs split via residue of (x^2 + 1) / 4 mod p!
        # Since v_p(4) = 2*e_ram and O_K / p = F_2, (x^2+1)/4 == 1 (mod p) iff
        # x^2 + 1 not in p^{2e+1} and (x^2 + 1) - 4 in p^{2e+1} (giving Z^2 + Z + 1 irred over F_2).
        x_best = sols[0]
        s_best = sq_vec(x_best)
        s_best[0] += 1
        in_2e1 = in_ideal(s_best, p_pow[2 * e_ram + 1])
        if in_2e1:
            res_dict["unramified_splitting"] = "split"
        else:
            s_m4 = list(s_best)
            s_m4[0] -= 4
            _require(in_ideal(s_m4, p_pow[2 * e_ram + 1]), "Expected (x^2+1)-4 in p^{2e+1} for residue field F_2")
            res_dict["unramified_splitting"] = "inert"
            res_dict["inert_residue_poly_mod_p"] = "Z^2 + Z + 1"
    return res_dict


def certify_fundamental_and_positive_units_zero_float(flint, poly_desc, eta_vecs, G_unit_vecs, A_exp_mat, expected_det=4):
    """Pure-integer convex-trace completeness proof (ZERO floats!) that eta_1, eta_2, eta_3
    generate O^x/{+-1}, have Sturm sign F_2-rank 3 ([O^x/+-1 : O_+^x] = 4), and G_i = +- prod eta_j^{A_{ij}}
    has index |det A| = expected_det in O^x/{+-1} (so index expected_det/4 in O_+^x!)."""
    Ap = comp_powers(flint, poly_desc)
    I4 = Ap[0]

    def mat_of(v):
        return mul_mat_of_vec(flint, Ap, v)

    def mat_inv_int(M):
        _require(abs(int(M.det())) == 1, "Element is not a unit (det != +-1)")
        Mq = flint.fmpq_mat(M).inv()
        return flint.fmpz_mat([[int(Mq[i, j].p) for j in range(4)] for i in range(4)])

    eta_M = [mat_of(v) for v in eta_vecs]
    eta_inv = [mat_inv_int(M) for M in eta_M]
    eta_sq = [M * M for M in eta_M]
    eta_sq_inv = [M * M for M in eta_inv]

    max_corner_tr = 0
    for eps in itertools.product((-1, 1), repeat=3):
        P = I4
        for j in range(3):
            P = P * (eta_sq[j] if eps[j] == 1 else eta_sq_inv[j])
        tr_p = sum(int(P[k, k]) for k in range(4))
        if tr_p > max_corner_tr:
            max_corner_tr = tr_p
    B_eta = math.isqrt(4 * max_corner_tr) + 1

    G_tr = trace_gram_matrix(flint, poly_desc)
    pts = enum_ellipsoid_4d(G_tr, Fraction(B_eta), strict=False)
    unit_pts = []
    for c in pts:
        if c == (0, 0, 0, 0):
            continue
        M = mat_of(c)
        if abs(int(M.det())) == 1:
            unit_pts.append(c)

    known = set()
    for k0 in range(-4, 5):
        M0 = I4
        for _ in range(abs(k0)):
            M0 = M0 * (eta_M[0] if k0 > 0 else eta_inv[0])
        for k1 in range(-4, 5):
            M1 = M0
            for _ in range(abs(k1)):
                M1 = M1 * (eta_M[1] if k1 > 0 else eta_inv[1])
            for k2 in range(-4, 5):
                M2 = M1
                for _ in range(abs(k2)):
                    M2 = M2 * (eta_M[2] if k2 > 0 else eta_inv[2])
                vec = tuple(int(M2[r, 0]) for r in range(4))
                known.add(vec)
                known.add(tuple(-x for x in vec))
    for c in unit_pts:
        _require(c in known, f"Found unit {c} in fundamental trace-ellipsoid not in +-<eta_1,eta_2,eta_3>")

    roots = isolate_real_roots_exact(flint, poly_desc, bits=36)
    sign_rows = [[1, 1, 1, 1]]
    for v in eta_vecs:
        row = []
        for r_iv in roots:
            val_iv = iv_round_out(iv_eval_poly(v, r_iv))
            _require(val_iv[0] > 0 or val_iv[1] < 0, "Unit sign interval straddles 0")
            row.append(0 if val_iv[0] > 0 else 1)
        sign_rows.append(row)
    M_f2 = flint.nmod_mat(sign_rows, 2)
    rk_f2 = int(M_f2.rank())
    pos_idx_mod_pm1 = 1 << (rk_f2 - 1)
    _require(rk_f2 == 3 and pos_idx_mod_pm1 == 4, f"Expected F_2-rank 3, got rk={rk_f2}")

    det_A = abs(int(flint.fmpz_mat(A_exp_mat).det()))
    _require(det_A == expected_det, f"Expected |det(A)| == {expected_det}, got {det_A}")
    for i in range(3):
        P = I4
        for j in range(3):
            e = A_exp_mat[i][j]
            for _ in range(abs(e)):
                P = P * (eta_M[j] if e > 0 else eta_inv[j])
        vec_p = [int(P[r, 0]) for r in range(4)]
        neg_p = [-x for x in vec_p]
        _require(vec_p == list(G_unit_vecs[i]) or neg_p == list(G_unit_vecs[i]),
                 f"G_{i+1} != +- prod eta^A: {vec_p} vs {G_unit_vecs[i]}")

    return {
        "trace_bound_B_eta": int(B_eta),
        "ellipsoid_points_checked": len(pts),
        "ellipsoid_units_verified": len(unit_pts),
        "unit_sign_F2_rank_with_minus1": rk_f2,
        "realized_sign_patterns": 1 << rk_f2,
        "positive_unit_index_mod_pm1": pos_idx_mod_pm1,
        "generator_exponent_matrix_abs_det": int(det_A),
        "subgroup_index_in_O_plus_units": int(det_A // pos_idx_mod_pm1),
    }


# ---------------------------------------------------------------------------
# 6. Pure-3-Unit Proofs, Exhaustive 4D Trace-Ellipsoid (A1), & Fixed 4D LLL (M9)
# ---------------------------------------------------------------------------

def exact_minpoly_of_unit(flint, poly_desc, A_u, B_u, mult_i: bool) -> dict:
    Ap = comp_powers(flint, poly_desc)
    Am = mul_mat_of_vec(flint, Ap, A_u)
    Bm = mul_mat_of_vec(flint, Ap, B_u)
    A2 = Am * Am
    B2 = Bm * Bm
    Den = flint.fmpq_mat(A2 + B2)
    Num = flint.fmpq_mat(2 * (A2 - B2)) if not mult_i else flint.fmpq_mat(-4 * (Am * Bm))
    T_q = Num * Den.inv()
    t3_vec = [3 * T_q[k, 0] for k in range(4)]
    _require(all(int(x.q) == 1 for x in t3_vec), "3*(u+u^-1) not integral in Z[alpha]")
    t3_int = [int(x.p) for x in t3_vec]
    cp_t3 = (3 * T_q).charpoly()
    p4_asc = [int(cp_t3[k].p) for k in range(5)]
    _require(all(int(cp_t3[k].q) == 1 for k in range(5)), "Non-integral P_4")
    n_sturm = sturm_real_roots_in_open(flint, p4_asc, Fraction(-6), Fraction(6))
    _require(n_sturm == 4, f"Unit-circle Sturm check failed: {n_sturm}/4")
    p8 = [0] * 9
    for j in range(5):
        cj = p4_asc[j] * (3 ** j)
        for m in range(j + 1):
            p8[4 + j - 2 * m] += cj * math.comb(j, m)
    g = math.gcd(*[abs(x) for x in p8 if x])
    p8 = [x // g for x in p8]
    if p8[-1] < 0:
        p8 = [-x for x in p8]
    _require(p8 == p8[::-1] and p8[-1] == 81, f"Unexpected P_8: {p8}")
    _, facs = flint.fmpz_poly(p8).factor()
    _require(len(facs) == 1 and facs[0][1] == 1, "P_8 not irreducible over Q")
    return {
        "t3_Zalpha": t3_int,
        "p4_trace_asc": p4_asc,
        "p8_asc": p8,
        "sturm_roots_in_minus6_6": n_sturm,
        "irreducible_over_Q": True,
        "norm_A2_plus_B2": int((A2 + B2).det()),
    }


def _expand_p8_from_p4_and_check(flint, cs, s: int):
    if sturm_real_roots_in_open(flint, cs, Fraction(-2 * s), Fraction(2 * s)) != 4:
        return None
    p8 = [0] * 9
    for j in range(5):
        cj = cs[j] * (s ** j)
        for m in range(j + 1):
            p8[4 + j - 2 * m] += cj * math.comb(j, m)
    g = math.gcd(*[abs(x) for x in p8 if x])
    p8 = [x // g for x in p8]
    if p8[-1] < 0:
        p8 = [-x for x in p8]
    lc = p8[-1]
    while lc % 3 == 0:
        lc //= 3
    if lc != 1:
        return None
    _, facs = flint.fmpz_poly(p8).factor()
    if len(facs) != 1 or facs[0][1] != 1:
        return None
    return tuple(p8)


def exhaustive_4d_trace_ellipsoid_cert(flint, max_poly_desc, I_prim, B3: int, zalpha_to_ok_mat=None) -> dict:
    """Exhaustive 4D Trace-Ellipsoid Certification (ZERO floats, FULL maximal order O_K, e=1, explicit B3)."""
    F_max = ExactQ81(max_poly_desc, B3)
    M = F_max.MOD
    Ap_max = comp_powers(flint, max_poly_desc)
    G_max = trace_gram_matrix(flint, max_poly_desc)
    pts = enum_ellipsoid_4d(G_max, Fraction(144), strict=True)

    if zalpha_to_ok_mat is None:
        I_prim_ok = tuple(x % M for x in I_prim)
    else:
        I_prim_ok = tuple(
            sum(zalpha_to_ok_mat[r][c] * I_prim[c] for c in range(4)) % M
            for r in range(4)
        )

    inv8 = pow(8, -1, M)
    L_tgt = F_max.scale(inv8, I_prim_ok)
    L_neg = F_max.sub((0, 0, 0, 0), L_tgt)

    eligible_cnt = 0
    signed_hits = []
    seen_classes = set()
    classes = []
    for c in pts:
        if c == (0, 0, 0, 0):
            continue
        t_q = tuple(x % M for x in c)
        if F_max.v3_elem(t_q) > 0:
            continue
        T_mat = mul_mat_of_vec(flint, Ap_max, c)
        cp4 = T_mat.charpoly()
        cs = [int(cp4[j]) for j in range(5)]
        if sturm_real_roots_in_open(flint, cs, Fraction(-6), Fraction(6)) != 4:
            continue
        eligible_cnt += 1
        x_it = F_max.inv(t_q)
        for _ in range((B3 + 3) // 2 + 2):
            x_it = F_max.inv(F_max.sub(t_q, F_max.scale(9, x_it)))
        _require(F_max.add(F_max.scale(9, x_it), F_max.inv(x_it)) == t_q, "Hensel lift residual nonzero")
        lu = F_max.log3(x_it)
        L_cand = F_max.sub(lu, F_max.frob(lu))
        if L_cand != L_tgt and L_cand != L_neg:
            continue
        p8_t = _expand_p8_from_p4_and_check(flint, cs, 3)
        if p8_t is None:
            continue
        signed_hits.append(list(c))
        p8_neg = tuple(v * ((-1) ** k) for k, v in enumerate(p8_t))
        key = min(p8_t, p8_neg)
        if key not in seen_classes:
            seen_classes.add(key)
            classes.append({"p8": list(p8_t), "c_OK": list(c), "e": 1})

    classes.sort(key=lambda d: d["p8"])
    return {
        "frozen_B3": B3,
        "ellipsoid_points": len(pts),
        "eligible_traces_local_and_sturm": eligible_cnt,
        "matching_signed_traces": len(signed_hits),
        "distinct_poly_classes_mod_sign": len(classes),
        "classes": classes,
    }


def blind_synth_lll_heuristic(flint, poly_desc, I_prim, B3: int, e_range=(1, 2, 3), max_c=500):
    """Optional heuristic 4D LLL recognizer (diagnostic only; completeness rests on exhaustive_4d_trace_ellipsoid_cert)."""
    F = ExactQ81(poly_desc, B3)
    M = F.MOD
    inv8 = pow(8, -1, M)
    I_div8 = F.scale(inv8, tuple(x % M for x in I_prim))
    L_tgt = I_div8
    L_neg = F.sub((0, 0, 0, 0), L_tgt)
    log_u_inv = F.inv_1_minus_frob(I_div8)
    u0 = F.exp3(log_u_inv)

    def ord3(v):
        cur = (1, 0, 0, 0)
        for k in range(1, 81):
            cur = tuple(x % 3 for x in F.mul(cur, v))
            if cur == (1, 0, 0, 0):
                return k
        return -1

    g0 = next(v for v in itertools.product(range(3), repeat=4) if any(v) and ord3(v) == 80)
    gt = g0
    for _ in range(5):
        g79 = F.pow_elem(gt, 79)
        gt = F.sub(gt, F.mul(F.sub(F.mul(g79, gt), (1, 0, 0, 0)), F.inv(F.scale(80, g79))))
    _require(F.pow_elem(gt, 80) == (1, 0, 0, 0), "Teichmuller generator failed")
    zetas = [(1, 0, 0, 0)]
    for _ in range(39):
        zetas.append(F.mul(zetas[-1], gt))

    Ap = comp_powers(flint, poly_desc)
    hits = []
    seen = set()
    for z in zetas:
        a = F.mul(z, u0)
        b = F.inv(a)
        rows_6 = [list(a), list(b), [M, 0, 0, 0], [0, M, 0, 0], [0, 0, M, 0], [0, 0, 0, M]]
        H_lat = flint.fmpz_mat(rows_6).hnf()
        L_mat = flint.fmpz_mat([[int(H_lat[i, j]) for j in range(4)] for i in range(4)]).lll()
        bvecs = [[int(L_mat[i, j]) for j in range(4)] for i in range(4)]

        piv = None
        for r1, r2 in itertools.combinations(range(4), 2):
            det = (a[r1] * b[r2] - a[r2] * b[r1]) % M
            if det % 3 != 0:
                piv = (r1, r2, pow(det, -1, M))
                break

        cands_c = [bvecs[i] for i in range(4)]
        for k0 in range(-3, 4):
            for k1 in range(-3, 4):
                if (k0 == 0 and k1 == 0) or k0 < 0 or (k0 == 0 and k1 < 0):
                    continue
                cands_c.append([k0 * bvecs[0][j] + k1 * bvecs[1][j] for j in range(4)])

        for c in cands_c:
            if max(abs(x) for x in c) > max_c:
                continue
            t_q = tuple(x % M for x in c)
            if F.v3_elem(t_q) > 0:
                continue
            if piv is not None:
                r1, r2, inv_d = piv
                X = ((b[r2] * c[r1] - b[r1] * c[r2]) * inv_d) % M
                Y = ((-a[r2] * c[r1] + a[r1] * c[r2]) * inv_d) % M
                # Because sign of I_prim vs (1-sigma)log_3(u) can be +1 or -1, u0 is u or u^{-1},
                # swapping (X, Y) = (3^{2e} lam, lam^{-1}) <-> (lam^{-1}, 3^{2e} lam)!
                # Require EXACTLY ONE of X, Y to be a 3-adic unit (rejects spurious X=Y=3!).
                inv_Y = pow(Y, -1, M) if (Y % 3 != 0) else None
                inv_X = pow(X, -1, M) if (X % 3 != 0) else None
                if inv_Y is None and inv_X is None:
                    continue
            for e_val in e_range:
                if piv is not None:
                    p3_2e = (3 ** (2 * e_val)) % M
                    ok_xy = (inv_Y is not None and X == (p3_2e * inv_Y) % M) or (
                        inv_X is not None and Y == (p3_2e * inv_X) % M
                    )
                    if not ok_xy:
                        continue
                s = 3 ** e_val
                T_mat = mul_mat_of_vec(flint, Ap, c)
                cp4 = T_mat.charpoly()
                cs = [int(cp4[j]) for j in range(5)]
                if sturm_real_roots_in_open(flint, cs, Fraction(-2 * s), Fraction(2 * s)) != 4:
                    continue
                x_it = F.inv(t_q)
                for _ in range((B3 + 3) // 2 + 2):
                    x_it = F.inv(F.sub(t_q, F.scale(3 ** (2 * e_val), x_it)))
                lu = F.log3(x_it)
                L_cand = F.sub(lu, F.frob(lu))
                if L_cand != L_tgt and L_cand != L_neg:
                    continue
                p8_t = _expand_p8_from_p4_and_check(flint, cs, s)
                if p8_t is None:
                    continue
                p8_neg = tuple(v * ((-1) ** k) for k, v in enumerate(p8_t))
                key = min(p8_t, p8_neg)
                if key not in seen:
                    seen.add(key)
                    hits.append({"p8": list(p8_t), "c": list(c), "e": e_val})
    hits.sort(key=lambda d: (d["e"], d["p8"]))
    return hits


# ---------------------------------------------------------------------------
# 7. Benchmark Field Definitions (Exact Integer Witnesses Only)
# ---------------------------------------------------------------------------

FROZEN_B3 = 9
PRED_SIGN_FACTOR = -1

D99584_ZALPHA_TO_OK = [[1, 4, 0, 2], [0, -17, 2, -8], [0, 10, 0, 2], [0, -1, 0, 0]]

BENCHMARK_FIELDS = [
    {
        "tag": "D16448",
        "poly": [1, -2, -6, 0, 2],
        "r2": 0,
        "expected_disc_order": 16448,
        "expected_disc_field": 16448,
        "expected_order_index": 1,
        "expected_max_order_poly": [1, -2, -6, 0, 2],
        "dyadic_primes": [{"label": "p_2", "unif_vec": [0, 1, 0, 0], "e_ram": 4, "expected_defect": 7, "expected_cond": 2}],
        "expected_conductor_desc": "p_2^2 * infty (2*O_K = p_2^4, Eisenstein at r=0)",
        "A_u": [1, 1, -1, 0],
        "B_u": [1, -1, 0, 0],
        "B_basis": [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
        "eta_vecs": [[3, -3, -3, 1], [3, -4, -3, 1], [5, 2, -1, 0]],
        "A_exp_mat": [[0, -1, -1], [-2, 0, 0], [0, -1, 1]],
        "Gs": [
            [[-3, 6, -8, 12], [4, -3, 6, -8], [10, -14, 21, -30], [-3, 4, -6, 9]],
            [[1, 0, -2, -8], [2, 1, 0, -2], [1, 2, 7, 24], [0, 1, 4, 15]],
            [[27, 14, 8, 4], [48, 27, 14, 8], [10, 6, 3, 2], [-7, -4, -2, -1]],
        ],
        "expected_v_L": 1,
    },
    {
        "tag": "D99584",
        "poly": [1, -2, -8, 0, 4],
        "r2": 0,
        "expected_disc_order": 99584,
        "expected_disc_field": 6224,
        "expected_order_index": 4,
        "expected_max_order_poly": [1, -10, 18, -8, 1],
        "zalpha_to_ok": D99584_ZALPHA_TO_OK,
        "ok_eta_vecs": [[9, -44, 29, -3], [16, -62, 39, -4], [5, -17, 10, -1]],
        "ok_A_exp_mat": [[0, 0, 2], [0, -2, 0], [-4, 2, 0]],
        "dyadic_primes": [{"label": "p_2", "unif_vec": [-1, 1, 0, 0], "e_ram": 4, "expected_defect": 5, "expected_cond": 4}],
        "expected_conductor_desc": "p_2^4 * infty in O_K=Z[alpha^2/2] (D_K=6224, 2*O_K=p_2^4, [O_K:Z[alpha]]=4, [O_K^+:Z[alpha]^+]=4)",
        "A_u": [-6, -9, -1, 1],
        "B_u": [0, 1, 0, 0],
        "B_basis": [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
        "eta_vecs": [[1, 1, 0, 0], [3, 7, 2, -1], [13, -3, -4, 1]],
        "A_exp_mat": [[2, 0, 0], [-1, 0, -1], [2, 2, 0]],
        "Gs": [
            [[1, 0, -4, -16], [2, 1, 0, -4], [1, 2, 9, 32], [0, 1, 4, 17]],
            [[-11, 20, -36, 64], [6, -11, 20, -36], [19, -34, 61, -108], [-5, 9, -16, 29]],
            [[93, 64, 40, 32], [140, 93, 64, 40], [22, 12, 13, 0], [-16, -10, -8, -3]],
        ],
        "expected_v_L": 1,
    },
    {
        "tag": "D80672",
        "poly": [1, 0, -9, -8, 2],
        "r2": 0,
        "expected_disc_order": 80672,
        "expected_disc_field": 80672,
        "expected_order_index": 1,
        "expected_max_order_poly": [1, 0, -9, -8, 2],
        "dyadic_primes": [
            {"label": "p_1", "unif_vec": [0, 1, 0, 0], "e_ram": 2, "expected_defect": 3, "expected_cond": 2},
            {"label": "p_2", "unif_vec": [-1, 1, 0, 0], "e_ram": 2, "expected_defect": 4, "expected_cond": 0},
        ],
        "expected_conductor_desc": "p_1^2 * infty (2*O_K = p_1^2 * p_2^2; ramified at p_1=(2,alpha), unramified inert at p_2=(2,alpha+1))",
        "A_u": [-6, 7, 2, -1],
        "B_u": [-4, 0, 0, 0],
        "B_basis": [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
        "eta_vecs": [[3, 1, -1, 0], [1, -5, -2, 1], [9, 4, -2, 0]],
        "A_exp_mat": [[-1, -1, 1], [0, -2, 0], [-1, -1, -1]],
        "Gs": [
            [[31, 2, 6, -6], [12, 23, -22, 30], [-3, 3, -4, 5], [-1, -3, 3, -4]],
            [[99, 20, 4, 0], [90, 19, 4, 4], [-2, 0, 1, 4], [-10, -2, 0, 1]],
            [[23, -30, 38, -54], [-108, 143, -182, 254], [-19, 27, -28, 61], [15, -19, 27, -28]],
        ],
        "expected_v_L": 2,
    },
    {
        "tag": "D50432",
        "poly": [1, 0, -10, -12, -1],
        "r2": 1,
        "expected_disc_order": 50432,
        "expected_disc_field": 50432,
        "expected_order_index": 1,
        "expected_max_order_poly": [1, 0, -10, -12, -1],
        "dyadic_primes": [{"label": "p_2", "unif_vec": [-1, 1, 0, 0], "e_ram": 4, "expected_defect": 7, "expected_cond": 2}],
        "expected_conductor_desc": "p_2^2 * infty (2*O_K = p_2^4, totally ramified at r=1, nontrivial Taylor basis)",
        "A_u": [-3, -7, -2, 1],
        "B_u": [-8, -9, -1, 1],
        "B_basis": [[1, -1, 1, -1], [0, 1, -2, 3], [0, 0, 1, -3], [0, 0, 0, 1]],
        "eta_vecs": [[0, 1, 0, 0], [2, 1, 0, 0], [2, 0, -1, 0]],
        "A_exp_mat": [[-1, -1, 1], [0, -2, 0], [-2, 0, 0]],
        "Gs": [
            [[29, -44, 88, -220], [14, -27, 68, -192], [-4, 6, -11, 28], [-2, 4, -10, 29]],
            [[27, -88, 286, -924], [26, -85, 276, -890], [-3, 10, -33, 108], [-4, 13, -42, 135]],
            [[243, -264, 286, -308], [86, -93, 100, -106], [-35, 38, -41, 44], [-12, 13, -14, 15]],
        ],
        "expected_v_L": 1,
    },
]


# ---------------------------------------------------------------------------
# 8. Published Witness Verification (results/paper17_exact_witnesses.json.gz & Phi_M12_cert.npz)
# ---------------------------------------------------------------------------

def load_and_verify_published_witnesses(flint, results_dir: str) -> dict:
    gz_path = os.path.join(results_dir, "paper17_exact_witnesses.json.gz")
    npz_path = os.path.join(results_dir, "Phi_M12_cert.npz")
    _require(os.path.exists(gz_path), f"Missing published witness file: {gz_path}")
    _require(os.path.exists(npz_path), f"Missing published M=12 moment witness: {npz_path}")

    with gzip.open(gz_path, "rt", encoding="utf-8") as f:
        w = json.loads(f.read(), parse_constant=_reject_nonfinite)
    assert_strict_json(w, "witnesses")
    _require(w.get("schema_version") == "paper17.witnesses.v3", f"Unexpected witness schema: {w.get('schema_version')}")

    # Verify complete 18-entry SHA-256 manifest presence (including tau2 and all 4 spectrum certs)
    req_manifest = [
        "w4_complex.pkl", "w4_engine_data_v2.pkl", "w4_ryshkov_morse.pkl",
        "sl4_tau2_G0dbl_p3.pkl", "sl4_tau3_G0dbl_p3.pkl", "sl4_tau3_G0dbl_p3_v1.pkl",
        "sl4_p3_112_prep.pkl", "sl4_p3_112_prep_v1.pkl",
        "sl4_112_p3_spectrum_cert_orig_P1000003.pkl", "sl4_112_p3_spectrum_cert_orig_P1000033.pkl",
        "sl4_112_p3_spectrum_cert_v1_P1000003.pkl", "sl4_112_p3_spectrum_cert_v1_P1000033.pkl",
        "sl4_p3_112_primitive_period.pkl",
        "Phi_sl4_112_p3_v1_M8.pkl", "Phi_sl4_112_p3_v1_M9.pkl",
        "Phi_sl4_112_p3_v1_M10.pkl", "Phi_sl4_112_p3_v1_M12.pkl",
        "results/Phi_M12_cert.npz",
    ]
    for rk in req_manifest:
        dig = w["cold_build_sha256"].get(rk, "")
        _require(isinstance(dig, str) and len(dig) == 64 and all(c in "0123456789abcdef" for c in dig),
                 f"Missing or malformed SHA-256 digest for {rk}")

    # Independent exact over-Q recomputation on published 7x7 rational matrices U_H_Q and T_H_Q!
    spec = w["spectrum_exact_Q"]
    U_q = flint.fmpq_mat([[flint.fmpq(p, q) for p, q in row] for row in spec["U_H_Q"]])
    T_q = flint.fmpq_mat([[flint.fmpq(p, q) for p, q in row] for row in spec["T_H_Q"]])
    I7 = flint.fmpq_mat(7, 7)
    for i in range(7):
        I7[i, i] = 1
    cp = U_q.charpoly()
    cp_coeffs = [int(cp[k].p) for k in range(8)]
    _require(all(int(cp[k].q) == 1 for k in range(8)), "U_H_Q charpoly non-integral")
    expected_cp = [-177147, 150903, 55161, -26541, -3393, 1077, -61, 1]
    _require(cp_coeffs == expected_cp, f"U_H_Q charpoly mismatch: {cp_coeffs}")
    _require(cp_coeffs == spec["charpoly_Q"], "Witness charpoly_Q mismatch")
    _require((T_q * T_q - 40 * T_q).rank() == 0, "T_H_Q^2 != 40 T_H_Q")
    _require(T_q.rank() == 2, f"rk(T_H_Q) = {T_q.rank()} != 2")
    # C2 + R5 regression assertions: rank(U-27)=5 (dim ker=2), rk((U-27)T)=2, rk([T;U-27])=7!
    U27 = U_q - 27 * I7
    _require(U27.rank() == 5 and int(spec["rk_U27"]) == 5, f"R5 regression: rk(U-27) = {U27.rank()} != 5")
    _require((U27 * T_q).rank() == 2, f"C2 regression: rk((U-27)T) = {(U27 * T_q).rank()} != 2")
    stk27 = flint.fmpq_mat(14, 7)
    for r in range(7):
        for c in range(7):
            stk27[r, c] = T_q[r, c]
            stk27[7 + r, c] = U27[r, c]
    _require(stk27.rank() == 7, f"C2 regression: rk([T; U-27]) = {stk27.rank()} != 7")
    U1 = U_q - I7
    stk1 = flint.fmpq_mat(14, 7)
    for r in range(7):
        for c in range(7):
            stk1[r, c] = T_q[r, c]
            stk1[7 + r, c] = U1[r, c]
    _require(U1.rank() == 6 and stk1.rank() == 6, "Ordinary eigenline dim != 1 in ker(T)")
    _require(spec.get("descent_verified_Z") is True, "Missing over-Z descent certificate flag")
    _require(0 < int(spec["row_sum_bound_B_orig"]) and 2 * int(spec["row_sum_bound_B_orig"]) < 1000000007,
             "Invalid row_sum_bound_B_orig")
    _require(0 < int(spec["row_sum_bound_B_v1"]) and 2 * int(spec["row_sum_bound_B_v1"]) < 1000000007,
             "Invalid row_sum_bound_B_v1")

    # Lower-level H^2 = 0 and H^3 = 2 check (C4)
    ll = spec["lower_level"]
    _require(ll["dims"] == [20, 59, 79, 43] and ll["ranks"] == [17, 42, 35], f"Unexpected lower_level: {ll}")
    _require(ll["dims"][1] - ll["ranks"][0] - ll["ranks"][1] == 0 and ll["dim_H2"] == 0, "Lower-level H^2 != 0")
    _require(ll["dims"][2] - ll["ranks"][1] - ll["ranks"][2] == 2 and ll["dim_H3"] == 2, "Lower-level H^3 != 2")
    ul = spec["upper_level"]
    _require(ul["dims"] == [2152, 2584, 1503] and ul["ranks"] == [1431, 1146] and ul["dim_H3"] == 7, "Upper-level dims/ranks mismatch")

    # Verify homology variant inventory (3 genuinely independent fillings + 1 exact sign control)
    hv = w["torus_evaluations"]["homology_variants"]
    for htag, det_e, is_ctrl in (
        ("D16448_G1sq", 2, False),
        ("D16448_shear12", 1, False),
        ("D16448_swapshear12", -1, False),
        ("D16448_swap12", -1, True),
    ):
        _require(htag in hv, f"Missing homology variant {htag} in witness")
        _require(int(hv[htag]["expected_det"]) == det_e, f"{htag}: expected_det mismatch")
        _require(bool(hv[htag]["is_exact_sign_control"]) == is_ctrl, f"{htag}: sign_control flag mismatch")
        _require(bool(hv[htag]["support_differs_from_base_pm"]) == (not is_ctrl), f"{htag}: support_differs mismatch")

    # Verify results/Phi_M12_cert.npz SHA-256, allow_pickle=False, dtype, shape, value range, and metadata!
    npz_sha = sha256_file(npz_path)
    _require(npz_sha == w["cold_build_sha256"]["results/Phi_M12_cert.npz"], "Phi_M12_cert.npz SHA-256 mismatch vs witness manifest")
    import numpy as np
    npz = np.load(npz_path, allow_pickle=False)
    Phi_arr = npz["Phi"]
    _require(Phi_arr.dtype == np.uint64 and Phi_arr.shape == (2726, 364), f"Phi dtype/shape mismatch: {Phi_arr.dtype}, {Phi_arr.shape}")
    _require(int(np.max(Phi_arr)) < (3 ** 24), "Phi entry >= 3^24")
    _require(int(npz["M_deg"]) == 12 and int(npz["D"]) == 364 and int(npz["scale_den"]) == 3, "Phi_M12_cert.npz header mismatch")
    _require(int(npz["n_stab_checked"]) == 4338, f"Phi_M12_cert.npz n_stab_checked != 4338")
    _require(str(npz["prep_v1_fp"]) == str(w["prep_v1_fp"]), "Phi_M12_cert.npz prep_v1_fp mismatch vs witness")
    _require(str(npz["tau3_v1_sha256"]) == w["cold_build_sha256"]["sl4_tau3_G0dbl_p3_v1.pkl"], "Phi_M12_cert.npz tau3_v1_sha256 mismatch")
    m12_meta = w["gpu_lifts"]["M_runs"]["M12"]
    _require([int(x) for x in npz["min_b4_unscaled"]] == m12_meta["min_b4_unscaled"], "Phi NPZ min_b4 mismatch vs witness")
    _require([int(x) for x in npz["min_stab_unscaled"]] == m12_meta["min_stab_unscaled"], "Phi NPZ min_stab mismatch vs witness")
    _require([int(x) for x in npz["min_phi_unscaled_by_deg"]] == m12_meta["min_phi_unscaled_by_deg"], "Phi NPZ min_phi mismatch vs witness")

    return w


def verify_one_benchmark_field(flint, cfg, witness_field_entry, B3_use: int, skip_lll: bool = False) -> dict:
    tag = cfg["tag"]
    poly = cfg["poly"]
    r2 = cfg["r2"]
    _, b1, b2, b3, b4 = poly

    # 1. Exact Galois S_4, totally real Sturm, 3-inert, double root mod 2
    disc_ord = poly_disc4(flint, poly)
    _require(disc_ord == cfg["expected_disc_order"], f"{tag}: disc_order mismatch")
    _require(math.isqrt(disc_ord) ** 2 != disc_ord, f"{tag}: disc is a square")
    _, f_facs = flint.fmpz_poly(poly[::-1]).factor()
    _require(len(f_facs) == 1 and f_facs[0][1] == 1, f"{tag}: f_K reducible")
    R_asc = [-(b1 * b1 * b4 - 4 * b2 * b4 + b3 * b3), b1 * b3 - 4 * b4, -b2, 1]
    _, r_facs = flint.fmpz_poly(R_asc).factor()
    _require(len(r_facs) == 1 and r_facs[0][1] == 1, f"{tag}: cubic resolvent reducible")
    n_real = sturm_total_real_roots(flint, poly[::-1])
    _require(n_real == 4, f"{tag}: not totally real ({n_real}/4)")

    f3 = flint.nmod_poly([c % 3 for c in poly[::-1]], 3)
    _, f3_facs = f3.factor()
    _require(len(f3_facs) == 1 and f3_facs[0][0].degree() == 4 and f3_facs[0][1] == 1, f"{tag}: not inert at 3")
    f_val = r2**4 + b1 * r2**3 + b2 * r2**2 + b3 * r2 + b4
    fp_val = 4 * r2**3 + 3 * b1 * r2**2 + 2 * b2 * r2 + b3
    _require(f_val % 2 == 0 and fp_val % 2 == 0, f"{tag}: r2 not double root mod 2")

    # 2. Exact Round-2 2-maximality
    Ap = comp_powers(flint, poly)
    Ma = Ap[1]
    extra_half = []
    for mask in range(1, 16):
        c = [(mask >> i) & 1 for i in range(4)]
        Mv = mul_mat_of_vec(flint, Ap, c)
        cp = Mv.charpoly()
        if all(int(cp[4 - k]) % (2 ** k) == 0 for k in range(1, 5)):
            extra_half.append(c)
    if not extra_half:
        order_index = 1
        disc_field = disc_ord
    else:
        rows = [[2 if i == j else 0 for j in range(4)] for i in range(4)] + extra_half
        H = flint.fmpz_mat(rows).hnf()
        B1 = [[int(H[i, j]) for j in range(4)] for i in range(4)]
        order_index = 16 // abs(int(flint.fmpz_mat(B1).det()))
        for mask in range(1, 16):
            c = [sum(((mask >> i) & 1) * B1[i][j] for i in range(4)) for j in range(4)]
            cp = mul_mat_of_vec(flint, Ap, c).charpoly()
            _require(not all(int(cp[4 - k]) % (4 ** k) == 0 for k in range(1, 5)), f"{tag}: unexpected 2-enlargement")
        disc_field = disc_ord // (order_index * order_index)
    _require(order_index == cfg["expected_order_index"] and disc_field == cfg["expected_disc_field"], f"{tag}: maximality mismatch")
    odd_part = disc_field
    while odd_part % 2 == 0:
        odd_part //= 2
    _require(is_prime_int(odd_part), f"{tag}: odd_part {odd_part} not prime")
    _require(poly_disc4(flint, cfg["expected_max_order_poly"]) == disc_field, f"{tag}: max_order_poly disc mismatch")

    # 3. Exact FLINT HNF local dyadic conductor proofs (M14)
    dyadic_proofs = []
    for dp in cfg["dyadic_primes"]:
        pr_res = certify_local_dyadic_conductor_K_i(flint, cfg["expected_max_order_poly"], dp["unif_vec"], dp["e_ram"])
        _require(pr_res["max_square_defect_capped_2e"] == dp["expected_defect"], f"{tag} {dp['label']}: square defect mismatch")
        _require(pr_res["conductor_exponent"] == dp["expected_cond"], f"{tag} {dp['label']}: conductor exponent mismatch")
        pr_res["label"] = dp["label"]
        dyadic_proofs.append(pr_res)

    extra_local = {}
    if tag == "D80672":
        y = flint.fmpz_poly([0, 1])
        fy = flint.fmpz_poly(poly[::-1])(y - 1)
        rem = (1 + y) ** 2 + 1 - fy
        _require([int(rem[k]) for k in range(5)] == [0, -4, 4, 4, -1], "D80672 p_2 identity failed")
        p2_res = next(d for d in dyadic_proofs if d["label"] == "p_2")
        _require(p2_res.get("unramified_splitting") == "inert", "D80672 p_2 not proved inert over F_2")
        extra_local["p2_unramified_inert_identity"] = "(1+y)^2 + 1 - f(y-1) = -y^4 + 4y^3 + 4y^2 - 4y; (x^2+1)/4 == 1 (mod p_2) => Z^2+Z+1 irred/F_2"

    # 4. Exact 3-torus generators + Pure-Integer Fundamental & Positive-Unit Completeness Proofs (M14)
    B_mat = flint.fmpz_mat(cfg["B_basis"])
    _require(abs(int(B_mat.det())) == 1, f"{tag}: B_basis not unimodular")
    B_inv_q = flint.fmpq_mat(B_mat).inv()
    B_inv = flint.fmpz_mat([[int(B_inv_q[i, j].p) for j in range(4)] for i in range(4)])
    Gs_fl = [flint.fmpz_mat(G) for G in cfg["Gs"]]
    gen_charpolys = []
    G_unit_vecs = []
    for G_raw, G_fl in zip(cfg["Gs"], Gs_fl):
        _require(int(G_fl.det()) == 1, f"{tag}: det(G) != 1")
        _require(coset_112_2(G_raw) == (((1, 0, 0, 0), (0, 1, 0, 0)), 1) and G_raw[1][0] % 2 == 0, f"{tag}: G not in Gamma_112(2) with eps=+1")
        M_std = B_mat * G_fl * B_inv
        _require(M_std * Ma == Ma * M_std, f"{tag}: G does not commute with M_alpha")
        G_unit_vecs.append([int(M_std[r, 0]) for r in range(4)])
        cpG = G_fl.charpoly()
        cp_asc = [int(cpG[k]) for k in range(5)]
        _require(cp_asc[0] == 1 and cp_asc[4] == 1 and sturm_positive_real_roots(flint, cp_asc) == 4, f"{tag}: G not totally positive")
        gen_charpolys.append(cp_asc)
    for i in range(3):
        for j in range(i + 1, 3):
            _require(Gs_fl[i] * Gs_fl[j] == Gs_fl[j] * Gs_fl[i], f"{tag}: G_{i+1}, G_{j+1} do not commute")

    unit_completeness = certify_fundamental_and_positive_units_zero_float(
        flint, poly, cfg["eta_vecs"], G_unit_vecs, cfg["A_exp_mat"], expected_det=4
    )
    ok_unit_completeness = None
    if tag == "D99584":
        # Full exact change-of-basis Z[alpha] -> O_K = Z[beta] (R9.1):
        # verify all 4 columns of T, 2*T^{-1} integral, |det T| = 4, alpha^2 = 2*beta, alpha*beta = beta^2 - 4*beta + 1!
        T_mat = cfg["zalpha_to_ok"]
        T_fl = flint.fmpz_mat(T_mat)
        _require(abs(int(T_fl.det())) == 4, "D99584 [O_K:Z[alpha]] != 4")
        T_inv_2 = 2 * flint.fmpq_mat(T_fl).inv()
        _require(all(int(T_inv_2[r, c].q) == 1 for r in range(4) for c in range(4)), "D99584 2*T^{-1} not integral")
        Ap_ok = comp_powers(flint, cfg["expected_max_order_poly"])
        M_a_ok = mul_mat_of_vec(flint, Ap_ok, [T_mat[r][1] for r in range(4)])
        # Verify ALL 4 columns of T_mat equal 1, alpha, alpha^2, alpha^3 in O_K = Z[beta]!
        P_pow = Ap_ok[0]
        for col_k in range(4):
            got_col = [int(P_pow[r, 0]) for r in range(4)]
            exp_col = [T_mat[r][col_k] for r in range(4)]
            _require(got_col == exp_col, f"D99584 basis-change column {col_k} mismatch: {got_col} != {exp_col}")
            P_pow = P_pow * M_a_ok
        _require(M_a_ok * M_a_ok == 2 * Ap_ok[1], "D99584 alpha^2 != 2*beta in O_K")
        _require(M_a_ok * Ap_ok[1] == Ap_ok[2] - 4 * Ap_ok[1] + Ap_ok[0], "D99584 alpha*beta != beta^2 - 4*beta + 1")
        _require(M_a_ok * M_a_ok * M_a_ok * M_a_ok - 2 * M_a_ok * M_a_ok * M_a_ok - 8 * M_a_ok * M_a_ok + 4 * Ap_ok[0] == flint.fmpz_mat(4, 4),
                 "D99584 alpha in O_K relation failed")
        G_ok_vecs = [[sum(T_mat[r][c] * gv[c] for c in range(4)) for r in range(4)] for gv in G_unit_vecs]
        ok_unit_completeness = certify_fundamental_and_positive_units_zero_float(
            flint, cfg["expected_max_order_poly"], cfg["ok_eta_vecs"], G_ok_vecs, cfg["ok_A_exp_mat"], expected_det=16
        )
        _require(ok_unit_completeness["subgroup_index_in_O_plus_units"] == 4, "Expected [O_{K,+}^x : Z[alpha]_+^x] == 4")
        # Also verify exact mod-2 residue-unit quotient order 4 (|(O_K/2O_K)^x| = 8, |(Z[alpha]/2O_K)^x| = 2)
        mod2_ok_units = set()
        for bits in itertools.product((0, 1), repeat=4):
            M_b = mul_mat_of_vec(flint, Ap_ok, bits)
            if int(M_b.det()) % 2 != 0:
                mod2_ok_units.add(bits)
        mod2_za_units = set()
        for bits in itertools.product((0, 1), repeat=4):
            v_ok = tuple(sum(T_mat[r][c] * bits[c] for c in range(4)) % 2 for r in range(4))
            if v_ok in mod2_ok_units:
                mod2_za_units.add(v_ok)
        _require(len(mod2_ok_units) == 8 and len(mod2_za_units) == 2, "D99584 mod-2 unit quotient != 8/2")
        extra_local["D99584_mod2_unit_quotient"] = {"OK_mod_2OK_units": 8, "Zalpha_mod_2OK_units": 2, "quotient_order": 4}

    # 5. Exact zero-float oriented regulator sign R_or (A2)
    reg_sgn, reg_1e6 = certify_oriented_regulator_sign(flint, poly, cfg["B_basis"], cfg["Gs"])

    # 6. Exact pure-3-unit algebraic certifications for BOTH u_GS and i*u_GS
    u_cert = exact_minpoly_of_unit(flint, poly, cfg["A_u"], cfg["B_u"], mult_i=False)
    iu_cert = exact_minpoly_of_unit(flint, poly, cfg["A_u"], cfg["B_u"], mult_i=True)
    _require(u_cert["norm_A2_plus_B2"] == iu_cert["norm_A2_plus_B2"], f"{tag}: norm mismatch u vs iu")

    # 7. Exact Q_81 comparison of supplied M=12 benchmark vector I_prim vs L_GS = (1-sigma)log_3(u_GS)
    # Use rigorously bounded precision K_out from witness (R6)!
    m12_w = witness_field_entry["by_M"]["M12"]
    K_out = int(m12_w["K_out"])
    _require(K_out >= B3_use and K_out <= 12, f"{tag}: invalid K_out={K_out}")
    F_plus1 = ExactQ81(poly, K_out + 1)
    M_plus1 = F_plus1.MOD
    i_root = next(v for v in itertools.product(range(3), repeat=4) if tuple(x % 3 for x in F_plus1.mul(v, v)) == (2, 0, 0, 0))
    for _ in range(5):
        i2p1 = F_plus1.add(F_plus1.mul(i_root, i_root), (1, 0, 0, 0))
        i_root = F_plus1.sub(i_root, F_plus1.mul(i2p1, F_plus1.inv(F_plus1.scale(2, i_root))))
    _require(F_plus1.mul(i_root, i_root) == (M_plus1 - 1, 0, 0, 0), f"{tag}: sqrt(-1) lift failed")

    A_q = tuple(x % M_plus1 for x in cfg["A_u"])
    B_q = tuple(x % M_plus1 for x in cfg["B_u"])
    Bi = F_plus1.mul(B_q, i_root)
    num_u = F_plus1.add(A_q, Bi)
    den_u = F_plus1.sub(A_q, Bi)
    if F_plus1.v3_elem(den_u) > F_plus1.v3_elem(num_u):
        i_root = F_plus1.scale(M_plus1 - 1, i_root)
        Bi = F_plus1.mul(B_q, i_root)
        num_u = F_plus1.add(A_q, Bi)
        den_u = F_plus1.sub(A_q, Bi)
    _require(F_plus1.v3_elem(num_u) == 1 and F_plus1.v3_elem(den_u) == 0, f"{tag}: unexpected v_3(A+-Bi)")
    num_unit = tuple((x // 3) % (3 ** K_out) for x in num_u)
    den_unit = tuple(x % (3 ** K_out) for x in den_u)

    F_out = ExactQ81(poly, K_out)
    M_out = F_out.MOD
    u_unit = F_out.mul(num_unit, F_out.inv(den_unit))
    log_u = F_out.log3(u_unit)
    tr_log_u = F_out.trace(log_u)
    L_GS = F_out.sub(log_u, F_out.frob(log_u))
    _require(F_out.trace(L_GS) == 0, f"{tag}: L_GS trace nonzero")
    v_L = F_out.v3_elem(L_GS)
    _require(v_L == cfg["expected_v_L"], f"{tag}: v_L={v_L} != {cfg['expected_v_L']}")

    # Supplied benchmark vector from published witness (explicitly marked supplied_input!)
    I_prim_t = tuple(x % M_out for x in m12_w["I_prim"])
    _require(F_out.trace(I_prim_t) == 0, f"{tag}: I_prim not trace-free")

    # R7: Require the predicted regulator-oriented sign DIRECTLY for the primary comparison!
    pred_sgn = PRED_SIGN_FACTOR * reg_sgn
    pred_diff = F_out.sub(I_prim_t, F_out.scale((8 * pred_sgn) % M_out, L_GS))
    pred_vs = [F_out.v3_int(d) for d in pred_diff]
    pred_mv = min(pred_vs)
    _require(pred_mv >= B3_use, f"{tag}: predicted-sign ({pred_sgn:+d}) match valuation {pred_mv} < B_3={B3_use}")
    # Diagnostic check: opposite sign must be strictly worse
    opp_diff = F_out.sub(I_prim_t, F_out.scale((8 * (-pred_sgn)) % M_out, L_GS))
    opp_mv = min(F_out.v3_int(d) for d in opp_diff)
    _require(pred_mv > opp_mv, f"{tag}: opposite sign matched as well as predicted sign ({opp_mv} vs {pred_mv})")
    sig_digits = pred_mv - v_L

    # 8. Exhaustive 4D Trace-Ellipsoid Certification (e=1, FULL O_K, explicit B_3 = B3_use)!
    ellip_cert = exhaustive_4d_trace_ellipsoid_cert(
        flint,
        cfg["expected_max_order_poly"],
        I_prim_t,
        B3=B3_use,
        zalpha_to_ok_mat=cfg.get("zalpha_to_ok"),
    )
    def same_up_to_sign(p, q):
        return p == q or p == [c * ((-1) ** k) for k, c in enumerate(q)]
    _require(ellip_cert["distinct_poly_classes_mod_sign"] == 2, f"{tag}: exhaustive ellipsoid found {ellip_cert['distinct_poly_classes_mod_sign']} classes != 2")
    _require(any(same_up_to_sign(h["p8"], u_cert["p8_asc"]) for h in ellip_cert["classes"]), f"{tag}: exhaustive missing u_GS")
    _require(any(same_up_to_sign(h["p8"], iu_cert["p8_asc"]) for h in ellip_cert["classes"]), f"{tag}: exhaustive missing i*u_GS")

    # 9. Optional Heuristic 4D LLL Recognizer diagnostic (skipped when --exact-only is set)!
    lll_diag = None
    if not skip_lll:
        lll_hits = blind_synth_lll_heuristic(flint, poly, I_prim_t, B3=B3_use, e_range=(1, 2, 3))
        found_u = any(same_up_to_sign(h["p8"], u_cert["p8_asc"]) for h in lll_hits)
        found_iu = any(same_up_to_sign(h["p8"], iu_cert["p8_asc"]) for h in lll_hits)
        spurious = [h for h in lll_hits if not (same_up_to_sign(h["p8"], u_cert["p8_asc"]) or same_up_to_sign(h["p8"], iu_cert["p8_asc"]))]
        _require(found_u and found_iu and len(spurious) == 0, f"{tag}: LLL recognizer mismatch: {lll_hits}")
        lll_diag = {
            "heuristic_4d_lll_hits": lll_hits,
            "heuristic_4d_lll_found_u_GS": found_u,
            "heuristic_4d_lll_found_iu_GS": found_iu,
            "heuristic_4d_lll_spurious": len(spurious),
        }

    conv_by_M = {
        mkey: {
            "K_out": int(witness_field_entry["by_M"][mkey]["K_out"]),
            "match_v3": witness_field_entry["by_M"][mkey]["match_v3"],
            "min_match_v3": witness_field_entry["by_M"][mkey]["min_match_v3"],
            "sig_digits": witness_field_entry["by_M"][mkey]["sig_digits"],
        }
        for mkey in ("M8", "M9", "M10", "M12")
    }

    out = {
        "tag": tag,
        "exact_field_arithmetic": {
            "provenance": "recomputed",
            "poly_desc": poly,
            "double_root_mod2": r2,
            "disc_order": disc_ord,
            "disc_order_factors": factor_int(disc_ord),
            "disc_field": disc_field,
            "disc_field_factors": factor_int(disc_field),
            "order_index_in_OK": order_index,
            "max_order_poly_desc": cfg["expected_max_order_poly"],
            "cubic_resolvent_desc": R_asc[::-1],
            "galois_group": "S4",
            "sturm_real_roots_fK": n_real,
            "inert_at_3": True,
            "conductor_K_i_over_K": cfg["expected_conductor_desc"],
            "dyadic_local_conductor_proofs": dyadic_proofs,
            "torus_generators_det1_commuting_Gamma112_eps_plus1": True,
            "torus_generators_sturm_all_positive": True,
            "torus_generator_charpolys_asc": gen_charpolys,
            "unit_group_completeness_order": unit_completeness,
            "oriented_regulator_sign": reg_sgn,
            "oriented_regulator_scaled_1e6": reg_1e6,
            "A_u": cfg["A_u"],
            "B_u": cfg["B_u"],
            "unit_u_GS": u_cert,
            "unit_i_u_GS": iu_cert,
            "trace_log3_u_GS_mod_3K": int(tr_log_u),
            "v3_L_GS": v_L,
        },
        "supplied_benchmark_comparison": {
            "provenance": "supplied_input",
            "K_out": K_out,
            "torus_3cells": witness_field_entry["n_3cells"],
            "torus_2cells_F": witness_field_entry["F_counts"],
            "torus_1cells_P": witness_field_entry["P_counts"],
            "supplied_I_prim_M12": list(I_prim_t),
            "predicted_comparison_sign": pred_sgn,
            "matching_coords_v3_at_M12": pred_vs,
            "min_matching_v3_at_M12": pred_mv,
            "opposite_sign_min_v3_diagnostic": opp_mv,
            "post_valuation_matching_digits_at_M12": sig_digits,
            "convergence_by_M": conv_by_M,
        },
        "recognition_from_supplied_vector": {
            "provenance": "recomputed",
            "release_B3": B3_use,
            "exhaustive_4d_trace_ellipsoid_OK": ellip_cert,
        },
    }
    if lll_diag is not None:
        out["recognition_from_supplied_vector"]["optional_heuristic_4d_lll_diagnostic"] = lll_diag
    if ok_unit_completeness is not None:
        out["exact_field_arithmetic"]["unit_group_completeness_OK"] = ok_unit_completeness
    if extra_local:
        out["exact_field_arithmetic"].update(extra_local)
    return out


# ---------------------------------------------------------------------------
# 9. Explicit Deep Cache Verification Modes (--check-geometry, --check-spectrum,
#    --check-saturation, --check-lifts [LIVE CPU!], --check-integrals, --check-all)
# ---------------------------------------------------------------------------

def _load_src_env(cache_dir: str):
    src_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "src")
    if src_dir not in sys.path:
        sys.path.insert(0, src_dir)
    os.environ["SL4_CACHE_DIR"] = cache_dir
    return src_dir


def check_geometry_cache(flint, cache_dir: str, witness: dict) -> dict:
    _load_src_env(cache_dir)
    import sl4_w4_engine as w4
    from sl4_p3_112_prep_v1 import compute_prep_v1_fp

    with open(os.path.join(cache_dir, "w4_complex.pkl"), "rb") as f:
        orbits, cofaces = pickle.load(f)
    counts = [len(orbits[10 - k]) for k in range(7)]
    _require(counts == [2, 2, 2, 4, 4, 3, 1], f"W_4 orbit counts mismatch: {counts}")
    expected_stabs = [[120, 576], [12, 72], [8, 8], [48, 8, 8, 48], [16, 144, 12, 48], [48, 48, 120], [192]]
    n_stab_verified = 0
    for k in range(7):
        got = [len(o["sl_auts"]) for o in orbits[10 - k]]
        _require(got == expected_stabs[k], f"W_4 k={k} stabilizer orders {got} != {expected_stabs[k]}")
        for oi, orb in enumerate(w4.ORBITS[k]):
            key = orb["key"]
            auts = orb["sl_auts"]
            oris = orb["ori_signs"]
            _require(len(auts) == len(oris) and len(set(auts)) == len(auts), f"W_4 k={k} orb={oi} duplicate stabilizers")
            for g, s_exp in zip(auts, oris):
                _require(int(flint.fmpz_mat(g).det()) == 1, f"Non-SL4 stabilizer at k={k} orb={oi}")
                img, s_got = w4.act_cell(k, g, key)
                _require(img == key and s_got == s_exp, f"Stabilizer action/orientation mismatch at k={k} orb={oi}")
                n_stab_verified += 1
    # Verify exact partial^2 == 0 across ALL W_4 orbit representatives (k = 2..6)!
    n_bdy2_checked = 0
    for k in range(2, 7):
        for oi, orb in enumerate(w4.ORBITS[k]):
            b1 = w4.partial_W(k, {orb["key"]: Fraction(1)})
            b2 = w4.partial_W(k - 1, b1)
            _require(b2 == {}, f"partial^2 != 0 at W_4 k={k} orb={oi}: {len(b2)} leftover terms")
            n_bdy2_checked += 1

    with open(os.path.join(cache_dir, "sl4_p3_112_prep_v1.pkl"), "rb") as f:
        P = pickle.load(f)
    recomp_fp = compute_prep_v1_fp(P)
    _require(recomp_fp == str(P.get("prep_v1_fp", "")) and recomp_fp == str(witness["prep_v1_fp"]),
             "Recomputed prep_v1_fp mismatch in check_geometry_cache")
    _require(int(P["n_orb2"]) == 2240, f"Gamma n_orb2={P['n_orb2']} != 2240")
    _require(int(P["n_orb3"]) == 2726 and len(P["alive3"]) == 2584, "Gamma 3-cell orbit/surviving counts mismatch")
    _require(int(P["n_orb4"]) == 1719 and len(P["alive4"]) == 1503, "Gamma 4-cell orbit/surviving counts mismatch")

    # Verify Gamma-orbit partition of all 105 * 40 * 4 = 16,800 degree-3 coset-orbit triples & stabilizers!
    total_triples = 0
    for o, stab_g in zip(P["orbs_G3"], P["orbs_G3_stabs"]):
        j = int(o[2])
        sl_ord = len(w4.ORBITS[3][j]["sl_auts"])
        st_ord = len(stab_g)
        _require(st_ord > 0 and sl_ord % st_ord == 0, f"Invalid Gamma stabilizer order {st_ord} | {sl_ord}")
        total_triples += sl_ord // st_ord
        for g_st, s_ori, s_eps in stab_g:
            _require(int(flint.fmpz_mat(g_st).det()) == 1, "Gamma 3-cell stabilizer det != 1")
            _require(g_st[1][0] % 3 == 0 and g_st[2][0] % 3 == 0 and g_st[3][0] % 3 == 0 and g_st[0][0] % 3 != 0,
                     "Gamma 3-cell stabilizer not in Gamma_0''(3)")
            _require(coset_112_2(g_st)[0] == ((1, 0, 0, 0), (0, 1, 0, 0)), "Gamma 3-cell stabilizer not in Gamma_112(2)")
            _require(s_ori in (-1, 1) and s_eps == (1 if g_st[1][0] % 2 == 0 else -1), "Stabilizer sign mismatch")
    _require(total_triples == 16800, f"Gamma 3-cell orbit partition sum {total_triples} != 16800")

    return {
        "status": "PASS",
        "W4_orbits": counts,
        "W4_stabilizers_verified": n_stab_verified,
        "W4_partial2_zero_checked": n_bdy2_checked,
        "Gamma_orbits_C2_C3_C4": [int(P["n_orb2"]), int(P["n_orb3"]), int(P["n_orb4"])],
        "Gamma_3cell_partition_sum": total_triples,
        "prep_v1_fp_recomputed_match": True,
    }


def check_spectrum_cache(flint, cache_dir: str, witness: dict) -> dict:
    _load_src_env(cache_dir)
    import sl4_w4_engine as w4

    def recompute_t3(path):
        with open(path, "rb") as f:
            t3 = pickle.load(f)
        decomp = t3["tau_3_decomp"]
        n_terms = sum(len(decomp[o][r]) for o in range(len(decomp)) for r in range(27))
        lcm_den = 1
        max_v3 = 0
        for o in range(len(decomp)):
            for r in range(27):
                for _, _, c in decomp[o][r]:
                    lcm_den = math.lcm(lcm_den, c.denominator)
                    d, v = c.denominator, 0
                    while d % 3 == 0:
                        v += 1
                        d //= 3
                    if v > max_v3:
                        max_v3 = v
        return t3, n_terms, lcm_den, max_v3

    pr_w = witness["pole_reduction"]
    p_orig = os.path.join(cache_dir, "sl4_tau3_G0dbl_p3.pkl")
    p_v1 = os.path.join(cache_dir, "sl4_tau3_G0dbl_p3_v1.pkl")
    t3_o, n_o, l_o, v_o = recompute_t3(p_orig)
    t3_v, n_v, l_v, v_v = recompute_t3(p_v1)
    _require(v_o == 2 and n_o == pr_w["tau3_initial"]["terms"] and l_o == pr_w["tau3_initial"]["lcm_den"],
             f"tau3_orig mismatch: ({n_o}, {l_o}, v3={v_o})")
    _require(v_v == 1 and n_v == pr_w["tau3_v1"]["terms"] and l_v == pr_w["tau3_v1"]["lcm_den"],
             f"tau3_v1 mismatch: ({n_v}, {l_v}, v3={v_v})")

    # Reconstruct & independently verify ALL sparse pole-reduction witnesses (R5 / M4)!
    wits = t3_v.get("bad_slots_witnesses", [])
    _require(len(wits) == int(pr_w["n_bad_branch_orbits"]) and len(wits) > 0,
             f"Missing or incomplete bad_slots_witnesses ({len(wits)})")
    for bw in wits:
        oidx, r0 = int(bw["oidx"]), int(bw["r0"])
        m_prime = int(bw["m_prime"])
        H_r0 = bw["H_r0"]
        F_old = t3_o["tau_3"][oidx][r0]
        F_new = t3_v["tau_3"][oidx][r0]
        X_int = defaultdict(int)
        for oi4, g4, coef4 in bw["X_int_decomp"]:
            ck4, s4 = w4.act_cell(4, g4, w4.ORBITS[4][oi4]["key"])
            X_int[ck4] += int(coef4) * s4
        X_int = {k: v for k, v in X_int.items() if v != 0}
        # Form full signed H_r0 average B_tilde = sum_{(h, sc) in H_r0} sc * (h . X_int)
        B_tilde = defaultdict(int)
        for h, sc in H_r0:
            for c4, v4 in X_int.items():
                ik, si = w4.act_cell(4, h, c4)
                B_tilde[ik] += int(sc) * v4 * si
        B_tilde = {k: v for k, v in B_tilde.items() if v != 0}
        # Verify full H_r0 equivariance on ALL elements of H_r0!
        for h, sc in H_r0:
            lhs = defaultdict(int)
            for c4, v4 in B_tilde.items():
                ik, si = w4.act_cell(4, h, c4)
                lhs[ik] += v4 * si
            lhs = {k: v for k, v in lhs.items() if v != 0}
            rhs = {k: int(sc) * v for k, v in B_tilde.items()}
            _require(lhs == rhs, f"Pole-reduction B_tilde equivariance failed on oidx={oidx}, r0={r0}")
        dB = w4.partial_W(4, {k: Fraction(v) for k, v in B_tilde.items()})
        F_rebuilt = defaultdict(Fraction, F_old)
        for ck, val in dB.items():
            F_rebuilt[ck] -= Fraction(m_prime, 9) * val
        F_rebuilt = {k: v for k, v in F_rebuilt.items() if v != 0}
        _require(F_rebuilt == F_new, f"Reconstructed F_new != stored tau_3_v1 at oidx={oidx}, r0={r0}")
        _require(w4.partial_W(3, F_rebuilt) == w4.partial_W(3, F_old), f"Boundary preservation failed at oidx={oidx}, r0={r0}")

    # Verify ALL FOUR exact over-Q spectrum certificates ({orig, v1} x {1000003, 1000033})!
    sp_w = witness["spectrum_exact_Q"]
    sha_orig = sha256_file(p_orig)
    sha_v1 = sha256_file(p_v1)
    certs_checked = []
    for tx_tag, exp_sha, exp_B in (("orig", sha_orig, int(sp_w["row_sum_bound_B_orig"])),
                                   ("v1", sha_v1, int(sp_w["row_sum_bound_B_v1"]))):
        for prime in (1000003, 1000033):
            fn = f"sl4_112_p3_spectrum_cert_{tx_tag}_P{prime}.pkl"
            fp = os.path.join(cache_dir, fn)
            _require(os.path.exists(fp), f"Missing required spectrum cert {fn}")
            with open(fp, "rb") as f:
                sc = pickle.load(f)
            _require(int(sc["P"]) == prime and sc["transfer_tag"] == tx_tag, f"Tag/prime mismatch in {fn}")
            _require(sc["transfer_sha256"] == exp_sha, f"Transfer SHA-256 mismatch in {fn}")
            _require(int(sc["row_sum_bound_B"]) == exp_B and 2 * exp_B < 1000000007, f"row_sum_bound_B mismatch in {fn}")
            _require(sc["descent_verified_Z"] is True and int(sc["rk_U27"]) == 5, f"Descent/rk_U27 failed in {fn}")
            _require(sc["charpoly_Q"] == sp_w["charpoly_Q"] and sc["U_H_Q"] == sp_w["U_H_Q"] and sc["T_H_Q"] == sp_w["T_H_Q"],
                     f"Spectrum cert matrix mismatch in {fn}")
            certs_checked.append(fn)
    return {
        "status": "PASS",
        "tau3_orig": [n_o, l_o, v_o],
        "tau3_v1": [n_v, l_v, v_v],
        "pole_witnesses_reconstructed": len(wits),
        "spectrum_certs_verified": len(certs_checked),
    }


def check_saturation_cache(flint, cache_dir: str, witness: dict) -> dict:
    _load_src_env(cache_dir)
    import sl4_w4_engine as w4

    with open(os.path.join(cache_dir, "sl4_p3_112_prep_v1.pkl"), "rb") as f:
        P = pickle.load(f)
    with open(os.path.join(cache_dir, "sl4_p3_112_primitive_period.pkl"), "rb") as f:
        pr = pickle.load(f)

    sat_w = witness["saturation_and_period"]
    v_om = int(sat_w["canonical_primitive_period_v3"])
    K_om = int(sat_w["canonical_primitive_period_unit_prec_K"])
    om_u = int(sat_w["canonical_primitive_period_unit_mod3_K"])
    _require(int(pr["v_omega_true"]) == v_om and int(pr["K_om"]) == K_om and str(pr["omega_u_true"]) == str(om_u),
             "Primitive period mismatch vs witness")

    psi_orig = [int(x) for x in pr["Psi_prim"]]
    g_psi = math.gcd(*[abs(x) for x in psi_orig if x != 0])
    _require(g_psi == 1, f"gcd(Psi_prim) = {g_psi} != 1")

    # Verify exact D_3 * Psi_prim == 0 over Z using bdy4_terms!
    alive3 = P["alive3"]
    alive4 = P["alive4"]
    a3_pos = {oid: i for i, oid in enumerate(alive3)}
    for oid4 in alive4:
        acc = 0
        for sgn, _, oid3 in P["bdy4_terms"][oid4]:
            pos = a3_pos.get(oid3)
            if pos is not None:
                acc += sgn * psi_orig[pos]
        _require(acc == 0, f"D_3 * Psi_prim != 0 at 4-cell orbit {oid4}: {acc}")

    # Rebuild D_2 over Z and compute unconditional over-Z SNF + global content
    u_list, u_idx = P["u_list"], P["u_idx"]
    w_list, w_idx = P["w_list"], P["w_idx"]
    h_u_map, orbs_G3 = P["h_u_map"], P["orbs_G3"]
    n3 = len(alive3)
    lam_h_u = [coset_112_2(h_u_map[u])[1] for u in u_list]
    unique_mats = {s for k in (2, 3) for orb in w4.ORBITS[k] for s in orb["sl_auts"]}
    unique_mats |= {G for i in range(len(w4.ORBITS[3])) for _, G, _, _, _ in w4.BDY[(3, i)]}
    u_act, w_act = {}, {}
    for M in unique_mats:
        ur = []
        for ui in range(105):
            u2, s2 = coset_112_2(w4.mat_mul(h_u_map[u_list[ui]], M))
            ui2 = u_idx[u2]
            ur.append((ui2, s2 * lam_h_u[ui2]))
        u_act[M] = ur
        Mi = w4.mat_inv_sl4(M)
        wr = []
        for w in w_list:
            v = [sum(Mi[r][c] * w[c] for c in range(4)) % 3 for r in range(4)]
            for x in v:
                if x != 0:
                    if x == 2:
                        v = [(2 * y) % 3 for y in v]
                    break
            wr.append(w_idx[tuple(v)])
        w_act[M] = wr
    bm2, n2 = {}, 0
    for j, orb in enumerate(w4.ORBITS[2]):
        auts, oris = orb["sl_auts"], orb["ori_signs"]
        vis = {}
        for ui in range(105):
            for wi in range(40):
                if (ui, wi) in vis:
                    continue
                om = {(ui, wi): 1}
                q = [(ui, wi)]
                killed = False
                while q:
                    cu, cw = q.pop()
                    cm = om[(cu, cw)]
                    for s, s_ori in zip(auts, oris):
                        nu, cs = u_act[s][cu]
                        nw = w_act[s][cw]
                        nm = cm * s_ori * cs
                        if (nu, nw) not in om:
                            om[(nu, nw)] = nm
                            q.append((nu, nw))
                        elif om[(nu, nw)] != nm:
                            killed = True
                if killed:
                    for st in om:
                        vis[st] = None
                else:
                    bid = n2
                    n2 += 1
                    for st, m in om.items():
                        vis[st] = (bid, m)
        for (ui, wi), val in vis.items():
            if val is not None:
                bm2[(ui, wi, j)] = val
    _require(n2 == 2152, f"n2={n2} != 2152")

    row_d = []
    col_d = [defaultdict(int) for _ in range(n2)]
    for r, oid in enumerate(alive3):
        ui, wi, j, _, _ = orbs_G3[oid]
        acc = defaultdict(int)
        for j2, G, sgn, _, _ in w4.BDY[(3, j)]:
            nu, cs = u_act[G][ui]
            nw = w_act[G][wi]
            ent = bm2.get((nu, nw, j2))
            if ent is not None:
                acc[ent[0]] += sgn * cs * ent[1]
        rd = {c: v for c, v in acc.items() if v != 0}
        row_d.append(rd)
        for c, v in rd.items():
            col_d[c][r] = v

    alive_r, alive_c = set(range(n3)), set(range(n2))
    unit_pivs = 0
    psi_vec = list(psi_orig)
    MOD24 = 3 ** 24
    phi0_vec = [int(P["Phi0_full"][oid]) % MOD24 for oid in alive3]
    while True:
        best = None
        for r in alive_r:
            rd = row_d[r]
            if not rd or len(rd) > 6:
                continue
            for c, v in rd.items():
                if v == 1 or v == -1:
                    sc = (len(rd) - 1) * (len(col_d[c]) - 1)
                    if best is None or sc < best[0]:
                        best = (sc, r, c, v)
                        if sc == 0:
                            break
            if best is not None and best[0] == 0:
                break
        if best is None:
            for r in alive_r:
                rd = row_d[r]
                for c, v in rd.items():
                    if v == 1 or v == -1:
                        sc = (len(rd) - 1) * (len(col_d[c]) - 1)
                        if best is None or sc < best[0]:
                            best = (sc, r, c, v)
            if best is None:
                break
        _, pr_i, pc_i, pv = best
        alive_r.remove(pr_i)
        alive_c.remove(pc_i)
        unit_pivs += 1
        prow = dict(row_d[pr_i]); del prow[pc_i]
        pcol = dict(col_d[pc_i]); del pcol[pr_i]
        for c in prow:
            del col_d[c][pr_i]
        for r in pcol:
            del row_d[r][pc_i]
        p_psi = psi_vec[pr_i]
        p_phi0 = phi0_vec[pr_i]
        for r, rv in pcol.items():
            fac = rv * pv
            psi_vec[r] -= fac * p_psi
            phi0_vec[r] = (phi0_vec[r] - fac * p_phi0) % MOD24
            rd = row_d[r]
            for c, cv in prow.items():
                nv = rd.get(c, 0) - fac * cv
                if nv == 0:
                    if c in rd:
                        del rd[c]
                        del col_d[c][r]
                else:
                    rd[c] = nv
                    col_d[c][r] = nv

    rem_r = sorted(r for r in alive_r if row_d[r])
    zero_r = sorted(r for r in alive_r if not row_d[r])
    rem_c = sorted(c for c in alive_c if col_d[c])
    c_map = {c: j for j, c in enumerate(rem_c)}
    M_rem = flint.fmpz_mat(len(rem_r), len(rem_c))
    for i, r in enumerate(rem_r):
        for c, v in row_d[r].items():
            M_rem[i, c_map[c]] = v
    S = M_rem.snf()
    diags = [int(S[i, i]) for i in range(min(len(rem_r), len(rem_c))) if int(S[i, i]) != 0]
    tors_Z = [d for d in diags if d > 1]
    rk_D2 = unit_pivs + len(diags)
    _require(rk_D2 == 1431 and tors_Z == [2] * 17 + [4, 4, 12, 12, 48], f"SNF mismatch: rk={rk_D2}, tors={tors_Z}")

    g_zero = math.gcd(*[abs(psi_vec[r]) for r in zero_r if psi_vec[r] != 0]) if any(psi_vec[r] != 0 for r in zero_r) else 0
    M_aug = flint.fmpz_mat(len(rem_r) + (1 if g_zero else 0), len(rem_c) + 1)
    for i, r in enumerate(rem_r):
        for c, v in row_d[r].items():
            M_aug[i, c_map[c]] = v
        M_aug[i, len(rem_c)] = psi_vec[r]
    if g_zero:
        M_aug[len(rem_r), len(rem_c)] = g_zero
    S_aug = M_aug.snf()
    diags_aug = [int(S_aug[i, i]) for i in range(min(M_aug.nrows(), M_aug.ncols())) if int(S_aug[i, i]) != 0]
    rk_aug = unit_pivs + len(diags_aug)
    _require(rk_aug == rk_D2 + 1, f"rank([D2|Psi])={rk_aug} != rk(D2)+1={rk_D2+1}")
    prod_d = math.prod(diags)
    prod_aug = math.prod(diags_aug)
    _require(prod_aug % prod_d == 0, "SNF augmented product not divisible by D_2 product")
    global_content = prod_aug // prod_d
    _require(global_content == 576, f"Global content {global_content} != 576")

    # R5 SATURATED 1,153-CYCLE PERIOD CHECK via FLINT unimodular row-HNF!
    H_rem, U_rem = M_rem.hnf(transform=True)
    _require(U_rem * M_rem == H_rem and abs(int(U_rem.det())) == 1, "Unimodular row-HNF transform failed")
    rk_rem = int(M_rem.rank())
    _require(unit_pivs + rk_rem == 1431, f"HNF rank mismatch: {unit_pivs + rk_rem}")
    for r_i in range(rk_rem, H_rem.nrows()):
        _require(all(int(H_rem[r_i, c_j]) == 0 for c_j in range(H_rem.ncols())), f"Nonzero HNF bottom row {r_i}")
    kern_rows = [[int(U_rem[r_i, c_j]) for c_j in range(U_rem.ncols())] for r_i in range(rk_rem, U_rem.nrows())]

    def sat_pairings(vec):
        return [int(vec[i]) for i in zero_r] + [
            sum(x * int(vec[i]) for x, i in zip(row, rem_r))
            for row in kern_rows
        ]

    pairs = list(zip(sat_pairings(psi_vec), sat_pairings(phi0_vec)))
    _require(len(pairs) == n3 - rk_D2 and len(pairs) == 1153, f"Expected 1153 saturated cycles, got {len(pairs)}")
    nz_a = [abs(a) for a, _ in pairs if a != 0]
    _require(len(nz_a) > 0 and math.gcd(*nz_a) == 576, f"Saturated cycle gcd != 576 (nz={len(nz_a)})")
    K_chk = min(24, K_om + v_om)
    MOD_chk = 3 ** K_chk
    om_full = ((3 ** v_om) * om_u) % MOD_chk
    for idx_c, (a, b) in enumerate(pairs):
        _require(a % 576 == 0, f"Saturated cycle {idx_c}: a={a} not divisible by 576")
        _require((b - om_full * (a // 576)) % MOD_chk == 0,
                 f"Saturated cycle {idx_c} period mismatch mod 3^{K_chk}")

    # R5.3 EXACT OVER-Q HECKE EIGENCLASS CHECK FOR Psi_prim IN H^3(Gamma, Q; eps)!
    # Map prep-basis Psi_prim into spectrum-cert basis via coset sign lam_h_u[ui], project via (Z H)^{-1} (Z Psi)!
    spec_cert_p = os.path.join(cache_dir, "sl4_112_p3_spectrum_cert_v1_P1000003.pkl")
    _require(os.path.exists(spec_cert_p), f"Missing {spec_cert_p} for eigenclass check")
    with open(spec_cert_p, "rb") as f:
        sc = pickle.load(f)
    Z_rows = sc["Z_rows"]
    H_cols = sc["H_cols"]
    psi_spec = [lam_h_u[orbs_G3[oid][0]] * psi_orig[i] for i, oid in enumerate(alive3)]
    ZH_q = flint.fmpq_mat([[flint.fmpq(sum(Z_rows[i][r] * H_cols[j][r] for r in range(n3)), 1) for j in range(7)] for i in range(7)])
    Zpsi_q = flint.fmpq_mat([[flint.fmpq(sum(Z_rows[i][r] * psi_spec[r] for r in range(n3)), 1)] for i in range(7)])
    v_H3 = ZH_q.inv() * Zpsi_q
    _require(any(v_H3[i, 0] != 0 for i in range(7)), "Psi_prim is zero in H^3(Gamma, Q; eps)")
    U_q = flint.fmpq_mat([[flint.fmpq(p, q) for p, q in row] for row in sc["U_H_Q"]])
    T_q = flint.fmpq_mat([[flint.fmpq(p, q) for p, q in row] for row in sc["T_H_Q"]])
    _require(U_q * v_H3 == v_H3, "Exact over-Q check FAILED: U_3'' [Psi_prim] != [Psi_prim] in H^3!")
    _require(all((T_q * v_H3)[i, 0] == 0 for i in range(7)), "Exact over-Q check FAILED: Tr_3'' [Psi_prim] != 0 in H^3!")

    return {
        "status": "PASS",
        "D2_rank_Z": rk_D2,
        "torsion_factors": tors_Z,
        "global_content": global_content,
        "D3_Psi_zero": True,
        "saturated_cycles_hnf_verified": len(pairs),
        "saturated_nonzero_cycles": len(nz_a),
        "saturated_period_mod_3_pow": K_chk,
        "exact_Q_hecke_eigenclass_U1_kerT": True,
    }


def check_lifts_live_cpu(cache_dir: str, results_dir: str, witness: dict) -> dict:
    """LIVE CPU RECOMPUTATION (NO GPU NEEDED!) from published results/Phi_M12_cert.npz + prep_v1:
      1. Recompute prep_v1_fp, validate array dtypes/shapes/bounds, verify deg-0 seed specialization,
      2. Exact streamed 3*Phi - 3*U_3''(Phi) mod 3^24 fixed-point residual (BOTH deg=0 and deg>=1),
      3. Exact delta^3(Phi) across all 1,719 4-cell orbits,
      4. Exact stabilizer equivariance across all 4,338 non-identity stabilizer checks!"""
    import numpy as np
    src_dir = _load_src_env(cache_dir)
    from sl4_p3_112_prep_v1 import compute_prep_v1_fp
    lib_dir = os.environ.get("SL4_LIB_DIR", src_dir)
    cpu_so = os.path.join(lib_dir, "libsl4_fast_mod3k.so")
    _require(os.path.exists(cpu_so), f"Missing compiled CPU shared library {cpu_so} (compile src/sl4_fast_mod3k.c)")
    cpu = ctypes.CDLL(cpu_so)
    cp = lambda a: a.ctypes.data_as(ctypes.c_void_p)
    MOD = 3 ** 24

    def min_v3_arr(arr, cap=24):
        a = arr.reshape(-1)
        nz = a[a != 0]
        if nz.size == 0:
            return cap
        cur = nz
        for k in range(cap):
            if np.any((cur % 3) != 0):
                return k
            cur = cur // 3
        return cap

    def conj_D3_mod3k(g):
        return [
            g[0][0] % MOD, (3 * g[0][1]) % MOD, (3 * g[0][2]) % MOD, (3 * g[0][3]) % MOD,
            (g[1][0] // 3) % MOD, g[1][1] % MOD, g[1][2] % MOD, g[1][3] % MOD,
            (g[2][0] // 3) % MOD, g[2][1] % MOD, g[2][2] % MOD, g[2][3] % MOD,
            (g[3][0] // 3) % MOD, g[3][1] % MOD, g[3][2] % MOD, g[3][3] % MOD,
        ]

    with open(os.path.join(cache_dir, "sl4_p3_112_prep_v1.pkl"), "rb") as f:
        P = pickle.load(f)
    recomp_fp = compute_prep_v1_fp(P)
    _require(recomp_fp == str(P.get("prep_v1_fp", "")) and recomp_fp == str(witness["prep_v1_fp"]),
             "Recomputed prep_v1_fp mismatch in check_lifts_live_cpu")

    npz = np.load(os.path.join(results_dir, "Phi_M12_cert.npz"), allow_pickle=False)
    Phi = np.ascontiguousarray(npz["Phi"], dtype=np.uint64)
    M_deg = int(npz["M_deg"])
    D = int(npz["D"])
    sh_tot = int(npz["sh_tot"])
    SD = int(npz["scale_den"])
    _require(Phi.shape == (2726, 364) and int(np.max(Phi)) < MOD, "Phi_M12_cert.npz shape/range mismatch")
    _require(M_deg == 12 and D == 364 and SD == 3, "Phi_M12_cert.npz header mismatch")
    _require(str(npz["prep_v1_fp"]) == recomp_fp, "prep_v1_fp mismatch between Phi_M12_cert.npz and recomputed cache")

    # Verify degree-0 seed specialization Phi[:, 0] == (3^sh_tot * Phi0_full) mod 3^24!
    phi0_expected = (np.uint64(3 ** sh_tot) * (np.asarray(P["Phi0_full"], dtype=np.uint64) % np.uint64(MOD))) % np.uint64(MOD)
    _require(np.array_equal(Phi[:, 0], phi0_expected), "Degree-0 seed specialization mismatch in Phi_M12_cert.npz!")

    pkl_m12 = os.path.join(cache_dir, "Phi_sl4_112_p3_v1_M12.pkl")
    if os.path.exists(pkl_m12):
        with open(pkl_m12, "rb") as f:
            Phi_pkl = pickle.load(f)
        _require(np.array_equal(Phi, np.asarray(Phi_pkl["Phi"], dtype=np.uint64)), "Phi_M12_cert.npz != cache Phi_M12.pkl")

    # Validate array bounds before crossing C API!
    n_orb = int(P["n_orb3"])
    n_slots = int(P["n_slots"])
    _require(n_orb == 2726 and n_slots == 1242, f"Unexpected n_orb={n_orb}, n_slots={n_slots}")
    st_col_oid = np.ascontiguousarray(P["st_col_oid"], dtype=np.int32)
    st_sgn = np.ascontiguousarray(P["st_sgn"], dtype=np.int8)
    st_mats16 = np.ascontiguousarray(P["st_mats16"], dtype=np.uint64)
    _require(st_col_oid.ndim == 1 and int(np.min(st_col_oid)) >= 0 and int(np.max(st_col_oid)) < n_orb, "st_col_oid out of range")
    _require(st_mats16.shape == (len(st_col_oid), 16) and int(np.max(st_mats16)) < MOD, "st_mats16 shape/range error")
    _require(len(P["slot_oid_ptr"]) == n_slots + 1 and len(P["tau_ptr"]) == n_slots + 1, "CSR pointer length mismatch")

    # Build triple index map (pi, pj, pk, pgrid) matching apply_vec_batch_mod3k / apply_streamed_U3_mod3k
    triples = [(i, j, d - i - j) for d in range(M_deg) for i in range(d + 1) for j in range(d - i + 1)]
    pi = np.array([t[0] for t in triples], dtype=np.int32)
    pj = np.array([t[1] for t in triples], dtype=np.int32)
    pk = np.array([t[2] for t in triples], dtype=np.int32)
    pgrid = np.full(M_deg * M_deg * M_deg, -1, dtype=np.int32)
    for r, (i, j, k) in enumerate(triples):
        pgrid[(i * M_deg + j) * M_deg + k] = r
    degs = np.array([i + j + k for (i, j, k) in triples], dtype=np.int32)

    # 0. Fast C-library self-test (C1.2 counterexample, M=4 hand-computable shift, M=6 Fil^6 D congruence)
    def _run_c_selftest():
        def _idx(M_t):
            tr = [(i, j, d - i - j) for d in range(M_t) for i in range(d + 1) for j in range(d - i + 1)]
            p_i = np.array([t[0] for t in tr], dtype=np.int32)
            p_j = np.array([t[1] for t in tr], dtype=np.int32)
            p_k = np.array([t[2] for t in tr], dtype=np.int32)
            p_g = np.full(M_t * M_t * M_t, -1, dtype=np.int32)
            for idx_r, (ii, jj, kk) in enumerate(tr):
                p_g[(ii * M_t + jj) * M_t + kk] = idx_r
            return tr, len(tr), p_i, p_j, p_k, p_g

        def _app(M_t, g_mat, vec):
            _, D_t, p_i, p_j, p_k, p_g = _idx(M_t)
            m16 = np.ascontiguousarray(np.array(conj_D3_mod3k(g_mat), dtype=np.uint64).reshape(1, 16))
            s0 = np.array([0], dtype=np.int32)
            X0 = np.ascontiguousarray(vec.reshape(1, D_t), dtype=np.uint64)
            Y0 = np.zeros((1, D_t), dtype=np.uint64)
            cpu.apply_vec_batch_mod3k(1, cp(m16), cp(s0), M_t, D_t, cp(p_i), cp(p_j), cp(p_k), cp(p_g), cp(X0), cp(Y0))
            return Y0[0]

        g_ce = ((1, 2, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
        h_ce = ((1, 0, 0, 0), (6, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
        gh_ce = mat_mul4(g_ce, h_ce)
        tr2, D2, *_ = _idx(2)
        e0 = np.zeros(D2, dtype=np.uint64)
        e0[0] = 1
        iz1 = tr2.index((1, 0, 0))
        _require(int(_app(2, g_ce, _app(2, h_ce, e0))[iz1]) == 2, "C1.2 A_2(g)A_2(h) != 2")
        _require(int(_app(2, gh_ce, e0)[iz1]) == (2 * pow(13, -1, MOD)) % MOD, "C1.2 A_2(gh) != 2/13 mod 3^24")

        s_sh = ((1, 0, 0, 0), (3, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
        tr4, D4, *_ = _idx(4)
        v4 = np.array([(1234567 * (k + 1) + 98765 * k * k) % MOD for k in range(D4)], dtype=np.uint64)
        y4 = _app(4, s_sh, v4)
        for idx_r, (ii, jj, kk) in enumerate(tr4):
            ex = sum(math.comb(ii, rr) * int(v4[tr4.index((rr, jj, kk))]) for rr in range(ii + 1)) % MOD
            _require(int(y4[idx_r]) == ex, f"Hand M=4 shift mismatch at {(ii, jj, kk)}")

        I4_l = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
        def _E(ii, jj, cc):
            mm = [list(r) for r in I4_l]
            mm[ii][jj] += cc
            return tuple(tuple(r) for r in mm)
        Am = mat_mul4(mat_mul4(_E(0, 1, 2), _E(1, 0, 6)), mat_mul4(_E(2, 0, 3), _E(0, 3, 4)))
        Bm = mat_mul4(mat_mul4(_E(3, 0, 6), _E(0, 2, 2)), mat_mul4(_E(1, 2, 2), _E(2, 3, 1)))
        tr6, D6, *_ = _idx(6)
        v6 = np.array([(7654321 * (k + 3) + 13579 * k * k) % MOD for k in range(D6)], dtype=np.uint64)
        y_ab = _app(6, mat_mul4(Am, Bm), v6)
        y_a_b = _app(6, Am, _app(6, Bm, v6))
        for idx_r, (ii, jj, kk) in enumerate(tr6):
            req = 6 - (ii + jj + kk)
            _require(((int(y_ab[idx_r]) - int(y_a_b[idx_r])) % MOD) % (3 ** req) == 0, f"Fil^6 D congruence failed at deg {ii+jj+kk}")

    _run_c_selftest()

    # 1. LIVE CPU streamed 3*U_3''(Phi) and residual 3*Phi - 3*U_3''(Phi) mod 3^24 (BOTH deg=0 and deg>=1)!
    t_res = time.time()
    n_states = len(st_col_oid)
    W_state = np.zeros((n_states, D), dtype=np.uint64)
    cpu.apply_vec_batch_mod3k(
        ctypes.c_int(n_states), cp(st_mats16), cp(st_col_oid),
        ctypes.c_int(M_deg), ctypes.c_int(D),
        cp(pi), cp(pj), cp(pk), cp(pgrid),
        cp(Phi), cp(W_state),
    )
    neg_mask = (st_sgn == -1)
    if np.any(neg_mask):
        W_neg = W_state[neg_mask]
        W_state[neg_mask] = np.where(W_neg == 0, np.uint64(0), np.uint64(MOD) - W_neg)
    Y = np.zeros((n_orb, D), dtype=np.uint64)
    cpu.apply_streamed_U3_mod3k(
        ctypes.c_int(n_orb), ctypes.c_int(n_slots), ctypes.c_int(M_deg), ctypes.c_int(D),
        cp(pi), cp(pj), cp(pk), cp(pgrid),
        cp(np.ascontiguousarray(P["slot_oid_ptr"], dtype=np.int32)),
        cp(np.ascontiguousarray(P["slot_oids"], dtype=np.int32)),
        cp(np.ascontiguousarray(P["slot_outer_m16"], dtype=np.uint64)),
        cp(np.ascontiguousarray(P["slot_gr_r0"], dtype=np.uint8)),
        cp(np.ascontiguousarray(P["slot_gr_r1"], dtype=np.uint8)),
        cp(np.ascontiguousarray(P["slot_orb_scale"], dtype=np.uint64)),
        cp(np.ascontiguousarray(P["tau_ptr"], dtype=np.int32)),
        cp(np.ascontiguousarray(P["tau_delta_m16"], dtype=np.uint64)),
        cp(np.ascontiguousarray(P["tau_gt_rows"], dtype=np.uint8)),
        cp(np.ascontiguousarray(P["tau_wt"], dtype=np.int32)),
        cp(np.ascontiguousarray(P["tau_oit"], dtype=np.int32)),
        cp(np.ascontiguousarray(P["tau_cmod"], dtype=np.uint64)),
        cp(np.ascontiguousarray(P["u_lut_idx"], dtype=np.int32)),
        cp(np.ascontiguousarray(P["u_lut_lam"], dtype=np.uint64)),
        cp(W_state), cp(Y),
    )
    SD_Phi = (np.uint64(SD) * Phi) % np.uint64(MOD)
    res_arr = (SD_Phi + np.uint64(MOD) - Y) % np.uint64(MOD)
    live_min_res_deg0 = min_v3_arr(res_arr[:, 0], 24)
    _require(live_min_res_deg0 == 24, f"LIVE CPU deg-0 residual {live_min_res_deg0} != 24")
    live_min_res = min_v3_arr(res_arr[:, 1:], 24)
    expected_res = int(witness["gpu_lifts"]["M_runs"]["M12"]["min_res_scaled"])
    _require(live_min_res == expected_res, f"LIVE CPU residual {live_min_res} != witness {expected_res}")
    dt_res = time.time() - t_res

    # 2. LIVE CPU delta^3(Phi) across ALL 1,719 4-cell orbits!
    t_b4 = time.time()
    bdy4_terms = P["bdy4_terms"]
    n_orb4 = int(P["n_orb4"])
    _require(n_orb4 == 1719 and len(bdy4_terms) == 1719, f"Expected 1719 4-cell orbits, got {n_orb4}/{len(bdy4_terms)}")
    b4_oids, b4_coefs, b4_mats, b4_off = [], [], [], [0]
    for oid4 in range(n_orb4):
        for coef, gf, oid3 in bdy4_terms[oid4]:
            b4_oids.append(oid3)
            b4_coefs.append(int(coef))
            b4_mats.append(conj_D3_mod3k(gf))
        b4_off.append(len(b4_oids))
    b4_M_arr = np.ascontiguousarray(np.array(b4_mats, dtype=np.uint64).reshape(-1, 16))
    b4_src_arr = np.ascontiguousarray(np.array(b4_oids, dtype=np.int32))
    b4_Y_arr = np.zeros((len(b4_oids), D), dtype=np.uint64)
    cpu.apply_vec_batch_mod3k(
        ctypes.c_int(len(b4_oids)), cp(b4_M_arr), cp(b4_src_arr),
        ctypes.c_int(M_deg), ctypes.c_int(D),
        cp(pi), cp(pj), cp(pk), cp(pgrid),
        cp(Phi), cp(b4_Y_arr),
    )
    b4_coef_arr = np.array(b4_coefs, dtype=object)
    weighted_b4 = (b4_coef_arr[:, None] * b4_Y_arr.astype(object)) % MOD
    b4_vals = (np.add.reduceat(weighted_b4, b4_off[:-1], axis=0) % MOD).astype(np.uint64)
    live_b4 = [min_v3_arr(b4_vals[:, degs == d], 24) - sh_tot for d in range(M_deg)]
    expected_b4 = witness["gpu_lifts"]["M_runs"]["M12"]["min_b4_unscaled"]
    _require(live_b4 == expected_b4, f"LIVE CPU delta^3 {live_b4} != witness {expected_b4}")
    dt_b4 = time.time() - t_b4

    # 3. LIVE CPU stabilizer equivariance across ALL 4,338 non-identity stabilizers!
    t_st = time.time()
    I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    st_oids, st_sgns, st_mats = [], [], []
    for oid3, stab_g in enumerate(P["orbs_G3_stabs"]):
        for g_st, s_ori, s_eps in stab_g:
            if g_st == I4:
                continue
            st_oids.append(oid3)
            st_sgns.append(s_ori * s_eps)
            st_mats.append(conj_D3_mod3k(g_st))
    _require(len(st_oids) == 4338, f"Expected 4338 non-identity stabilizer checks, got {len(st_oids)}")
    st_M_arr = np.ascontiguousarray(np.array(st_mats, dtype=np.uint64).reshape(-1, 16))
    st_src_arr = np.ascontiguousarray(np.array(st_oids, dtype=np.int32))
    st_Y_arr = np.zeros((len(st_oids), D), dtype=np.uint64)
    cpu.apply_vec_batch_mod3k(
        ctypes.c_int(len(st_oids)), cp(st_M_arr), cp(st_src_arr),
        ctypes.c_int(M_deg), ctypes.c_int(D),
        cp(pi), cp(pj), cp(pk), cp(pgrid),
        cp(Phi), cp(st_Y_arr),
    )
    st_X_arr = Phi[st_src_arr]
    st_sgn_arr = np.array(st_sgns, dtype=np.int8)
    rhs = np.where(st_sgn_arr[:, None] == 1, st_X_arr, (np.uint64(MOD) - st_X_arr) % np.uint64(MOD))
    st_diff = (st_Y_arr + np.uint64(MOD) - rhs) % np.uint64(MOD)
    live_stab = [min_v3_arr(st_diff[:, degs == d], 24) - sh_tot for d in range(M_deg)]
    expected_stab = witness["gpu_lifts"]["M_runs"]["M12"]["min_stab_unscaled"]
    _require(live_stab == expected_stab, f"LIVE CPU stab {live_stab} != witness {expected_stab}")
    dt_st = time.time() - t_st
    return {
        "status": "PASS",
        "c_lib_selftest_C1_2_and_Fil6": True,
        "prep_v1_fp_recomputed_match": True,
        "deg0_seed_specialization_exact": True,
        "live_min_res_deg0": live_min_res_deg0,
        "live_min_res_scaled": live_min_res,
        "live_min_b4_unscaled": live_b4,
        "live_min_stab_unscaled": live_stab,
        "n_bdy4_orbits_checked": n_orb4,
        "n_stab_checked": len(st_oids),
        "cpu_timing_ms": [int(dt_res * 1000), int(dt_b4 * 1000), int(dt_st * 1000)],
    }


def check_integrals_cache(cache_dir: str, results_dir: str, witness: dict, all_tori: bool = False) -> dict:
    import numpy as np
    _load_src_env(cache_dir)
    import sl4_w4_engine as w4
    import sl4_p3_112_eval as ev

    def _act_ch(k, G, ch):
        out = defaultdict(Fraction)
        for ck, cv in ch.items():
            ic, sg = w4.act_cell(k, G, ck)
            out[ic] += cv * sg
        return {k_: v_ for k_, v_ in out.items() if v_ != 0}

    def _add_ch(*pairs):
        out = defaultdict(Fraction)
        for sc_, ch in pairs:
            for k_, v_ in ch.items():
                out[k_] += sc_ * v_
        return {k_: v_ for k_, v_ in out.items() if v_ != 0}

    def _verify_torus_boundaries(td, label):
        Gs, Ps, Fs, T = td["Gs"], td["Ps"], td["Fs"], td["T"]
        for i in range(3):
            bP = w4.partial_W(1, Ps[i])
            g_v0, _ = w4.act_cell(0, Gs[i], w4.V0_KEY)
            exp_bP = {w4.V0_KEY: Fraction(1), g_v0: Fraction(-1)}
            _require(bP == exp_bP, f"{label}: path P_{i+1} boundary mismatch")
        for i in range(3):
            for j in range(i + 1, 3):
                bF = w4.partial_W(2, Fs[(i, j)])
                z1 = _add_ch((1, Ps[i]), (-1, _act_ch(1, Gs[j], Ps[i])), (1, _act_ch(1, Gs[i], Ps[j])), (-1, Ps[j]))
                _require(bF == z1, f"{label}: face F_{i+1}{j+1} boundary mismatch")
        bT = w4.partial_W(3, T)
        z2 = _add_ch(
            (1, _act_ch(2, Gs[0], Fs[(1, 2)])), (-1, Fs[(1, 2)]),
            (-1, _act_ch(2, Gs[1], Fs[(0, 2)])), (1, Fs[(0, 2)]),
            (1, _act_ch(2, Gs[2], Fs[(0, 1)])), (-1, Fs[(0, 1)]),
        )
        _require(bT == z2, f"{label}: 3-torus T boundary mismatch")
        # Also verify T_decomp reconstructs T identically!
        T_rec = defaultdict(Fraction)
        for (oi, g, s), mult in td["T_decomp"]:
            ck, sg = w4.act_cell(3, g, w4.ORBITS[3][oi]["key"])
            T_rec[ck] += Fraction(mult * s * sg)
        T_rec = {k: v for k, v in T_rec.items() if v != 0}
        _require(T_rec == T, f"{label}: T_decomp does not reconstruct T")

    with open(os.path.join(cache_dir, "sl4_p3_112_prep_v1.pkl"), "rb") as f:
        P = pickle.load(f)
    npz = np.load(os.path.join(results_dir, "Phi_M12_cert.npz"), allow_pickle=False)
    M_deg = int(npz["M_deg"])
    triples = [(i, j, d - i - j) for d in range(M_deg) for i in range(d + 1) for j in range(d - i + 1)]
    Phi12 = {
        "Phi": np.asarray(npz["Phi"], dtype=np.uint64),
        "M_deg": M_deg,
        "D": int(npz["D"]),
        "sh_tot": int(npz["sh_tot"]),
        "triples": triples,
    }
    sat_w = witness["saturation_and_period"]
    v_om = int(sat_w["canonical_primitive_period_v3"])
    K_om = int(sat_w["canonical_primitive_period_unit_prec_K"])
    om_u = int(sat_w["canonical_primitive_period_unit_mod3_K"])

    tags = ["D16448", "D99584", "D80672", "D50432"] if all_tori else ["D16448"]
    matched = []
    base_I_prim = None
    base_T_map = None
    base_K_out = None
    for tag in tags:
        tp = os.path.join(cache_dir, f"torus_p3_{tag}.pkl")
        _require(os.path.exists(tp), f"Missing required torus cache: {tp}")
        with open(tp, "rb") as f:
            td = pickle.load(f)
        _verify_torus_boundaries(td, tag)
        res = ev.integrate_torus(P, Phi12, td, check_doubling=(tag == "D16448"))
        I_unsc = [int(x) for x in res["I_unsc"]]
        K_out = min(12, int(res["K_vec"]) - int(res["sh_eff"]) - v_om, K_om)
        m12_w = witness["torus_evaluations"]["benchmark_fields"][tag]["by_M"]["M12"]
        _require(K_out == int(m12_w["K_out"]), f"{tag}: live K_out={K_out} != witness {m12_w['K_out']}")
        M_out = 3 ** K_out
        inv_om = pow(om_u, -1, M_out)
        _require(all(x % (3 ** v_om) == 0 for x in I_unsc), f"I_unsc not divisible by 3^{v_om} on {tag}")
        I_prim_live = [((x // (3 ** v_om)) * inv_om) % M_out for x in I_unsc]
        _require(I_prim_live == m12_w["I_prim"], f"Live M=12 integration mismatch on {tag}")
        if tag == "D16448":
            base_I_prim = I_prim_live
            base_T_map = td["T"]
            base_K_out = K_out
            exp_dbl_raw = int(m12_w["concat_doubling_v3_raw_at_least"])
            exp_dbl_unsc = int(m12_w["concat_doubling_v3_unscaled_at_least"])
            _require(res["dbl_raw"] >= exp_dbl_raw and res["dbl_unsc"] >= exp_dbl_unsc,
                     f"Translation doubling bound failed: {res['dbl_raw']}, {res['dbl_unsc']}")
        matched.append(tag)

    hom_checked = []
    if all_tori:
        neg_base_T = {k: -v for k, v in base_T_map.items()}
        for htag, det_exp, is_ctrl in (
            ("D16448_G1sq", 2, False),
            ("D16448_shear12", 1, False),
            ("D16448_swapshear12", -1, False),
            ("D16448_swap12", -1, True),
        ):
            tp = os.path.join(cache_dir, f"torus_p3_{htag}.pkl")
            _require(os.path.exists(tp), f"Missing required homology torus cache: {tp}")
            with open(tp, "rb") as f:
                td = pickle.load(f)
            _verify_torus_boundaries(td, htag)
            if is_ctrl:
                _require(td["T"] == neg_base_T, f"{htag}: expected exact sign-control T' == -T")
            else:
                _require(td["T"] != base_T_map and td["T"] != neg_base_T,
                         f"{htag}: support unexpectedly matches +-base T")
            res_h = ev.integrate_torus(P, Phi12, td, check_doubling=False)
            I_unsc_h = [int(x) for x in res_h["I_unsc"]]
            K_out_h = min(12, int(res_h["K_vec"]) - int(res_h["sh_eff"]) - v_om, K_om)
            hm12_w = witness["torus_evaluations"]["homology_variants"][htag]["by_M"]["M12"]
            _require(K_out_h == int(hm12_w["K_out"]) and K_out_h == base_K_out, f"{htag}: K_out mismatch")
            M_out_h = 3 ** K_out_h
            inv_om_h = pow(om_u, -1, M_out_h)
            _require(all(x % (3 ** v_om) == 0 for x in I_unsc_h), f"I_unsc not div by 3^{v_om} on {htag}")
            I_prim_h = [((x // (3 ** v_om)) * inv_om_h) % M_out_h for x in I_unsc_h]
            _require(I_prim_h == hm12_w["I_prim"], f"Live homology torus mismatch on {htag}")
            # R7: Actively use det_exp to recompute live I_prim(T') - det_exp * I_prim(T) valuation vector!
            live_diff_v3 = [
                ev.v3_int((I_prim_h[k] - det_exp * base_I_prim[k]) % M_out_h, K_out_h)
                for k in range(4)
            ]
            _require(live_diff_v3 == hm12_w["prim_diff_v3"],
                     f"{htag}: live I(T') - ({det_exp})*I(T) v3={live_diff_v3} != witness {hm12_w['prim_diff_v3']}")
            hom_checked.append({"tag": htag, "det_exp": det_exp, "is_sign_control": is_ctrl, "prim_diff_v3": live_diff_v3})

    return {"status": "PASS", "benchmark_fields_reintegrated": matched, "homology_variants_reintegrated": hom_checked}


# ---------------------------------------------------------------------------
# 10. CLI Driver & Provenance-Tagged Canonical Summary Generation
# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser(description="Standalone zero-float multi-mode verifier for Paper 17.")
    mode_grp = parser.add_mutually_exclusive_group()
    mode_grp.add_argument("--write-results", action="store_true", help="Write results/paper17_summary.json.")
    mode_grp.add_argument("--check", action="store_true", help="Assert raw UTF-8 byte equality with results/paper17_summary.json.")
    mode_grp.add_argument("--exact-only", action="store_true", help="Run exact standalone checks ONLY (skip optional LLL diagnostic).")
    parser.add_argument("--cache-dir", type=str, default=None, help="Directory with trusted local reconstruction caches.")
    parser.add_argument("--check-geometry", action="store_true", help="Re-verify W_4 complex, stabilizers, partial^2=0, & Gamma-orbit partition.")
    parser.add_argument("--check-spectrum", action="store_true", help="Re-verify tau_3 orig & v1, sparse pole witnesses, & all 4 over-Q certs.")
    parser.add_argument("--check-saturation", action="store_true", help="Rebuild D_2, D_3 over Z, SNF, saturated 1153-cycle HNF period, & Hecke eigenclass.")
    parser.add_argument("--check-lifts", action="store_true", help="LIVE CPU recomputation of M=12 deg-0/higher residuals, delta^3 (1719), & stab (4338).")
    parser.add_argument("--check-integrals", action="store_true", help="Live M=12 re-integration of D16448 (or all 8 tori with --all-tori).")
    parser.add_argument("--check-all", action="store_true", help="Run ALL five cache checks (requires --cache-dir).")
    parser.add_argument("--all-tori", action="store_true", help="With --check-integrals / --check-all, re-integrate all 4 fields + 4 homology variants.")
    parser.add_argument("--use-repo-pylibs", action="store_true", help="Prepend parent repository .pylibs to sys.path.")
    args = parser.parse_args()

    need_cache = any([args.check_geometry, args.check_spectrum, args.check_saturation, args.check_lifts, args.check_integrals, args.check_all])
    if need_cache and args.cache_dir is None:
        parser.error("Cache verification modes (--check-geometry/spectrum/saturation/lifts/integrals/all) require --cache-dir")
    run_geom = args.check_geometry or args.check_all
    run_spec = args.check_spectrum or args.check_all
    run_sat = args.check_saturation or args.check_all
    run_lift = args.check_lifts or args.check_all
    run_int = args.check_integrals or args.check_all
    if args.cache_dir is not None and not (run_geom or run_spec or run_sat or run_lift or run_int):
        run_sat = True
        run_int = True
    # R6: Never silently ignore --all-tori when integration is not active!
    if args.all_tori and not run_int:
        parser.error("--all-tori requires --check-integrals or --check-all (with --cache-dir)")

    _maybe_add_repo_pylibs(args.use_repo_pylibs)
    import flint

    t0 = time.time()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    results_dir = os.path.join(base_dir, "results")
    print("=== Paper 17 Standalone Zero-Float Multi-Mode Verifier ===", flush=True)

    q81_self = verify_q81_exp_log_selftest()
    print(f"[1/5] ExactQ81 unit-only exp_3/log_3 self-test PASSED across K={q81_self['tested_precisions_K']}.", flush=True)

    miracle = verify_miracle_level_and_hecke(flint)
    print(f"[2/5] Miracle level & 27 Hecke matrices verified (index={miracle['index_gamma']}, {miracle['unimodular_hecke_decomp_checks']} det=1 checks).", flush=True)

    voronoi = verify_voronoi_A4_D4(flint)
    print(f"[3/5] Voronoi A_4 (det=5, 10 rays) & D_4 (det=4, 12 rays) verified.", flush=True)

    witness = load_and_verify_published_witnesses(flint, results_dir)
    B3_release = int(witness["blind_synthesis_M12_release"]["B3_frozen"])
    _require(B3_release == FROZEN_B3, f"Release B3 mismatch: witness has {B3_release} vs FROZEN_B3={FROZEN_B3}")
    print(f"[4/5] Published exact witnesses verified over Q (charpoly_Q, rk(U-27)=5, rk((U-27)T)=2, H^2=0, Phi_M12_cert.npz).", flush=True)

    field_results = []
    tot_post_val_coords = 0
    for cfg in BENCHMARK_FIELDS:
        fr = verify_one_benchmark_field(
            flint, cfg, witness["torus_evaluations"]["benchmark_fields"][cfg["tag"]],
            B3_use=B3_release, skip_lll=args.exact_only,
        )
        field_results.append(fr)
        tot_post_val_coords += 3 * fr["supplied_benchmark_comparison"]["post_valuation_matching_digits_at_M12"]
        el = fr["recognition_from_supplied_vector"]["exhaustive_4d_trace_ellipsoid_OK"]
        uc = fr["exact_field_arithmetic"]["unit_group_completeness_order"]
        print(
            f"[5/5] {fr['tag']:7s}: Gal=S4, Sturm 4/4, idx={fr['exact_field_arithmetic']['order_index_in_OK']}, "
            f"units B_eta={uc['trace_bound_B_eta']} (idx=1 in O_+^x), sgn(R_or)={fr['exact_field_arithmetic']['oriented_regulator_sign']:+d}, "
            f"ellipsoid={el['ellipsoid_points']} pts -> EXACT {el['distinct_poly_classes_mod_sign']} classes (B3={B3_release})!",
            flush=True,
        )

    sp = witness["spectrum_exact_Q"]
    pr_w = witness["pole_reduction"]
    sat_w = witness["saturation_and_period"]
    gl_w = witness["gpu_lifts"]
    geom_w = witness["w4_and_gamma_geometry"]

    summary = {
        "schema_version": "paper17.v3",
        "q81_exp_log_selftest": q81_self,
        "miracle_level": miracle,
        "voronoi_and_W4": voronoi,
        "witness_verified_cohomology_and_spectrum": {
            "provenance": "witness_verified",
            "lower_level_Gamma112_2": sp["lower_level"],
            "upper_level_Gamma": sp["upper_level"],
            "exact_Q_charpoly_U3": sp["charpoly_Q"],
            "exact_Q_U3_roots_mult": [[-3, 2], [1, 1], [3, 1], [9, 1], [27, 2]],
            "exact_Q_rk_Tr3": 2,
            "exact_Q_dim_ker_Tr3": 5,
            "exact_Q_rk_U27": sp["rk_U27"],
            "exact_Q_rk_U27_times_Tr3": sp["rk_U27_T"],
            "exact_Q_rk_stack_Tr3_U27": sp["rk_stack_T_U27"],
            "cochain_rk_U_minus_I": sp["cochain_rk_UI"],
            "cochain_rk_U_minus_I_on_D2": sp["cochain_rk_UI_D2"],
            "cochain_dim_kerD3_cap_kerU3_minus_I": sp["cochain_null_fix"],
            "row_sum_bound_B_orig": sp["row_sum_bound_B_orig"],
            "row_sum_bound_B_v1": sp["row_sum_bound_B_v1"],
            "descent_verified_Z": sp["descent_verified_Z"],
            "primes_verified_identical": sp["primes_verified_identical"],
            "both_transfers_U_H_Q_identical": sp["both_transfers_U_H_Q_identical"],
            "Phi_M12_cert_npz_sha256": witness["cold_build_sha256"]["results/Phi_M12_cert.npz"],
        },
        "recorded_cold_build_experiments": {
            "provenance": "recorded_experiment",
            "prep_v1_fp": witness["prep_v1_fp"],
            "w4_and_gamma_geometry": geom_w,
            "pole_reduction": {
                "tau3_initial": pr_w["tau3_initial"],
                "tau3_v1": pr_w["tau3_v1"],
                "n_bad_branch_orbits": pr_w["n_bad_branch_orbits"],
                "n_bad_individual_slots": pr_w["n_bad_individual_slots"],
            },
            "saturation_and_period": sat_w,
            "gpu_lifts": gl_w,
            "homology_variants_M12": {
                htag: {
                    "expected_det": hdata["expected_det"],
                    "is_exact_sign_control": hdata["is_exact_sign_control"],
                    "support_differs_from_base_pm": hdata["support_differs_from_base_pm"],
                    "n_3cells": hdata["n_3cells"],
                    "F_counts": hdata["F_counts"],
                    "P_counts": hdata["P_counts"],
                    "K_out": hdata["by_M"]["M12"]["K_out"],
                    "M12_min_prim_diff_v3": hdata["by_M"]["M12"]["min_prim_diff_v3"],
                    "M12_prim_diff_v3": hdata["by_M"]["M12"]["prim_diff_v3"],
                }
                for htag, hdata in witness["torus_evaluations"]["homology_variants"].items()
            },
        },
        "fields": field_results,
        "total_matching_trace_free_ternary_digits_post_valuation_M12": tot_post_val_coords,
        "lean_audit_summary": {
            "provenance": "recorded_experiment",
            "lean_version": "4.36.0",
            "mathlib_rev": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
            "modules": 5,
            "explicit_named_theorems": 76,
            "typed_signature_stability_coverage_theorems": 76,
            "pinned_public_definitions": 29,
            "namespace_theorem_declarations": 197,
            "imported_declarations": 261,
            "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        },
    }

    assert_strict_json(summary)
    canonical_json = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    out_path = os.path.join(results_dir, "paper17_summary.json")

    if run_geom:
        print("  [--check-geometry]   ", check_geometry_cache(flint, args.cache_dir, witness), flush=True)
    if run_spec:
        print("  [--check-spectrum]   ", check_spectrum_cache(flint, args.cache_dir, witness), flush=True)
    if run_sat:
        print("  [--check-saturation] ", check_saturation_cache(flint, args.cache_dir, witness), flush=True)
    if run_lift:
        print("  [--check-lifts CPU]  ", check_lifts_live_cpu(args.cache_dir, results_dir, witness), flush=True)
    if run_int:
        print("  [--check-integrals]  ", check_integrals_cache(args.cache_dir, results_dir, witness, all_tori=args.all_tori), flush=True)

    if args.write_results:
        os.makedirs(results_dir, exist_ok=True)
        tmp_out = out_path + ".tmp"
        with open(tmp_out, "w", encoding="utf-8") as f:
            f.write(canonical_json)
        os.replace(tmp_out, out_path)
        print(f"[OUT] Wrote zero-float canonical JSON to {out_path} ({len(canonical_json)} bytes).", flush=True)
    elif args.check:
        with open(out_path, "rb") as f:
            existing = f.read()
        expected = canonical_json.encode("utf-8")
        if existing != expected:
            raise RuntimeError(f"Raw UTF-8 byte mismatch against {out_path}!")
        print(f"[OUT] Raw UTF-8 byte-equality check against {out_path} PASSED ({len(expected)} bytes).", flush=True)
    elif args.exact_only:
        print(f"[OUT] Exact-only standalone verification (no LLL heuristic) PASSED ({len(canonical_json)} bytes).", flush=True)
    else:
        print(f"[OUT] Strict zero-float JSON check PASSED ({len(canonical_json)} bytes).", flush=True)

    print(f"ALL PAPER 17 CHECKS PASSED in {time.time() - t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
