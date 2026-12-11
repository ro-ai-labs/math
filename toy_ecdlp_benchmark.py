#!/usr/bin/env python3
"""Blinded toy ECDLP benchmark auditing TraceCriterion conic algebra vs baselines.

Strictly separates public curve parameters (p, a, b, G, n, R) from the hidden scalar k.
Measures:
  - Suite A: End-to-end blinded key recovery across toy curves and secp256k1-like primes
             (exhaustive Python, exhaustive C, Pollard rho C, conic msolve IC, MITM-5 IC).
  - Suite B: Scaling laws as field size p grows toward secp256k1 properties
             (F4/msolve explosion in factor-base degree m vs O(1/p) hit-rate collapse).
  - Suite C: Blinded cvc5 QF_FF probe comparing H mod C = 0 vs Tr(V)=5 vs V=1.
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PYLIBS = ROOT / '.pylibs'
if str(PYLIBS) not in sys.path:
    sys.path.insert(0, str(PYLIBS))

from flint import nmod_poly  # type: ignore
import sympy as sp  # type: ignore

LIB_MSOLVE = ctypes.CDLL(str(ROOT / 'libmsolve_inproc.so'))
LIB_MSOLVE.solve_ff_inproc.argtypes = [
    ctypes.c_uint32, ctypes.c_int32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32),
    ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_int64),
]
LIB_MSOLVE.solve_ff_inproc.restype = ctypes.c_int32

LIB_BASE = ctypes.CDLL(str(ROOT / 'libec_baseline.so'))
_u64 = ctypes.c_uint64
_pu64 = ctypes.POINTER(ctypes.c_uint64)
LIB_BASE.exhaustive_ecdlp_c.argtypes = [_u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, _pu64]
LIB_BASE.exhaustive_ecdlp_c.restype = _u64
LIB_BASE.pollard_rho_ecdlp_c.argtypes = [_u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, _pu64]
LIB_BASE.pollard_rho_ecdlp_c.restype = _u64


@dataclass(frozen=True)
class PublicECProblem:
    """Strict blinding boundary: exposes ONLY public parameters (no secret_k)."""
    name: str
    p: int
    a: int
    b: int
    G: tuple[int, int]
    n: int
    R: tuple[int, int]


class CountingCurve:
    """Short Weierstrass curve y^2 = x^3 + a*x + b mod p with explicit EC-op counter."""

    def __init__(self, p: int, a: int, b: int):
        self.p = int(p)
        self.a = int(a) % self.p
        self.b = int(b) % self.p
        self.adds = 0
        self.doubles = 0

    def reset_ops(self) -> None:
        self.adds = 0
        self.doubles = 0

    def total_ops(self) -> int:
        return self.adds + self.doubles

    def is_on_curve(self, P: tuple[int, int] | None) -> bool:
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0

    def neg(self, P: tuple[int, int] | None) -> tuple[int, int] | None:
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P: tuple[int, int] | None, Q: tuple[int, int] | None) -> tuple[int, int] | None:
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                self.adds += 1
                return None
            lam = ((3 * x1 * x1 + self.a) * pow(2 * y1, -1, p)) % p
            self.doubles += 1
        else:
            lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
            self.adds += 1
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k: int, P: tuple[int, int] | None) -> tuple[int, int] | None:
        res = None
        cur = P
        k = int(k)
        while k > 0:
            if k & 1:
                res = self.add(res, cur)
            k >>= 1
            if k > 0:
                cur = self.add(cur, cur)
        return res


def sqrt_mod_p(rhs: int, p: int) -> int | None:
    rhs %= p
    if rhs == 0:
        return 0
    if pow(rhs, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(rhs, (p + 1) // 4, p)
    # Tonelli-Shanks
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(rhs, q, p)
    r = pow(rhs, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2i = (t * t) % p
        while t2i != 1:
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def verify_curve_certificate(spec: dict) -> None:
    p, a, b, n = spec['p'], spec['a'], spec['b'], spec['n']
    G = tuple(spec['G'])
    assert sp.isprime(p), f'p={p} not prime'
    assert sp.isprime(n), f'n={n} not prime'
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert disc != 0, f'singular curve {spec}'
    c = CountingCurve(p, a, b)
    assert c.is_on_curve(G)
    assert c.mul(n, G) is None, f'n*G != O on {spec["name"]}'
    hasse_upper = p + 1 + 2 * math.isqrt(p) + 1
    if p < 200:
        cnt = 1
        for x in range(p):
            rhs = (pow(x, 3, p) + a * x + b) % p
            if rhs == 0:
                cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
        assert cnt == n, f'#E(F_{p})={cnt} != n={n} on {spec["name"]}'
    else:
        assert 2 * n > hasse_upper, f'cofactor not uniquely 1 on {spec["name"]}'


def get_curve_suite() -> list[dict]:
    """Curated multi-curve, multi-scale suite including secp256k1-like primes (p % 12 == 7, b=7)."""
    suite = [
        # Boundary minimal example (p=13, b=7: only 3 abscissae -> 0 conic relations possible)
        {'name': 'b4_p13_b7', 'bits': 4, 'p': 13, 'a': 0, 'b': 7, 'n': 7, 'G': (7, 8), 'secp_like': False, 'run_exh_py': True, 'run_ic': True},
        # Small non-GLV (a != 0, p % 3 == 2)
        {'name': 'b6_p47_a1b4', 'bits': 6, 'p': 47, 'a': 1, 'b': 4, 'n': 59, 'G': (1, 37), 'secp_like': False, 'run_exh_py': True, 'run_ic': True},
        # Small b=7 curves
        {'name': 'b6_p43_b7', 'bits': 6, 'p': 43, 'a': 0, 'b': 7, 'n': 31, 'G': (2, 31), 'secp_like': False, 'run_exh_py': True, 'run_ic': True},
        {'name': 'b7_p67_secp', 'bits': 7, 'p': 67, 'a': 0, 'b': 7, 'n': 79, 'G': (2, 22), 'secp_like': True, 'run_exh_py': True, 'run_ic': True},
        {'name': 'b7_p79_a0b3', 'bits': 7, 'p': 79, 'a': 0, 'b': 3, 'n': 97, 'G': (1, 2), 'secp_like': False, 'run_exh_py': True, 'run_ic': True},
        # 10-bit contrast: secp256k1-like vs b=3 vs a!=0 non-GLV
        {'name': 'b10_p823_secp', 'bits': 10, 'p': 823, 'a': 0, 'b': 7, 'n': 829, 'G': (1, 568), 'secp_like': True, 'run_exh_py': True, 'run_ic': True},
        {'name': 'b10_p823_a0b3', 'bits': 10, 'p': 823, 'a': 0, 'b': 3, 'n': 829, 'G': (1, 2), 'secp_like': False, 'run_exh_py': True, 'run_ic': True},
        {'name': 'b10_p827_a5b8', 'bits': 10, 'p': 827, 'a': 5, 'b': 8, 'n': 809, 'G': (1, 798), 'secp_like': False, 'run_exh_py': True, 'run_ic': True},
        # Scaled secp256k1-like primes (y^2 = x^3 + 7, p % 12 == 7, prime n, h=1)
        {'name': 'b14_p8467_secp', 'bits': 14, 'p': 8467, 'a': 0, 'b': 7, 'n': 8563, 'G': (2, 3715), 'secp_like': True, 'run_exh_py': True, 'run_ic': True},
        {'name': 'b17_p131371_secp', 'bits': 17, 'p': 131371, 'a': 0, 'b': 7, 'n': 131893, 'G': (3, 59788), 'secp_like': True, 'run_exh_py': True, 'run_ic': True},
        {'name': 'b20_p1046047_secp', 'bits': 20, 'p': 1046047, 'a': 0, 'b': 7, 'n': 1046779, 'G': (1, 194336), 'secp_like': True, 'run_exh_py': True, 'run_ic': True},
        {'name': 'b24_p9438571_secp', 'bits': 24, 'p': 9438571, 'a': 0, 'b': 7, 'n': 9441361, 'G': (4, 1045022), 'secp_like': True, 'run_exh_py': False, 'run_ic': True},
        {'name': 'b28_p150996427_secp', 'bits': 28, 'p': 150996427, 'a': 0, 'b': 7, 'n': 151016377, 'G': (2, 58456345), 'secp_like': True, 'run_exh_py': False, 'run_ic': True},
        {'name': 'b30_p1073741503_secp', 'bits': 30, 'p': 1073741503, 'a': 0, 'b': 7, 'n': 1073755141, 'G': (1, 349074442), 'secp_like': True, 'run_exh_py': False, 'run_ic': True},
        # Beyond msolve's < 2^31 cap: 32-bit fixture & 36-bit Solinas-like secp256k1 prime
        {'name': 'b32_p2415919123_secp', 'bits': 32, 'p': 2415919123, 'a': 0, 'b': 7, 'n': 2416015489, 'G': (2, 396557640), 'secp_like': True, 'run_exh_py': False, 'run_ic': False},
        {'name': 'b36_p68719475707_secp', 'bits': 36, 'p': 68719475707, 'a': 0, 'b': 7, 'n': 68718961147, 'G': (2, 39864926934), 'secp_like': True, 'run_exh_py': False, 'run_ic': False},
    ]
    for s in suite:
        verify_curve_certificate(s)
    return suite


# ---------------------------------------------------------------------------
# Fast 4-variable polynomial expansion for arbitrary (a, b) and H(X) mod C(X)
# ---------------------------------------------------------------------------

def _poly_add(u: dict[tuple[int, int, int, int], int], v: dict[tuple[int, int, int, int], int], p: int):
    out = dict(u)
    for k, c in v.items():
        val = (out.get(k, 0) + c) % p
        if val:
            out[k] = val
        elif k in out:
            del out[k]
    return out


def _poly_sub(u: dict[tuple[int, int, int, int], int], v: dict[tuple[int, int, int, int], int], p: int):
    out = dict(u)
    for k, c in v.items():
        val = (out.get(k, 0) - c) % p
        if val:
            out[k] = val
        elif k in out:
            del out[k]
    return out


def _poly_scale(u: dict[tuple[int, int, int, int], int], s: int, p: int):
    s %= p
    if s == 0 or not u:
        return {}
    return {k: (c * s) % p for k, c in u.items() if (c * s) % p}


def _poly_mul(u: dict[tuple[int, int, int, int], int], v: dict[tuple[int, int, int, int], int], p: int):
    if not u or not v:
        return {}
    out: dict[tuple[int, int, int, int], int] = {}
    for (a0, a1, a2, a3), ca in u.items():
        for (b0, b1, b2, b3), cb in v.items():
            k = (a0 + b0, a1 + b1, a2 + b2, a3 + b3)
            out[k] = out.get(k, 0) + ca * cb
    return {k: c % p for k, c in out.items() if c % p}


def _poly_mul_sub_into(acc: dict[tuple[int, int, int, int], int], u: dict[tuple[int, int, int, int], int], v: dict[tuple[int, int, int, int], int], p: int):
    if not u or not v:
        return
    for (a0, a1, a2, a3), ca in u.items():
        for (b0, b1, b2, b3), cb in v.items():
            k = (a0 + b0, a1 + b1, a2 + b2, a3 + b3)
            acc[k] = acc.get(k, 0) - ca * cb


def build_conic_remainder_polys(p: int, a_c: int, b_c: int, r: int, yR: int, H_coeffs: list[int]):
    """Build exact remainder polynomials [r0, r1, r2, r3, r4] of H(X) mod C(X) in Z_p[a2,a1,s,t].

    Curve: y^2 = x^3 + a_c*x + b_c.
    Target: R = (r, yR).
    a(X) = X^3 + a2*X^2 + a1*X + a0, where a0 = yR*(s*r + t) - (r^3 + a2*r^2 + a1*r).
    b(X) = s*X + t.
    N(X) = a(X)^2 - (X^3 + a_c*X + b_c)*b(X)^2 = (X - r) * C(X), where C is monic deg 5.
    """
    Z = (0, 0, 0, 0)
    def const(v):
        v %= p
        return {Z: v} if v else {}

    p_a2 = {(1, 0, 0, 0): 1}
    p_a1 = {(0, 1, 0, 0): 1}
    p_s = {(0, 0, 1, 0): 1}
    p_t = {(0, 0, 0, 1): 1}
    r_p = r % p
    yR_p = yR % p
    r2 = (r_p * r_p) % p
    r3 = (r2 * r_p) % p

    # a0 = yR*r*s + yR*t - r^3 - r^2*a2 - r*a1
    a0 = {}
    for term, coef in [((0, 0, 1, 0), yR_p * r_p), ((0, 0, 0, 1), yR_p), (Z, -r3), ((1, 0, 0, 0), -r2), ((0, 1, 0, 0), -r_p)]:
        c = coef % p
        if c:
            a0[term] = c

    a_poly = [a0, p_a1, p_a2, {Z: 1}]
    b_poly = [p_t, p_s]

    # b^2 = [t^2, 2st, s^2]
    b2 = [
        {(0, 0, 0, 2): 1},
        {(0, 0, 1, 1): 2 % p} if 2 % p else {},
        {(0, 0, 2, 0): 1},
    ]
    # a^2 (length 7)
    aa = [{} for _ in range(7)]
    for i in range(4):
        for j in range(4):
            aa[i + j] = _poly_add(aa[i + j], _poly_mul(a_poly[i], a_poly[j], p), p)
    # rhs = (X^3 + a_c*X + b_c) * b^2 (length 6)
    f_poly = [const(b_c), const(a_c), {}, {Z: 1}]
    for i in range(4):
        if not f_poly[i]:
            continue
        for j in range(3):
            if not b2[j]:
                continue
            aa[i + j] = _poly_sub(aa[i + j], _poly_mul(f_poly[i], b2[j], p), p)

    # Synthetic division of N(X) by (X - r) gives monic deg-5 C = [C0, C1, C2, C3, C4, 1]
    C = [{} for _ in range(6)]
    rem = aa[6]
    C[5] = rem
    for i in range(5, 0, -1):
        rem = _poly_add(aa[i], _poly_scale(rem, r_p, p), p)
        C[i - 1] = rem
    # Sanity: aa[0] + r*rem == 0 (universal identity for valid R)

    # Synthetic reduction of H(X) mod C(X)
    cur: list[dict[tuple[int, int, int, int], int]] = [const(c) for c in H_coeffs]
    while len(cur) > 5:
        lead = cur.pop()
        if lead:
            shift = len(cur) - 5
            for j in range(5):
                _poly_mul_sub_into(cur[shift + j], lead, C[j], p)
            for j in range(5):
                cur[shift + j] = {k: v % p for k, v in cur[shift + j].items() if v % p}
    while len(cur) < 5:
        cur.append({})
    return cur


def solve_conic_msolve(p: int, a_c: int, b_c: int, R: tuple[int, int], H_coeffs: list[int], max_sols: int = 128):
    rem = build_conic_remainder_polys(p, a_c, b_c, R[0], R[1], H_coeffs)
    lens_l = []
    exps_l = []
    cfs_l = []
    for poly in rem:
        terms = [(mon, cf % p) for mon, cf in poly.items() if cf % p != 0]
        lens_l.append(len(terms))
        for mon, cf in terms:
            exps_l.extend(mon)
            cfs_l.append(int(cf))
    if all(l == 0 for l in lens_l):
        return 'degenerate_zero', []
    lens = (ctypes.c_int32 * len(lens_l))(*lens_l)
    exps = (ctypes.c_int32 * max(1, len(exps_l)))(*(exps_l if exps_l else [0]))
    cfs = (ctypes.c_int32 * max(1, len(cfs_l)))(*(cfs_l if cfs_l else [0]))
    out = (ctypes.c_int64 * (max_sols * 4))()
    nsol = LIB_MSOLVE.solve_ff_inproc(p, 4, len(lens_l), lens, exps, cfs, 1, max_sols, out)
    if nsol < 0:
        return 'unsat', []
    sols = [(int(out[i * 4]), int(out[i * 4 + 1]), int(out[i * 4 + 2]), int(out[i * 4 + 3])) for i in range(nsol)]
    return 'sat', sols


def extract_conic_points(p: int, a_c: int, b_c: int, R: tuple[int, int], params: tuple[int, int, int, int], valid_x_set: set[int]):
    a2, a1, s, t = params
    r, yR = R
    a0 = (yR * (s * r + t) - (pow(r, 3, p) + a2 * r * r + a1 * r)) % p
    a_p = [a0, a1, a2, 1]
    b_p = [t, s]
    N = [0] * 7
    for i in range(4):
        for j in range(4):
            N[i + j] = (N[i + j] + a_p[i] * a_p[j]) % p
    bb = [(b_p[0] * b_p[0]) % p, (2 * b_p[0] * b_p[1]) % p, (b_p[1] * b_p[1]) % p]
    f_poly = [b_c % p, a_c % p, 0, 1]
    for i in range(4):
        for j in range(3):
            N[i + j] = (N[i + j] - f_poly[i] * bb[j]) % p
    Cnum = [0] * 6
    remv = N[6]
    Cnum[5] = remv
    for i in range(5, 0, -1):
        remv = (N[i] + r * remv) % p
        Cnum[i - 1] = remv
    rts = nmod_poly(Cnum, p).roots()
    if len(rts) != 5 or any(int(mult) != 1 for _, mult in rts):
        return None
    pts = []
    seen = {r}
    for rt, _ in rts:
        x = int(rt)
        if x in seen or x not in valid_x_set:
            return None
        seen.add(x)
        den = (s * x + t) % p
        if den == 0:
            return None
        ax = (a0 + x * (a1 + x * (a2 + x))) % p
        y = (-ax * pow(den, -1, p)) % p
        if (y * y - (x * x * x + a_c * x + b_c)) % p != 0:
            return None
        pts.append((x, y))
    # Verify exact geometric group sum == R
    c = CountingCurve(p, a_c, b_c)
    acc = None
    for pt in pts:
        acc = c.add(acc, pt)
    if acc != R:
        return None
    return pts


def build_H_linear(xs: list[int], p: int) -> list[int]:
    H = [1]
    for xv in xs:
        nh = [0] * (len(H) + 1)
        for i, c in enumerate(H):
            nh[i] = (nh[i] - xv * c) % p
            nh[i + 1] = (nh[i + 1] + c) % p
        H = nh
    return H


def build_H_glv(us: list[int], p: int) -> list[int]:
    H = [1]
    for uv in us:
        nh = [0] * (len(H) + 3)
        for i, c in enumerate(H):
            nh[i] = (nh[i] - uv * c) % p
            nh[i + 3] = (nh[i + 3] + c) % p
        H = nh
    return H


# ---------------------------------------------------------------------------
# Incremental Mod-n Gaussian Elimination
# ---------------------------------------------------------------------------

class ModNLinearSolver:
    def __init__(self, m: int, n: int):
        self.m = m
        self.n = n
        self.pivots: dict[int, list[int]] = {}

    @property
    def rank(self) -> int:
        return len(self.pivots)

    def add_equation(self, coeffs: list[int], rhs: int) -> bool:
        """Insert sum coeffs[j]*l_j == rhs mod n. Returns True if rank increased."""
        n = self.n
        row = [c % n for c in coeffs] + [rhs % n]
        for col in range(self.m):
            val = row[col]
            if val == 0:
                continue
            if col in self.pivots:
                prow = self.pivots[col]
                for j in range(col, self.m + 1):
                    row[j] = (row[j] - val * prow[j]) % n
            else:
                inv = pow(val, -1, n)
                for j in range(col, self.m + 1):
                    row[j] = (row[j] * inv) % n
                self.pivots[col] = row
                return True
        return False

    def solve(self) -> list[int] | None:
        if self.rank < self.m:
            return None
        n = self.n
        sol = [0] * self.m
        for col in range(self.m - 1, -1, -1):
            row = self.pivots[col]
            rhs = row[self.m]
            for j in range(col + 1, self.m):
                rhs = (rhs - row[j] * sol[j]) % n
            sol[col] = rhs % n
        return sol


# ---------------------------------------------------------------------------
# ECDLP Solvers (Strictly Blinded: accept ONLY PublicECProblem)
# ---------------------------------------------------------------------------

def solve_exhaustive_py(prob: PublicECProblem, max_ops: int = 2_000_000) -> dict:
    t0 = time.perf_counter()
    c = CountingCurve(prob.p, prob.a, prob.b)
    cur = prob.G
    limit = min(prob.n - 1, max_ops)
    for k in range(1, limit + 1):
        if cur == prob.R:
            return {
                'status': 'solved',
                'recovered_k': k,
                'ec_ops': c.total_ops(),
                'solver_calls': 0,
                'wall_s': time.perf_counter() - t0,
            }
        if k < limit:
            cur = c.add(cur, prob.G)
    return {'status': 'budget_exceeded', 'recovered_k': None, 'ec_ops': c.total_ops(), 'solver_calls': 0, 'wall_s': time.perf_counter() - t0}


def solve_exhaustive_c(prob: PublicECProblem, max_ops: int = 0) -> dict:
    t0 = time.perf_counter()
    ops = _u64(0)
    k = LIB_BASE.exhaustive_ecdlp_c(prob.p, prob.a, prob.b, prob.n, prob.G[0], prob.G[1], prob.R[0], prob.R[1], max_ops, ctypes.byref(ops))
    dt = time.perf_counter() - t0
    return {
        'status': 'solved' if k > 0 else 'budget_exceeded',
        'recovered_k': int(k) if k > 0 else None,
        'ec_ops': int(ops.value),
        'solver_calls': 0,
        'wall_s': dt,
    }


def solve_pollard_rho_c(prob: PublicECProblem, seed: int = 1, max_ops: int = 0) -> dict:
    t0 = time.perf_counter()
    ops = _u64(0)
    k = LIB_BASE.pollard_rho_ecdlp_c(prob.p, prob.a, prob.b, prob.n, prob.G[0], prob.G[1], prob.R[0], prob.R[1], seed, max_ops, ctypes.byref(ops))
    dt = time.perf_counter() - t0
    return {
        'status': 'solved' if k > 0 else 'budget_exceeded',
        'recovered_k': int(k) if k > 0 else None,
        'ec_ops': int(ops.value),
        'solver_calls': 0,
        'wall_s': dt,
    }


def _find_factor_base(prob: PublicECProblem, m: int, use_glv: bool):
    p, a, b, G, n = prob.p, prob.a, prob.b, prob.G, prob.n
    curve = CountingCurve(p, a, b)
    if use_glv:
        assert a == 0 and p % 3 == 1 and n > 3
        # Cube root of unity omega mod p
        g_prim = 2
        while pow(g_prim, (p - 1) // 3, p) == 1:
            g_prim += 1
        omega = pow(g_prim, (p - 1) // 3, p)
        assert pow(omega, 3, p) == 1 and omega != 1
        phi_G = ((omega * G[0]) % p, G[1])
        # Roots of lam^2 + lam + 1 = 0 mod n
        g_n = 2
        while pow(g_n, (n - 1) // 3, n) == 1:
            g_n += 1
        lam_cand = pow(g_n, (n - 1) // 3, n)
        if curve.mul(lam_cand, G) == phi_G:
            lam = lam_cand
        else:
            lam = (-lam_cand - 1) % n
            assert curve.mul(lam, G) == phi_G
        k_orb = m // 3
        us = []
        orbit_rep = {}  # x -> (var_idx, omega_pow, rep_y)
        u = 1
        while len(us) < k_orb and u < p:
            if pow(u, (p - 1) // 3, p) == 1 and pow((u + b) % p, (p - 1) // 2, p) == 1:
                rhs = (u + b) % p
                if rhs != 0:
                    y0 = sqrt_mod_p(rhs, p)
                    # find cube root of u mod p
                    # since p % 3 == 1, find one root x0
                    # Use flint nmod_poly([-u, 0, 0, 1], p).roots()
                    rts = nmod_poly([(-u) % p, 0, 0, 1], p).roots()
                    if len(rts) == 3 and y0 is not None:
                        x0 = int(rts[0][0])
                        rep_y = min(y0, p - y0)
                        var_idx = len(us)
                        us.append(u)
                        cur_x = x0
                        for e in range(3):
                            orbit_rep[cur_x] = (var_idx, e, rep_y)
                            cur_x = (cur_x * omega) % p
            u += 1
        if len(us) < k_orb:
            return None
        H = build_H_glv(us, p)
        return {'mode': 'glv', 'n_vars': k_orb, 'lam': lam, 'H': H, 'valid_x': set(orbit_rep.keys()), 'map': orbit_rep, 'setup_ops': curve.total_ops()}

    xs = []
    rep_y_map = {}
    x = 1
    while len(xs) < m and x < p:
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs != 0:
            y0 = sqrt_mod_p(rhs, p)
            if y0 is not None:
                rep_y = min(y0, p - y0)
                idx = len(xs)
                xs.append(x)
                rep_y_map[x] = (idx, rep_y)
        x += 1
    if len(xs) < m:
        return None
    H = build_H_linear(xs, p)
    return {'mode': 'std', 'n_vars': m, 'H': H, 'valid_x': set(xs), 'map': rep_y_map, 'setup_ops': curve.total_ops()}


def _decompose_pts_to_row(pts: list[tuple[int, int]], fb: dict, n: int) -> list[int]:
    row = [0] * fb['n_vars']
    if fb['mode'] == 'glv':
        lam = fb['lam']
        for x, y in pts:
            var_idx, e, rep_y = fb['map'][x]
            sign = 1 if y == rep_y else -1
            coeff = (sign * pow(lam, e, n)) % n
            row[var_idx] = (row[var_idx] + coeff) % n
    else:
        for x, y in pts:
            var_idx, rep_y = fb['map'][x]
            sign = 1 if y == rep_y else -1
            row[var_idx] = (row[var_idx] + sign) % n
    return row


def solve_conic_msolve_ic(
    prob: PublicECProblem,
    fb_size: int = 6,
    use_glv: bool = False,
    seed: int = 1,
    max_calls: int = 1500,
    timeout_s: float = 8.0,
) -> dict:
    """End-to-end 5-point conic index calculus via libmsolve_inproc (strictly blinded)."""
    t0 = time.perf_counter()
    if prob.p >= 2**30:
        return {'status': 'unsupported_field_ge_2_30', 'recovered_k': None, 'ec_ops': 0, 'solver_calls': 0, 'wall_s': time.perf_counter() - t0}

    fb = _find_factor_base(prob, fb_size, use_glv)
    if fb is None:
        return {'status': 'insufficient_curve_abscissae', 'recovered_k': None, 'ec_ops': 0, 'solver_calls': 0, 'wall_s': time.perf_counter() - t0}

    rng = random.Random(seed)
    c = CountingCurve(prob.p, prob.a, prob.b)
    ec_ops = fb['setup_ops']
    calls = 0
    la = ModNLinearSolver(fb['n_vars'], prob.n)
    H = fb['H']
    valid_x = fb['valid_x']

    # Phase 1: Collect full-rank factor base relations on random known targets T = alpha * G
    t_collect0 = time.perf_counter()
    tries_used = 0
    while la.rank < fb['n_vars']:
        if calls >= max_calls or (time.perf_counter() - t0) >= timeout_s:
            return {
                'status': 'budget_exceeded',
                'phase_stopped': f'collect(rank={la.rank}/{fb["n_vars"]})',
                'recovered_k': None,
                'ec_ops': ec_ops + c.total_ops(),
                'solver_calls': calls,
                'wall_s': time.perf_counter() - t0,
            }
        alpha = rng.randrange(1, prob.n)
        T = c.mul(alpha, prob.G)
        if T is None or T[0] in valid_x:
            continue
        calls += 1
        tries_used += 1
        kind, sols = solve_conic_msolve(prob.p, prob.a, prob.b, T, H)
        if kind != 'sat':
            continue
        for par in sols:
            pts = extract_conic_points(prob.p, prob.a, prob.b, T, par, valid_x)
            if pts is not None:
                row = _decompose_pts_to_row(pts, fb, prob.n)
                la.add_equation(row, alpha)
                if la.rank == fb['n_vars']:
                    break

    t_collect = time.perf_counter() - t_collect0
    fb_logs = la.solve()
    assert fb_logs is not None

    # Phase 2: Target descent on Q = R + gamma * G
    t_desc0 = time.perf_counter()
    descent_calls = 0
    while True:
        if calls >= max_calls or (time.perf_counter() - t0) >= timeout_s:
            return {
                'status': 'budget_exceeded',
                'phase_stopped': 'target_descent',
                'recovered_k': None,
                'ec_ops': ec_ops + c.total_ops(),
                'solver_calls': calls,
                'collect_s': t_collect,
                'descent_s': time.perf_counter() - t_desc0,
                'wall_s': time.perf_counter() - t0,
            }
        gamma = 0 if descent_calls == 0 else rng.randrange(1, prob.n)
        Q = prob.R if gamma == 0 else c.add(prob.R, c.mul(gamma, prob.G))
        descent_calls += 1
        if Q is None or Q[0] in valid_x:
            continue
        calls += 1
        kind, sols = solve_conic_msolve(prob.p, prob.a, prob.b, Q, H)
        if kind != 'sat':
            continue
        for par in sols:
            pts = extract_conic_points(prob.p, prob.a, prob.b, Q, par, valid_x)
            if pts is not None:
                row = _decompose_pts_to_row(pts, fb, prob.n)
                rhs_sum = sum(coeff * logv for coeff, logv in zip(row, fb_logs)) % prob.n
                k_cand = (rhs_sum - gamma) % prob.n
                return {
                    'status': 'solved',
                    'recovered_k': k_cand,
                    'ec_ops': ec_ops + c.total_ops(),
                    'solver_calls': calls,
                    'descent_calls': descent_calls,
                    'collect_s': t_collect,
                    'descent_s': time.perf_counter() - t_desc0,
                    'wall_s': time.perf_counter() - t0,
                }


def solve_mitm5_ic(prob: PublicECProblem, fb_size: int = 6, use_glv: bool = False, seed: int = 1, max_queries: int = 5000, timeout_s: float = 8.0) -> dict:
    """Matched combinatorial 2+3 MITM distinct-abscissa 5-point solver on the EXACT same factor base."""
    t0 = time.perf_counter()
    fb = _find_factor_base(prob, fb_size, use_glv)
    if fb is None:
        return {'status': 'insufficient_curve_abscissae', 'recovered_k': None, 'ec_ops': 0, 'solver_calls': 0, 'wall_s': time.perf_counter() - t0}
    c = CountingCurve(prob.p, prob.a, prob.b)
    ec_ops = fb['setup_ops']
    valid_x = sorted(fb['valid_x'])
    # Build signed points in factor base
    fb_pts = []
    for x in valid_x:
        rhs = (pow(x, 3, prob.p) + prob.a * x + prob.b) % prob.p
        y = sqrt_mod_p(rhs, prob.p)
        assert y is not None and y != 0
        fb_pts.append((x, min(y, prob.p - y)))
    # Precompute pair sums (2 distinct x) -> (x1, x2, P1, P2) and triple sums (3 distinct x)
    from itertools import combinations
    pair_sums: dict[tuple[int, int] | None, list[tuple[frozenset[int], list[tuple[int, int]]]]] = {}
    for (x1, y1), (x2, y2) in combinations(fb_pts, 2):
        for s1 in (1, -1):
            p1 = (x1, y1 if s1 == 1 else (prob.p - y1))
            for s2 in (1, -1):
                p2 = (x2, y2 if s2 == 1 else (prob.p - y2))
                sm = c.add(p1, p2)
                pair_sums.setdefault(sm, []).append((frozenset((x1, x2)), [p1, p2]))
    triples = []
    for (x1, y1), (x2, y2), (x3, y3) in combinations(fb_pts, 3):
        for s1 in (1, -1):
            p1 = (x1, y1 if s1 == 1 else (prob.p - y1))
            for s2 in (1, -1):
                p2 = (x2, y2 if s2 == 1 else (prob.p - y2))
                s12 = c.add(p1, p2)
                for s3 in (1, -1):
                    p3 = (x3, y3 if s3 == 1 else (prob.p - y3))
                    sm = c.add(s12, p3)
                    triples.append((frozenset((x1, x2, x3)), sm, [p1, p2, p3]))

    def mitm_decompose(Q):
        if Q[0] in fb['valid_x']:
            return None
        for xs3, s3, pts3 in triples:
            need = c.add(Q, c.neg(s3))
            if need in pair_sums:
                for xs2, pts2 in pair_sums[need]:
                    if xs3.isdisjoint(xs2):
                        return pts3 + pts2
        return None

    rng = random.Random(seed)
    la = ModNLinearSolver(fb['n_vars'], prob.n)
    queries = 0
    while la.rank < fb['n_vars']:
        if queries >= max_queries or (time.perf_counter() - t0) >= timeout_s:
            return {'status': 'budget_exceeded', 'recovered_k': None, 'ec_ops': ec_ops + c.total_ops(), 'solver_calls': queries, 'wall_s': time.perf_counter() - t0}
        alpha = rng.randrange(1, prob.n)
        T = c.mul(alpha, prob.G)
        if T is None or T[0] in fb['valid_x']:
            continue
        queries += 1
        pts = mitm_decompose(T)
        if pts is not None:
            la.add_equation(_decompose_pts_to_row(pts, fb, prob.n), alpha)
    fb_logs = la.solve()
    assert fb_logs is not None
    dq = 0
    while queries < max_queries and (time.perf_counter() - t0) < timeout_s:
        gamma = 0 if dq == 0 else rng.randrange(1, prob.n)
        dq += 1
        Q = prob.R if gamma == 0 else c.add(prob.R, c.mul(gamma, prob.G))
        if Q is None or Q[0] in fb['valid_x']:
            continue
        queries += 1
        pts = mitm_decompose(Q)
        if pts is not None:
            row = _decompose_pts_to_row(pts, fb, prob.n)
            k_cand = (sum(a * b for a, b in zip(row, fb_logs)) - gamma) % prob.n
            return {'status': 'solved', 'recovered_k': k_cand, 'ec_ops': ec_ops + c.total_ops(), 'solver_calls': queries, 'wall_s': time.perf_counter() - t0}
    return {'status': 'budget_exceeded', 'recovered_k': None, 'ec_ops': ec_ops + c.total_ops(), 'solver_calls': queries, 'wall_s': time.perf_counter() - t0}


# ---------------------------------------------------------------------------
# Internal Consistency Verification vs SymPy reference
# ---------------------------------------------------------------------------

def self_test_poly_builder():
    """Verify fast monomial-dict build_conic_remainder_polys matches SymPy ring identically."""
    for p, a_c, b_c in [(43, 0, 7), (47, 1, 4), (823, 0, 7), (1073741503, 0, 7)]:
        c = CountingCurve(p, a_c, b_c)
        pts = []
        for x in range(1, 300):
            rhs = (x**3 + a_c * x + b_c) % p
            y = sqrt_mod_p(rhs, p)
            if y is not None and y != 0:
                pts.append((x, y))
            if len(pts) >= 8:
                break
        R = pts[0]
        xs = [pt[0] for pt in pts[1:7]]
        H = build_H_linear(xs, p)
        fast_rem = build_conic_remainder_polys(p, a_c, b_c, R[0], R[1], H)

        Ring, a2, a1, s, t = sp.ring('a2,a1,s,t', sp.GF(p))
        r_p, yR_p = R[0] % p, R[1] % p
        a0 = Ring(yR_p) * (s * Ring(r_p) + t) - (Ring(pow(r_p, 3, p)) + a2 * Ring(pow(r_p, 2, p)) + a1 * Ring(r_p))
        ap = [a0, a1, a2, Ring(1)]
        bp = [t, s]
        def pmul(u, v):
            out = [Ring(0)] * (len(u) + len(v) - 1)
            for i, cu in enumerate(u):
                for j, cv in enumerate(v):
                    out[i + j] += cu * cv
            return out
        aa = pmul(ap, ap)
        rhs = pmul([Ring(b_c % p), Ring(a_c % p), Ring(0), Ring(1)], pmul(bp, bp))
        N = [aa[i] - (rhs[i] if i < len(rhs) else Ring(0)) for i in range(7)]
        C = [Ring(0)] * 6
        remv = N[6]
        C[5] = remv
        for i in range(5, 0, -1):
            remv = N[i] + Ring(r_p) * remv
            C[i - 1] = remv
        assert N[0] + Ring(r_p) * remv == 0
        cur = [Ring(cv % p) for cv in H]
        while len(cur) > 5:
            lead = cur.pop()
            if lead != 0:
                shift = len(cur) - 5
                for j in range(5):
                    cur[shift + j] -= lead * C[j]
        for idx in range(5):
            sym_d = {tuple(m): int(cf) % p for m, cf in cur[idx].to_dict().items() if int(cf) % p}
            assert fast_rem[idx] == sym_d, f'Mismatch at p={p}, idx={idx}'
    print('Self-test passed: conic polynomial builder matches SymPy across F_p and arbitrary (a,b).', flush=True)


# ---------------------------------------------------------------------------
# Suite A, B, C Runners
# ---------------------------------------------------------------------------

def run_suite_a(suite: list[dict], n_trials: int = 5) -> list[dict]:
    print('\n=== SUITE A: BLINDED ECDLP TRIALS ACROSS TOY & SECP256K1-LIKE CURVES ===', flush=True)
    rows = []
    for spc in suite:
        p, a, b, n = spc['p'], spc['a'], spc['b'], spc['n']
        G = tuple(spc['G'])
        curve = CountingCurve(p, a, b)
        rng = random.Random(10_000 + p + n)
        secrets = [rng.randrange(1, n) for _ in range(n_trials)]

        def eval_solver(label, fn, trials_subset=secrets, **kwargs):
            ok_cnt = 0
            ops_list = []
            calls_list = []
            times = []
            statuses = []
            for idx, sk in enumerate(trials_subset):
                R = curve.mul(sk, G)
                prob = PublicECProblem(spc['name'], p, a, b, G, n, R)
                res = fn(prob, **kwargs)
                rec = res.get('recovered_k')
                valid = (rec is not None) and (1 <= rec < n) and (rec == sk) and (curve.mul(rec, G) == R)
                if valid:
                    ok_cnt += 1
                ops_list.append(res.get('ec_ops', 0))
                calls_list.append(res.get('solver_calls', 0))
                times.append(res['wall_s'])
                statuses.append(res['status'])
            mean_ops = sum(ops_list) / len(ops_list)
            mean_calls = sum(calls_list) / len(calls_list)
            mean_t = sum(times) / len(times)
            rec_row = {
                'curve': spc['name'], 'bits': spc['bits'], 'p': p, 'a': a, 'b': b, 'n': n,
                'secp_like': spc['secp_like'], 'solver': label, 'trials': len(trials_subset),
                'solved': ok_cnt, 'mean_ec_ops': mean_ops, 'mean_solver_calls': mean_calls,
                'mean_wall_s': mean_t, 'statuses': dict(Counter(statuses)),
            }
            print(f"{spc['name']:24s} ({spc['bits']:2d}b) | {label:18s} | {ok_cnt}/{len(trials_subset)} | ops={mean_ops:11.1f} | calls={mean_calls:7.1f} | {mean_t:7.4f}s | {dict(Counter(statuses))}", flush=True)
            rows.append(rec_row)

        if spc['run_exh_py']:
            eval_solver('exhaustive_py', solve_exhaustive_py, max_ops=1_500_000)
        if n <= 200_000_000:
            eval_solver('exhaustive_c', solve_exhaustive_c, max_ops=0)
        else:
            # 1 trial exact C exhaustive timing on 30b (~10-25s) or rate sample on >30b
            if n <= 1_200_000_000:
                eval_solver('exhaustive_c_1tr', solve_exhaustive_c, trials_subset=secrets[:1], max_ops=0)
            else:
                eval_solver('exhaustive_c_cap1e7', solve_exhaustive_c, trials_subset=secrets[:1], max_ops=10_000_000)
        eval_solver('pollard_rho_c', solve_pollard_rho_c, seed=77, max_ops=0)

        if spc['run_ic']:
            # Standard 6-abscissa conic IC (m=6) and GLV k2/k3
            mc = 4500 if n <= 200_000 else 600
            ts = 10.0 if n <= 200_000 else 3.0
            eval_solver('conic_msolve_m6', solve_conic_msolve_ic, fb_size=6, use_glv=False, seed=42, max_calls=mc, timeout_s=ts)
            if a == 0 and p % 3 == 1:
                eval_solver('conic_glv_k2', solve_conic_msolve_ic, fb_size=6, use_glv=True, seed=42, max_calls=mc, timeout_s=ts)
                if 823 <= p <= 1_100_000:
                    eval_solver('conic_glv_k3', solve_conic_msolve_ic, trials_subset=secrets[:3], fb_size=9, use_glv=True, seed=42, max_calls=60, timeout_s=8.0)
            if p <= 10_000:
                eval_solver('mitm5_m6', solve_mitm5_ic, fb_size=6, use_glv=False, seed=42, max_queries=2500, timeout_s=5.0)
    return rows


def run_suite_b_scaling() -> dict:
    print('\n=== SUITE B: SCALING WALLS ON SECP256K1-LIKE PRIMES (10b -> 36b) ===', flush=True)
    # B1: F4 / msolve wall-time explosion in factor-base degree m across bit lengths
    b1_curves = [
        (823, 0, 7),
        (1046047, 0, 7),
        (9438571, 0, 7),
        (1073741503, 0, 7),
    ]
    b1_rows = []
    for p, a, b in b1_curves:
        # Find 1 target R not in factor base
        pts_x = []
        R = None
        for x in range(1, 2000):
            rhs = (pow(x, 3, p) + a * x + b) % p
            y = sqrt_mod_p(rhs, p)
            if y is not None and y != 0:
                if R is None:
                    R = (x, y)
                else:
                    pts_x.append(x)
            if len(pts_x) >= 11:
                break
        for m in [6, 7, 8, 9, 10, 11]:
            H = build_H_linear(pts_x[:m], p)
            # Time inside subprocess with 8s hard timeout so large m can't stall
            code = f"""
import time, json
import sys; sys.path.insert(0, '.')
from toy_ecdlp_benchmark import solve_conic_msolve_ic, build_conic_remainder_polys, solve_conic_msolve
t0 = time.perf_counter()
kind, sols = solve_conic_msolve({p}, {a}, {b}, {R}, {H})
dt = time.perf_counter() - t0
print(json.dumps({{'kind': kind, 'nsols': len(sols), 'dt': dt}}))
"""
            t0 = time.perf_counter()
            try:
                pr = subprocess.run([sys.executable, '-c', code], cwd=str(ROOT), capture_output=True, text=True, timeout=8.0)
                if pr.returncode == 0 and pr.stdout.strip():
                    info = json.loads(pr.stdout.strip().splitlines()[-1])
                    info.update({'p': p, 'bits': p.bit_length(), 'mode': 'std', 'degH': m, 'status': 'ok'})
                else:
                    info = {'p': p, 'bits': p.bit_length(), 'mode': 'std', 'degH': m, 'status': f'rc_{pr.returncode}', 'dt': time.perf_counter() - t0}
            except subprocess.TimeoutExpired:
                info = {'p': p, 'bits': p.bit_length(), 'mode': 'std', 'degH': m, 'status': 'timeout_8s', 'dt': 8.0}
            print(f"B1 F4 scale: p={p:10d} ({p.bit_length():2d}b) | degH={m:2d} | {info['status']:10s} | dt={info['dt']:.4f}s", flush=True)
            b1_rows.append(info)
            if info['status'] == 'timeout_8s':
                break

    # B2: Empirical target decomposition hit-rate vs group order n (fixed degH=6 & GLV degH=9 where fast)
    b2_specs = [
        (43, 0, 7, 31, (2, 31), 30),
        (67, 0, 7, 79, (2, 22), 78),
        (823, 0, 7, 829, (1, 568), 400),
        (8467, 0, 7, 8563, (2, 3715), 2000),
        (131371, 0, 7, 131893, (3, 59788), 2500),
        (1046047, 0, 7, 1046779, (1, 194336), 3000),
        (9438571, 0, 7, 9441361, (4, 1045022), 1000),
        (150996427, 0, 7, 151016377, (2, 58456345), 1000),
        (1073741503, 0, 7, 1073755141, (1, 349074442), 1000),
    ]
    b2_rows = []
    for p, a, b, n, G, n_samples in b2_specs:
        prob = PublicECProblem(f'p{p}', p, a, b, G, n, G)
        fb = _find_factor_base(prob, 6, use_glv=(a == 0 and p % 3 == 1))
        if fb is None:
            fb = _find_factor_base(prob, 6, use_glv=False)
        curve = CountingCurve(p, a, b)
        rng = random.Random(p + 999)
        hits = 0
        tested = 0
        t0 = time.perf_counter()
        scalars = list(range(1, n)) if n_samples >= n - 1 else [rng.randrange(1, n) for _ in range(n_samples)]
        for k in scalars:
            T = curve.mul(k, G)
            if T is None or T[0] in fb['valid_x']:
                tested += 1
                continue
            tested += 1
            kind, sols = solve_conic_msolve(p, a, b, T, fb['H'])
            if kind == 'sat' and any(extract_conic_points(p, a, b, T, par, fb['valid_x']) is not None for par in sols):
                hits += 1
        dt = time.perf_counter() - t0
        upper_bound = min(1.0, (32 * math.comb(6, 5)) / (n - 1))
        emp_rate = hits / tested
        row = {
            'p': p, 'bits': p.bit_length(), 'n': n, 'tested': tested, 'hits': hits,
            'empirical_hit_rate': emp_rate, 'comb_upper_bound_32C65': upper_bound,
            'ms_per_call': (dt / tested) * 1000.0,
        }
        print(f"B2 hit-rate (m=6): p={p:10d} ({p.bit_length():2d}b) | n={n:10d} | hits={hits:3d}/{tested:4d} ({100*emp_rate:6.3f}%) | bound<= {100*upper_bound:6.3f}% | {row['ms_per_call']:.2f} ms/call", flush=True)
        b2_rows.append(row)

    return {'b1_f4_degree_blowup': b1_rows, 'b2_hit_rate_collapse': b2_rows}


def run_suite_c_cvc5_probe() -> list[dict]:
    """Compare blinded relation recovery in cvc5 QF_FF across Arms A, B (Tr(V)=5), C (V=1)."""
    print('\n=== SUITE C: BLINDED CVC5 QF_FF CHARACTER-TRACE PROBE (ARMS A/B/C) ===', flush=True)
    # Import cleanly from repo's existing cvc5 probe harness in subprocess to isolate cvc5 timeout/mem
    probe_targets = [
        # (p, G, k_blinded_list, d)
        (67, (2, 22), [5, 11, 23], 4),
        (823, (1, 568), [17, 103, 211], 4),
    ]
    from solver_research.ecc_compact_solver_bundle.five_point_research.quintic.quintic_circuit import dickson
    rows = []
    for p, G, ks, d in probe_targets:
        curve = CountingCurve(p, 0, 7)
        consts = []
        for x in range(1, p):
            if (pow(x, 3, p) + 7) % p != 0 and pow((pow(x, 3, p) + 7) % p, (p - 1) // 2, p) == 1:
                dv = dickson(x, d, p)
                if dv not in consts:
                    consts.append(dv)
                if len(consts) == 2:
                    break
        for k in ks:
            R = curve.mul(k, G)
            for arm in ['A', 'B', 'C']:
                code = f"""
import json, sys
from pathlib import Path
sys.path.insert(0, '.')
sys.path.insert(0, '.pylibs')
from character_trace_benchmark import worker
import multiprocessing
conn_p, conn_c = multiprocessing.Pipe()
spec = {{'p': {p}, 'target': [{R[0]}, {R[1]}], 'd': {d}, 'constants': {consts}}}
# skip if target happens to map into constants (just report)
from solver_research.ecc_compact_solver_bundle.five_point_research.quintic.quintic_circuit import dickson
if dickson({R[0]}, {d}, {p}) in {consts}:
    print(json.dumps({{'status': 'target_in_H', 'solve_seconds': 0.0}}))
else:
    proc = multiprocessing.Process(target=worker, args=(conn_c, spec, '{arm}', 3.0, 11))
    proc.start()
    done_payload = None
    import time as _time
    deadline = _time.perf_counter() + 4.5
    while _time.perf_counter() < deadline:
        rem_t = max(0.05, min(0.25, deadline - _time.perf_counter()))
        if conn_p.poll(rem_t):
            tag, payload = conn_p.recv()
            if tag == 'done':
                done_payload = payload
                break
        elif not proc.is_alive():
            break
    if proc.is_alive():
        proc.terminate(); proc.join()
    else:
        proc.join()
    if done_payload is not None:
        print(json.dumps(done_payload))
    else:
        print(json.dumps({{'status': 'timeout', 'solve_seconds': 3.0}}))
"""
                pr = subprocess.run([sys.executable, '-c', code], cwd=str(ROOT), capture_output=True, text=True, timeout=8.0)
                if pr.returncode == 0 and pr.stdout.strip():
                    info = json.loads(pr.stdout.strip().splitlines()[-1])
                else:
                    info = {'status': f'err_{pr.returncode}', 'stderr': pr.stderr[-120:]}
                row = {
                    'p': p, 'target': list(R), 'arm': arm,
                    'status': info.get('status'),
                    'error': info.get('error'),
                    'verified_relation': info.get('verified_relation', False),
                    'solve_seconds': info.get('solve_seconds'),
                }
                rows.append(row)
                print(f"cvc5 probe: p={p:3d} target={str(R):12s} arm={arm} status={row['status']:10s} verified={row['verified_relation']} solve_s={row.get('solve_seconds')}", flush=True)
    return rows


def main():
    self_test_poly_builder()
    suite = get_curve_suite()
    suite_a = run_suite_a(suite, n_trials=5)
    suite_b = run_suite_b_scaling()
    suite_c = run_suite_c_cvc5_probe()
    out = {
        'suite_a_blinded_recovery': suite_a,
        'suite_b_scaling': suite_b,
        'suite_c_cvc5_trace_probe': suite_c,
    }
    out_path = ROOT / 'toy_ecdlp_benchmark_results.json'
    out_path.write_text(json.dumps(out, indent=2))
    print(f'\nSaved full results to {out_path}', flush=True)


if __name__ == '__main__':
    main()
