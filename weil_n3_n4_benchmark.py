#!/usr/bin/env python3
"""Head-to-head benchmark on genuine non-subfield curves E(F_{p^n}): y^2 = x^3 + z
(b = z not in any proper subfield, p = 1 mod 3):
  - n = 3: Conic L(4O) (6x6 quadratic) vs Symmetrized Semaev S_4 (3x3 quartic)
  - n = 4: Conic L(5O) (12x12 quadratic) with 1 thread and 8 threads in msolve
"""
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parent
MSOLVE_BIN = ROOT / '.mamba_solvers/bin/msolve'
sys.path.insert(0, str(ROOT / '.pylibs'))
os.environ.setdefault('SYMPY_GROUND_TYPES', 'python')

from flint import nmod_poly
import sympy as sp

from weil_descent_experiment import (
    ExtField,
    find_irreducible,
    poly_add,
    poly_scale,
    poly_mul,
    fmt_mon_poly,
    ext_sym_add,
    ext_sym_sub,
    ext_sym_scale_const,
    ext_sym_mul,
    ext_const_sym,
    parse_msolve_rur,
)


class NonSubfieldCurve:
    """E(F_{p^n}): y^2 = x^3 + b with arbitrary b in F_{p^n}."""
    def __init__(self, F: ExtField, b_ext):
        self.F = F
        self.b = list(b_ext)

    def on_curve(self, P):
        if P is None:
            return True
        x, y = P
        F = self.F
        return F.mul(y, y) == F.add(F.mul(F.mul(x, x), x), self.b)

    def neg(self, P):
        return None if P is None else (P[0], self.F.neg(P[1]))

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        F = self.F
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if F.is_zero(F.add(y1, y2)):
                return None
            num = F.scale(F.mul(x1, x1), 3)
            den = F.scale(y1, 2)
            lam = F.mul(num, F.inv(den))
        else:
            lam = F.mul(F.sub(y2, y1), F.inv(F.sub(x2, x1)))
        x3 = F.sub(F.sub(F.mul(lam, lam), x1), x2)
        y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
        return (x3, y3)

    def sum_points(self, pts):
        acc = None
        for P in pts:
            acc = self.add(acc, P)
        return acc


def precompute_symmetrized_S4_formula():
    """Precompute universal Symmetrized Semaev S_4(d3, d2, d1, d0; b) via resultant over Z.

    Eliminates a1 between:
      P(a1) = a1^3 - d2*a1 + d1 = 0
      Q(a1) = (d2 - a1^2)^2 - 8*b*a1 + 4*(b*d3 - d0) = 0
    where (X - r)(X^3 - e1*X^2 + e2*X - e3) = X^4 + d3*X^3 + d2*X^2 + d1*X + d0.
    Returns a SymPy polynomial in (d3, d2, d1, d0, b).
    """
    a1, d3, d2, d1, d0, b = sp.symbols('a1 d3 d2 d1 d0 b')
    P = a1**3 - d2 * a1 + d1
    Q = (d2 - a1**2)**2 - 8 * b * a1 + 4 * (b * d3 - d0)
    res = sp.resultant(P, Q, a1)
    # Remove any trivial integer content
    poly = sp.Poly(res, d3, d2, d1, d0, b)
    return poly.as_dict()


S4_UNIVERSAL = precompute_symmetrized_S4_formula()


def eval_ext_monomial_pow(F: ExtField, A, e):
    """Raise symbolic ext element A to integer power e >= 0."""
    if e == 0:
        return ext_const_sym(F.one)
    res = A
    for _ in range(e - 1):
        res = ext_sym_mul(F, res, A)
    return res


def solve_n3_conic(F: ExtField, curve: NonSubfieldCurve, target, threads=1, timeout=15.0):
    """Conic L(4O) on E(F_{p^3}): y^2 = x^3 + b (6 quadratic eqs in 6 F_p vars)."""
    p = F.p
    r, yR = target
    t0 = perf_counter()

    vnames = ['u0', 'u1', 'u2', 'v0', 'v1', 'v2']
    a1 = [{('u0',): 1}, {('u1',): 1}, {('u2',): 1}]
    b0 = [{('v0',): 1}, {('v1',): 1}, {('v2',): 1}]
    r2 = F.mul(r, r)
    a0 = ext_sym_sub(
        F,
        ext_sym_sub(F, ext_sym_scale_const(F, b0, yR), ext_const_sym(r2)),
        ext_sym_scale_const(F, a1, r),
    )
    b0_sq = ext_sym_mul(F, b0, b0)
    a1_sq = ext_sym_mul(F, a1, a1)
    n3 = ext_sym_sub(F, [poly_scale(c, 2, p) for c in a1], b0_sq)
    n2 = ext_sym_add(F, a1_sq, [poly_scale(c, 2, p) for c in a0])
    n1 = [poly_scale(c, 2, p) for c in ext_sym_mul(F, a1, a0)]
    c2 = ext_sym_add(F, n3, ext_const_sym(r))
    c1 = ext_sym_add(F, n2, ext_sym_scale_const(F, c2, r))
    c0 = ext_sym_add(F, n1, ext_sym_scale_const(F, c1, r))
    eqs = [c2[1], c2[2], c1[1], c1[2], c0[1], c0[2]]
    ms_text = ', '.join(vnames) + '\n' + str(p) + '\n' + ',\n'.join(fmt_mon_poly(eq) for eq in eqs) + '\n'
    t_build = perf_counter() - t0

    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / 'in.ms'
        out = Path(td) / 'out.ms'
        inp.write_text(ms_text)
        t_ms0 = perf_counter()
        subprocess.run(
            [str(MSOLVE_BIN), '-t', str(threads), '-f', str(inp), '-o', str(out)],
            capture_output=True, text=True, timeout=timeout, check=True,
        )
        t_ms = perf_counter() - t_ms0
        txt = out.read_text()

    t_v0 = perf_counter()
    kind, sols = parse_msolve_rur(txt, p)
    verified = False
    for sol in sols:
        a1_v, b0_v = sol[:3], sol[3:]
        if F.is_zero(b0_v):
            continue
        a0_v = F.sub(F.sub(F.mul(yR, b0_v), r2), F.mul(a1_v, r))
        n3_v = F.sub(F.scale(a1_v, 2), F.mul(b0_v, b0_v))
        n2_v = F.add(F.mul(a1_v, a1_v), F.scale(a0_v, 2))
        n1_v = F.scale(F.mul(a1_v, a0_v), 2)
        c2_v = F.add(n3_v, r)
        c1_v = F.add(n2_v, F.mul(r, c2_v))
        c0_v = F.add(n1_v, F.mul(r, c1_v))
        if c2_v[1:] != [0, 0] or c1_v[1:] != [0, 0] or c0_v[1:] != [0, 0]:
            continue
        cc_fp = [c0_v[0], c1_v[0], c2_v[0], 1]
        rts = nmod_poly(cc_fp, p).roots()
        if len(rts) != 3 or any(int(m) != 1 for _, m in rts):
            continue
        b0_inv = F.inv(b0_v)
        rec = []
        ok = True
        for rt, _ in rts:
            x_fp = int(rt)
            x_ext = F.from_fp(x_fp)
            ax = F.add(F.add(F.from_fp((x_fp * x_fp) % p), F.scale(a1_v, x_fp)), a0_v)
            y_ext = F.mul(F.neg(ax), b0_inv)
            P = (x_ext, y_ext)
            if not curve.on_curve(P):
                ok = False
                break
            rec.append(P)
        if ok and curve.sum_points(rec) == target:
            verified = True
            break
    t_v = perf_counter() - t_v0
    return {
        'method': 'conic_L4O_6x6_deg2',
        'verified': verified, 'fp_sols': len(sols),
        'build_s': t_build, 'msolve_s': t_ms, 'verify_s': t_v, 'total_s': t_build + t_ms + t_v,
    }


def solve_n3_semaev_S4(F: ExtField, curve: NonSubfieldCurve, target, threads=1, timeout=15.0):
    """Symmetrized Semaev S_4(e1, e2, e3; r) = 0 on E(F_{p^3}): 3 quartic eqs in 3 F_p vars."""
    p = F.p
    r, yR = target
    t0 = perf_counter()

    vnames = ['e1', 'e2', 'e3']
    e1 = [{('e1',): 1}, {}, {}]
    e2 = [{('e2',): 1}, {}, {}]
    e3 = [{('e3',): 1}, {}, {}]
    # d3 = -(e1 + r), d2 = e2 + r*e1, d1 = -(e3 + r*e2), d0 = r*e3
    neg_one = F.from_fp(p - 1)
    d3 = ext_sym_scale_const(F, ext_sym_add(F, e1, ext_const_sym(r)), neg_one)
    d2 = ext_sym_add(F, e2, ext_sym_scale_const(F, e1, r))
    d1 = ext_sym_scale_const(F, ext_sym_add(F, e3, ext_sym_scale_const(F, e2, r)), neg_one)
    d0 = ext_sym_scale_const(F, e3, r)

    # Precompute small powers of d3, d2, d1, d0 and b
    pows_d3 = [eval_ext_monomial_pow(F, d3, k) for k in range(5)]
    pows_d2 = [eval_ext_monomial_pow(F, d2, k) for k in range(5)]
    pows_d1 = [eval_ext_monomial_pow(F, d1, k) for k in range(5)]
    pows_d0 = [eval_ext_monomial_pow(F, d0, k) for k in range(5)]
    pows_b = [F.pow(curve.b, k) for k in range(5)]

    acc = [{}, {}, {}]
    for (k3, k2, k1, k0, kb), coeff in S4_UNIVERSAL.items():
        c_mod = int(coeff) % p
        if not c_mod:
            continue
        term = ext_const_sym(F.scale(pows_b[kb], c_mod))
        if k3:
            term = ext_sym_mul(F, term, pows_d3[k3])
        if k2:
            term = ext_sym_mul(F, term, pows_d2[k2])
        if k1:
            term = ext_sym_mul(F, term, pows_d1[k1])
        if k0:
            term = ext_sym_mul(F, term, pows_d0[k0])
        acc = ext_sym_add(F, acc, term)

    degs = [max((len(k) for k in eq), default=0) for eq in acc]
    ms_text = ', '.join(vnames) + '\n' + str(p) + '\n' + ',\n'.join(fmt_mon_poly(eq) for eq in acc) + '\n'
    t_build = perf_counter() - t0

    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / 'in.ms'
        out = Path(td) / 'out.ms'
        inp.write_text(ms_text)
        t_ms0 = perf_counter()
        subprocess.run(
            [str(MSOLVE_BIN), '-t', str(threads), '-f', str(inp), '-o', str(out)],
            capture_output=True, text=True, timeout=timeout, check=True,
        )
        t_ms = perf_counter() - t_ms0
        txt = out.read_text()

    t_v0 = perf_counter()
    kind, sols = parse_msolve_rur(txt, p)
    verified = False
    for sol in sols:
        e1_v, e2_v, e3_v = sol
        cc_fp = [(-e3_v) % p, e2_v % p, (-e1_v) % p, 1]
        rts = nmod_poly(cc_fp, p).roots()
        if len(rts) != 3 or any(int(m) != 1 for _, m in rts):
            continue
        # Lift 3 x-coordinates and check 8 sign combinations for sum = target
        lifted = []
        ok = True
        for rt, _ in rts:
            x_ext = F.from_fp(int(rt))
            rhs = F.add(F.mul(F.mul(x_ext, x_ext), x_ext), curve.b)
            y_ext = F.sqrt(rhs)
            if y_ext is None:
                ok = False
                break
            lifted.append([(x_ext, y_ext), (x_ext, F.neg(y_ext))])
        if not ok:
            continue
        for s0 in lifted[0]:
            for s1 in lifted[1]:
                for s2 in lifted[2]:
                    if curve.sum_points([s0, s1, s2]) == target:
                        verified = True
                        break
                if verified:
                    break
            if verified:
                break
        if verified:
            break
    t_v = perf_counter() - t_v0
    return {
        'method': 'semaev_S4_3x3_deg4',
        'eq_degs': degs,
        'verified': verified, 'fp_sols': len(sols),
        'build_s': t_build, 'msolve_s': t_ms, 'verify_s': t_v, 'total_s': t_build + t_ms + t_v,
    }


def solve_n4_conic(F: ExtField, curve: NonSubfieldCurve, target, threads=1, timeout=30.0):
    """Conic L(5O) on E(F_{p^4}): y^2 = x^3 + b (12 quadratic eqs in 12 F_p vars).

    a(X) = a2*X^2 + a1*X + a0, b(X) = X + b0,
    a0 = yR*(r + b0) - a2*r^2 - a1*r (vanishing at -R = (r, -yR)).
    Norm N(X) = (X^3 + b)*(X + b0)^2 - a(X)^2 = (X - r)*(X^4 + c3*X^3 + c2*X^2 + c1*X + c0).
    """
    assert F.n == 4
    p = F.p
    r, yR = target
    t0 = perf_counter()

    vnames = [f'u{i}' for i in range(4)] + [f'v{i}' for i in range(4)] + [f'w{i}' for i in range(4)]
    a2 = [{(f'u{i}',): 1} for i in range(4)]
    a1 = [{(f'v{i}',): 1} for i in range(4)]
    b0 = [{(f'w{i}',): 1} for i in range(4)]

    r2 = F.mul(r, r)
    # a0 = yR*r + yR*b0 - a2*r^2 - a1*r
    a0 = ext_sym_sub(
        F,
        ext_sym_sub(
            F,
            ext_sym_add(F, ext_const_sym(F.mul(yR, r)), ext_sym_scale_const(F, b0, yR)),
            ext_sym_scale_const(F, a2, r2),
        ),
        ext_sym_scale_const(F, a1, r),
    )

    # (X^3 + b)*(X^2 + 2*b0*X + b0^2) = X^5 + 2*b0*X^4 + b0^2*X^3 + b*X^2 + 2*b*b0*X + b*b0^2
    # a(X)^2 = a2^2*X^4 + 2*a2*a1*X^3 + (a1^2 + 2*a2*a0)*X^2 + 2*a1*a0*X + a0^2
    b0_sq = ext_sym_mul(F, b0, b0)
    a2_sq = ext_sym_mul(F, a2, a2)
    a1_sq = ext_sym_mul(F, a1, a1)
    two_b0 = [poly_scale(c, 2, p) for c in b0]
    two_a2a1 = [poly_scale(c, 2, p) for c in ext_sym_mul(F, a2, a1)]
    two_a2a0 = [poly_scale(c, 2, p) for c in ext_sym_mul(F, a2, a0)]
    two_a1a0 = [poly_scale(c, 2, p) for c in ext_sym_mul(F, a1, a0)]

    n4 = ext_sym_sub(F, two_b0, a2_sq)
    n3 = ext_sym_sub(F, b0_sq, two_a2a1)
    n2 = ext_sym_sub(F, ext_const_sym(curve.b), ext_sym_add(F, a1_sq, two_a2a0))
    n1 = ext_sym_sub(F, ext_sym_scale_const(F, two_b0, curve.b), two_a1a0)

    # Synthetic division by (X - r):
    c3 = ext_sym_add(F, n4, ext_const_sym(r))
    c2 = ext_sym_add(F, n3, ext_sym_scale_const(F, c3, r))
    c1 = ext_sym_add(F, n2, ext_sym_scale_const(F, c2, r))
    c0 = ext_sym_add(F, n1, ext_sym_scale_const(F, c1, r))

    eqs = [c3[1], c3[2], c3[3], c2[1], c2[2], c2[3], c1[1], c1[2], c1[3], c0[1], c0[2], c0[3]]
    degs = [max((len(k) for k in eq), default=0) for eq in eqs]
    ms_text = ', '.join(vnames) + '\n' + str(p) + '\n' + ',\n'.join(fmt_mon_poly(eq) for eq in eqs) + '\n'
    t_build = perf_counter() - t0

    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / 'in.ms'
        out = Path(td) / 'out.ms'
        inp.write_text(ms_text)
        t_ms0 = perf_counter()
        try:
            proc = subprocess.run(
                [str(MSOLVE_BIN), '-t', str(threads), '-f', str(inp), '-o', str(out)],
                capture_output=True, text=True, timeout=timeout,
            )
            t_ms = perf_counter() - t_ms0
        except subprocess.TimeoutExpired:
            return {
                'method': 'conic_L5O_12x12_deg2', 'threads': threads, 'eq_degs': degs,
                'status': 'timeout', 'verified': False, 'build_s': t_build, 'msolve_s': timeout,
                'total_s': perf_counter() - t0,
            }
        txt = out.read_text() if out.exists() else ''

    t_v0 = perf_counter()
    kind, sols = parse_msolve_rur(txt, p)
    verified = False
    for sol in sols:
        a2_v, a1_v, b0_v = sol[:4], sol[4:8], sol[8:12]
        a0_v = F.sub(F.sub(F.add(F.mul(yR, r), F.mul(yR, b0_v)), F.mul(a2_v, r2)), F.mul(a1_v, r))
        b0_sq_v = F.mul(b0_v, b0_v)
        n4_v = F.sub(F.scale(b0_v, 2), F.mul(a2_v, a2_v))
        n3_v = F.sub(b0_sq_v, F.scale(F.mul(a2_v, a1_v), 2))
        n2_v = F.sub(curve.b, F.add(F.mul(a1_v, a1_v), F.scale(F.mul(a2_v, a0_v), 2)))
        n1_v = F.sub(F.mul(curve.b, F.scale(b0_v, 2)), F.scale(F.mul(a1_v, a0_v), 2))
        c3_v = F.add(n4_v, r)
        c2_v = F.add(n3_v, F.mul(r, c3_v))
        c1_v = F.add(n2_v, F.mul(r, c2_v))
        c0_v = F.add(n1_v, F.mul(r, c1_v))
        if c3_v[1:] != [0, 0, 0] or c2_v[1:] != [0, 0, 0] or c1_v[1:] != [0, 0, 0] or c0_v[1:] != [0, 0, 0]:
            continue
        cc_fp = [c0_v[0], c1_v[0], c2_v[0], c3_v[0], 1]
        rts = nmod_poly(cc_fp, p).roots()
        if len(rts) != 4 or any(int(m) != 1 for _, m in rts):
            continue
        rec = []
        ok = True
        for rt, _ in rts:
            x_fp = int(rt)
            x_ext = F.from_fp(x_fp)
            den = F.add(x_ext, b0_v)
            if F.is_zero(den):
                ok = False
                break
            ax = F.add(F.add(F.scale(a2_v, (x_fp * x_fp) % p), F.scale(a1_v, x_fp)), a0_v)
            y_ext = F.mul(F.neg(ax), F.inv(den))
            P = (x_ext, y_ext)
            if not curve.on_curve(P):
                ok = False
                break
            rec.append(P)
        if ok and curve.sum_points(rec) == target:
            verified = True
            break
    t_v = perf_counter() - t_v0
    return {
        'method': 'conic_L5O_12x12_deg2', 'threads': threads, 'eq_degs': degs,
        'status': 'sat' if verified else ('unsat' if kind in ('unsat', 'zero_dim') else kind),
        'rur_kind': kind, 'fp_sols': len(sols), 'verified': verified,
        'build_s': t_build, 'msolve_s': t_ms, 'verify_s': t_v, 'total_s': t_build + t_ms + t_v,
    }


def main():
    results = {'n3_head_to_head': [], 'n4_conic_L5O': []}

    print('=== 1. n=3 NON-SUBFIELD E(F_{p^3}): y^2 = x^3 + z (p = 1 mod 3) ===', flush=True)
    print('Head-to-head: Conic L(4O) [6x6 deg-2] vs Symmetrized Semaev S_4 [3x3 deg-4]', flush=True)
    for p in (103, 1009, 10009, 100003, 1000003, 1000000009):
        assert p % 3 == 1
        mod_coeffs = find_irreducible(p, 3)
        F = ExtField(p, mod_coeffs)
        b_ext = [0, 1, 0]  # b = z (not in F_p!)
        curve = NonSubfieldCurve(F, b_ext)
        rng = random.Random(20261205 + p)

        # Sample 3 distinct F_p x-coordinates lifting to E(F_{p^3})
        pts = []
        used_x = set()
        while len(pts) < 3:
            x = rng.randrange(1, p)
            if x in used_x:
                continue
            x_ext = F.from_fp(x)
            rhs = F.add(F.mul(F.mul(x_ext, x_ext), x_ext), b_ext)
            y_ext = F.sqrt(rhs)
            if y_ext is not None and not F.is_zero(y_ext):
                if rng.randrange(2):
                    y_ext = F.neg(y_ext)
                P = (x_ext, y_ext)
                assert curve.on_curve(P)
                used_x.add(x)
                pts.append(P)
        target = curve.sum_points(pts)
        assert target is not None and curve.on_curve(target)

        r_conic = solve_n3_conic(F, curve, target, threads=1, timeout=15.0)
        r_s4 = solve_n3_semaev_S4(F, curve, target, threads=1, timeout=15.0)
        assert r_conic['verified'] and r_s4['verified']
        results['n3_head_to_head'].append({
            'p': p, 'q_bits': (p ** 3).bit_length(), 'conic': r_conic, 'semaev_S4': r_s4,
        })
        print(
            f"p={p:10d} (~{(p**3).bit_length():2d}-bit) | "
            f"Conic 6x6 deg2: ms={r_conic['msolve_s']*1000:5.2f}ms tot={r_conic['total_s']*1000:5.2f}ms | "
            f"Semaev S4 3x3 deg4: ms={r_s4['msolve_s']*1000:5.2f}ms tot={r_s4['total_s']*1000:5.2f}ms",
            flush=True,
        )

    print('\n=== 2. n=4 NON-SUBFIELD E(F_{p^4}): y^2 = x^3 + z (12x12 QUADRATIC L(5O)) ===', flush=True)
    for p in (103, 1009, 100003):
        mod_coeffs = find_irreducible(p, 4)
        F = ExtField(p, mod_coeffs)
        b_ext = [0, 1, 0, 0]  # b = z (not in F_{p^2}!)
        curve = NonSubfieldCurve(F, b_ext)
        rng = random.Random(77777 + p)

        pts = []
        used_x = set()
        while len(pts) < 4:
            x = rng.randrange(1, p)
            if x in used_x:
                continue
            x_ext = F.from_fp(x)
            rhs = F.add(F.mul(F.mul(x_ext, x_ext), x_ext), b_ext)
            y_ext = F.sqrt(rhs)
            if y_ext is not None and not F.is_zero(y_ext):
                if rng.randrange(2):
                    y_ext = F.neg(y_ext)
                P = (x_ext, y_ext)
                assert curve.on_curve(P)
                used_x.add(x)
                pts.append(P)
        target = curve.sum_points(pts)
        assert target is not None and curve.on_curve(target)

        r1 = solve_n4_conic(F, curve, target, threads=1, timeout=30.0)
        r8 = solve_n4_conic(F, curve, target, threads=8, timeout=30.0)
        results['n4_conic_L5O'].append({
            'p': p, 'q_bits': (p ** 4).bit_length(), 't1': r1, 't8': r8,
        })
        print(
            f"p={p:6d} (~{(p**4).bit_length():2d}-bit) L(5O) 12x12 deg2 | "
            f"t1: {r1['status']:7s} ms={r1['msolve_s']:.3f}s verified={r1['verified']} | "
            f"t8: {r8['status']:7s} ms={r8['msolve_s']:.3f}s verified={r8['verified']}",
            flush=True,
        )

    dest = ROOT / 'weil_n3_n4_results.json'
    dest.write_text(json.dumps(results, indent=2) + '\n')
    print(f'\nSaved {dest}', flush=True)


if __name__ == '__main__':
    main()
