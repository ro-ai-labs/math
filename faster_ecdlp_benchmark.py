#!/usr/bin/env python3
"""Benchmarking faster ECDLP methods across secp256k1-like primes (14b -> 52b):
  Track 1: Algebraic conic speedup within TraceCriterion/WeilCubic:
           L(4O) 2-variable cubic divisor (std/GLV) vs L(6O) 4-var quintic vs 1+2 MITM.
  Track 2: True group-theoretic & engineering speedups:
           Negation Batch-64 BSGS (bsgs_neg_c) & GLV-6 Batch-64 DP Pollard Rho (1t/4t/8t)
           vs standard pollard_rho_c baseline across 14b..52b secp256k1-like curves.
"""

from __future__ import annotations

import ctypes
import json
import math
import random
import sys
import time
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PYLIBS = ROOT / '.pylibs'
if str(PYLIBS) not in sys.path:
    sys.path.insert(0, str(PYLIBS))

from flint import nmod_poly  # type: ignore
import sympy as sp  # type: ignore

from toy_ecdlp_benchmark import (
    CountingCurve,
    LIB_BASE,
    LIB_MSOLVE,
    ModNLinearSolver,
    PublicECProblem,
    _find_factor_base,
    build_H_linear,
    sqrt_mod_p,
    verify_curve_certificate,
)

LIB_FAST = ctypes.CDLL(str(ROOT / 'libec_fast_solvers.so'))
_u64 = ctypes.c_uint64
_pu64 = ctypes.POINTER(_u64)
LIB_FAST.bsgs_neg_c.argtypes = [_u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, _pu64]
LIB_FAST.bsgs_neg_c.restype = _u64
LIB_FAST.pollard_rho_glv6_c.argtypes = [_u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, ctypes.c_int, _u64, _pu64]
LIB_FAST.pollard_rho_glv6_c.restype = _u64


CURVES = [
    {'name': 'b14_p8467_secp', 'bits': 14, 'p': 8467, 'a': 0, 'b': 7, 'n': 8563, 'G': (2, 3715)},
    {'name': 'b17_p131371_secp', 'bits': 17, 'p': 131371, 'a': 0, 'b': 7, 'n': 131893, 'G': (3, 59788)},
    {'name': 'b20_p1046047_secp', 'bits': 20, 'p': 1046047, 'a': 0, 'b': 7, 'n': 1046779, 'G': (1, 194336)},
    {'name': 'b24_p9438571_secp', 'bits': 24, 'p': 9438571, 'a': 0, 'b': 7, 'n': 9441361, 'G': (4, 1045022)},
    {'name': 'b28_p150996427_secp', 'bits': 28, 'p': 150996427, 'a': 0, 'b': 7, 'n': 151016377, 'G': (2, 58456345)},
    {'name': 'b30_p1073741503_secp', 'bits': 30, 'p': 1073741503, 'a': 0, 'b': 7, 'n': 1073755141, 'G': (1, 349074442)},
    {'name': 'b36_p68719475707_secp', 'bits': 36, 'p': 68719475707, 'a': 0, 'b': 7, 'n': 68718961147, 'G': (2, 39864926934)},
    {'name': 'b40_p1099511622367_secp', 'bits': 40, 'p': 1099511622367, 'a': 0, 'b': 7, 'n': 1099513423039, 'G': (1, 999228730009)},
    {'name': 'b44_p17592186040927_secp', 'bits': 44, 'p': 17592186040927, 'a': 0, 'b': 7, 'n': 17592187310023, 'G': (1, 11939384650995)},
    {'name': 'b48_p281474976707983_secp', 'bits': 48, 'p': 281474976707983, 'a': 0, 'b': 7, 'n': 281474961723409, 'G': (1, 33586863315917)},
    {'name': 'b52_p4503599627369383_secp', 'bits': 52, 'p': 4503599627369383, 'a': 0, 'b': 7, 'n': 4503599759134657, 'G': (1, 1736899477777744)},
]


# ---------------------------------------------------------------------------
# Track 1: 2-Variable L(4O) Cubic Divisor IC (std & GLV) vs 1+2 MITM
# ---------------------------------------------------------------------------

def build_l4o_remainder_polys(p: int, b_c: int, r: int, yR: int, H_coeffs: list[int]):
    Z = (0, 0)
    def padd(u, v):
        out = dict(u)
        for k, c in v.items():
            val = (out.get(k, 0) + c) % p
            if val:
                out[k] = val
            elif k in out:
                del out[k]
        return out
    def psub(u, v):
        out = dict(u)
        for k, c in v.items():
            val = (out.get(k, 0) - c) % p
            if val:
                out[k] = val
            elif k in out:
                del out[k]
        return out
    def pscale(u, s):
        s %= p
        return {k: (c * s) % p for k, c in u.items() if (c * s) % p} if s else {}
    def pmul(u, v):
        out = {}
        for (a0, a1), ca in u.items():
            for (b0, b1), cb in v.items():
                k = (a0 + b0, a1 + b1)
                out[k] = out.get(k, 0) + ca * cb
        return {k: c % p for k, c in out.items() if c % p}

    a0 = {(0, 1): yR % p, (1, 0): (-r) % p, Z: (-r * r) % p}
    a0 = {k: v % p for k, v in a0.items() if v % p}
    ap = [a0, {(1, 0): 1}, {Z: 1}]
    b2 = {(0, 2): 1}
    aa = [{} for _ in range(5)]
    for i in range(3):
        for j in range(3):
            aa[i + j] = padd(aa[i + j], pmul(ap[i], ap[j]))
    aa[0] = psub(aa[0], pscale(b2, b_c))
    aa[3] = psub(aa[3], b2)

    C = [{} for _ in range(4)]
    rem = aa[4]
    C[3] = rem
    for i in range(3, 0, -1):
        rem = padd(aa[i], pscale(rem, r))
        C[i - 1] = rem

    cur = [{Z: c % p} if c % p else {} for c in H_coeffs]
    while len(cur) > 3:
        lead = cur.pop()
        if lead:
            sh = len(cur) - 3
            for j in range(3):
                cur[sh + j] = psub(cur[sh + j], pmul(lead, C[j]))
    while len(cur) < 3:
        cur.append({})
    return cur


def solve_l4o_msolve(p: int, b_c: int, R: tuple[int, int], H_coeffs: list[int], max_sols: int = 128):
    rem = build_l4o_remainder_polys(p, b_c, R[0], R[1], H_coeffs)
    lens_l, exps_l, cfs_l = [], [], []
    for pl in rem:
        ts = [(mon, cf % p) for mon, cf in pl.items() if cf % p]
        lens_l.append(len(ts))
        for mon, cf in ts:
            exps_l.extend(mon)
            cfs_l.append(int(cf))
    lens = (ctypes.c_int32 * 3)(*lens_l)
    exps = (ctypes.c_int32 * max(1, len(exps_l)))(*(exps_l or [0]))
    cfs = (ctypes.c_int32 * max(1, len(cfs_l)))(*(cfs_l or [0]))
    out = (ctypes.c_int64 * (max_sols * 2))()
    ns = LIB_MSOLVE.solve_ff_inproc(p, 2, 3, lens, exps, cfs, 1, max_sols, out)
    if ns < 0:
        return []
    return [(int(out[2 * i]), int(out[2 * i + 1])) for i in range(ns)]


def extract_l4o_points(p: int, b_c: int, R: tuple[int, int], params: tuple[int, int], valid_x: set[int]):
    a1, b0 = params
    if b0 == 0:
        return None
    r, yR = R
    a0 = (yR * b0 - r * r - a1 * r) % p
    ap = [a0, a1, 1]
    N = [0] * 5
    for i in range(3):
        for j in range(3):
            N[i + j] = (N[i + j] + ap[i] * ap[j]) % p
    N[0] = (N[0] - b_c * b0 * b0) % p
    N[3] = (N[3] - b0 * b0) % p
    C = [0] * 4
    rem = N[4]
    C[3] = rem
    for i in range(3, 0, -1):
        rem = (N[i] + r * rem) % p
        C[i - 1] = rem
    rts = nmod_poly(C, p).roots()
    if len(rts) != 3 or any(int(m) != 1 for _, m in rts):
        return None
    pts = []
    inv_b0 = pow(b0, -1, p)
    seen = {r}
    c = CountingCurve(p, 0, b_c)
    acc = None
    for rt, _ in rts:
        x = int(rt)
        if x in seen or x not in valid_x:
            return None
        seen.add(x)
        y = (-(a0 + a1 * x + x * x) * inv_b0) % p
        if (y * y - x**3 - b_c) % p != 0:
            return None
        pts.append((x, y))
        acc = c.add(acc, (x, y))
    return pts if acc == R else None


def solve_l4o_glv_ic(prob: PublicECProblem, fb_size: int = 12, seed: int = 1, max_calls: int = 300, timeout_s: float = 8.0) -> dict:
    t0 = time.perf_counter()
    fb = _find_factor_base(prob, fb_size, use_glv=True)
    if fb is None:
        return {'status': 'insufficient_abscissae', 'recovered_k': None, 'calls': 0, 'wall_s': time.perf_counter() - t0}
    c = CountingCurve(prob.p, prob.a, prob.b)
    rng = random.Random(seed)
    la = ModNLinearSolver(fb['n_vars'], prob.n)
    calls = 0
    while la.rank < fb['n_vars']:
        if calls >= max_calls or (time.perf_counter() - t0) >= timeout_s:
            return {'status': 'budget_exceeded', 'recovered_k': None, 'calls': calls, 'wall_s': time.perf_counter() - t0}
        alpha = rng.randrange(1, prob.n)
        T = c.mul(alpha, prob.G)
        if T is None or T[0] in fb['valid_x']:
            continue
        calls += 1
        for par in solve_l4o_msolve(prob.p, prob.b, T, fb['H']):
            pts = extract_l4o_points(prob.p, prob.b, T, par, fb['valid_x'])
            if pts is not None:
                row = [0] * fb['n_vars']
                for px, py in pts:
                    vi, e, ry = fb['map'][px]
                    row[vi] = (row[vi] + (1 if py == ry else -1) * pow(fb['lam'], e, prob.n)) % prob.n
                la.add_equation(row, alpha)
                if la.rank == fb['n_vars']:
                    break
    fb_logs = la.solve()
    assert fb_logs is not None
    dq = 0
    while calls < max_calls and (time.perf_counter() - t0) < timeout_s:
        gamma = 0 if dq == 0 else rng.randrange(1, prob.n)
        dq += 1
        Q = prob.R if gamma == 0 else c.add(prob.R, c.mul(gamma, prob.G))
        if Q is None or Q[0] in fb['valid_x']:
            continue
        calls += 1
        for par in solve_l4o_msolve(prob.p, prob.b, Q, fb['H']):
            pts = extract_l4o_points(prob.p, prob.b, Q, par, fb['valid_x'])
            if pts is not None:
                row = [0] * fb['n_vars']
                for px, py in pts:
                    vi, e, ry = fb['map'][px]
                    row[vi] = (row[vi] + (1 if py == ry else -1) * pow(fb['lam'], e, prob.n)) % prob.n
                k_cand = (sum(a * b for a, b in zip(row, fb_logs)) - gamma) % prob.n
                return {'status': 'solved', 'recovered_k': k_cand, 'calls': calls, 'wall_s': time.perf_counter() - t0}
    return {'status': 'budget_exceeded', 'recovered_k': None, 'calls': calls, 'wall_s': time.perf_counter() - t0}


def solve_mitm3_glv_py(prob: PublicECProblem, fb_size: int = 12, seed: int = 1, max_calls: int = 300, timeout_s: float = 8.0) -> dict:
    """Matched 1+2 combinatorial MITM on exact same 3-point factor base as solve_l4o_glv_ic."""
    t0 = time.perf_counter()
    fb = _find_factor_base(prob, fb_size, use_glv=True)
    if fb is None:
        return {'status': 'insufficient_abscissae', 'recovered_k': None, 'calls': 0, 'wall_s': time.perf_counter() - t0}
    c = CountingCurve(prob.p, prob.a, prob.b)
    fb_pts = []
    for x in sorted(fb['valid_x']):
        y = sqrt_mod_p((pow(x, 3, prob.p) + prob.b) % prob.p, prob.p)
        assert y is not None
        fb_pts.append((x, min(y, prob.p - y)))
    all_signed = [(x, sy) for (x, y) in fb_pts for sy in (y, (prob.p - y) % prob.p)]
    pair_map: dict[tuple[int, int] | None, tuple[frozenset[int], list[tuple[int, int]]]] = {}
    for (x1, y1), (x2, y2) in combinations(all_signed, 2):
        if x1 == x2:
            continue
        sm = c.add((x1, y1), (x2, y2))
        if sm not in pair_map:
            pair_map[sm] = (frozenset((x1, x2)), [(x1, y1), (x2, y2)])

    def mitm3(Q):
        if Q[0] in fb['valid_x']:
            return None
        for x3, y3 in all_signed:
            need = c.add(Q, (x3, (-y3) % prob.p))
            if need in pair_map:
                xs2, pts2 = pair_map[need]
                if x3 not in xs2:
                    return [(x3, y3)] + pts2
        return None

    rng = random.Random(seed)
    la = ModNLinearSolver(fb['n_vars'], prob.n)
    calls = 0
    while la.rank < fb['n_vars'] and calls < max_calls and (time.perf_counter() - t0) < timeout_s:
        alpha = rng.randrange(1, prob.n)
        T = c.mul(alpha, prob.G)
        if T is None or T[0] in fb['valid_x']:
            continue
        calls += 1
        pts = mitm3(T)
        if pts is not None:
            row = [0] * fb['n_vars']
            for px, py in pts:
                vi, e, ry = fb['map'][px]
                row[vi] = (row[vi] + (1 if py == ry else -1) * pow(fb['lam'], e, prob.n)) % prob.n
            la.add_equation(row, alpha)
    fb_logs = la.solve()
    if fb_logs is None:
        return {'status': 'budget_exceeded', 'recovered_k': None, 'calls': calls, 'wall_s': time.perf_counter() - t0}
    dq = 0
    while calls < max_calls and (time.perf_counter() - t0) < timeout_s:
        gamma = 0 if dq == 0 else rng.randrange(1, prob.n)
        dq += 1
        Q = prob.R if gamma == 0 else c.add(prob.R, c.mul(gamma, prob.G))
        if Q is None or Q[0] in fb['valid_x']:
            continue
        calls += 1
        pts = mitm3(Q)
        if pts is not None:
            row = [0] * fb['n_vars']
            for px, py in pts:
                vi, e, ry = fb['map'][px]
                row[vi] = (row[vi] + (1 if py == ry else -1) * pow(fb['lam'], e, prob.n)) % prob.n
            k_cand = (sum(a * b for a, b in zip(row, fb_logs)) - gamma) % prob.n
            return {'status': 'solved', 'recovered_k': k_cand, 'calls': calls, 'wall_s': time.perf_counter() - t0}
    return {'status': 'budget_exceeded', 'recovered_k': None, 'calls': calls, 'wall_s': time.perf_counter() - t0}


def main():
    for s in CURVES:
        verify_curve_certificate(s)
    print(f'Verified {len(CURVES)} secp256k1-like curve certificates (14b -> 52b).', flush=True)

    # 1. Track 1a: L(4O) 2-var vs L(6O) 4-var per-call degree scaling on p=1073741503 (30b)
    print('\n=== TRACK 1A: 2-VAR L(4O) PER-CALL Msolve SCALING AT 30b (p=1073741503) ===', flush=True)
    p30 = 1073741503
    xs30 = []
    for x in range(2, 1000):
        if sqrt_mod_p((pow(x, 3, p30) + 7) % p30, p30) is not None:
            xs30.append(x)
            if len(xs30) >= 26:
                break
    l4o_scale = []
    for m in [4, 6, 8, 10, 12, 15, 18, 22, 26]:
        H = build_H_linear(xs30[:m], p30)
        t0 = time.perf_counter()
        sols = solve_l4o_msolve(p30, 7, (1, 349074442), H)
        dt = time.perf_counter() - t0
        print(f'L(4O) 2-var p=1073741503 (30b) | degH={m:2d} | dt={dt:.5f}s | nsols={len(sols)}', flush=True)
        l4o_scale.append({'degH': m, 'dt_s': dt, 'nsols': len(sols)})

    # 2. Track 1b: End-to-end 2-var L(4O) GLV vs 1+2 MITM on 14b, 17b, 20b
    print('\n=== TRACK 1B: L(4O) 2-VAR GLV vs 1+2 MITM END-TO-END (5 TRIALS EACH) ===', flush=True)
    track1_rows = []
    for spec, m, max_calls in [
        (CURVES[0], 12, 300),
        (CURVES[1], 18, 300),
        (CURVES[2], 24, 150),
    ]:
        p, n, G = spec['p'], spec['n'], spec['G']
        c = CountingCurve(p, 0, 7)
        rng = random.Random(50_000 + p)
        secrets = [rng.randrange(1, n) for _ in range(5)]
        for label, fn in [('conic_l4o_glv', solve_l4o_glv_ic), ('mitm3_glv_py', solve_mitm3_glv_py)]:
            ok = 0; times = []; calls = []
            for sk in secrets:
                prob = PublicECProblem(spec['name'], p, 0, 7, G, n, c.mul(sk, G))
                res = fn(prob, fb_size=m, seed=42, max_calls=max_calls, timeout_s=8.0)
                if res.get('recovered_k') == sk:
                    ok += 1
                times.append(res['wall_s'])
                calls.append(res['calls'])
            row = {
                'curve': spec['name'], 'bits': spec['bits'], 'fb_size': m,
                'solver': label, 'solved': ok, 'trials': 5,
                'mean_calls': sum(calls) / 5, 'mean_wall_s': sum(times) / 5,
            }
            print(f"{spec['name']:28s} (m={m:2d}) | {label:15s} | {ok}/5 | calls={row['mean_calls']:6.1f} | {row['mean_wall_s']:.4f}s", flush=True)
            track1_rows.append(row)

    # 3. Track 2: High-Speed Cryptographic Solvers across 14b -> 52b (5 blinded trials per curve)
    print('\n=== TRACK 2: OPTIMAL C SOLVERS ACROSS 14b -> 52b SECP256K1-LIKE CURVES (5 TRIALS) ===', flush=True)
    track2_rows = []
    for spec in CURVES:
        bits, p, n, G = spec['bits'], spec['p'], spec['n'], spec['G']
        c = CountingCurve(p, 0, 7)
        rng = random.Random(80_000 + bits)
        secrets = [rng.randrange(1, n) for _ in range(5)]

        def eval_c(label, call_fn, trials=secrets):
            ok = 0; ops_l = []; dt_l = []
            for idx, sk in enumerate(trials):
                R = c.mul(sk, G)
                ops = _u64(0)
                t0 = time.perf_counter()
                rec = call_fn(p, n, G, R, idx + 100, ctypes.byref(ops))
                dt = time.perf_counter() - t0
                if rec == sk and c.mul(int(rec), G) == R:
                    ok += 1
                ops_l.append(int(ops.value))
                dt_l.append(dt)
            row = {
                'curve': spec['name'], 'bits': bits, 'p': p, 'n': n,
                'solver': label, 'trials': len(trials), 'solved': ok,
                'mean_ec_ops': sum(ops_l) / len(ops_l),
                'mean_wall_s': sum(dt_l) / len(dt_l),
            }
            print(f"{spec['name']:30s} ({bits:2d}b) | {label:18s} | {ok}/{len(trials)} | ops={row['mean_ec_ops']:12.1f} | {row['mean_wall_s']:7.5f}s", flush=True)
            track2_rows.append(row)

        if bits <= 40:
            eval_c('old_pollard_rho_c', lambda p, n, G, R, s, po: LIB_BASE.pollard_rho_ecdlp_c(p, 0, 7, n, G[0], G[1], R[0], R[1], s, 0, po))
        if bits <= 44:
            eval_c('bsgs_neg_c', lambda p, n, G, R, s, po: LIB_FAST.bsgs_neg_c(p, 0, 7, n, G[0], G[1], R[0], R[1], po))
        if bits <= 48:
            eval_c('glv6_rho_1t', lambda p, n, G, R, s, po: LIB_FAST.pollard_rho_glv6_c(p, 0, 7, n, G[0], G[1], R[0], R[1], s, 1, 0, po))
        eval_c('glv6_rho_4t', lambda p, n, G, R, s, po: LIB_FAST.pollard_rho_glv6_c(p, 0, 7, n, G[0], G[1], R[0], R[1], s, 4, 0, po))
        if bits >= 36:
            eval_c('glv6_rho_8t', lambda p, n, G, R, s, po: LIB_FAST.pollard_rho_glv6_c(p, 0, 7, n, G[0], G[1], R[0], R[1], s, 8, 0, po))

    out = {
        'track1a_l4o_scaling_30b': l4o_scale,
        'track1b_l4o_vs_mitm3': track1_rows,
        'track2_fast_c_solvers': track2_rows,
    }
    out_path = ROOT / 'faster_ecdlp_benchmark_results.json'
    out_path.write_text(json.dumps(out, indent=2))
    print(f'\nSaved faster benchmark results to {out_path}', flush=True)


if __name__ == '__main__':
    main()
