#!/usr/bin/env python3
"""WALL-BREAKER CRACK #1 SUITE — Direct Field-Arithmetic Attacks on Prime-Field r>=3,4 Index Calculus.

Attacks the sole remaining classical frontier (Crack #1: P1+...+Pr = R in F, |F| = p^alpha) from 3 fresh angles:
  1. EXP 1 — DEPTH-1 PURELY QUADRATIC BOOLEAN L(4O) & L(5O) `msolve` F4 BENCHMARK:
     Unlike Probe #4's sequential EC scalar-mul circuit (depth B), point decomposition P1+P2+P3 = R
     with x_i in [0, 2^b) (x_i = sum 2^j * beta_{i,j}, beta^2=beta) is a DEPTH-1 purely quadratic system
     of ONLY (3b + 5) variables and ZERO EC-addition chain!
     Tests blind recovery of (x1, x2, x3) for b = 2..6 (and r=4 L(5O) for b = 2..4), measuring exact
     F4 regularity d_reg, Macaulay matrix dims, and scaling exponent vs naive MITM.
  2. EXP 2 — 10-WAY EXOTIC STRUCTURED FACTOR-BASE CENSUS (14b & 16b):
     Tests 10 algebraically structured factor bases (Small-x, Small-y, GLV-3, Geom-prog g^j, Squares t^2,
     Cubes t^3, Eisenstein 2D box a + b*beta, Solinas 2-limb a + b*W, Reciprocals 1/t, Random control)
     for: (a) internal 4-point relation excess P1+P2+P3+P4 = O, (b) 5-point/rich hyperplane multiplicity
     in P^3/P^4 (Guth-Katz incidence check), and (c) FLINT full-rank index-calculus percolation!
  3. EXP 3 — BILINEAR / LOW-RANK MATRIX AUDIT OF x(Pi + Pj) & 4-RELATION KERNEL:
     Tests whether the M x M pairwise EC-sum matrices M_x[i,j] = x(Pi+Pj), M_y[i,j] = y(Pi+Pj),
     and the binary 4-relation indicator B_R[i,j] = 1[Pi+Pj in R-(F+F)] exhibit ANY rank drop over F_p
     or F_2 on ANY of the 10 structured factor bases (which would immediately yield O(r*M) << O(M^2)
     sub-quadratic relation collection!).
"""

from __future__ import annotations

import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import flint
import sympy as sp

from holy_grail_pgl3_lll_cubic_xedni import ec_add7


def find_e7_prime_order(p_start: int) -> tuple[int, int, tuple[int, int]]:
    """Find prime p >= p_start with p = 7 mod 12, (7/p) = -1, and prime #E_7(F_p) = n."""
    p = int(sp.nextprime(p_start))
    while True:
        if p % 12 == 7 and pow(7, (p - 1) // 2, p) == p - 1:
            # Count points fast using Legendre symbols!
            cnt = 1
            for x in range(p):
                rhs = (x * x * x + 7) % p
                if rhs == 0:
                    cnt += 1
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    cnt += 2
            if sp.isprime(cnt):
                G = next(
                    (x, pow((x**3 + 7) % p, (p + 1) // 4, p))
                    for x in range(1, p) if pow((x**3 + 7) % p, (p - 1) // 2, p) == 1
                )
                return p, cnt, G
        p = int(sp.nextprime(p))


def ec_mul7(k: int, P: tuple[int, int], p: int) -> tuple[int, int] | None:
    R, Q = None, P
    while k > 0:
        if k & 1:
            R = ec_add7(R, Q, p)
        Q = ec_add7(Q, Q, p)
        k >>= 1
    return R


# ---------------------------------------------------------------------------
# EXP 1: Depth-1 Purely Quadratic Boolean L(4O) & L(5O) `msolve` F4 Benchmark
# ---------------------------------------------------------------------------
MSOLVE_BIN = str(ROOT / '.mamba_solvers' / 'bin' / 'msolve')


def run_msolve(vars_list: list[str], polys_str: list[str], p: int, timeout_s: float = 20.0) -> dict:
    """Invoke msolve 0.11.0 with -v 2 to capture exact F4 regularity, max Macaulay matrix, and solutions."""
    content = ', '.join(vars_list) + '\n' + str(p) + '\n' + ',\n'.join(polys_str) + '\n'
    with tempfile.NamedTemporaryFile('w', suffix='.ms', delete=False) as fin, \
         tempfile.NamedTemporaryFile('r', suffix='.out', delete=False) as fout:
        fin.write(content)
        in_path, out_path = fin.name, fout.name

    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [MSOLVE_BIN, '-t', '4', '-v', '2', '-f', in_path, '-o', out_path],
            capture_output=True, text=True, timeout=timeout_s,
        )
        dt = time.perf_counter() - t0
        log = proc.stdout + '\n' + proc.stderr
        out_txt = Path(out_path).read_text().strip() if Path(out_path).exists() else ''
        # Parse max matrix size and max F4 degree from verbose log
        mats = [(int(r), int(c)) for r, c in re.findall(r'(\d+)\s+x\s+(\d+)', log)]
        degs = [int(d) for d in re.findall(r'^\s*(\d+)\s+\d+\s+\d+\s+x\s+\d+', log, flags=re.M)]
        max_mat = max(mats, key=lambda rc: rc[0] * rc[1]) if mats else (0, 0)
        d_reg = max(degs) if degs else 0
        # Parse msolve finite-field solution format: [0, [dim, ...]] or [-1]
        status = 'timeout'
        if out_txt.startswith('[-1]'):
            status = 'no_sol'
        elif out_txt.startswith('[0,'):
            status = 'solved_0dim'
        elif out_txt.startswith('[1,'):
            status = 'pos_dim'
        else:
            status = f'other({out_txt[:30]})'
        return {
            'status': status, 'elapsed_s': round(dt, 4),
            'd_reg': d_reg, 'max_rows': max_mat[0], 'max_cols': max_mat[1],
            'out_preview': out_txt[:140],
        }
    except subprocess.TimeoutExpired as exc:
        dt = time.perf_counter() - t0
        log = (exc.stdout.decode() if isinstance(exc.stdout, bytes) else (exc.stdout or '')) + \
              (exc.stderr.decode() if isinstance(exc.stderr, bytes) else (exc.stderr or ''))
        mats = [(int(r), int(c)) for r, c in re.findall(r'(\d+)\s+x\s+(\d+)', log)]
        degs = [int(d) for d in re.findall(r'^\s*(\d+)\s+\d+\s+\d+\s+x\s+\d+', log, flags=re.M)]
        max_mat = max(mats, key=lambda rc: rc[0] * rc[1]) if mats else (0, 0)
        d_reg = max(degs) if degs else 0
        return {
            'status': 'TIMEOUT', 'elapsed_s': round(dt, 3),
            'd_reg': d_reg, 'max_rows': max_mat[0], 'max_cols': max_mat[1],
            'out_preview': '',
        }
    finally:
        for fp in (in_path, out_path):
            try: os.unlink(fp)
            except OSError: pass


def poly_to_msolve_str(expr: sp.Expr, syms: list[sp.Symbol], p: int) -> str:
    """Canonical expanded polynomial mod p accepted cleanly by msolve 0.11.0 (zero parentheses!)."""
    P = sp.Poly(expr, *syms, modulus=p)
    terms = []
    for mon, coeff in P.terms():
        c = int(coeff) % p
        if c == 0:
            continue
        factors = []
        for s, e in zip(syms, mon):
            if e == 1:
                factors.append(str(s))
            elif e > 1:
                factors.append(f'{s}^{e}')
        if not factors:
            terms.append(str(c))
        elif c == 1:
            terms.append('*'.join(factors))
        else:
            terms.append(f'{c}*' + '*'.join(factors))
    return ' + '.join(terms) if terms else '0'


def build_and_bench_boolean_l4o_f4(p: int, pts: list[tuple[int, int]]) -> list[dict]:
    """EXP 1A: Depth-1 purely quadratic Boolean L(4O) system for P1+P2+P3 = R with x_i in [0, 2^b).
    Variables: b_{1,0..b-1}, b_{2,0..b-1}, b_{3,0..b-1} (Boolean: beta^2 - beta = 0),
               plus ONLY 5 field auxiliaries: u1, t0 (=2*u0), w (=u1^2), p12 (=x1*x2), e3 (=p12*x3)!
    Also tests symmetry breaking (fix leading bits or distinctness) AND direct unsliced S4 vs L(4O)!
    """
    print(f'\n=== EXP 1A: DEPTH-1 PURELY QUADRATIC BOOLEAN L(4O) msolve F4 (p={p}) ===', flush=True)
    # Index points by x
    by_x = {}
    for P in pts:
        by_x.setdefault(P[0], []).append(P)
    res_list = []

    for b in [2, 3, 4, 5, 6]:
        B_lim = 1 << b
        # Find smallest offset x0 >= 0 so [x0, x0 + 2^b) contains >= 3 distinct valid x-coordinates!
        x0 = next(off for off in range(p - B_lim) if sum(1 for x in range(off, off + B_lim) if x in by_x) >= 3)
        small_pts = [P for x in range(x0, x0 + B_lim) for P in by_x.get(x, [])]
        rng = random.Random(700 + b)
        chosen = None
        for _ in range(500):
            P1, P2, P3 = rng.sample(small_pts, 3)
            xs = sorted([P1[0], P2[0], P3[0]])
            if len(set(xs)) < 3:
                continue
            R = ec_add7(ec_add7(P1, P2, p), P3, p)
            if R is None or R[0] in xs:
                continue
            chosen = (P1, P2, P3, R)
            break
        assert chosen is not None
        P1, P2, P3, R = chosen
        xR = R[0]
        true_xs = sorted([P1[0], P2[0], P3[0]])
        true_dxs = [x - x0 for x in true_xs]

        b_syms = [[sp.Symbol(f'b{i}_{j}') for j in range(b)] for i in range(1, 4)]
        u1, t0, w, p12, e3 = sp.symbols('u1 t0 w p12 e3')
        all_syms = [u1, t0, w, p12, e3] + [s for row in b_syms for s in row]

        x1 = x0 + sum((1 << j) * b_syms[0][j] for j in range(b))
        x2 = x0 + sum((1 << j) * b_syms[1][j] for j in range(b))
        x3 = x0 + sum((1 << j) * b_syms[2][j] for j in range(b))
        e1 = x1 + x2 + x3
        e2 = p12 + (x1 + x2) * x3

        # 6 purely quadratic L(4O) equations!
        # Wait: check exact L(4O) equation:
        #   (x^2 + u1*x + u0)^2 - s2*(x^3 + 7) = (x - xR)*(x - x1)*(x - x2)*(x - x3)
        #   where s2 = 2*u1 + e1 + xR, t0 = 2*u0 = e2 + xR*e1 - u1^2,
        #   eq1: t0*u1 + e3 + xR*e2 = 0
        #   eq2: t0^2 - 28*(2*u1 + e1 + xR) - 4*xR*e3 = 0
        eqs = [
            p12 - x1 * x2,
            e3 - p12 * x3,
            w - u1 * u1,
            t0 - (e2 + xR * e1 - w),
            t0 * u1 + e3 + xR * e2,
            t0 * t0 - 28 * (2 * u1 + e1 + xR) - 4 * xR * e3,
        ]
        # Boolean field equations beta^2 - beta = 0
        for row in b_syms:
            for s in row:
                eqs.append(s * s - s)

        polys = [poly_to_msolve_str(eq, all_syms, p) for eq in eqs]
        vars_str = [str(s) for s in all_syms]
        info = run_msolve(vars_str, polys, p, timeout_s=20.0)

        # ALSO test 1-bit symmetry break (b1_{b-1} = 0, b3_{b-1} = 1 if true_xs satisfies it)
        # Wait: only add valid symmetry break if true_xs has min < 2^(b-1) <= max!
        info_sym = None
        if true_dxs[0] < (1 << (b - 1)) <= true_dxs[2]:
            eqs_sb = eqs + [b_syms[0][b - 1], b_syms[2][b - 1] - 1]
            polys_sb = [poly_to_msolve_str(eq, all_syms, p) for eq in eqs_sb]
            info_sym = run_msolve(vars_str, polys_sb, p, timeout_s=20.0)

        row_res = {
            'r': 3, 'b_per_x': b, 'n_bool': 3 * b, 'n_vars': len(all_syms),
            'true_xs': true_xs, 'xR': xR,
            'msolve_raw': info, 'msolve_symbreak': info_sym,
        }
        res_list.append(row_res)
        sb_s = f" | symbrk={info_sym['status']} d={info_sym['d_reg']} {info_sym['max_rows']}x{info_sym['max_cols']} ({info_sym['elapsed_s']}s)" if info_sym else ''
        print(
            f"  L(4O) r=3 b={b} (3b={3*b:2d} bool, {len(all_syms):2d} vars, xs={true_xs}): "
            f"{info['status']} d_reg={info['d_reg']} mat={info['max_rows']}x{info['max_cols']} ({info['elapsed_s']}s){sb_s}",
            flush=True,
        )
    return res_list


def build_and_bench_boolean_l5o_f4(p: int, pts: list[tuple[int, int]]) -> list[dict]:
    """EXP 1B: Depth-1 purely quadratic Boolean L(5O) system for P1+P2+P3+P4 = R with x_i in [0, 2^b).
    Recall L(5O): (x + u)^2*(x^3 + 7) - (v2*x^2 + v1*x + v0)^2 = (x - xR)*E(x),
    with v0 = -(xR + u)*yR - v2*xR^2 - v1*xR (LINEAR in u, v1, v2!).
    Equating x^4, x^3, x^2, x^1, x^0 coeffs yields 5 purely quadratic equations in (u, v1, v2, e1..e4)!
    """
    print(f'\n=== EXP 1B: DEPTH-1 PURELY QUADRATIC BOOLEAN L(5O) (r=4) msolve F4 (p={p}) ===', flush=True)
    by_x = {}
    for P in pts:
        by_x.setdefault(P[0], []).append(P)
    res_list = []

    for b in [2, 3, 4]:
        B_lim = 1 << b
        x0 = next(off for off in range(p - B_lim) if sum(1 for x in range(off, off + B_lim) if x in by_x) >= 4)
        small_pts = [P for x in range(x0, x0 + B_lim) for P in by_x.get(x, [])]
        rng = random.Random(800 + b)
        chosen = None
        for _ in range(500):
            P1, P2, P3, P4 = rng.sample(small_pts, 4)
            xs = sorted([P1[0], P2[0], P3[0], P4[0]])
            if len(set(xs)) < 4:
                continue
            R = ec_add7(ec_add7(P1, P2, p), ec_add7(P3, P4, p), p)
            if R is None or R[0] in xs:
                continue
            chosen = (P1, P2, P3, P4, R)
            break
        assert chosen is not None
        P1, P2, P3, P4, R = chosen
        xR, yR = R
        true_xs = sorted([P1[0], P2[0], P3[0], P4[0]])

        # Verify exact L(5O) coefficients symbolically first!
        b_syms = [[sp.Symbol(f'b{i}_{j}') for j in range(b)] for i in range(1, 5)]
        u, v1, v2, p12, p34 = sp.symbols('u v1 v2 p12 p34')
        all_syms = [u, v1, v2, p12, p34] + [s for row in b_syms for s in row]

        x1 = x0 + sum((1 << j) * b_syms[0][j] for j in range(b))
        x2 = x0 + sum((1 << j) * b_syms[1][j] for j in range(b))
        x3 = x0 + sum((1 << j) * b_syms[2][j] for j in range(b))
        x4 = x0 + sum((1 << j) * b_syms[3][j] for j in range(b))
        # Elementary symmetrics purely quadratic via p12=x1*x2, p34=x3*x4!
        # Wait: e3 = p12*(x3+x4) + p34*(x1+x2) (deg 2!), e4 = p12*p34 (deg 2!)
        e1 = x1 + x2 + x3 + x4
        e2 = p12 + p34 + (x1 + x2) * (x3 + x4)
        e3 = p12 * (x3 + x4) + p34 * (x1 + x2)
        e4 = p12 * p34

        # Note: (x+u)^2*(x^3+7) - (v2*x^2 + v1*x + v0)^2 = (x - xR)*(x^4 - e1*x^3 + e2*x^2 - e3*x + e4)
        # where v0 = -(xR + u)*yR - v2*xR^2 - v1*xR (so f(xR, -yR) = 0 -> (x - xR) divides LHS automatically!)
        # Equate x^4, x^3, x^2, x^1 coeffs (x^0 is automatically redundant since x=xR vanishes on both sides!):
        #   x^4: 2*u - v2^2            = -(e1 + xR)
        #   x^3: u^2 - 2*v1*v2         = e2 + xR*e1
        #   x^2: 7 - v1^2 - 2*v0*v2    = -(e3 + xR*e2)
        #   x^1: 14*u - 2*v0*v1        = e4 + xR*e3
        #   x^0: 7*u^2 - v0^2          = -xR*e4  (include as redundant degree-2 check!)
        v0 = -(xR + u) * yR - v2 * (xR * xR % p) - v1 * xR
        eqs = [
            p12 - x1 * x2,
            p34 - x3 * x4,
            (2 * u - v2 * v2) + (e1 + xR),
            (u * u - 2 * v1 * v2) - (e2 + xR * e1),
            (7 - v1 * v1 - 2 * v0 * v2) + (e3 + xR * e2),
            (14 * u - 2 * v0 * v1) - (e4 + xR * e3),
            (7 * u * u - v0 * v0) + xR * e4,
        ]
        for row in b_syms:
            for s in row:
                eqs.append(s * s - s)

        polys = [poly_to_msolve_str(eq, all_syms, p) for eq in eqs]
        vars_str = [str(s) for s in all_syms]
        info = run_msolve(vars_str, polys, p, timeout_s=20.0)
        res_list.append({
            'r': 4, 'b_per_x': b, 'n_bool': 4 * b, 'n_vars': len(all_syms),
            'true_xs': true_xs, 'R': [xR, yR], 'msolve': info,
        })
        print(
            f"  L(5O) r=4 b={b} (4b={4*b:2d} bool, {len(all_syms):2d} vars, xs={true_xs}): "
            f"{info['status']} d_reg={info['d_reg']} mat={info['max_rows']}x{info['max_cols']} ({info['elapsed_s']}s)",
            flush=True,
        )
    return res_list


# ---------------------------------------------------------------------------
# EXP 2 & 3: 10-Way Structured Factor Bases + Coplanarity/Incidence + Bilinear Rank Audit
# ---------------------------------------------------------------------------
def build_10_factor_bases(p: int, n: int, pts: list[tuple[int, int]], target_M: int) -> dict[str, list[tuple[int, int]]]:
    """Build 10 algebraically distinct factor bases of matched size ~target_M (up to +-P dedup: 1 pt per x)."""
    # Keep canonical representative (x, min(y, p-y)) per x-coordinate!
    by_x = {}
    for x, y in pts:
        if x not in by_x or y < by_x[x][1]:
            by_x[x] = (x, y)
    all_xs = sorted(by_x.keys())

    # Find primitive root g mod p and cube root of unity beta mod p (beta^3 = 1, beta != 1)
    g = int(sp.primitive_root(p))
    beta = pow(g, (p - 1) // 3, p)
    assert pow(beta, 3, p) == 1 and beta != 1

    def take_from_x_iter(x_iter):
        seen = set()
        out = []
        for x in x_iter:
            xm = x % p
            if xm in by_x and xm not in seen:
                seen.add(xm)
                out.append(by_x[xm])
                if len(out) >= target_M:
                    break
        return out

    # 1. Small-x interval
    fb_small_x = take_from_x_iter(range(1, p))

    # 2. Small-y interval (points with smallest y!)
    fb_small_y = sorted(by_x.values(), key=lambda P: P[1])[:target_M]

    # 3. GLV-3 orbit closed (take smallest x and include beta*x, beta^2*x)
    glv_seen, fb_glv = set(), []
    for x in all_xs:
        if x in glv_seen: continue
        orb = [x, (x * beta) % p, (x * beta * beta) % p]
        for xo in orb:
            if xo in by_x and xo not in glv_seen and len(fb_glv) < target_M:
                glv_seen.add(xo)
                fb_glv.append(by_x[xo])
        if len(fb_glv) >= target_M: break

    # 4. Multiplicative geometric progression x = g^j mod p
    def gp_gen():
        cur = 1
        for _ in range(p - 1):
            yield cur
            cur = (cur * g) % p
    fb_geom = take_from_x_iter(gp_gen())

    # 5. Squares x = t^2 mod p
    fb_squares = take_from_x_iter((t * t) % p for t in range(1, p))

    # 6. Cubes x = t^3 mod p (matches y^2 = x^3 + 7!)
    fb_cubes = take_from_x_iter(pow(t, 3, p) for t in range(1, p))

    # 7. Eisenstein 2D box: x = a + b*beta mod p, spiral by max(|a|,|b|)
    def eis_gen():
        for rad in range(1, int(math.isqrt(p)) + 5):
            for a in range(-rad, rad + 1):
                for b in range(-rad, rad + 1):
                    if max(abs(a), abs(b)) == rad:
                        yield (a + b * beta) % p
    fb_eisenstein = take_from_x_iter(eis_gen())

    # 8. Solinas 2-limb box: x = a + b*W mod p, W = isqrt(p)
    W = math.isqrt(p)
    def sol_gen():
        for rad in range(1, W + 5):
            for a in range(-rad, rad + 1):
                for b in range(-rad, rad + 1):
                    if max(abs(a), abs(b)) == rad:
                        yield (a + b * W) % p
    fb_solinas = take_from_x_iter(sol_gen())

    # 9. Reciprocals x = t^(-1) mod p (t = 1..p-1)
    fb_recip = take_from_x_iter(pow(t, -1, p) for t in range(1, p))

    # 10. Random control
    rng = random.Random(2026 + p)
    fb_rand = rng.sample(list(by_x.values()), target_M)

    return {
        '1_small_x': fb_small_x,
        '2_small_y': fb_small_y,
        '3_glv3_closed': fb_glv,
        '4_geom_prog': fb_geom,
        '5_squares_t2': fb_squares,
        '6_cubes_t3': fb_cubes,
        '7_eisenstein_box': fb_eisenstein,
        '8_solinas_2limb': fb_solinas,
        '9_reciprocals': fb_recip,
        '10_random_ctrl': fb_rand,
    }


def analyze_10_factor_bases_and_ranks(p: int, n: int, pts: list[tuple[int, int]], dlog_v: dict, target_M: int) -> list[dict]:
    print(f'\n=== EXP 2 & 3: 10-WAY STRUCTURED FACTOR BASES + COPLANARITY + BILINEAR RANK AUDIT (p={p}, n={n}, M={target_M}) ===', flush=True)
    fbs = build_10_factor_bases(p, n, pts, target_M)
    # Expected unordered 4-tuples of distinct indices {i<j<k<l} with +-P_i +-P_j +-P_k +-P_l = O:
    # 8 distinct sign patterns (fixing s_i = +1 -> 2^3 = 8 sign combos) * C(M, 4) / n!
    exp_rels_4 = 8.0 * math.comb(target_M, 4) / n
    out = []

    for name, fb in fbs.items():
        M = len(fb)
        # 1. Exact internal 4-point relations +-Pi +-Pj +-Pk +-Pl = O (i < j < k < l) via 2+2 MITM!
        # Group pairwise sums Pi +- Pj by canonical x (tracking exact signed sum point S)!
        pair_map: dict[tuple[int, int], list[tuple[int, int, int, int]]] = {}
        # Also build M x M bilinear matrices M_x[i,j] = x(Pi+Pj), M_y[i,j] = y(Pi+Pj) mod p!
        Mx_rows = [[0] * M for _ in range(M)]
        My_rows = [[0] * M for _ in range(M)]
        for i in range(M):
            Pi = fb[i]
            P2 = ec_add7(Pi, Pi, p)
            Mx_rows[i][i] = P2[0] if P2 else 0
            My_rows[i][i] = P2[1] if P2 else 0
            for j in range(i + 1, M):
                Pj = fb[j]
                S_p = ec_add7(Pi, Pj, p)
                S_m = ec_add7(Pi, (Pj[0], (-Pj[1]) % p), p)
                if S_p is not None:
                    Mx_rows[i][j] = Mx_rows[j][i] = S_p[0]
                    My_rows[i][j] = My_rows[j][i] = S_p[1]
                    pair_map.setdefault(S_p, []).append((i, 1, j, 1))
                    pair_map.setdefault((S_p[0], (-S_p[1]) % p), []).append((i, -1, j, -1))
                if S_m is not None:
                    pair_map.setdefault(S_m, []).append((i, 1, j, -1))
                    pair_map.setdefault((S_m[0], (-S_m[1]) % p), []).append((i, -1, j, 1))

        # Count distinct 4-relations {i<j<k<l} and track max hyperplane/collision multiplicity (rich sums)!
        rels_4 = {}
        max_pair_mult = 0
        # For each S, pairs summing to S vs pairs summing to -S give 4-point sums == O!
        seen_S = set()
        for S, lst_pos in pair_map.items():
            mult = len(lst_pos)
            if mult > max_pair_mult:
                max_pair_mult = mult
            neg_S = (S[0], (-S[1]) % p)
            if S in seen_S or neg_S not in pair_map:
                continue
            seen_S.add(S)
            seen_S.add(neg_S)
            lst_neg = pair_map[neg_S]
            for (i1, s1, j1, s2) in lst_pos:
                for (i2, s3, j2, s4) in lst_neg:
                    idxs = (i1, j1, i2, j2)
                    if len(set(idxs)) < 4:
                        continue
                    pairs_s = sorted([(i1, s1), (j1, s2), (i2, s3), (j2, s4)])
                    # Normalize sign so smallest index has +1
                    if pairs_s[0][1] < 0:
                        pairs_s = [(idx, -sg) for idx, sg in pairs_s]
                    key = tuple(pairs_s)
                    if key not in rels_4:
                        rels_4[key] = True

        n_rels = len(rels_4)
        z_rels = (n_rels - exp_rels_4) / math.sqrt(max(1.0, exp_rels_4))

        # Compute exact FLINT rank mod n of the 4-relation matrix (index calculus percolation)!
        if n_rels > 0:
            mat_rows = []
            for rel_key in list(rels_4.keys())[:min(n_rels, M * 6)]:
                row = [0] * M
                for idx, sg in rel_key:
                    row[idx] = sg % n
                mat_rows.append(row)
            ic_rank = int(flint.nmod_mat(mat_rows, n).rank())
        else:
            ic_rank = 0

        # EXP 3: Exact F_p-rank of M x M bilinear pairwise-sum matrices M_x and M_y!
        rk_Mx = int(flint.nmod_mat(Mx_rows, p).rank())
        rk_My = int(flint.nmod_mat(My_rows, p).rank())

        # Also check F_2-rank of the binary 4-relation indicator matrix B_R[i,j] = 1[Pi+Pj collides with R - (Pk+Pl)]
        # Pick a random target R and build B_R!
        rng_r = random.Random(999 + p)
        R_tgt = rng_r.choice(pts)
        # Collect set of all S_right = R - (Pk + Pl) (all 4 sign choices)
        right_set = set()
        for S_p in pair_map:
            right_set.add(ec_add7(R_tgt, (S_p[0], (-S_p[1]) % p), p))
        B_rows = [[0] * M for _ in range(M)]
        b_ones = 0
        for i in range(M):
            for j in range(i + 1, M):
                S_p = ec_add7(fb[i], fb[j], p)
                if S_p in right_set:
                    B_rows[i][j] = B_rows[j][i] = 1
                    b_ones += 1
        rk_B2 = int(flint.nmod_mat(B_rows, 2).rank())

        row_out = {
            'fb_name': name, 'M': M,
            'rels_4': n_rels, 'exp_rels_4': round(exp_rels_4, 1), 'z_rels_4': round(z_rels, 2),
            'max_pair_mult': max_pair_mult,
            'ic_rank_over_M_minus_1': f'{ic_rank}/{M-1}',
            'rk_Mx_Fp': f'{rk_Mx}/{M}', 'rk_My_Fp': f'{rk_My}/{M}',
            'B_R_ones': b_ones, 'rk_BR_F2': f'{rk_B2}/{M}',
        }
        out.append(row_out)
        print(
            f"  {name:17s}: rels4={n_rels:4d} (exp {exp_rels_4:5.1f}, z={z_rels:+5.2f}) | max_mult={max_pair_mult} | "
            f"IC_rk={ic_rank:2d}/{M-1} | rk(Mx,My)=({rk_Mx},{rk_My})/{M} | B_R(ones={b_ones:3d}, rk2={rk_B2:2d}/{M})",
            flush=True,
        )
    return out


def main():
    t0 = time.perf_counter()
    # 14-bit prime-order secp256k1-like curve: p = 8467, n = 8563
    p14, n14, G14 = find_e7_prime_order(8460)
    print(f'14b curve: p={p14}, n={n14}, G={G14}', flush=True)
    pts14, dlog14, cur = [], {}, None
    for k in range(1, n14):
        cur = ec_add7(cur, G14, p14)
        pts14.append(cur)
        dlog14[cur] = k
    assert ec_add7(cur, G14, p14) is None

    # EXP 1A & 1B: Depth-1 Purely Quadratic Boolean L(4O) and L(5O) msolve F4!
    exp1a = build_and_bench_boolean_l4o_f4(p14, pts14)
    exp1b = build_and_bench_boolean_l5o_f4(p14, pts14)

    # EXP 2 & 3 on 14b (M = 40 = 1.96 n^(1/3)) and 16b (M = 72 = 1.78 n^(1/3))
    exp2_14b = analyze_10_factor_bases_and_ranks(p14, n14, pts14, dlog14, target_M=40)

    p16, n16, G16 = find_e7_prime_order(65500)
    print(f'\n16b curve: p={p16}, n={n16}, G={G16}', flush=True)
    pts16, dlog16, cur = [], {}, None
    for k in range(1, n16):
        cur = ec_add7(cur, G16, p16)
        pts16.append(cur)
        dlog16[cur] = k
    assert ec_add7(cur, G16, p16) is None
    exp2_16b = analyze_10_factor_bases_and_ranks(p16, n16, pts16, dlog16, target_M=72)

    out = ROOT / 'wall_breaker_crack1_results.json'
    out.write_text(json.dumps({
        'curve_14b': {'p': p14, 'n': n14},
        'curve_16b': {'p': p16, 'n': n16},
        'exp1a_boolean_l4o_f4': exp1a,
        'exp1b_boolean_l5o_f4': exp1b,
        'exp2_3_14b_10fbs': exp2_14b,
        'exp2_3_16b_10fbs': exp2_16b,
        'elapsed_sec': round(time.perf_counter() - t0, 2),
    }, indent=2))
    print(f'\nSaved {out} ({time.perf_counter() - t0:.1f}s)', flush=True)


if __name__ == '__main__':
    main()
