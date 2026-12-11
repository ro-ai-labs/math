#!/usr/bin/env python3
"""WALL-BREAKER CRACK #1 — WAVE 2:
  1. EXP 2A — Audit `2_small_y` z=+5.48 anomaly at 14b across 6 primes (10b..16b) + GLV-3 orbit
     variance accounting + Picard genus-3 cover factor base (y = v^2 small square!).
  2. EXP 2B — COMPLETE MULTIPLICATIVE MELLIN SPECTRUM over F_n^* (ALL n-1 multiplicative characters
     eta(k) vs chi_p(x(kG)), chi_p(y(kG)), and sgn(y(kG))) on 10b, 14b, 18b (n = 829, 8563, 131893)!
     Tests Legendre-oracle bias chi_n(k) (which would break DLP in poly-time via R + cG!) and measures
     exact Mellin spectral moments (M2, M4, M6) vs additive SU(2) (1, 2, 5) and complex Gaussian (1, 2, 6).
  3. EXP 2C — Full-Symmetry-Broken Gap-Encoded L(4O) & L(5O) msolve F4 (x1 < x2 < x3 via non-negative
     (b-1)-bit gaps d1, d2, d3 killing 100% of S_3 6x and S_4 24x multiplicity!) + fixed d_reg parsing.
  4. EXP 2D — Best-Case Multiplicative Subgroup H = {x : x^M = 1} Factor Base on smooth-(p-1) E_7 curves:
     tests 4-relation density, bilinear F_p-rank of M_x/M_y, AND sparse-polynomial msolve F4 on
     <S4(x1,x2,x3,xR), x1^M - 1, x2^M - 1, x3^M - 1> (ZERO Boolean variables!).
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
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import flint
import numpy as np
import sympy as sp

from holy_grail_pgl3_lll_cubic_xedni import ec_add7
from wall_breaker_crack1_msolve_and_factor_bases import (
    MSOLVE_BIN,
    find_e7_prime_order,
    poly_to_msolve_str,
)


def run_msolve_clean(vars_list: list[str], polys_str: list[str], p: int, timeout_s: float = 20.0) -> dict:
    """Invoke msolve 0.11.0 with -v 2 and accurately parse F4 step degrees and max Macaulay dims."""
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
        status = 'no_sol' if out_txt.startswith('[-1]') else ('solved_0dim' if out_txt.startswith('[0,') else out_txt[:24])
    except subprocess.TimeoutExpired as exc:
        dt = time.perf_counter() - t0
        log = (exc.stdout.decode() if isinstance(exc.stdout, bytes) else (exc.stdout or '')) + \
              (exc.stderr.decode() if isinstance(exc.stderr, bytes) else (exc.stderr or ''))
        status = 'TIMEOUT'
    finally:
        for fp in (in_path, out_path):
            try: os.unlink(fp)
            except OSError: pass

    mats = [(int(r), int(c)) for r, c in re.findall(r'(\d+)\s+x\s+(\d+)', log)]
    # msolve -v 2 table lines look like: "   3       12          45 x 67   ..."
    degs = [int(m.group(1)) for m in re.finditer(r'^\s*(\d+)\s+\d+\s+\d+\s+\d+\s+x\s+\d+|^\s*(\d+)\s+\d+\s+x\s+\d+', log, flags=re.M) if m.group(1)]
    if not degs:
        # fallback: lines starting with spaces + small integer followed by spaces + integer and containing ' x '
        for line in log.splitlines():
            if ' x ' in line:
                toks = line.split()
                if toks and toks[0].isdigit() and int(toks[0]) < 100:
                    degs.append(int(toks[0]))
    max_mat = max(mats, key=lambda rc: rc[0] * rc[1]) if mats else (0, 0)
    d_reg = max(degs) if degs else 0
    return {
        'status': status, 'elapsed_s': round(dt, 4),
        'd_reg': d_reg, 'max_rows': max_mat[0], 'max_cols': max_mat[1],
    }


def count_4_rels_distinct(fb: list[tuple[int, int]], p: int) -> int:
    M = len(fb)
    pair_map: dict[tuple[int, int], list[tuple[int, int, int, int]]] = {}
    for i in range(M):
        Pi = fb[i]
        for j in range(i + 1, M):
            Pj = fb[j]
            Sp = ec_add7(Pi, Pj, p)
            Sm = ec_add7(Pi, (Pj[0], (-Pj[1]) % p), p)
            if Sp is not None:
                pair_map.setdefault(Sp, []).append((i, 1, j, 1))
                pair_map.setdefault((Sp[0], (-Sp[1]) % p), []).append((i, -1, j, -1))
            if Sm is not None:
                pair_map.setdefault(Sm, []).append((i, 1, j, -1))
                pair_map.setdefault((Sm[0], (-Sm[1]) % p), []).append((i, -1, j, 1))
    rels = set()
    seen_S = set()
    for S, lp in pair_map.items():
        nS = (S[0], (-S[1]) % p)
        if S in seen_S or nS not in pair_map:
            continue
        seen_S.add(S); seen_S.add(nS)
        for (i1, s1, j1, s2) in lp:
            for (i2, s3, j2, s4) in pair_map[nS]:
                if len({i1, j1, i2, j2}) < 4:
                    continue
                ps = sorted([(i1, s1), (j1, s2), (i2, s3), (j2, s4)])
                if ps[0][1] < 0:
                    ps = [(idx, -sg) for idx, sg in ps]
                rels.add(tuple(ps))
    return len(rels)


# ---------------------------------------------------------------------------
# EXP 2A: Audit `2_small_y` across 6 curves + GLV-3 orbit dedup + Picard y=v^2
# ---------------------------------------------------------------------------
def exp2a_small_y_and_picard_audit() -> list[dict]:
    print('=== EXP 2A: AUDIT `2_small_y` (+5.48 AT 14b) & PICARD y=v^2 COVER ACROSS 6 PRIMES ===', flush=True)
    starts = [800, 2000, 4000, 8460, 16400, 32800]
    out = []
    tot_sy, tot_pic, tot_rnd, tot_exp = 0, 0, 0, 0.0
    for st in starts:
        p, n, G = find_e7_prime_order(st)
        by_x = {}
        cur = None
        for _ in range(n - 1):
            cur = ec_add7(cur, G, p)
            x, y = cur
            if x not in by_x or y < by_x[x][1]:
                by_x[x] = (x, y)
        M = max(18, int(round(1.9 * (n ** (1.0 / 3.0)))))
        # Make M multiple of 3 for clean GLV-3 triplets in small_y
        M = (M // 3) * 3
        exp4 = 8.0 * math.comb(M, 4) / n

        # 1. small_y (note: ALWAYS consists of complete Z/3 GLV triplets {(x,y),(bx,y),(b^2 x,y)} -> 3x orbit variance!)
        fb_sy = sorted(by_x.values(), key=lambda P: P[1])[:M]
        # Verify triplet structure: count distinct y values
        n_dist_y = len({P[1] for P in fb_sy})

        # 2. Picard cover y = v^2 (smallest v >= 1 with y = v^2 mod p having a cube root x of y^2 - 7!)
        by_y = {}
        for P in by_x.values():
            by_y.setdefault(P[1], []).append(P)
        fb_pic = []
        seen_x = set()
        for v in range(1, p):
            yv = (v * v) % p
            yv_c = min(yv, p - yv)
            if yv_c in by_y:
                for P in by_y[yv_c]:
                    if P[0] not in seen_x and len(fb_pic) < M:
                        seen_x.add(P[0])
                        fb_pic.append(P)
            if len(fb_pic) >= M:
                break

        # 3. Random GLV-3-closed control (matched 3x orbit variance!)
        rng = random.Random(3000 + p)
        y_keys = list(by_y.keys())
        rng.shuffle(y_keys)
        fb_glv_rnd = []
        for yk in y_keys:
            for P in by_y[yk]:
                if len(fb_glv_rnd) < M:
                    fb_glv_rnd.append(P)
            if len(fb_glv_rnd) >= M:
                break

        r_sy = count_4_rels_distinct(fb_sy, p)
        r_pic = count_4_rels_distinct(fb_pic, p)
        r_rnd = count_4_rels_distinct(fb_glv_rnd, p)
        tot_sy += r_sy; tot_pic += r_pic; tot_rnd += r_rnd; tot_exp += exp4
        # Note: Z/3-closed FB has std = sqrt(3 * exp4) because non-invariant 4-rels come in orbits of 3!
        sd3 = math.sqrt(3.0 * exp4)
        row = {
            'p': p, 'n': n, 'M': M, 'distinct_y_in_small_y': n_dist_y,
            'exp4': round(exp4, 1),
            'small_y': r_sy, 'z_sy_glv3': round((r_sy - exp4) / sd3, 2),
            'picard_y_v2': r_pic, 'z_pic_glv3': round((r_pic - exp4) / sd3, 2),
            'rand_glv3_ctrl': r_rnd, 'z_rnd_glv3': round((r_rnd - exp4) / sd3, 2),
        }
        out.append(row)
        print(
            f"  p={p:5d} (M={M:2d}, dist_y={n_dist_y:2d}, exp={exp4:5.1f}): "
            f"small_y={r_sy:3d} (z3={row['z_sy_glv3']:+5.2f}) | picard_v2={r_pic:3d} (z3={row['z_pic_glv3']:+5.2f}) | "
            f"rand_glv3={r_rnd:3d} (z3={row['z_rnd_glv3']:+5.2f})",
            flush=True,
        )
    sd_agg = math.sqrt(3.0 * tot_exp)
    print(
        f"  AGGREGATE (6 curves, exp={tot_exp:.1f}): small_y={tot_sy} (z3={(tot_sy-tot_exp)/sd_agg:+.2f}) | "
        f"picard_v2={tot_pic} (z3={(tot_pic-tot_exp)/sd_agg:+.2f}) | rand_glv3={tot_rnd} (z3={(tot_rnd-tot_exp)/sd_agg:+.2f})",
        flush=True,
    )
    return out


# ---------------------------------------------------------------------------
# EXP 2B: Complete Multiplicative Mellin Spectrum over F_n^* (10b, 14b, 18b)
# ---------------------------------------------------------------------------
def exp2b_multiplicative_mellin_spectrum() -> list[dict]:
    print('\n=== EXP 2B: COMPLETE MULTIPLICATIVE MELLIN SPECTRUM OVER F_n^* (10b, 14b, 18b) ===', flush=True)
    # Use our exact canonical prime-order secp256k1-like ladder: 10b (p=823, n=829), 14b (p=8467, n=8563), 18b (p=131371, n=131893)
    starts = [820, 8460, 131360]
    out = []
    for st in starts:
        p, n, G = find_e7_prime_order(st)
        # Find primitive root g_n of F_n^*!
        gn = int(sp.primitive_root(n))
        # Build lookup of x(kG), y(kG) for k = 1..n-1
        xs = np.empty(n, dtype=np.int64)
        ys = np.empty(n, dtype=np.int64)
        xs[0] = ys[0] = 0
        cur = None
        for k in range(1, n):
            cur = ec_add7(cur, G, p)
            xs[k], ys[k] = cur[0], cur[1]

        # Precompute Legendre symbol mod p for 0..p-1
        leg = np.full(p, -1, dtype=np.float64)
        leg[0] = 0.0
        # squares mod p
        sq = (np.arange(1, (p + 1) // 2, dtype=np.int64) ** 2) % p
        leg[sq] = 1.0

        # Reorder k = g_n^j mod n for j = 0..n-2 so the multiplicative Mellin transform IS an exact FFT of length (n-1)!
        ord_k = np.empty(n - 1, dtype=np.int64)
        v = 1
        for j in range(n - 1):
            ord_k[j] = v
            v = (v * gn) % n

        chi_x_seq = leg[xs[ord_k]]
        chi_y_seq = leg[ys[ord_k]]
        sgn_y_seq = np.where(ys[ord_k] < (p // 2), 1.0, -1.0)

        # Compute exact multiplicative Mellin transform via FFT of length (n-1) (ignoring trivial char j=0)!
        rec = {'p': p, 'n': n, 'n_mod_4': n % 4, 'n_mod_3': n % 3, 'gn': gn}
        for label, seq in [('chi_p(x)', chi_x_seq), ('chi_p(y)', chi_y_seq), ('sgn(y)', sgn_y_seq)]:
            F = np.fft.fft(seq)
            # Exclude trivial character index 0; normalize power P(r) = |F[r]|^2 / (n - 1)
            # Note: since chi_x(-P) = chi_x(P) and (-1) = g_n^((n-1)/2), for EVEN functions F[odd] == 0 identically,
            # and for ODD functions F[even] == 0 identically!! Restrict strictly to the NONZERO parity half!
            pow_all = (np.abs(F) ** 2) / (n - 1)
            even_energy = float(np.mean(pow_all[2::2]))
            odd_energy = float(np.mean(pow_all[1::2]))
            if odd_energy < 1e-9:
                # Strictly EVEN function (chi_p(x)): only even multiplicative characters (eta(-1) = +1) are nonzero!
                # Each nonzero char has expected |F|^2 / (n-1) = 2.0 (since half the modes carry 100% of Parseval energy)!
                nz = pow_all[2::2] / 2.0
                parity = 'even_chars_only'
            elif even_energy < 1e-9:
                # Strictly ODD function (chi_p(y), sgn(y)): only odd multiplicative characters (eta(-1) = -1) are nonzero!
                nz = pow_all[1::2] / 2.0
                parity = 'odd_chars_only'
            else:
                nz = pow_all[1:]
                parity = 'all_chars'

            # Also extract EXACT Legendre character eta_2 (index (n-1)//2) and cubic char eta_3 (index (n-1)//3 if 3|(n-1))!
            idx_leg = (n - 1) // 2
            z_leg = float(np.real(F[idx_leg]) / math.sqrt(n - 1))
            z_cub = float(np.abs(F[(n - 1) // 3]) / math.sqrt(n - 1)) if (n - 1) % 3 == 0 else None

            m2 = float(np.mean(nz))
            m4 = float(np.mean(nz ** 2))
            m6 = float(np.mean(nz ** 3))
            mx = float(np.max(nz))
            # Expected max of m = len(nz) i.i.d. Exp(1) random variables (complex Gaussian) is ~ ln(m) + 0.577!
            exp_mx = math.log(len(nz)) + 0.5772
            rec[label] = {
                'parity': parity, 'n_nz_chars': int(len(nz)),
                'M2': round(m2, 3), 'M4': round(m4, 3), 'M6': round(m6, 3),
                'max_norm': round(mx, 2), 'exp_CG_max': round(exp_mx, 2),
                'z_Legendre_chi_n': round(z_leg, 3),
                'z_cubic_chi_n3': round(z_cub, 3) if z_cub is not None else None,
            }
            print(
                f"  {p:6d} (n={n:6d}, n%4={n%4}) {label:9s} [{parity:15s}]: "
                f"M2,M4,M6=({m2:.2f},{m4:.2f},{m6:.2f}) [CG=1,2,6 | SU2=1,2,5] | "
                f"max={mx:5.2f} (CG {exp_mx:4.2f}) | z(chi_n)={z_leg:+6.3f} z(chi3)={z_cub}",
                flush=True,
            )
        out.append(rec)
    return out


# ---------------------------------------------------------------------------
# EXP 2C: Full-Symmetry-Broken Gap-Encoded L(4O) & L(5O) msolve F4
# ---------------------------------------------------------------------------
def exp2c_gap_encoded_f4() -> list[dict]:
    print('\n=== EXP 2C: FULL-SYMMETRY-BROKEN GAP-ENCODED L(4O) & L(5O) msolve F4 (p=8467) ===', flush=True)
    p, n, G = find_e7_prime_order(8460)
    by_x = {}
    cur = None
    for _ in range(n - 1):
        cur = ec_add7(cur, G, p)
        by_x.setdefault(cur[0], []).append(cur)

    res = []
    # L(4O) with x1 = x0 + d1, x2 = x1 + 1 + d2, x3 = x2 + 1 + d3, d_i in [0, 2^bg) -> ZERO S_3 multiplicity!
    for bg in [1, 2, 3, 4]:
        lim = 1 << bg
        rng = random.Random(4200 + bg)
        # Find x0, P1, P2, P3 with gaps d1, d2, d3 in [0, 2^bg)
        chosen = None
        for x0 in range(1, 300):
            cands = [x for x in range(x0, x0 + 3 * lim + 2) if x in by_x]
            for a in cands:
                d1 = a - x0
                if d1 >= lim: continue
                for b_x in cands:
                    d2 = b_x - a - 1
                    if not (0 <= d2 < lim): continue
                    for c_x in cands:
                        d3 = c_x - b_x - 1
                        if not (0 <= d3 < lim): continue
                        P1, P2, P3 = by_x[a][0], by_x[b_x][0], by_x[c_x][0]
                        R = ec_add7(ec_add7(P1, P2, p), P3, p)
                        if R is not None and R[0] not in (a, b_x, c_x):
                            chosen = (x0, P1, P2, P3, R, (d1, d2, d3))
                            break
                    if chosen: break
                if chosen: break
            if chosen: break
        assert chosen is not None
        x0, P1, P2, P3, R, ds = chosen
        xR = R[0]
        b_syms = [[sp.Symbol(f'd{i}_{j}') for j in range(bg)] for i in range(1, 4)]
        u1, t0, w, p12, e3 = sp.symbols('u1 t0 w p12 e3')
        all_syms = [u1, t0, w, p12, e3] + [s for row in b_syms for s in row]

        d1s = sum((1 << j) * b_syms[0][j] for j in range(bg))
        d2s = sum((1 << j) * b_syms[1][j] for j in range(bg))
        d3s = sum((1 << j) * b_syms[2][j] for j in range(bg))
        x1 = x0 + d1s
        x2 = x1 + 1 + d2s
        x3 = x2 + 1 + d3s
        e1 = x1 + x2 + x3
        e2 = p12 + (x1 + x2) * x3
        eqs = [
            p12 - x1 * x2,
            e3 - p12 * x3,
            w - u1 * u1,
            t0 - (e2 + xR * e1 - w),
            t0 * u1 + e3 + xR * e2,
            t0 * t0 - 28 * (2 * u1 + e1 + xR) - 4 * xR * e3,
        ] + [s * s - s for row in b_syms for s in row]
        polys = [poly_to_msolve_str(eq, all_syms, p) for eq in eqs]
        info = run_msolve_clean([str(s) for s in all_syms], polys, p, timeout_s=20.0)
        row = {'model': 'L4O_gap_symbroken', 'bg': bg, 'n_bool': 3 * bg, 'n_vars': len(all_syms), 'gaps': list(ds), **info}
        res.append(row)
        print(
            f"  Gap-L(4O) bg={bg} (3bg={3*bg:2d} bool, {len(all_syms):2d} vars, gaps={ds}): "
            f"{info['status']} d_reg={info['d_reg']} mat={info['max_rows']}x{info['max_cols']} ({info['elapsed_s']}s)",
            flush=True,
        )

    # Gap-encoded L(5O) (r=4): d1, d2, d3, d4 in [0, 2^bg) -> ZERO S_4 (24x) multiplicity!
    for bg in [1, 2, 3]:
        lim = 1 << bg
        chosen = None
        for x0 in range(1, 300):
            cands = [x for x in range(x0, x0 + 4 * lim + 4) if x in by_x]
            for a in cands:
                d1 = a - x0
                if d1 >= lim: continue
                for b_x in cands:
                    d2 = b_x - a - 1
                    if not (0 <= d2 < lim): continue
                    for c_x in cands:
                        d3 = c_x - b_x - 1
                        if not (0 <= d3 < lim): continue
                        for e_x in cands:
                            d4 = e_x - c_x - 1
                            if not (0 <= d4 < lim): continue
                            P1, P2, P3, P4 = by_x[a][0], by_x[b_x][0], by_x[c_x][0], by_x[e_x][0]
                            R = ec_add7(ec_add7(P1, P2, p), ec_add7(P3, P4, p), p)
                            if R is not None and R[0] not in (a, b_x, c_x, e_x):
                                chosen = (x0, P1, P2, P3, P4, R, (d1, d2, d3, d4))
                                break
                        if chosen: break
                    if chosen: break
                if chosen: break
            if chosen: break
        assert chosen is not None
        x0, P1, P2, P3, P4, R, ds = chosen
        xR, yR = R
        b_syms = [[sp.Symbol(f'd{i}_{j}') for j in range(bg)] for i in range(1, 5)]
        u, v1, v2, p12, p34 = sp.symbols('u v1 v2 p12 p34')
        all_syms = [u, v1, v2, p12, p34] + [s for row in b_syms for s in row]

        d1s = sum((1 << j) * b_syms[0][j] for j in range(bg))
        d2s = sum((1 << j) * b_syms[1][j] for j in range(bg))
        d3s = sum((1 << j) * b_syms[2][j] for j in range(bg))
        d4s = sum((1 << j) * b_syms[3][j] for j in range(bg))
        x1 = x0 + d1s
        x2 = x1 + 1 + d2s
        x3 = x2 + 1 + d3s
        x4 = x3 + 1 + d4s
        e1 = x1 + x2 + x3 + x4
        e2 = p12 + p34 + (x1 + x2) * (x3 + x4)
        e3 = p12 * (x3 + x4) + p34 * (x1 + x2)
        e4 = p12 * p34
        v0 = -(xR + u) * yR - v2 * (xR * xR % p) - v1 * xR
        eqs = [
            p12 - x1 * x2,
            p34 - x3 * x4,
            (2 * u - v2 * v2) + (e1 + xR),
            (u * u - 2 * v1 * v2) - (e2 + xR * e1),
            (7 - v1 * v1 - 2 * v0 * v2) + (e3 + xR * e2),
            (14 * u - 2 * v0 * v1) - (e4 + xR * e3),
            (7 * u * u - v0 * v0) + xR * e4,
        ] + [s * s - s for row in b_syms for s in row]
        polys = [poly_to_msolve_str(eq, all_syms, p) for eq in eqs]
        info = run_msolve_clean([str(s) for s in all_syms], polys, p, timeout_s=20.0)
        row = {'model': 'L5O_gap_symbroken', 'bg': bg, 'n_bool': 4 * bg, 'n_vars': len(all_syms), 'gaps': list(ds), **info}
        res.append(row)
        print(
            f"  Gap-L(5O) bg={bg} (4bg={4*bg:2d} bool, {len(all_syms):2d} vars, gaps={ds}): "
            f"{info['status']} d_reg={info['d_reg']} mat={info['max_rows']}x{info['max_cols']} ({info['elapsed_s']}s)",
            flush=True,
        )
    return res


# ---------------------------------------------------------------------------
# EXP 2D: Best-Case Multiplicative Subgroup H = {x : x^M = 1} on Smooth-(p-1) E_7
# ---------------------------------------------------------------------------
def exp2d_multiplicative_subgroup_factor_base() -> dict:
    print('\n=== EXP 2D: BEST-CASE MULTIPLICATIVE SUBGROUP H = {x : x^M = 1} FACTOR BASE & SPARSE F4 ===', flush=True)
    # Find prime-order E_7 curve around 14b where p-1 has a divisor M in [55, 95] (so |H cap x(E)| ~ 35..48!)
    found = None
    p = int(sp.nextprime(8000))
    while found is None:
        if p % 12 == 7 and pow(7, (p - 1) // 2, p) == p - 1:
            divs = [d for d in sp.divisors(p - 1) if 60 <= d <= 100 and d % 3 != 0]
            if divs:
                cnt = 1
                for x in range(p):
                    rhs = (x * x * x + 7) % p
                    if rhs == 0: cnt += 1
                    elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
                if sp.isprime(cnt):
                    G = next((x, pow((x**3 + 7) % p, (p + 1) // 4, p)) for x in range(1, p) if pow((x**3 + 7) % p, (p - 1) // 2, p) == 1)
                    found = (p, cnt, G, divs[0])
                    break
        p = int(sp.nextprime(p))
    p, n, G, M_sub = found
    g = int(sp.primitive_root(p))
    zeta = pow(g, (p - 1) // M_sub, p)
    assert pow(zeta, M_sub, p) == 1 and pow(zeta, M_sub // 2, p) != 1

    by_x = {}
    cur = None
    for _ in range(n - 1):
        cur = ec_add7(cur, G, p)
        if cur[0] not in by_x or cur[1] < by_x[cur[0]][1]:
            by_x[cur[0]] = cur
    H_elems = [pow(zeta, j, p) for j in range(M_sub)]
    fb_H = [by_x[x] for x in H_elems if x in by_x]
    M_fb = len(fb_H)
    exp4 = 8.0 * math.comb(M_fb, 4) / n
    rels_H = count_4_rels_distinct(fb_H, p)

    # Bilinear rank of M_x on H!
    Mx = [[0] * M_fb for _ in range(M_fb)]
    for i in range(M_fb):
        P2 = ec_add7(fb_H[i], fb_H[i], p)
        Mx[i][i] = P2[0] if P2 else 0
        for j in range(i + 1, M_fb):
            Sp = ec_add7(fb_H[i], fb_H[j], p)
            Mx[i][j] = Mx[j][i] = Sp[0] if Sp else 0
    rk_Mx = int(flint.nmod_mat(Mx, p).rank())
    print(
        f"  Smooth-(p-1) E_7: p={p}, n={n}, |H|={M_sub} (|H| | p-1), |F_H|={M_fb}: "
        f"rels4={rels_H} (exp {exp4:.1f}, z={(rels_H-exp4)/math.sqrt(exp4):+.2f}) | rk(Mx)={rk_Mx}/{M_fb}",
        flush=True,
    )

    # Sparse polynomial msolve F4 on <L(4O), x1^d - 1, x2^d - 1, x3^d - 1> (ZERO Boolean variables!)
    # Sweep exact subgroup orders d | (p-1) for small d = 6, 8, 12, 16, 20 to measure F4 degree scaling!
    f4_H = []
    # Find small divisors of p-1 (pick any p ~ 8000 with 4, 6, 8, 10, 12 dividing p-1)
    p_s = 8467
    # Check divisors of 8466 = 2 * 3 * 17 * 83 -> 6, 17, 34; better pick p with 2*3*4*5? No, p=7 mod 12 => p-1 = 6 mod 12 (not div by 4!).
    # So pick p = 7 mod 12 with 6, 10, 14, 18, 22 or 3*5=15, 3*7=21 dividing p-1!
    # Check our p above!
    small_divs = [d for d in sp.divisors(p - 1) if 5 <= d <= 25]
    for d in small_divs[:4]:
        zd = pow(g, (p - 1) // d, p)
        Hd = [pow(zd, j, p) for j in range(d)]
        pts_d = [by_x[x] for x in Hd if x in by_x]
        if len(pts_d) < 3:
            continue
        P1, P2, P3 = pts_d[0], pts_d[1], pts_d[2]
        R = ec_add7(ec_add7(P1, P2, p), P3, p)
        if R is None:
            continue
        xR = R[0]
        x1, x2, x3, u1, t0 = sp.symbols('x1 x2 x3 u1 t0')
        all_syms = [u1, t0, x1, x2, x3]
        e1 = x1 + x2 + x3
        e2 = x1 * x2 + x1 * x3 + x2 * x3
        e3 = x1 * x2 * x3
        eqs = [
            t0 - (e2 + xR * e1 - u1 * u1),
            t0 * u1 + e3 + xR * e2,
            t0 * t0 - 28 * (2 * u1 + e1 + xR) - 4 * xR * e3,
            x1**d - 1,
            x2**d - 1,
            x3**d - 1,
        ]
        polys = [poly_to_msolve_str(eq, all_syms, p) for eq in eqs]
        info = run_msolve_clean([str(s) for s in all_syms], polys, p, timeout_s=15.0)
        f4_H.append({'subgroup_M': int(d), 'pts_in_H': len(pts_d), **info})
        print(
            f"  Sparse-Subgroup F4 (x_i^{d}=1, ZERO bool vars!): "
            f"{info['status']} d_reg={info['d_reg']} mat={info['max_rows']}x{info['max_cols']} ({info['elapsed_s']}s)",
            flush=True,
        )
    return {
        'p': p, 'n': n, 'M_sub': int(M_sub), 'M_fb': M_fb,
        'rels_4': rels_H, 'exp_4': round(exp4, 1), 'rk_Mx': f'{rk_Mx}/{M_fb}',
        'sparse_subgroup_f4': f4_H,
    }


def main():
    t0 = time.perf_counter()
    r2a = exp2a_small_y_and_picard_audit()
    r2b = exp2b_multiplicative_mellin_spectrum()
    r2c = exp2c_gap_encoded_f4()
    r2d = exp2d_multiplicative_subgroup_factor_base()
    out = ROOT / 'wall_breaker_crack1_wave2_results.json'
    out.write_text(json.dumps({
        'exp2a_small_y_picard': r2a,
        'exp2b_mellin_spectrum': r2b,
        'exp2c_gap_encoded_f4': r2c,
        'exp2d_subgroup_f4': r2d,
        'elapsed_sec': round(time.perf_counter() - t0, 2),
    }, indent=2))
    print(f'\nSaved {out} ({time.perf_counter()-t0:.1f}s)', flush=True)


if __name__ == '__main__':
    main()
