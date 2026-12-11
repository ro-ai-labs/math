#!/usr/bin/env python3
"""Novel Probe #4: Exact msolve F4 Groebner-Basis Regularity Scaling on Prime-Field ECDLP Circuits.

Builds a strictly quadratic (deg <= 2) expanded polynomial encoding of R = sum_{i=0}^{B-1} b_i Q_i
on prime-field y^2 = x^3 + 7 (using offset accumulator S_0 = c_0 G so affine addition never hits O,
with endpoint linearization at i = 0 and i = B - 1 to minimize variable count to 4*B - 8).

Compares head-to-head using native C msolve 0.11.0 (F4 Groebner basis, 4 threads):
  1. 1D Binary Ladder: Q_i = 2^i G (i = 0..B-1) for B = 3..9 bits.
  2. 2D GLV Split Ladder: Q_0..Q_{B/2-1} = 2^j G, Q_{B/2}..Q_{B-1} = 2^j psi(G) (exploiting
     secp256k1 CM endomorphism psi(x,y) = (beta*x, y)) for B = 4, 6, 8 bits.
  3. Low-Hamming-Weight Constrained Circuit: adding linear hyperplane sum(b_i) - 2 = 0 (w = 2)
     to measure whether sparse-key constraints collapse F4 degree-of-regularity d_reg.

Extracts exact verified blind bit recovery, max F4 step degree d_reg, max Macaulay matrix size,
and wall time, fitting empirical exponential scaling of F4 on prime-field ECDLP circuits.
"""

from __future__ import annotations

import ast
import json
import math
import random
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import sympy as sp

from toy_ecdlp_benchmark import get_curve_suite
from bridge2_xedni_rank_suppression import gw_add_mod, gw_mul_mod, gw_neg_mod

MSOLVE_BIN = ROOT / '.mamba_solvers' / 'bin' / 'msolve'


def ec_add7(P, Q, p: int):
    return gw_add_mod(P, Q, 0, 0, 0, 0, p)


def ec_mul7(P, k: int, p: int):
    return gw_mul_mod(P, k, 0, 0, 0, 0, p)


def ec_neg7(P, p: int):
    return gw_neg_mod(P, 0, 0, p)


def build_expanded_quadratic_ecdlp_system(
    p: int,
    Q_list: list[tuple[int, int]],
    S0: tuple[int, int],
    S_end: tuple[int, int],
    hamming_w: int | None = None,
) -> tuple[list[str], list[str]]:
    """Build exact expanded quadratic polynomial system over F_p for:
       S_end = S0 + sum_{i=0}^{B-1} b_i * Q_list[i],  b_i in {0, 1}.
    Eliminates step 0 (S_1 linear in b_0) and step B-1 (S_{B-1} linear in b_{B-1}).
    """
    B = len(Q_list)
    assert B >= 3
    P1_if1 = ec_add7(S0, Q_list[0], p)
    dx0 = (P1_if1[0] - S0[0]) % p
    dy0 = (P1_if1[1] - S0[1]) % p

    Pm1_if1 = ec_add7(S_end, ec_neg7(Q_list[B - 1], p), p)
    dxm = (Pm1_if1[0] - S_end[0]) % p
    dym = (Pm1_if1[1] - S_end[1]) % p

    var_names = [f'b{i}' for i in range(B)]
    for i in range(1, B - 1):
        var_names.append(f'l{i}')
    for k in range(2, B - 1):
        var_names.append(f'x{k}')
        var_names.append(f'y{k}')

    syms = {nm: sp.Symbol(nm) for nm in var_names}
    sym_list = [syms[nm] for nm in var_names]

    def x_expr(k: int):
        if k == 1:
            return S0[0] + dx0 * syms['b0']
        if k == B - 1:
            return S_end[0] + dxm * syms[f'b{B - 1}']
        return syms[f'x{k}']

    def y_expr(k: int):
        if k == 1:
            return S0[1] + dy0 * syms['b0']
        if k == B - 1:
            return S_end[1] + dym * syms[f'b{B - 1}']
        return syms[f'y{k}']

    raw_exprs = []
    for i in range(B):
        bi = syms[f'b{i}']
        raw_exprs.append(bi ** 2 - bi)
    if hamming_w is not None:
        raw_exprs.append(sum(syms[f'b{i}'] for i in range(B)) - hamming_w)

    for i in range(1, B - 1):
        qx, qy = Q_list[i]
        xi, yi = x_expr(i), y_expr(i)
        xip1, yip1 = x_expr(i + 1), y_expr(i + 1)
        bi = syms[f'b{i}']
        li = syms[f'l{i}']
        raw_exprs.append(li - bi * li)
        raw_exprs.append(li * (xi - qx) - bi * (yi - qy))
        raw_exprs.append(xip1 - xi - li ** 2 + bi * (2 * xi + qx))
        raw_exprs.append(yip1 - yi + 2 * bi * yi - li * (xi - xip1))

    polys = []
    for e in raw_exprs:
        poly_mod = sp.Poly(e, *sym_list, modulus=p)
        polys.append(str(poly_mod.as_expr()).replace('**', '^'))
    return var_names, polys


def parse_msolve_bits(out_txt: str, B: int, p: int) -> tuple[int | None, list[int] | None]:
    """Parse msolve F_p rational parametrization output to extract (degree, [b0..b_{B-1}])."""
    s = out_txt.strip()
    if not s or s.startswith('[-1]'):
        return None, None
    try:
        data = ast.literal_eval(s.rstrip(':'))
        # Format: [0, [char, nvars, deg, var_list, lin_form, [1, [elim_poly, deriv_poly, param_list]]]]
        if not (isinstance(data, list) and len(data) >= 2 and isinstance(data[1], list)):
            return None, None
        info = data[1]
        deg = int(info[2])
        if deg != 1:
            return deg, None
        param_block = info[5][1]
        elim_coeffs = param_block[0][1]  # [c0, c1] -> c0 + c1*t = 0
        deriv_coeffs = param_block[1][1]  # [d0]
        deriv_val = deriv_coeffs[0] % p
        t_val = (-elim_coeffs[0] * pow(elim_coeffs[1], -1, p)) % p
        param_list = param_block[2]
        # In msolve char p, each entry param_list[j] = [[deg_j, coeffs_j]] gives
        #   deriv(t) * v_j + poly_j(t) = 0  =>  v_j = -poly_j(t) / deriv(t) mod p!
        # (Wait: for constant poly [0, [c]] -> v_j = -c / deriv_val mod p; for [-1, [0]] -> 0!)
        rec_bits = []
        inv_der = pow(deriv_val, -1, p)
        for j in range(B):
            deg_j, coeffs_j = param_list[j][0]
            if deg_j < 0:
                val = 0
            else:
                pv = 0
                tp = 1
                for cj in coeffs_j:
                    pv = (pv + cj * tp) % p
                    tp = (tp * t_val) % p
                val = (-pv * inv_der) % p
            rec_bits.append(val)
        return deg, rec_bits
    except Exception:
        return None, None


def run_msolve(var_names: list[str], p: int, polys: list[str], B: int, timeout_sec: float = 20.0, threads: int = 4) -> dict:
    with tempfile.TemporaryDirectory(prefix='msolve_ecdlp_') as td:
        in_p = Path(td) / 'in.ms'
        out_p = Path(td) / 'out.ms'
        in_p.write_text(', '.join(var_names) + '\n' + str(p) + '\n' + ',\n'.join(polys) + '\n')

        t0 = time.perf_counter()
        try:
            proc = subprocess.run(
                [str(MSOLVE_BIN), '-v', '2', '-t', str(threads), '-f', str(in_p), '-o', str(out_p)],
                capture_output=True, text=True, timeout=timeout_sec,
            )
            dt = time.perf_counter() - t0
            timed_out = False
            log = proc.stdout + '\n' + proc.stderr
            out_txt = out_p.read_text() if out_p.exists() else ''
        except subprocess.TimeoutExpired as exc:
            dt = time.perf_counter() - t0
            timed_out = True
            proc = None
            out_b = exc.stdout if isinstance(exc.stdout, (bytes, bytearray)) else (exc.stdout or '').encode()
            err_b = exc.stderr if isinstance(exc.stderr, (bytes, bytearray)) else (exc.stderr or '').encode()
            log = out_b.decode('utf-8', 'ignore') + '\n' + err_b.decode('utf-8', 'ignore')
            out_txt = ''

    max_deg = 0
    max_rows = 0
    max_cols = 0
    f4_rounds = 0
    for line in log.splitlines():
        m = re.match(r'^\s*(\d+)\s+\d+\s+\d+\s+(\d+)\s*x\s*(\d+)', line)
        if m:
            deg, r, c = int(m.group(1)), int(m.group(2)), int(m.group(3))
            f4_rounds += 1
            if deg > max_deg:
                max_deg = deg
            if r * c > max_rows * max_cols:
                max_rows, max_cols = r, c

    deg_sol, rec_bits = parse_msolve_bits(out_txt, B, p) if not timed_out else (None, None)
    return {
        'B': B, 'vars': len(var_names), 'eqs': len(polys),
        'timed_out': timed_out,
        'sol_deg': deg_sol, 'rec_bits': rec_bits,
        'elapsed_sec': round(dt, 4),
        'f4_rounds': f4_rounds, 'max_f4_deg': max_deg,
        'max_mac_rows': max_rows, 'max_mac_cols': max_cols,
    }


def main():
    print('=== NOVEL PROBE 4: msolve F4 GROEBNER REGULARITY SCALING (BINARY vs GLV-2D vs SPARSE) ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    cv = suite['b14_p8467_secp']
    p, n, G = cv['p'], cv['n'], tuple(cv['G'])
    g_prim = sp.ntheory.residue_ntheory.primitive_root(p)
    beta = pow(g_prim, (p - 1) // 3, p)
    psi_G = ((beta * G[0]) % p, G[1])
    S0 = ec_mul7(G, 4123, p)
    print(f'  Curve: p={p}, n={n}, G={G}, beta={beta}, psi(G)={psi_G}', flush=True)

    results = {'binary_1D': [], 'glv_2D': [], 'hamming_w2': []}

    # 4A: 1D Binary Ladder B = 3..9
    print('\n--- 4A: 1D Binary Ladder (Q_i = 2^i G) ---', flush=True)
    for B in [3, 4, 5, 6, 7, 8, 9]:
        rng = random.Random(100 + B)
        bits = [rng.randrange(2) for _ in range(B)]
        if sum(bits) == 0:
            bits[0] = 1
        Q_list = [ec_mul7(G, 1 << i, p) for i in range(B)]
        S_end = S0
        for bi, Qi in zip(bits, Q_list):
            if bi:
                S_end = ec_add7(S_end, Qi, p)
        vnames, polys = build_expanded_quadratic_ecdlp_system(p, Q_list, S0, S_end, hamming_w=None)
        r = run_msolve(vnames, p, polys, B, timeout_sec=20.0, threads=4)
        r['blind_recovery_ok'] = (r['rec_bits'] == bits)
        del r['rec_bits']
        results['binary_1D'].append(r)
        print(
            f"  1D Binary B={B}: vars={r['vars']:2d}, eqs={r['eqs']:2d} | ok={str(r['blind_recovery_ok']):5s} "
            f"(to={r['timed_out']}) | d_reg={r['max_f4_deg']:2d} | max_mac={r['max_mac_rows']:6d}x{r['max_mac_cols']:6d} | t={r['elapsed_sec']:.4f}s",
            flush=True,
        )
        if r['timed_out']:
            break

    # 4B: 2D GLV Split Ladder B = 4, 6, 8
    print('\n--- 4B: 2D GLV Split Ladder (Q_j = 2^j G and 2^j psi(G)) ---', flush=True)
    for B in [4, 6, 8]:
        half = B // 2
        rng = random.Random(200 + B)
        bits = [rng.randrange(2) for _ in range(B)]
        if sum(bits) == 0:
            bits[0] = 1
        Q_list = [ec_mul7(G, 1 << j, p) for j in range(half)] + [ec_mul7(psi_G, 1 << j, p) for j in range(half)]
        S_end = S0
        for bi, Qi in zip(bits, Q_list):
            if bi:
                S_end = ec_add7(S_end, Qi, p)
        vnames, polys = build_expanded_quadratic_ecdlp_system(p, Q_list, S0, S_end, hamming_w=None)
        r = run_msolve(vnames, p, polys, B, timeout_sec=20.0, threads=4)
        r['blind_recovery_ok'] = (r['rec_bits'] == bits)
        del r['rec_bits']
        results['glv_2D'].append(r)
        print(
            f"  2D GLV    B={B}: vars={r['vars']:2d}, eqs={r['eqs']:2d} | ok={str(r['blind_recovery_ok']):5s} "
            f"(to={r['timed_out']}) | d_reg={r['max_f4_deg']:2d} | max_mac={r['max_mac_rows']:6d}x{r['max_mac_cols']:6d} | t={r['elapsed_sec']:.4f}s",
            flush=True,
        )
        if r['timed_out']:
            break

    # 4C: Hamming-Weight w = 2 Constrained Binary Ladder B = 4..9
    print('\n--- 4C: Hamming-Weight w=2 Constrained Binary Ladder (sum b_i = 2) ---', flush=True)
    for B in [4, 5, 6, 7, 8, 9]:
        rng = random.Random(300 + B)
        pos = sorted(rng.sample(range(B), 2))
        bits = [1 if i in pos else 0 for i in range(B)]
        Q_list = [ec_mul7(G, 1 << i, p) for i in range(B)]
        S_end = S0
        for bi, Qi in zip(bits, Q_list):
            if bi:
                S_end = ec_add7(S_end, Qi, p)
        vnames, polys = build_expanded_quadratic_ecdlp_system(p, Q_list, S0, S_end, hamming_w=2)
        r = run_msolve(vnames, p, polys, B, timeout_sec=20.0, threads=4)
        r['blind_recovery_ok'] = (r['rec_bits'] == bits)
        del r['rec_bits']
        results['hamming_w2'].append(r)
        print(
            f"  Sparse w2 B={B}: vars={r['vars']:2d}, eqs={r['eqs']:2d} | ok={str(r['blind_recovery_ok']):5s} "
            f"(to={r['timed_out']}) | d_reg={r['max_f4_deg']:2d} | max_mac={r['max_mac_rows']:6d}x{r['max_mac_cols']:6d} | t={r['elapsed_sec']:.4f}s",
            flush=True,
        )
        if r['timed_out']:
            break

    out = ROOT / 'novel_probe4_msolve_results.json'
    out.write_text(json.dumps(results, indent=2))
    print(f'\nSaved {out}', flush=True)


if __name__ == '__main__':
    main()
