#!/usr/bin/env python3
"""P1: Native Shoup NTL BKZ/LLL Empirical HNP Calibration & Crossover Table.

Measures exact (beta, m) -> centered gap bits g (where |e_i| <= n / 2^g, corresponding
to g+1 raw top bits) vs Gaussian Heuristic g_GH = log2(n)/(m+1) across:
  - 40b secp-matched curve n = 1099509876919 (m in [2, 4, 8, 16, 32, 64], beta in [0, 10, 20, 30])
  - 256b secp256k1 group order n (m in [2, 8, 16, 32, 64], LLL vs BKZ)
"""

from __future__ import annotations

import ctypes
import json
import math
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LIB_BKZ = ctypes.CDLL(str(ROOT / 'libntl_bkz.so'))
LIB_BKZ.solve_hnp_ntl_c.argtypes = [
    ctypes.c_char_p, ctypes.c_int,
    ctypes.POINTER(ctypes.c_char_p), ctypes.POINTER(ctypes.c_char_p),
    ctypes.c_char_p, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_char_p, ctypes.c_int,
]
LIB_BKZ.solve_hnp_ntl_c.restype = ctypes.c_double

SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
TOY40_N = 1099509876919


def run_hnp_trial(n: int, m: int, g_bits: float, beta: int, seed: int, prune: int = 12, use_rr: int = 1) -> tuple[bool, float, float]:
    rng = random.Random(seed)
    sk = rng.randrange(1, n)
    # Fractional bit bound W = floor(n / 2^g_bits), centered error |e_i| <= W
    W = max(1, int(n / (2.0 ** g_bits)))
    a_l = [rng.randrange(1, n) for _ in range(m)]
    b_l = [(a * sk + rng.randint(-W, W)) % n for a in a_l]
    a_arr = (ctypes.c_char_p * m)(*[str(x).encode() for x in a_l])
    b_arr = (ctypes.c_char_p * m)(*[str(x).encode() for x in b_l])
    out = ctypes.create_string_buffer(256)
    t0 = time.perf_counter()
    lr = LIB_BKZ.solve_hnp_ntl_c(str(n).encode(), m, a_arr, b_arr, str(W).encode(), beta, prune, use_rr, out, 256)
    dt = time.perf_counter() - t0
    ok = (out.value.decode() == str(sk))
    return ok, dt, lr


def measure_40b_table() -> list[dict]:
    print('=== P1A: 40-BIT (n = 1099509876919) BKZ/LLL CROSSOVER TABLE ===', flush=True)
    n_bits = math.log2(TOY40_N)
    configs = [
        (2,  [0]),
        (4,  [0, 10]),
        (8,  [0, 10]),
        (16, [0, 10, 20]),
        (32, [0, 10, 20, 30]),
        (64, [0, 10, 20]),
    ]
    rows = []
    for m, betas in configs:
        g_gh = n_bits / (m + 1)
        g_it = n_bits / m
        # Sweep g from max(1.0, floor(g_gh)-0.5) upwards in 0.5-bit steps until >= 3/4 blinded trials solve
        for beta in betas:
            g_start = max(0.5, math.floor(max(g_gh, g_it - 0.5) * 2.0) / 2.0 - 0.5)
            g_cur = g_start
            g_found = None
            mean_dt = 0.0
            trials_log = []
            while g_cur <= max(g_gh, g_it) + 6.0:
                hits = 0
                dts = []
                for t in range(4):
                    ok, dt, _ = run_hnp_trial(TOY40_N, m, g_cur, beta, 50000 + m * 1000 + beta * 100 + int(g_cur * 10) + t, prune=12, use_rr=0)
                    if ok:
                        hits += 1
                    dts.append(dt)
                trials_log.append((g_cur, hits))
                if hits >= 3:
                    g_found = g_cur
                    mean_dt = sum(dts) / len(dts)
                    break
                g_cur += 0.5
            shortfall = (g_found - g_gh) if g_found is not None else None
            sf_str = f'{shortfall:+.2f}b' if shortfall is not None else 'NONE'
            b_name = 'LLL' if beta == 0 else f'BKZ-{beta}'
            print(
                f"  40b m={m:2d} {b_name:6s} | GH={g_gh:5.2f} IT={g_it:5.2f} | emp_gap={g_found} bits "
                f"(+1 raw MSB) | shortfall={sf_str} | dt={mean_dt:.3f}s",
                flush=True,
            )
            rows.append({
                'bits': 40, 'm': m, 'beta': beta, 'method': b_name,
                'g_GH': round(g_gh, 3), 'g_IT': round(g_it, 3),
                'emp_centered_gap_bits': g_found,
                'emp_raw_msb_leak_bits': (g_found + 1.0) if g_found is not None else None,
                'shortfall_vs_GH_bits': round(shortfall, 3) if shortfall is not None else None,
                'mean_solve_s': round(mean_dt, 4),
            })
    return rows


def measure_256b_table() -> list[dict]:
    print('\n=== P1B: DIRECT 256-BIT secp256k1 (N_secp) LLL vs BKZ CROSSOVER PROBES ===', flush=True)
    n_bits = math.log2(SECP_N)
    # Use 1.0-bit resolution around expected LLL vs BKZ transitions on 256-bit integers (`use_rr=1`, 250-bit float GSO!)
    configs = [
        (2,  0,  [127, 128, 129, 130]),
        (8,  0,  [29, 30, 31, 32, 33]),
        (16, 0,  [15, 16, 17, 18, 19]),
        (16, 15, [15, 16, 17]),
        (32, 0,  [9, 10, 11, 12]),
        (32, 15, [8, 9, 10, 11]),
        (64, 0,  [5, 6, 7]),
        (64, 15, [4, 5, 6, 7]),
    ]
    rows = []
    for m, beta, g_grid in configs:
        g_gh = n_bits / (m + 1)
        g_it = n_bits / m
        g_found = None
        mean_dt = 0.0
        probe_hist = []
        for g_cur in g_grid:
            hits = 0
            dts = []
            n_t = 1 if (m >= 48 and beta > 0) else 2
            for t in range(n_t):
                ok, dt, lr = run_hnp_trial(SECP_N, m, float(g_cur), beta, 80000 + m * 1000 + beta * 50 + g_cur * 10 + t, prune=12, use_rr=1)
                if ok:
                    hits += 1
                dts.append(dt)
            probe_hist.append({'g': g_cur, 'hits': f'{hits}/{n_t}', 'dt': round(sum(dts) / n_t, 3)})
            if hits == n_t and g_found is None:
                g_found = float(g_cur)
                mean_dt = sum(dts) / n_t
                break
        shortfall = (g_found - g_gh) if g_found is not None else None
        b_name = 'LLL' if beta == 0 else f'BKZ-{beta}'
        print(
            f"  256b m={m:2d} {b_name:6s} | GH={g_gh:5.2f} IT={g_it:5.2f} | emp_gap={g_found} "
            f"(shortfall={f'{shortfall:+.2f}' if shortfall is not None else 'NONE'}b) | dt={mean_dt:.3f}s | hist={probe_hist}",
            flush=True,
        )
        rows.append({
            'bits': 256, 'm': m, 'beta': beta, 'method': b_name,
            'g_GH': round(g_gh, 3), 'g_IT': round(g_it, 3),
            'emp_centered_gap_bits': g_found,
            'emp_raw_msb_leak_bits': (g_found + 1.0) if g_found is not None else None,
            'shortfall_vs_GH_bits': round(shortfall, 3) if shortfall is not None else None,
            'mean_solve_s': round(mean_dt, 4),
            'probes': probe_hist,
        })
    return rows


def main():
    t0 = time.perf_counter()
    rows_40 = measure_40b_table()
    rows_256 = measure_256b_table()
    summary = {
        'error_convention': 'Centered |e_i| <= n / 2^g (equals g+1 raw top MSB bits via midpoint shifting b_i + W).',
        'table_40b': rows_40,
        'table_256b_secp256k1': rows_256,
        'elapsed_s': round(time.perf_counter() - t0, 2),
    }
    out_path = ROOT / 'p1_bkz_calibration_results.json'
    out_path.write_text(json.dumps(summary, indent=2))
    print(f'\nSaved P1 calibration table to {out_path} in {summary["elapsed_s"]}s', flush=True)


if __name__ == '__main__':
    main()
