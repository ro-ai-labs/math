#!/usr/bin/env python3
"""Blinded benchmark for ultra-fast Montgomery-domain ECDLP (v2) and
Multi-Target K-Key Union-Find Landmark Harvesting across 40b..56b secp256k1-like curves.
"""

from __future__ import annotations

import ctypes
import json
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

from toy_ecdlp_benchmark import CountingCurve, verify_curve_certificate

LIB_V1 = ctypes.CDLL(str(ROOT / 'libec_fast_solvers.so'))
LIB_V2 = ctypes.CDLL(str(ROOT / 'libec_fast_solvers_v2.so'))
_u64 = ctypes.c_uint64
_pu64 = ctypes.POINTER(_u64)

LIB_V1.pollard_rho_glv6_c.argtypes = [_u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, ctypes.c_int, _u64, _pu64]
LIB_V1.pollard_rho_glv6_c.restype = _u64

LIB_V2.pollard_rho_glv6_v2_c.argtypes = [_u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64, ctypes.c_int, _u64, _pu64]
LIB_V2.pollard_rho_glv6_v2_c.restype = _u64

LIB_V2.pollard_rho_glv6_multi_c.argtypes = [_u64, _u64, _u64, _u64, _u64, _u64, ctypes.c_int, _pu64, _pu64, _pu64, _u64, ctypes.c_int, _u64, _pu64]
LIB_V2.pollard_rho_glv6_multi_c.restype = ctypes.c_int

CURVES = [
    {'name': 'b40_p1099511622367_secp', 'bits': 40, 'p': 1099511622367, 'a': 0, 'b': 7, 'n': 1099513423039, 'G': (1, 999228730009)},
    {'name': 'b44_p17592186040927_secp', 'bits': 44, 'p': 17592186040927, 'a': 0, 'b': 7, 'n': 17592187310023, 'G': (1, 11939384650995)},
    {'name': 'b48_p281474976707983_secp', 'bits': 48, 'p': 281474976707983, 'a': 0, 'b': 7, 'n': 281474961723409, 'G': (1, 33586863315917)},
    {'name': 'b52_p4503599627369383_secp', 'bits': 52, 'p': 4503599627369383, 'a': 0, 'b': 7, 'n': 4503599759134657, 'G': (1, 1736899477777744)},
    {'name': 'b56_p72057594037924723_secp', 'bits': 56, 'p': 72057594037924723, 'a': 0, 'b': 7, 'n': 72057594517283707, 'G': (2, 26841704678930554)},
]


def main():
    for s in CURVES:
        verify_curve_certificate(s)
    print(f'Verified {len(CURVES)} curve certificates (40b -> 56b).', flush=True)

    # 1. Single-key v1 vs v2 throughput & timing benchmark
    print('\n=== SINGLE-KEY MONTGOMERY V2 vs V1 (40b -> 56b) ===', flush=True)
    single_rows = []
    for spec in CURVES:
        bits, p, n, G = spec['bits'], spec['p'], spec['n'], spec['G']
        c = CountingCurve(p, 0, 7)
        n_trials = 3 if bits == 56 else 5
        rng = random.Random(100_000 + bits)
        secrets = [rng.randrange(1, n) for _ in range(n_trials)]

        def run_single(label, fn, threads):
            ok = 0; ops_l = []; dt_l = []
            for idx, sk in enumerate(secrets):
                R = c.mul(sk, G)
                ops = _u64(0)
                t0 = time.perf_counter()
                rec = fn(p, 0, 7, n, G[0], G[1], R[0], R[1], 500 + idx, threads, 0, ctypes.byref(ops))
                dt = time.perf_counter() - t0
                if rec == sk and c.mul(int(rec), G) == R:
                    ok += 1
                ops_l.append(int(ops.value))
                dt_l.append(dt)
            m_ops = sum(ops_l) / len(ops_l)
            m_dt = sum(dt_l) / len(dt_l)
            rate = (m_ops / m_dt) / 1e6
            row = {
                'curve': spec['name'], 'bits': bits, 'solver': label, 'threads': threads,
                'trials': n_trials, 'solved': ok, 'mean_ec_ops': m_ops,
                'mean_wall_s': m_dt, 'throughput_Mops_s': rate,
            }
            print(f"{spec['name']:28s} ({bits:2d}b) | {label:12s} | {ok}/{n_trials} | ops={m_ops:13.1f} | {m_dt:6.4f}s | {rate:6.1f} Mops/s", flush=True)
            single_rows.append(row)

        if bits <= 48:
            run_single('v1_1t', LIB_V1.pollard_rho_glv6_c, 1)
            run_single('v2_1t', LIB_V2.pollard_rho_glv6_v2_c, 1)
        if bits <= 52:
            run_single('v1_8t', LIB_V1.pollard_rho_glv6_c, 8)
        run_single('v2_8t', LIB_V2.pollard_rho_glv6_v2_c, 8)

    # 2. Multi-target batching speedup O(sqrt(n / (6K))) per key
    print('\n=== MULTI-TARGET SHARED LANDMARK ENGINE (40b & 44b, K = 1..256) ===', flush=True)
    multi_rows = []
    for spec, ks_list, n_batches in [
        (CURVES[0], [1, 16, 64, 256], 4),
        (CURVES[1], [1, 16, 64], 3),
    ]:
        bits, p, n, G = spec['bits'], spec['p'], spec['n'], spec['G']
        c = CountingCurve(p, 0, 7)
        rng = random.Random(200_000 + bits)
        base_ops_per_key = None
        for K in ks_list:
            ok_batches = 0; tot_ops = []; tot_dt = []
            for b_idx in range(n_batches):
                secrets = [rng.randrange(1, n) for _ in range(K)]
                targs = [c.mul(sk, G) for sk in secrets]
                rx = (_u64 * K)(*[pt[0] for pt in targs])
                ry = (_u64 * K)(*[pt[1] for pt in targs])
                out_k = (_u64 * K)()
                ops = _u64(0)
                t0 = time.perf_counter()
                cnt = LIB_V2.pollard_rho_glv6_multi_c(p, 0, 7, n, G[0], G[1], K, rx, ry, out_k, 900 + b_idx, 8, 0, ctypes.byref(ops))
                dt = time.perf_counter() - t0
                if cnt == K and all(out_k[i] == secrets[i] and c.mul(int(out_k[i]), G) == targs[i] for i in range(K)):
                    ok_batches += 1
                tot_ops.append(int(ops.value))
                tot_dt.append(dt)
            m_ops_key = (sum(tot_ops) / n_batches) / K
            m_dt_key = (sum(tot_dt) / n_batches) / K
            if base_ops_per_key is None:
                base_ops_per_key = m_ops_key
            speedup = base_ops_per_key / m_ops_key
            row = {
                'curve': spec['name'], 'bits': bits, 'K': K, 'batches': n_batches,
                'all_solved_batches': ok_batches, 'mean_total_s': sum(tot_dt) / n_batches,
                'mean_ops_per_key': m_ops_key, 'mean_ms_per_key': m_dt_key * 1000.0,
                'amortized_speedup_vs_K1': speedup,
            }
            print(f"{spec['name']:28s} ({bits:2d}b) | K={K:3d} | {ok_batches}/{n_batches} | total={row['mean_total_s']:.4f}s | {m_ops_key:9.1f} ops/key | {row['mean_ms_per_key']:6.3f} ms/key | {speedup:5.2f}x", flush=True)
            multi_rows.append(row)

    out = {'single_key_v1_vs_v2': single_rows, 'multi_target_scaling': multi_rows}
    out_p = ROOT / 'ultra_ecdlp_benchmark_results.json'
    out_p.write_text(json.dumps(out, indent=2))
    print(f'\nSaved to {out_p}', flush=True)


if __name__ == '__main__':
    main()
