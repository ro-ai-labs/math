#!/usr/bin/env python3
"""Head-to-head race on 31-bit (p=1051) and 40-bit (p=10039) prime-order
non-subfield E(F_{p^3}): y^2 = x^3 + b:
  - 14-core in-process libmsolve 2-LP + GLV Weil descent
  - Native C Pollard-rho (16-branch r-adding walk)
"""
import ctypes
import json
import os
from pathlib import Path
import random
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))
os.environ.setdefault('SYMPY_GROUND_TYPES', 'python')

from ecdlp_fp3_scaled import (
    run_scaled_ecdlp,
    find_prime_order_curve_fast,
    scalar_mul,
)

rho_lib = ctypes.CDLL(str(ROOT / 'libpollard_rho_fp3.so'))
rho_lib.pollard_rho_fp3.argtypes = [ctypes.c_uint64] * 16 + [ctypes.POINTER(ctypes.c_uint64)]
rho_lib.pollard_rho_fp3.restype = ctypes.c_uint64


def run_c_rho(p, m0, n, G, Q, seed=42):
    steps = ctypes.c_uint64(0)
    t0 = perf_counter()
    k = int(rho_lib.pollard_rho_fp3(
        p, m0, n,
        G[0][0], G[0][1], G[0][2],
        G[1][0], G[1][1], G[1][2],
        Q[0][0], Q[0][1], Q[0][2],
        Q[1][0], Q[1][1], Q[1][2],
        seed, ctypes.byref(steps),
    ))
    dt = perf_counter() - t0
    return k, int(steps.value), dt


def main():
    results = []
    for p in (1051, 10039):
        print(f'\n=== HEAD-TO-HEAD: p={p} ===', flush=True)
        # Run 2-LP Weil descent (14 cores)
        wd = run_scaled_ecdlp(p, n_workers=14)
        print(
            f"[2-LP Weil Descent 14c] ~{wd['q_bits']}-bit n={wd['prime_order_n']} | "
            f"orbits={wd['glv_orbits']} -> M={wd['matrix_size_M']} (resolved {wd['resolved_orbits']}/{wd['glv_orbits']}) | "
            f"calls={wd['total_msolve_calls']} ({wd['calls_per_sec']:.0f}/s) | "
            f"collect={wd['relation_collect_s']:.2f}s LA={wd['linear_algebra_s']*1000:.1f}ms "
            f"target={wd['target_extract_s']*1000:.1f}ms | total={wd['total_attack_s']:.2f}s | k={wd['recovered_k']}",
            flush=True,
        )

        # Reconstruct exact same curve, G, Q for native C Pollard-rho
        F, curve, b_ext, n, G = find_prime_order_curve_fast(p)
        assert F.mod[1] == 0 and F.mod[2] == 0, f'Expected binomial z^3+m0, got {F.mod}'
        Q = scalar_mul(curve, wd['secret_k'], G)
        k_rho, rho_steps, rho_s = run_c_rho(p, F.mod[0], n, G, Q, seed=20261205)
        assert k_rho == wd['secret_k']
        print(
            f"[Native C Pollard-rho 1c] ~{wd['q_bits']}-bit n={n} | "
            f"steps={rho_steps:,} (3x EC ops={3*rho_steps:,}) | time={rho_s:.4f}s | k={k_rho} (verified)",
            flush=True,
        )
        results.append({
            'p': p,
            'q_bits': wd['q_bits'],
            'prime_order_n': n,
            'weil_descent_2lp': wd,
            'c_pollard_rho_1c': {
                'steps': rho_steps,
                'ec_additions': 3 * rho_steps,
                'seconds': rho_s,
                'recovered_k': k_rho,
                'match': k_rho == wd['secret_k'],
            },
        })

    dest = ROOT / 'ecdlp_40bit_vs_rho_results.json'
    dest.write_text(json.dumps(results, indent=2) + '\n')
    print(f'\nSaved {dest}', flush=True)


if __name__ == '__main__':
    main()
