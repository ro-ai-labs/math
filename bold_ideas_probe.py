#!/usr/bin/env python3
"""Testing bold unorthodox hypotheses on toy secp256k1-like primes:
  1. Sparse multiplicative-coset factor base H(X) = X^m - c (direct & repeated-squaring chain)
     in L(4O) 2-var and L(6O) 4-var msolve vs dense polynomial H(X).
  2. Teichmüller canonical coordinate lift (x^p mod p^2) & Buium-style p-derivation
     residual check on secp256k1-like curve E(F_823): checking whether lift defect leaks k.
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

import sympy as sp  # type: ignore
from faster_ecdlp_benchmark import solve_l4o_msolve
from toy_ecdlp_benchmark import CountingCurve, build_H_linear, solve_conic_msolve, sqrt_mod_p


LIB_MSOLVE = ctypes.CDLL(str(ROOT / 'libmsolve_inproc.so'))
LIB_MSOLVE.solve_ff_inproc.argtypes = [
    ctypes.c_uint32, ctypes.c_int32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32),
    ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_int64),
]
LIB_MSOLVE.solve_ff_inproc.restype = ctypes.c_int32


def test_sparse_subgroup_vs_dense():
    print('=== PROBE 1: SPARSE SUBGROUP H(X)=X^m-c vs DENSE H(X) IN L(4O) & L(6O) ===', flush=True)
    # Find a 20b secp256k1-like prime p ≡ 7 (mod 12) where 32 | (p - 1) or smooth p-1? Wait p≡7(12)=>p-1 ≡ 6(12) => max 2-power dividing p-1 is 2!
    # Aha! Because p ≡ 3 (mod 4) on secp256k1, 4 never divides p-1; instead check smooth odd divisors m | (p-1), e.g. m = 18, 24? Wait 4|24 fails! Smooth divisors are 2 * 3^a * 5^b = 6, 10, 14, 18, 22, 26, 30, ...
    # Pick p=1046047 or find ~20b prime p≡7(12) with 30 | (p-1) -> e.g. 2*3*5*34867 + 1
    p = next(x for x in range(1046000, 1052000) if x % 60 == 31 and x % 12 == 7 and sp.isprime(x))
    G = next((x, sqrt_mod_p((x**3 + 7) % p, p)) for x in range(1, 50) if sqrt_mod_p((x**3 + 7) % p, p) is not None)
    rows = []
    # Find c with c^((p-1)/m) == 1 so X^m - c splits cleanly over F_p
    for m in [6, 10, 15, 18, 26, 30]:
        if (p - 1) % m != 0:
            # pick largest smooth odd divisor <= m or use m = 6, 10, 15, 30
            continue
        # Count how many roots of X^m - 1 lie on curve y^2 = x^3 + 7
        H_sparse = [(-1) % p] + [0] * (m - 1) + [1]
        # Build dense H of exact same degree
        xs_dense = []
        for x in range(1, 500):
            if x != G[0] and sqrt_mod_p((x**3 + 7) % p, p) is not None:
                xs_dense.append(x)
                if len(xs_dense) == m:
                    break
        H_dense = build_H_linear(xs_dense, p)

        t0 = time.perf_counter()
        sols_sp = solve_l4o_msolve(p, 7, G, H_sparse)
        dt_sp = time.perf_counter() - t0

        t0 = time.perf_counter()
        sols_dn = solve_l4o_msolve(p, 7, G, H_dense)
        dt_dn = time.perf_counter() - t0

        dt_l6_sp = None
        dt_l6_dn = None
        if m <= 10:
            t0 = time.perf_counter()
            solve_conic_msolve(p, 0, 7, G, H_sparse)
            dt_l6_sp = time.perf_counter() - t0
            t0 = time.perf_counter()
            solve_conic_msolve(p, 0, 7, G, H_dense)
            dt_l6_dn = time.perf_counter() - t0

        row = {
            'p': p, 'm': m,
            'l4o_sparse_s': dt_sp, 'l4o_dense_s': dt_dn,
            'l6o_sparse_s': dt_l6_sp, 'l6o_dense_s': dt_l6_dn,
        }
        rows.append(row)
        print(f'p={p} m={m:2d}: L4O sparse={dt_sp:.5f}s vs dense={dt_dn:.5f}s | L6O sparse={dt_l6_sp} vs dense={dt_l6_dn}', flush=True)
    return rows


def test_teichmuller_buium_lift():
    print('\n=== PROBE 2: TEICHMÜLLER LIFT DEFECT OVER Z/p^2Z (p=823, n=829) ===', flush=True)
    p, a, b, n, G = 823, 0, 7, 829, (1, 568)
    p2 = p * p

    def add_modp2(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 % p2 == x2 % p2:
            if (y1 + y2) % p2 == 0:
                return None
            lam = ((3 * x1 * x1) * pow(2 * y1, -1, p2)) % p2
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % p2, -1, p2)) % p2
        x3 = (lam * lam - x1 - x2) % p2
        y3 = (lam * (x1 - x3) - y1) % p2
        return (x3, y3)

    def teich_lift(pt):
        # Multiplicative Teichmüller x_T = x^p mod p^2, then Hensel-lift y onto y^2 = x^3 + 7 mod p^2
        x, y = pt
        xT = pow(x, p, p2)
        rhs = (pow(xT, 3, p2) + 7) % p2
        # yT = y + t*p satisfying yT^2 = rhs mod p^2
        diff = (rhs - y * y) % p2
        assert diff % p == 0
        t_step = ((diff // p) * pow(2 * y, -1, p)) % p
        yT = (y + t_step * p) % p2
        assert (yT * yT - rhs) % p2 == 0
        return (xT, yT)

    G_T = teich_lift(G)
    cur_p = G
    cur_T = G_T
    c = CountingCurve(p, a, b)
    defects_x = []
    # For each k=1..200, compare (teich_lift(k*G) - (k*G_T)) mod p^2 (always divisible by p!)
    for k in range(1, 201):
        target_T = teich_lift(cur_p)
        # Compute vertical p-adic defect quotient ((cur_T[0] - target_T[0]) // p) mod p
        dx_p = ((cur_T[0] - target_T[0]) % p2) // p
        defects_x.append(dx_p)
        cur_p = c.add(cur_p, G)
        cur_T = add_modp2(cur_T, G_T)

    # Check if defect quotient is linear, periodic, or uniform mod p across k
    diffs = [(defects_x[i + 1] - defects_x[i]) % p for i in range(len(defects_x) - 1)]
    unique_diffs = len(set(diffs))
    print(f'p=823 k=1..200 Teichmüller lift defect: first_10={defects_x[:10]}, unique consecutive diffs={unique_diffs}/{len(diffs)} (uniform random ~{len(diffs)-len(diffs)**2//(2*p)})')
    return {'first_10_defects': defects_x[:10], 'unique_diffs': unique_diffs, 'total_diffs': len(diffs)}


def main():
    out = {
        'sparse_subgroup_vs_dense': test_sparse_subgroup_vs_dense(),
        'teichmuller_defect': test_teichmuller_buium_lift(),
    }
    p = ROOT / 'bold_ideas_probe_results.json'
    p.write_text(json.dumps(out, indent=2))
    print(f'\nSaved to {p}')


if __name__ == '__main__':
    main()
