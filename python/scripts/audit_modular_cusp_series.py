#!/usr/bin/env python3
"""
Independent exact-integer formal-series and finite-field audit for Paper 02
Theorem 4.3 (Modular Rigidity Classification over X_1(N) and N >= 7 Residue Jumps).

Verifies directly from the defining torsion sum without assuming the closed-form
predictions:
  1. Exact cusp principal parts & constant terms in Z[X]/(X^c - 1) for:
     - N = 5, U = tau/5  ->  9*q^(-1/5) + 108 + O(q^(1/5))
     - N = 5, U = 2tau/5 ->  63 + O(q^(1/5))   (obstructing descent to X_0(5))
     - N = 6, U = tau/6  -> 10*q^(-1/6) + 55 + O(q^(1/6))
     - 7 <= N <= 24, U = tau/N -> all three coefficients of Eq. (eq:three-term-jumps),
       including the arithmetic resonances at N = 7 and N = 8.
  2. Characteristic-p (F_379) direct evaluation on y^2 = x^3 + x + 219 over all 80
     nonzero 9-torsion points at U = (228, 58) in E[5]*:
     D_{E, j*U}(19, 9) mod 379 = [173, 300, 300, 173] for j = 1, 2, 3, 4.
  3. Exact N = 3 sharpness at (a, c) = (11, 5) via the 5-division polynomial
     F(u) = 32(u + 1)^2(u^2 + 20u - 8) - 27u(u + 4)^3: 108*F'(8)/F(8) = 45.
"""

from __future__ import annotations

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from math import lcm


def _add_term(poly: dict[tuple[int, int], int], exp_t: int, exp_x: int, coeff: int, c: int) -> None:
    key = (exp_t, exp_x % c)
    new_val = poly[key] + coeff
    if new_val:
        poly[key] = new_val
    else:
        poly.pop(key, None)


def exact_cusp_series(N: int, k: int = 1) -> dict[int, int]:
    """Compute exact integer coefficients of D_{E_tau, k*tau/N}(2c+1, c) in Q = q^(1/N)
    through Q^0 directly from the defining torsion sum, where c = lcm(N, 2) - 1.

    Uses T = q^(1/(N*c)), R = N*c, V = X * T^(N*y) (X^c = 1), W = T^(k*c).
    On the horizontal slice y = 0 (X != 1), G(V) = 1/V + O(Q), whose trace over
    X^c = 1, X != 1 is -1, contributing +c^2 to D = c^2 - 1 - sum G(P).
    """
    c = lcm(N, 2) - 1
    R = N * c
    w = k * c
    trace: dict[int, int] = defaultdict(int, {0: c * c})

    def eval_F(e: int) -> dict[tuple[int, int], int]:
        poly: dict[tuple[int, int], int] = defaultdict(int)
        for h, mult in ((e + w, 1), (e - w, 1), (e, -2)):
            m, r = divmod(h, R)
            if r == 0:
                raise AssertionError(f"Unexpected zero residue h={h} mod R={R}")
            _add_term(poly, 0, 0, -mult * m, c)
            for j in range(1, (R - 1) // r + 1):
                _add_term(poly, r * j, j, -mult, c)
            for j in range(1, (R - 1) // (R - r) + 1):
                _add_term(poly, (R - r) * j, -j, mult, c)
        return poly

    for y in range(1, c):
        num = eval_F(N * y - w)
        den = eval_F(N * y + w)
        lead_i, lead_j = min(den)
        sign = den[(lead_i, lead_j)]
        if abs(sign) != 1 or sum(1 for (r, _s) in den if r == lead_i) != 1:
            raise AssertionError(f"Non-monomial leading denominator at N={N}, k={k}, y={y}")
        start = min(num)[0] - lead_i
        if lead_i + max(0, -start) >= R:
            raise AssertionError(f"Insufficient truncation precision at N={N}, k={k}, y={y}")
        den_trunc = [(r, s, val) for (r, s), val in den.items() if r + start <= lead_i]
        while num:
            m, h = min(num)
            if m > lead_i:
                break
            coeff = sign * num[(m, h)]
            if (h - lead_j) % c == 0:
                trace[m - lead_i] -= c * coeff
            for r, s, val in den_trunc:
                if r + m - lead_i <= lead_i:
                    _add_term(num, r + m - lead_i, s + h - lead_j, -val * coeff, c)

    if not all(exp % c == 0 or val == 0 for exp, val in trace.items()):
        raise AssertionError(f"Non-integral Q^(1/N) exponent in trace for N={N}, k={k}")
    return {exp // c: val for exp, val in sorted(trace.items()) if val != 0}


def verify_f379_n5_generator_obstruction() -> dict[str, object]:
    """Direct evaluation of D_{E, j*U}(19, 9) mod 379 on y^2 = x^3 + x + 219 over F_379."""
    p, A, B = 379, 1, 219
    if (4 * A**3 + 27 * B**2) % p == 0:
        raise AssertionError("Singular curve")

    ys_by_sq: dict[int, list[int]] = {}
    for y in range(p):
        ys_by_sq.setdefault((y * y) % p, []).append(y)
    pts = [(x, y) for x in range(p) for y in ys_by_sq.get((x**3 + A * x + B) % p, ())]

    def ec_add(P: tuple[int, int] | None, Q: tuple[int, int] | None) -> tuple[int, int] | None:
        if P is None:
            return Q
        if Q is None:
            return P
        u, v = P
        x, y = Q
        if u == x:
            if (v + y) % p == 0:
                return None
            lam = ((3 * u * u + A) * pow(2 * v, -1, p)) % p
        else:
            lam = ((y - v) * pow(x - u, -1, p)) % p
        rx = (lam * lam - u - x) % p
        return rx, (lam * (u - rx) - v) % p

    def ec_mul(n: int, P: tuple[int, int] | None) -> tuple[int, int] | None:
        acc = None
        cur = P
        while n > 0:
            if n & 1:
                acc = ec_add(cur, acc)
            n >>= 1
            cur = ec_add(cur, cur)
        return acc

    U = (228, 58)
    nine_tors = [P for P in pts if ec_mul(9, P) is None]
    if U not in pts or ec_mul(5, U) is not None or len(nine_tors) != 80:
        raise AssertionError("Unexpected F_379 torsion structure")

    def eval_symbol(pt_u: tuple[int, int]) -> int:
        def f_u(P: tuple[int, int]) -> int:
            return (P[1] * pow(P[0] - pt_u[0], -1, p)) % p

        def ratio(P: tuple[int, int]) -> int:
            return (f_u(ec_mul(19, P)) * pow(f_u(P), -1, p)) % p  # type: ignore[arg-type]

        neg_u = ec_mul(4, pt_u)
        total = sum(
            2 * ratio(P) - ratio(ec_add(P, pt_u)) - ratio(ec_add(P, neg_u))  # type: ignore[arg-type]
            for P in nine_tors
        )
        return (total * pow(2, -1, p)) % p

    gens = [ec_mul(j, U) for j in (1, 2, 3, 4)]
    vals = [eval_symbol(g) for g in gens]  # type: ignore[arg-type]
    if vals != [173, 300, 300, 173]:
        raise AssertionError(f"Unexpected F_379 values: {vals}")
    return {
        "p": p,
        "curve": "y^2 = x^3 + x + 219",
        "group_order": len(pts) + 1,
        "nonzero_9_torsion": len(nine_tors),
        "generators": gens,
        "D_19_9_mod_p": vals,
    }


def verify_n3_sharpness_division_poly() -> dict[str, int]:
    """Verify D(11, 5) = 108 * F'(8) / F(8) = 45 (I_3(11, 5) = 1) on E_1: y^2 = x^3 + 1."""
    # F(u) = 32*(u+1)^2*(u^2 + 20*u - 8) - 27*u*(u+4)^3
    def F(u: int) -> int:
        return 32 * (u + 1) ** 2 * (u * u + 20 * u - 8) - 27 * u * (u + 4) ** 3

    def Fp(u: int) -> int:
        return (
            64 * (u + 1) * (u * u + 20 * u - 8)
            + 32 * (u + 1) ** 2 * (2 * u + 20)
            - 27 * (u + 4) ** 3
            - 81 * u * (u + 4) ** 2
        )

    f8 = F(8)
    fp8 = Fp(8)
    D_val = Fraction(108 * fp8, f8)
    if f8 != 186624 or fp8 != 77760 or D_val != 45:
        raise AssertionError(f"Unexpected N=3 sharpness values: F(8)={f8}, F'(8)={fp8}, D={D_val}")
    return {"F_8": f8, "Fp_8": fp8, "D_11_5": int(D_val), "I3_11_5": int(D_val) // 45}


def run_audit(max_N: int = 24) -> dict[str, object]:
    n5_k1 = exact_cusp_series(5, 1)
    n5_k2 = exact_cusp_series(5, 2)
    n6_k1 = exact_cusp_series(6, 1)
    if n5_k1 != {-1: 9, 0: 108}:
        raise AssertionError(f"N=5 k=1 mismatch: {n5_k1}")
    if n5_k2 != {0: 63}:
        raise AssertionError(f"N=5 k=2 mismatch: {n5_k2}")
    if n6_k1 != {-1: 10, 0: 55}:
        raise AssertionError(f"N=6 k=1 mismatch: {n6_k1}")

    n_ge_7: dict[str, dict[str, int]] = {}
    for N in range(7, max_N + 1):
        c = lcm(N, 2) - 1
        scale = c * (c + 1)
        A = Fraction(1, 2) - Fraction(3, N)
        B = Fraction(2, N)
        expected = {
            -2: int(-scale * A),
            -1: int(scale * (B - A * (N == 7))),
            0: int(scale * (1 + B - A * (3 * (N == 7) + (N == 8)))),
        }
        got = exact_cusp_series(N, 1)
        if got != expected:
            raise AssertionError(f"N={N} mismatch: got {got}, expected {expected}")
        n_ge_7[str(N)] = {str(k): v for k, v in got.items()}

    f379 = verify_f379_n5_generator_obstruction()
    n3_sharp = verify_n3_sharpness_division_poly()
    return {
        "n5_tau_over_5": {str(k): v for k, v in n5_k1.items()},
        "n5_2tau_over_5": {str(k): v for k, v in n5_k2.items()},
        "n6_tau_over_6": {str(k): v for k, v in n6_k1.items()},
        "n7_to_n24_count": len(n_ge_7),
        "n7_to_n24_all_exact": True,
        "n7_to_n24_series": n_ge_7,
        "f379_x0_5_obstruction": f379,
        "n3_sharpness": n3_sharp,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit Paper 02 Theorem 4.3 cusp expansions and X_0(5) obstruction.")
    parser.add_argument("--max-n", type=int, default=24, help="Maximum torsion order N to verify (default: 24)")
    parser.add_argument("--json", action="store_true", help="Emit full JSON summary")
    args = parser.parse_args()

    res = run_audit(max_N=args.max_n)
    if args.json:
        print(json.dumps(res, indent=2))
    else:
        print(f"N=5, U=tau/5:  {res['n5_tau_over_5']}")
        print(f"N=5, U=2tau/5: {res['n5_2tau_over_5']}  (obstructs X_0(5)-descent)")
        print(f"N=6, U=tau/6:  {res['n6_tau_over_6']}")
        print(f"7 <= N <= {args.max_n}: {res['n7_to_n24_count']}/{args.max_n - 6} exact 3-term series matched")
        print(f"F_379 N=5 check: D(19, 9) mod 379 = {res['f379_x0_5_obstruction']['D_19_9_mod_p']}")
        print(f"N=3 sharpness: F(8)={res['n3_sharpness']['F_8']}, F'(8)={res['n3_sharpness']['Fp_8']}, D(11,5)={res['n3_sharpness']['D_11_5']}")
        print("All Paper 02 modular cusp & X_1(N) checks PASSED.")


if __name__ == "__main__":
    main()
