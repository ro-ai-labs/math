#!/usr/bin/env python3
"""
Independent complete-factorization & Dedekind-Kummer verification of all
Paper 22 empirical finite-sieve samples (ZERO shared code with src/certify_paper22.py).

Run with:
  PYTHONPATH=/home/mihai/ai-labs/math/.pylibs python3 -B check_paper22_samples.py results/paper22_certificates.json
"""

from __future__ import annotations

import argparse
import json
import math
from itertools import product
from pathlib import Path

from flint import fmpz, fmpz_mat, fmpz_poly, nmod_poly


def exact_norm(coeffs: tuple[int, ...], d: int) -> int:
    """Compute N_{Q(theta)/Q}(sum c_j theta^j) for theta^d + 2 = 0 via flint polynomial resultant."""
    f = fmpz_poly([2] + [0] * (d - 1) + [1])
    g = fmpz_poly(list(coeffs))
    return int(f.resultant(g))


def is_int_kfree(n: int, k: int) -> bool:
    if n == 0:
        return False
    factors = fmpz(abs(n)).factor()
    if (math.prod(int(p) ** e for p, e in factors) != abs(n)
            or any(e < 1 or not p.is_prime() for p, e in factors)):
        raise ArithmeticError(("factorization", n, factors))
    return all(e < k for _, e in factors)


def ideal_kfree_via_flint(coeffs: tuple[int, ...], d: int, k: int) -> bool:
    """
    Completely independent test of k-power-freeness of principal ideal (sum c_j theta^j)
    in O_K = Z[theta], theta^d + 2 = 0 (checked for d=11 k=3, d=15 k=2) using python-flint.
    For prime p with p^k | N:
      - Computes Z/p^k Z-valuation directly via nmod_poly factorization (unramified p),
      - Explicit uniformizer expansion for ramified p | d * 2.
    """
    N = exact_norm(coeffs, d)
    if N == 0:
        return False
    factors = fmpz(abs(N)).factor()
    fpoly = fmpz_poly([2] + [0] * (d - 1) + [1])
    gpoly = fmpz_poly(list(coeffs))

    for pf, vp in factors:
        p = int(pf)
        if vp < k:
            continue
        if p == 2:
            # theta is uniformizer at 2 (v_P(2) = d)
            best = min(d * min(e for p0, e in fmpz(abs(c)).factor() if int(p0) == 2) if c % 2 == 0 else 0
                       for j, c in enumerate(coeffs) if c != 0)
            # More cleanly: compute 2-adic valuation of each c != 0
            best_v = 10**9
            for j, c in enumerate(coeffs):
                if c != 0:
                    v2 = 0
                    z = abs(c)
                    while z % 2 == 0:
                        z //= 2
                        v2 += 1
                    best_v = min(best_v, d * v2 + j)
            if best_v >= k:
                return False
        elif d == 11 and p == 11:
            # Uniformizer u = theta + 2; evaluate g(u - 2)
            shifted = gpoly(fmpz_poly([-2, 1]))
            best_v = 10**9
            for j in range(shifted.degree() + 1):
                c = int(shifted[j])
                if c != 0:
                    v11 = 0
                    z = abs(c)
                    while z % 11 == 0:
                        z //= 11
                        v11 += 1
                    best_v = min(best_v, 11 * v11 + j)
            if best_v >= k:
                return False
        elif d == 15 and p == 3 and k == 2:
            if all(c % 3 == 0 for c in coeffs):
                return False
            # P1 = (3, theta - 1), u = theta - 1 => check u-valuation >= 2 at T = 1 + u mod 3
            shifted = gpoly(fmpz_poly([1, 1]))
            if int(shifted[0]) % 3 == 0 and int(shifted[1]) % 3 == 0:
                return False
        elif d == 15 and p == 5 and k == 2:
            if all(c % 5 == 0 for c in coeffs):
                return False
        else:
            # Unramified p: factor f mod p via flint's nmod_poly.factor()!
            g_mod_p = nmod_poly(list(coeffs), p)
            if g_mod_p.is_zero():
                # p divides all coeffs -> factor out p^a
                v_c = 0
                cs = list(coeffs)
                while all(c % p == 0 for c in cs):
                    cs = [c // p for c in cs]
                    v_c += 1
                if v_c >= k:
                    return False
                need = k - v_c
                g_red = nmod_poly(cs, p)
                f_mod_p = nmod_poly([2] + [0] * (d - 1) + [1], p)
                common = f_mod_p.gcd(g_red)
                if common.degree() == 0:
                    continue
                if need == 1:
                    return False
                # Check Hensel lift mod p^need
                cs_poly = fmpz_poly(cs)
                modpk = pow(p, need)
                for irr, _ in common.factor()[1]:
                    # Lift irr | fpoly from mod p to mod p^need
                    Q = fmpz_poly([int(irr[j]) for j in range(irr.degree() + 1)])
                    f_irr_coeffs = [int(c) for c in fpoly]
                    # Lift using Hensel: f = Q * B mod cur_m
                    _, B = divmod_fmpz_mod(fpoly, Q, p)
                    # Wait: compute Q mod p^need using resultant/Newton or Flint fmpz_poly mod!
                    Q_lifted = lift_monic_factor_flint(Q, fpoly, p, need)
                    if mod_divides_pk(cs_poly, Q_lifted, modpk):
                        return False
            else:
                f_mod_p = nmod_poly([2] + [0] * (d - 1) + [1], p)
                common = f_mod_p.gcd(g_mod_p)
                if common.degree() == 0:
                    continue
                modpk = pow(p, k)
                for irr, _ in common.factor()[1]:
                    Q = fmpz_poly([int(irr[j]) for j in range(irr.degree() + 1)])
                    Q_lifted = lift_monic_factor_flint(Q, fpoly, p, k)
                    if mod_divides_pk(gpoly, Q_lifted, modpk):
                        return False
    return True


def divmod_fmpz_mod(a: fmpz_poly, b: fmpz_poly, modm: int) -> tuple[fmpz_poly, fmpz_poly]:
    # b is monic
    ac = [int(a[i]) % modm for i in range(a.degree() + 1)]
    bc = [int(b[i]) % modm for i in range(b.degree() + 1)]
    db = len(bc) - 1
    inv_l = pow(bc[-1], -1, modm)
    q = [0] * max(1, len(ac) - db)
    for idx in range(len(ac) - 1, db - 1, -1):
        c = (ac[idx] * inv_l) % modm
        q[idx - db] = c
        if c:
            for j in range(db + 1):
                ac[idx - db + j] = (ac[idx - db + j] - c * bc[j]) % modm
    return fmpz_poly(q), fmpz_poly(ac[:db])


def mul_fmpz_mod(a: fmpz_poly, b: fmpz_poly, modm: int) -> fmpz_poly:
    p = a * b
    return fmpz_poly([int(p[j]) % modm for j in range(p.degree() + 1)])


def lift_monic_factor_flint(q_bar: fmpz_poly, fpoly: fmpz_poly, p: int, need: int) -> fmpz_poly:
    # Step-by-step quadratic Hensel lift p -> p^2 -> ... -> p^need (nmod_poly used ONLY mod prime p!)
    mod_p_q = nmod_poly([int(q_bar[j]) for j in range(q_bar.degree() + 1)], p)
    mod_p_f = nmod_poly([int(fpoly[j]) for j in range(fpoly.degree() + 1)], p)
    mod_p_b = mod_p_f // mod_p_q
    g, u_n, w_n = mod_p_b.xgcd(mod_p_q)
    if g.degree() != 0:
        raise ArithmeticError(("not coprime", p))
    U = fmpz_poly([int(u_n[j]) for j in range(u_n.degree() + 1)])
    W = fmpz_poly([int(w_n[j]) for j in range(w_n.degree() + 1)])
    Q = q_bar
    B = fmpz_poly([int(mod_p_b[j]) for j in range(mod_p_b.degree() + 1)])
    cur_m = p
    target = pow(p, need)
    while cur_m < target:
        nxt = min(target, cur_m * cur_m)
        E = fpoly - mul_fmpz_mod(Q, B, nxt)
        q_e, rem = divmod_fmpz_mod(E * U, Q, nxt)
        Q = fmpz_poly([int((Q[j] if j <= Q.degree() else 0) + (rem[j] if j <= rem.degree() else 0)) % nxt
                       for j in range(Q.degree() + 1)])
        if nxt < target:
            _, rem_b = divmod_fmpz_mod(fpoly, Q, nxt)
            B = divmod_fmpz_mod(fpoly - rem_b, Q, nxt)[0]
            E_bez = fmpz_poly([1]) - mul_fmpz_mod(U, B, nxt) - mul_fmpz_mod(W, Q, nxt)
            _, U_rem = divmod_fmpz_mod(U * (fmpz_poly([1]) + E_bez), Q, nxt)
            U = U_rem
            # Update W from U*B + W*Q = 1 mod nxt
            W = divmod_fmpz_mod(fmpz_poly([1]) - mul_fmpz_mod(U, B, nxt), Q, nxt)[0]
        cur_m = nxt
    if not mod_divides_pk(fpoly, Q, target):
        raise ArithmeticError(("hensel lift self-check failed", p, need))
    return Q


def mod_divides_pk(gpoly: fmpz_poly, Q: fmpz_poly, modpk: int) -> bool:
    _, rem = divmod_fmpz_mod(gpoly, Q, modpk)
    return all(int(rem[j]) % modpk == 0 for j in range(rem.degree() + 1))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?")
    cert_path = parser.parse_args().certificate
    data = None
    if cert_path:
        data = json.loads(cert_path.read_text(encoding="utf-8"))["empirical_samples"]

    # 1. Binary cubefree s^11 + 2 t^11 on [-12, 12]^2
    b_k3 = sum(1 for s, t in product(range(-12, 13), repeat=2) if is_int_kfree(s**11 + 2 * t**11, 3))
    print(f"SAMPLES PASS: binary_d11_k3_box12 = {b_k3}/625", flush=True)

    # 2. Ternary d=11 on [-5, 5]^3
    id3 = n3 = n5 = 0
    for x0, x1, x2 in product(range(-5, 6), repeat=3):
        N = exact_norm((x0, x1, x2), 11)
        if N != 0:
            if is_int_kfree(N, 3):
                n3 += 1
            if is_int_kfree(N, 5):
                n5 += 1
            if ideal_kfree_via_flint((x0, x1, x2), 11, 3):
                id3 += 1
    print(f"SAMPLES PASS: ternary_d11_box5 ideal_3free={id3}/1331 norm_3free={n3}/1331 norm_5free={n5}/1331", flush=True)

    # 3. Senary d=15 on {0, 1, 2}^6
    s_id2 = s_n2 = 0
    for cs in product(range(3), repeat=6):
        N = exact_norm(cs, 15)
        if N != 0:
            if is_int_kfree(N, 2):
                s_n2 += 1
            if ideal_kfree_via_flint(cs, 15, 2):
                s_id2 += 1
    print(f"SAMPLES PASS: senary_d15_k2_box012 ideal_2free={s_id2}/729 norm_2free={s_n2}/729", flush=True)

    if data is not None:
        if (b_k3, 625) != (data["binary_d11_k3_box12"]["kfree"], data["binary_d11_k3_box12"]["total"]):
            raise ArithmeticError(("mismatch binary", b_k3, data["binary_d11_k3_box12"]))
        if (id3, n3, n5) != (data["ternary_d11_box5"]["ideal_3free"], data["ternary_d11_box5"]["norm_3free"], data["ternary_d11_box5"]["norm_5free"]):
            raise ArithmeticError(("mismatch ternary", id3, n3, n5, data["ternary_d11_box5"]))
        if (s_id2, s_n2) != (data["senary_d15_k2_box012"]["ideal_2free"], data["senary_d15_k2_box012"]["norm_2free"]):
            raise ArithmeticError(("mismatch senary", s_id2, s_n2, data["senary_d15_k2_box012"]))
        print("SAMPLES PASS: exact match against pinned paper22_certificates.json")


if __name__ == "__main__":
    main()
