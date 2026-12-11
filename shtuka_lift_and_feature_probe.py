#!/usr/bin/env python3
"""Testing shtuka/Frobenius/p-adic lift and curve-feature leakage hypotheses
on synthetic prime-field curves vs anomalous (n == p) curves.
"""

from __future__ import annotations

import json
import math
import random
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PYLIBS = ROOT / '.pylibs'
if str(PYLIBS) not in sys.path:
    sys.path.insert(0, str(PYLIBS))

import sympy as sp  # type: ignore

from toy_ecdlp_benchmark import (
    CountingCurve,
    PublicECProblem,
    _find_factor_base,
    solve_conic_msolve,
    extract_conic_points,
    sqrt_mod_p,
)


def ec_add_mod(P, Q, a, b, mod):
    """Short-Weierstrass EC addition over Z/modZ (returns None for infinity or Raises if non-unit)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 % mod == x2 % mod:
        if (y1 + y2) % mod == 0:
            return None
        den = (2 * y1) % mod
        if math.gcd(den, mod) != 1:
            return 'NON_UNIT'
        lam = ((3 * x1 * x1 + a) * pow(den, -1, mod)) % mod
    else:
        den = (x2 - x1) % mod
        if math.gcd(den, mod) != 1:
            return 'NON_UNIT'
        lam = ((y2 - y1) * pow(den, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def ec_mul_mod(k, P, a, b, mod):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add_mod(res, cur, a, b, mod)
            if res == 'NON_UNIT':
                return 'NON_UNIT'
        k >>= 1
        if k > 0:
            cur = ec_add_mod(cur, cur, a, b, mod)
            if cur == 'NON_UNIT':
                return 'NON_UNIT'
    return res


def lift_point_mod_p2(pt, a, b, p):
    """Hensel lift (x, y) mod p to canonical curve mod p^2 (choosing standard integer x lift)."""
    x, y = pt
    p2 = p * p
    rhs = (x**3 + a * x + b) % p2
    # (y + t*p)^2 = y^2 + 2*y*t*p = rhs (mod p^2)
    diff = (rhs - y * y) % p2
    assert diff % p == 0
    k_step = ((diff // p) * pow(2 * y, -1, p)) % p
    y_lift = (y + k_step * p) % p2
    assert (y_lift * y_lift - rhs) % p2 == 0
    return (x % p2, y_lift)


def smart_anomalous_attack(p, a, b, G, R):
    """Smart's Z/p^2Z Hensel lift attack: works in O(log p) IFF #E(F_p) == p."""
    p2 = p * p
    G_lift = lift_point_mod_p2(G, a, b, p)
    R_lift = lift_point_mod_p2(R, a, b, p)
    pG = ec_mul_mod(p, G_lift, a, b, p2)
    pR = ec_mul_mod(p, R_lift, a, b, p2)
    if pG is None or pR is None or pG == 'NON_UNIT' or pR == 'NON_UNIT':
        return None
    # In E_1(Z/p^2Z), P = (x, y) with p | den or large coords: -x/y mod p^2 lies in p*Z/p^2Z
    def formal_log(Q):
        # Compute Q -> -X/Y mod p^2; notice in E_1(Z/p^2Z), -X/Y = t*p mod p^2!
        #Wait: pG mod p == O means (den = Y_proj) -> if affine Q=(x,y) isn't infinity mod p^2, wait!
        # For n == p, [p]G_lift reduces to O mod p, so [p]G_lift has p^2 | Z_proj or x/y mod p!
        return None
    return pG, pR


def smart_anomalous_projective(p, a, b, G, R):
    """Exact Jacobian projective Z/p^2Z implementation of Smart's attack (O(log p))."""
    p2 = p * p
    def j_add(P, Q):
        X1, Y1, Z1 = P
        X2, Y2, Z2 = Q
        if Z1 % p2 == 0:
            return Q
        if Z2 % p2 == 0:
            return P
        Z1Z1 = (Z1 * Z1) % p2
        Z2Z2 = (Z2 * Z2) % p2
        U1 = (X1 * Z2Z2) % p2
        U2 = (X2 * Z1Z1) % p2
        S1 = (Y1 * Z2 * Z2Z2) % p2
        S2 = (Y2 * Z1 * Z1Z1) % p2
        H = (U2 - U1) % p2
        rr = (S2 - S1) % p2
        if H == 0:
            if rr == 0:
                return j_dbl(P)
            return (0, 1, 0)
        HH = (H * H) % p2
        HHH = (H * HH) % p2
        V = (U1 * HH) % p2
        X3 = (rr * rr - HHH - 2 * V) % p2
        Y3 = (rr * (V - X3) - S1 * HHH) % p2
        Z3 = (H * Z1 * Z2) % p2
        return (X3, Y3, Z3)

    def j_dbl(P):
        X1, Y1, Z1 = P
        if Z1 % p2 == 0 or Y1 % p2 == 0:
            return (0, 1, 0)
        YY = (Y1 * Y1) % p2
        S = (4 * X1 * YY) % p2
        ZZ = (Z1 * Z1) % p2
        M = (3 * X1 * X1 + a * ZZ * ZZ) % p2
        X3 = (M * M - 2 * S) % p2
        Y3 = (M * (S - X3) - 8 * YY * YY) % p2
        Z3 = (2 * Y1 * Z1) % p2
        return (X3, Y3, Z3)

    def j_mul(k, P):
        res = (0, 1, 0)
        cur = P
        while k > 0:
            if k & 1:
                res = j_add(res, cur)
            k >>= 1
            if k > 0:
                cur = j_dbl(cur)
        return res

    Gx, Gy = lift_point_mod_p2(G, a, b, p)
    Rx, Ry = lift_point_mod_p2(R, a, b, p)
    pG = j_mul(p, (Gx, Gy, 1))
    pR = j_mul(p, (Rx, Ry, 1))
    # In Jacobian coords (X, Y, Z), affine (x, y) = (X/Z^2, Y/Z^3), so -x/y = -(X * Z) / Y!
    # Check whether pG actually lands in kernel of reduction (p | Z_proj / p | Y_proj? No: at infinity x/y = -(X*Z)/Y -> wait for n=p, p|Z^2? Actually affine O has Z = p*z0, so Z/Y? Check (-X*Z) / Y!)
    # Let's check projective (X/Z^2) / (Y/Z^3) = X*Z / Y mod p^2!
    def kern_coord(pt):
        X, Y, Z = pt
        # Check if reduction mod p is O: in Jacobian coords, reduction is O iff Z % p == 0 (if gcd(Y, p) == 1)
        if Z % p != 0:
            return None  # Did NOT land in formal group kernel E_1(Z_p) because #E(F_p) != p!
        if Y % p == 0:
            return None
        # Affine x/y in Weierstrass E_1 is (X * Z) * Y^{-1} mod p^2 (since Z is divisible by p, X*Z is multiple of p!)
        val = (-(X * Z) * pow(Y, -1, p2)) % p2
        assert val % p == 0
        return val // p

    lg = kern_coord(pG)
    lr = kern_coord(pR)
    if lg is None or lr is None or lg == 0:
        return None
    return (lr * pow(lg, -1, p)) % p


def find_anomalous_curve():
    """Find a synthetic anomalous prime-order curve (#E(F_p) == p, p ~ 16 bits)."""
    for p in range(30001, 50000, 2):
        if not sp.isprime(p):
            continue
        # Test small coefficients a=1..30, b=1..30 for #E(F_p) == p
        for a in range(1, 20):
            for b in range(1, 20):
                if (4 * a**3 + 27 * b**2) % p == 0:
                    continue
                # Quick point check: pick a point and test if p * P == O!
                P = None
                for x in range(1, 30):
                    y = sqrt_mod_p((x**3 + a * x + b) % p, p)
                    if y is not None and y != 0:
                        P = (x, y)
                        break
                if P is None:
                    continue
                c = CountingCurve(p, a, b)
                if c.mul(p, P) is None:
                    # Verify Hasse: since p prime and 2p > p + 1 + 2sqrt(p), order == p uniquely!
                    return p, a, b, P
    raise RuntimeError('not found')


def run_padic_experiment():
    print('=== EXPERIMENT 1: CANONICAL p-ADIC LIFT (ANOMALOUS n=p vs SECP256K1-LIKE n!=p) ===', flush=True)
    p_an, a_an, b_an, G_an = find_anomalous_curve()
    c_an = CountingCurve(p_an, a_an, b_an)
    rng = random.Random(42)
    an_ok = 0
    for _ in range(10):
        sk = rng.randrange(1, p_an)
        R = c_an.mul(sk, G_an)
        rec = smart_anomalous_projective(p_an, a_an, b_an, G_an, R)
        if rec == sk:
            an_ok += 1

    # Now test exact same lift on secp256k1-like p=1046047, n=1046779 (n != p)
    p_s, a_s, b_s, n_s, G_s = 1046047, 0, 7, 1046779, (1, 194336)
    c_s = CountingCurve(p_s, a_s, b_s)
    secp_hits = 0
    for _ in range(10):
        sk = rng.randrange(1, n_s)
        R = c_s.mul(sk, G_s)
        rec = smart_anomalous_projective(p_s, a_s, b_s, G_s, R)
        if rec == sk:
            secp_hits += 1

    # Check whether n*G_lift in E_1(Z/p^2Z) reveals anything when lift y is perturbed by t*p?
    # Note: for n != p, pG != O mod p -> DOES NOT even enter E_1(Z_p)! Only n*G enters E_1(Z_p), and n*R - k*(n*G) = n*(R - kG), which STILL requires knowing k to match!
    print(f'Anomalous (p={p_an}, n={p_an}, n==p): Smart p-adic lift solved {an_ok}/10 in O(log p).')
    print(f'Secp256k1-like (p={p_s}, n={n_s}, n!=p): Smart p-adic lift solved {secp_hits}/10 (pG fails to enter E_1(Z_p)).')
    return {'anomalous_p': p_an, 'anomalous_solved': an_ok, 'secp_p': p_s, 'secp_n': n_s, 'secp_solved': secp_hits}


def run_feature_leakage_audit():
    print('\n=== EXPERIMENT 2: EXHAUSTIVE COORDINATE & TRACE-CRITERION LEAKAGE AUDIT (p=823, n=829) ===', flush=True)
    p, a, b, n, G = 823, 0, 7, 829, (1, 568)
    c = CountingCurve(p, a, b)
    prob = PublicECProblem('p823', p, a, b, G, n, G)
    fb = _find_factor_base(prob, 6, use_glv=True)

    # Collect features for ALL k in 1..828
    # Predictors vs targets: (k % 2), (k % 3), (k < n/2)
    cur = G
    records = []
    for k in range(1, n):
        x, y = cur
        leg_x = 1 if pow(x, (p - 1) // 2, p) == 1 else 0
        leg_y = 1 if pow(y, (p - 1) // 2, p) == 1 else 0
        cub_x = pow(x, (p - 1) // 3, p)
        if cub_x == 1:
            cub_cls = 0
        elif cub_x == pow(2, (p - 1) // 3, p):
            cub_cls = 1
        else:
            cub_cls = 2
        conic_hit = 0
        if x not in fb['valid_x']:
            kind, sols = solve_conic_msolve(p, 0, 7, cur, fb['H'])
            if kind == 'sat':
                conic_hit = sum(1 for pr in sols if extract_conic_points(p, 0, 7, cur, pr, fb['valid_x']) is not None)
        records.append({
            'k_mod2': k % 2,
            'k_mod3': k % 3,
            'k_half': 1 if k < n / 2 else 0,
            'x_mod2': x % 2,
            'y_mod2': y % 2,
            'leg_x': leg_x,
            'leg_y': leg_y,
            'cub_cls': cub_cls,
            'x_half': 1 if x < p / 2 else 0,
            'y_half': 1 if y < p / 2 else 0,
            'conic_sat': 1 if conic_hit > 0 else 0,
            'conic_cnt': conic_hit,
        })
        cur = c.add(cur, G)

    def best_pred_acc(feat_key, target_key):
        # Optimal Bayes accuracy mapping each feature value -> majority class
        buckets = {}
        for r in records:
            buckets.setdefault(r[feat_key], []).append(r[target_key])
        correct = sum(Counter(vals).most_common(1)[0][1] for vals in buckets.values())
        return correct / len(records)

    base_2 = max(sum(r['k_mod2'] == v for r in records) for v in (0, 1)) / len(records)
    base_3 = max(sum(r['k_mod3'] == v for r in records) for v in (0, 1, 2)) / len(records)
    base_h = max(sum(r['k_half'] == v for r in records) for v in (0, 1)) / len(records)

    summary = {'n_points': len(records), 'baselines': {'k_mod2': base_2, 'k_mod3': base_3, 'k_half': base_h}, 'features': {}}
    for fkey in ['x_mod2', 'y_mod2', 'leg_x', 'leg_y', 'cub_cls', 'x_half', 'y_half', 'conic_sat', 'conic_cnt']:
        acc2 = best_pred_acc(fkey, 'k_mod2')
        acc3 = best_pred_acc(fkey, 'k_mod3')
        acch = best_pred_acc(fkey, 'k_half')
        summary['features'][fkey] = {'vs_k_mod2': acc2, 'vs_k_mod3': acc3, 'vs_k_half': acch}
        print(f'Feature {fkey:10s} | acc(k%2)={acc2:.4f} (base {base_2:.4f}) | acc(k%3)={acc3:.4f} (base {base_3:.4f}) | acc(k<n/2)={acch:.4f} (base {base_h:.4f})')
    return summary


def main():
    out = {
        'padic_lift_experiment': run_padic_experiment(),
        'feature_leakage_audit_p823': run_feature_leakage_audit(),
    }
    p = ROOT / 'shtuka_lift_and_feature_probe_results.json'
    p.write_text(json.dumps(out, indent=2))
    print(f'\nSaved results to {p}')


if __name__ == '__main__':
    main()
