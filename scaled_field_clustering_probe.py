#!/usr/bin/env python3
"""Testing cross-field scaling, unit-square clustering, rational height blowup,
and embedding-degree / Weil-trace obstructions on secp256k1-like primes.
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PYLIBS = ROOT / '.pylibs'
if str(PYLIBS) not in sys.path:
    sys.path.insert(0, str(PYLIBS))

import sympy as sp  # type: ignore
from toy_ecdlp_benchmark import CountingCurve, sqrt_mod_p


def rat_add(P, Q, b=7):
    """Exact rational arithmetic on E(Q): y^2 = x^3 + b."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def pearson(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    denx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    deny = math.sqrt(sum((y - my) ** 2 for y in ys))
    return num / (denx * deny) if denx > 0 and deny > 0 else 0.0


def grid_chi2_uniformity(xs_norm: list[float], ys_norm: list[float], bins: int = 10) -> tuple[float, int]:
    counts = [0] * (bins * bins)
    for xn, yn in zip(xs_norm, ys_norm):
        ix = min(bins - 1, int(xn * bins))
        iy = min(bins - 1, int(yn * bins))
        counts[ix * bins + iy] += 1
    expected = len(xs_norm) / (bins * bins)
    chi2 = sum((c - expected) ** 2 / expected for c in counts)
    return chi2, bins * bins - 1


def main():
    # 1. Cross-field normalized coordinate correlation across secp256k1-like primes:
    # Compare p1 = 8467 (14b) vs p2 = 1046047 (20b) vs p3 = 1099511622367 (40b)
    # Using smallest valid x=2 (exists on BOTH 8467 and check 1046047 / 1099511622367!)
    # Find smallest common x0 where x0^3 + 7 is QR on all three primes:
    primes = [
        (8467, 8563),
        (1046047, 1046779),
        (1099511622367, 1099513423039),
    ]
    x0 = None
    for xc in range(1, 200):
        if all(sqrt_mod_p((pow(xc, 3, p) + 7) % p, p) is not None for p, _ in primes):
            x0 = xc
            break
    assert x0 is not None
    Gs = [(x0, sqrt_mod_p((pow(x0, 3, p) + 7) % p, p)) for p, _ in primes]
    cs = [CountingCurve(p, 0, 7) for p, _ in primes]

    # Walk k = 1..2000 across all 3 scaled fields
    N_walk = 2000
    norm_xs = [[] for _ in primes]
    norm_ys = [[] for _ in primes]
    curs = list(Gs)
    first_5_dx = []
    for k in range(1, N_walk + 1):
        for i, (p, _) in enumerate(primes):
            norm_xs[i].append(curs[i][0] / p)
            norm_ys[i].append(curs[i][1] / p)
        if k <= 5:
            first_5_dx.append({
                'k': k,
                'x_over_p': [round(curs[i][0] / primes[i][0], 6) for i in range(3)],
                'raw_x': [curs[i][0] for i in range(3)],
            })
        curs = [cs[i].add(curs[i], Gs[i]) for i in range(3)]

    corr_14_20 = pearson(norm_xs[0], norm_xs[1])
    corr_20_40 = pearson(norm_xs[1], norm_xs[2])
    corr_14_40 = pearson(norm_xs[0], norm_xs[2])
    chi2_20, df_20 = grid_chi2_uniformity(norm_xs[1], norm_ys[1], bins=10)
    chi2_40, df_40 = grid_chi2_uniformity(norm_xs[2], norm_ys[2], bins=10)

    # Also test closely-scaled primes: p_small = 1046047, find prime p_scaled near 16 * 1046047 (p % 12 == 7)
    base_p = 1046047
    p_scaled = next(cand for cand in range(16 * base_p - 500, 16 * base_p + 500) if cand % 12 == 7 and sp.isprime(cand))
    x0_close = next(xc for xc in range(1, 200) if sqrt_mod_p((pow(xc, 3, base_p) + 7) % base_p, base_p) is not None and sqrt_mod_p((pow(xc, 3, p_scaled) + 7) % p_scaled, p_scaled) is not None)
    G_b = (x0_close, sqrt_mod_p((pow(x0_close, 3, base_p) + 7) % base_p, base_p))
    G_s = (x0_close, sqrt_mod_p((pow(x0_close, 3, p_scaled) + 7) % p_scaled, p_scaled))
    c_b, c_s = CountingCurve(base_p, 0, 7), CountingCurve(p_scaled, 0, 7)
    nb, ns = [], []
    cb_pt, cs_pt = G_b, G_s
    for k in range(1, N_walk + 1):
        nb.append(cb_pt[0] / base_p)
        ns.append(cs_pt[0] / p_scaled)
        cb_pt = c_b.add(cb_pt, G_b)
        cs_pt = c_s.add(cs_pt, G_s)
    corr_close_16x = pearson(nb, ns)

    # 2. Global rational height explosion check on a nearby CM-0 curve E_rat: y^2 = x^3 + 17 (has P0 = (-2, 3))
    # Demonstrates why lifting k*P0 to Q explodes quadratically in bit-length: height(k*P0) ~ k^2 * h(P0)
    P_rat = (Fraction(-2), Fraction(3))
    cur_r = P_rat
    rat_bits = []
    for k in range(1, 9):
        if k > 1:
            cur_r = rat_add(cur_r, P_rat, b=17)
        num_bits = max(cur_r[0].numerator.bit_length(), cur_r[0].denominator.bit_length())
        rat_bits.append({'k': k, 'x_max_bits': num_bits})

    # 3. Embedding degree check on secp256k1-like primes (p^k == 1 mod n)
    emb_rows = []
    for p_v, n_v in [(8467, 8563), (1046047, 1046779), (1099511622367, 1099513423039)]:
        # ord_n(p) divides n - 1
        phi = n_v - 1
        facs = sp.factorint(phi)
        ord_p = phi
        for pr in facs:
            while ord_p % pr == 0 and pow(p_v, ord_p // pr, n_v) == 1:
                ord_p //= pr
        emb_rows.append({'p': p_v, 'n': n_v, 'embedding_degree': int(ord_p), 'ratio_to_n': ord_p / n_v})

    res = {
        'common_generator_x': x0,
        'first_5_steps': first_5_dx,
        'cross_prime_x_over_p_correlations': {
            'corr_14b_vs_20b': corr_14_20,
            'corr_20b_vs_40b': corr_20_40,
            'corr_14b_vs_40b': corr_14_40,
            'p_scaled_16x': p_scaled,
            'corr_20b_vs_16x_scaled': corr_close_16x,
        },
        'unit_square_uniformity_10x10': {
            'p20_chi2': chi2_20, 'p40_chi2': chi2_40, 'df': df_20,
            'expected_chi2_mean': df_20,
        },
        'rational_lift_height_growth_y2_x3_17': rat_bits,
        'embedding_degrees_secp_like': emb_rows,
    }
    out_p = ROOT / 'scaled_field_clustering_probe_results.json'
    out_p.write_text(json.dumps(res, indent=2))
    print(json.dumps(res, indent=2))


if __name__ == '__main__':
    main()
