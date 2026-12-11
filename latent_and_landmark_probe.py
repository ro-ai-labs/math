#!/usr/bin/env python3
"""Testing whether an embedded/latent coordinate space or spatial landmarks on
secp256k1-like curve E(F_8467): y^2=x^3+7 retain information about scalar k.
"""

from __future__ import annotations

import json
import math
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

from toy_ecdlp_benchmark import CountingCurve


def extract_features(pt, p, c, G):
    x, y = pt
    p2 = c.add(pt, pt)
    pg = c.add(pt, G)
    x2, y2 = p2 if p2 else (0, 0)
    xg, yg = pg if pg else (0, 0)
    return [
        x / p,
        y / p,
        x2 / p,
        y2 / p,
        xg / p,
        yg / p,
        1.0 if pow(x, (p - 1) // 2, p) == 1 else 0.0,
        1.0 if pow(y, (p - 1) // 2, p) == 1 else 0.0,
        float(x & 1),
        float(y & 1),
    ]


def main():
    p, a, b, n, G = 8467, 0, 7, 8563, (2, 3715)
    c = CountingCurve(p, a, b)
    pts = []
    cur = G
    for k in range(1, n):
        pts.append((k, cur, extract_features(cur, p, c, G)))
        cur = c.add(cur, G)

    rng = random.Random(123)
    rng.shuffle(pts)
    split = int(0.8 * len(pts))
    train = pts[:split]
    test = pts[split:]

    # 1. Nearest-neighbor in 2D normalized (x/p, y/p) AND in full 10D feature embedding:
    # For computational speed on 1712 test x 6850 train, sample 500 test points against all 6850 train landmarks
    sample_test = test[:500]
    errs_2d = []
    errs_10d = []
    parity_2d_ok = 0
    parity_10d_ok = 0
    for k_t, pt_t, f_t in sample_test:
        # 2D NN
        best_2d = min(train, key=lambda tr: (tr[2][0] - f_t[0]) ** 2 + (tr[2][1] - f_t[1]) ** 2)
        d2 = min((k_t - best_2d[0]) % n, (best_2d[0] - k_t) % n) / n
        errs_2d.append(d2)
        if (k_t % 2) == (best_2d[0] % 2):
            parity_2d_ok += 1
        # 10D NN
        best_10d = min(train, key=lambda tr: sum((tr[2][i] - f_t[i]) ** 2 for i in range(10)))
        d10 = min((k_t - best_10d[0]) % n, (best_10d[0] - k_t) % n) / n
        errs_10d.append(d10)
        if (k_t % 2) == (best_10d[0] % 2):
            parity_10d_ok += 1

    # Random baseline circular distance on [0, 1): E[min(|u-v|, 1-|u-v|)] = 1/4 = 0.25!
    # Also test linear regression on 10D features -> k / n via normal equations (tiny 11x11 solve)
    # Solve (X^T X + 1e-6 I) w = X^T y
    dim = 11
    XtX = [[0.0] * dim for _ in range(dim)]
    Xty = [0.0] * dim
    for k_tr, _, f_tr in train:
        row = f_tr + [1.0]
        y_val = k_tr / n
        for i in range(dim):
            Xty[i] += row[i] * y_val
            for j in range(dim):
                XtX[i][j] += row[i] * row[j]
    for i in range(dim):
        XtX[i][i] += 1e-6
    aug = [XtX[i] + [Xty[i]] for i in range(dim)]
    for col in range(dim):
        piv = max(range(col, dim), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        div = aug[col][col]
        aug[col] = [v / div for v in aug[col]]
        for r in range(dim):
            if r != col:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(dim + 1)]
    w = [aug[i][dim] for i in range(dim)]
    sq_errs = []
    for k_t, _, f_t in test:
        pred = sum(w[i] * v for i, v in enumerate(f_t + [1.0]))
        sq_errs.append((pred - (k_t / n)) ** 2)
    rmse = math.sqrt(sum(sq_errs) / len(sq_errs))
    uniform_std = 1.0 / math.sqrt(12.0)

    out = {
        'p': p,
        'n': n,
        'train_landmarks': len(train),
        'test_points': len(test),
        'nn_2d_mean_circular_k_err': sum(errs_2d) / len(errs_2d),
        'nn_10d_mean_circular_k_err': sum(errs_10d) / len(errs_10d),
        'expected_random_circular_err': 0.25,
        'nn_2d_parity_acc': parity_2d_ok / len(sample_test),
        'nn_10d_parity_acc': parity_10d_ok / len(sample_test),
        'linear_probe_10d_rmse_k_over_n': rmse,
        'uniform_constant_baseline_std': uniform_std,
    }
    (ROOT / 'latent_and_landmark_probe_results.json').write_text(json.dumps(out, indent=2))
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
