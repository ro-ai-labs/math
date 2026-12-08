"""Evaluate previous-gap predictors chronologically on extracted word offsets.

Run extract_gap_predict_words on each packed bitstream with the same word list,
then run this file with its CSV and 10-billion-bit length. Split by bit offset;
words spanning the split are discarded. Predictors use only training-half gaps.
"""
import argparse
import json

import numpy as np
from scipy.stats import rankdata


def metrics(gaps_train, gaps_test):
    x, y = gaps_train[:-1], gaps_train[1:]
    a, b = gaps_test[:-1], gaps_test[1:]
    mean = float(y.mean())
    baseline = np.full_like(b, mean, dtype=float)
    slope = float(np.cov(x, y, ddof=0)[0, 1] / np.var(x))
    linear = mean + slope * (a - float(x.mean()))
    edges = np.quantile(x, np.arange(1, 10) / 10)
    bins = np.searchsorted(edges, x, side="right")
    binmeans = np.array([y[bins == i].mean() for i in range(10)])
    decile = binmeans[np.searchsorted(edges, a, side="right")]
    base_loss = (b - baseline) ** 2
    estimates = {}
    for name, pred in (("baseline", baseline), ("linear", linear), ("decile", decile)):
        loss = (b - pred) ** 2
        delta = (base_loss - loss) / base_loss.mean()
        # A block standard error retains short-range dependence of adjacent gaps.
        blocks = np.array_split(delta, min(200, len(delta)))
        block_means = np.array([block.mean() for block in blocks])
        estimates[name] = {
            "test_rmse": float(np.sqrt(loss.mean())),
            "relative_mse_improvement": float(delta.mean()),
            "improvement_approx_95pct_ci": [float(delta.mean() - 1.96 * block_means.std(ddof=1) / np.sqrt(len(block_means))), float(delta.mean() + 1.96 * block_means.std(ddof=1) / np.sqrt(len(block_means)))],
        }
    rank_r = float(np.corrcoef(rankdata(a), rankdata(b))[0, 1])
    cor = float(np.corrcoef(a, b)[0, 1])
    # Fisher interval is approximate; gap pairs share an observation.
    fisher = np.arctanh(cor)
    halfwidth = 1.96 / np.sqrt(len(b) - 3)
    return {
        "train_gaps": len(gaps_train), "test_gaps": len(gaps_test),
        "train_mean": mean, "test_mean": float(b.mean()),
        "test_std": float(b.std()), "train_linear_slope": slope,
        "test_pearson_lag1": cor,
        "test_pearson_approx_95pct_ci": list(np.tanh([fisher - halfwidth, fisher + halfwidth])),
        "test_spearman_lag1": rank_r,
        "train_previous_gap_decile_means_of_next_gap": list(binmeans),
        "test_previous_gap_decile_means_of_next_gap": [float(b[np.searchsorted(edges, a, side="right") == i].mean()) for i in range(10)],
        "predictors": estimates,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("csv")
    ap.add_argument("--n-bits", type=int, default=10_000_000_000)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    rows = np.loadtxt(args.csv, delimiter=",", skiprows=1, dtype=np.int64)
    result = {"input": args.csv, "n_bits": args.n_bits, "split_bit_offset": args.n_bits // 2, "patterns": {}}
    split = args.n_bits // 2
    for pattern in np.unique(rows[:, 0]):
        pos = rows[rows[:, 0] == pattern, 1]
        train = pos[pos + 16 <= split]
        test = pos[pos >= split]
        result["patterns"][str(pattern)] = metrics(np.diff(train), np.diff(test))
    with open(args.out, "w") as f:
        json.dump(result, f, indent=2)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
