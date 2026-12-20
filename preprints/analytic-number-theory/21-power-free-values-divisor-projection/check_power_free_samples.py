"""Check the four Paper 21 samples by complete integer factorization.

Run with:
  PYTHONPATH=/home/mihai/ai-labs/math/.pylibs python3 -B check_power_free_samples.py results/paper21_certificates.json

Uses python-flint complete integer factorization and primality testing to verify
that all four breakthrough empirical sample counts in `results/paper21_certificates.json`
hold with NO prime-size cutoff (confirming no larger prime k-th power divides any
surviving value).
"""

import argparse
import json
from itertools import product
from math import prod
from pathlib import Path

from flint import fmpz


def power_free(value, k):
    if not value:
        return False
    factors = fmpz(abs(value)).factor()
    if (prod(p**e for p, e in factors) != abs(value)
            or len({int(p) for p, e in factors}) != len(factors)
            or any(e < 1 or not p.is_prime() for p, e in factors)):
        raise ArithmeticError(("factorization", value, factors))
    return all(e < k for _, e in factors)


def samples():
    primes = [n for n in range(2, 25001) if fmpz(n).is_prime()]
    yield ("binary_s10_plus_2t10_cubefree_box50", "total", 3,
           (s**10 + 2 * t**10 for s, t in product(range(1, 51), repeat=2)))
    yield ("univariate_n9_plus_2_5free_2000", "total", 5,
           (n**9 + 2 for n in range(1, 2001)))
    yield ("prime_arg_q9_plus_2_5free_25000", "total_primes", 5,
           (q**9 + 2 for q in primes))
    yield ("prime_pair_q1_10_plus_2q2_10_cubefree_400", "total_prime_pairs", 3,
           (p**10 + 2 * q**10 for p, q in product([t for t in primes if t <= 400], repeat=2)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?")
    path = parser.parse_args().certificate
    data = None
    if path:
        data = json.loads(path.read_text(encoding="utf-8"))["stage4_empirical_sanity_checks"]
    for key, total_key, k, values in samples():
        passed = total = 0
        for total, value in enumerate(values, 1):
            passed += power_free(value, k)
        print(f"COMPLETE-FACTORIZATION PASS: {key}  {passed}/{total}", flush=True)
        if data is not None:
            row = data[key]
            if (passed, total) != (row["kfree_count"], row[total_key]):
                raise ArithmeticError((key, passed, total, row))


if __name__ == "__main__":
    main()
