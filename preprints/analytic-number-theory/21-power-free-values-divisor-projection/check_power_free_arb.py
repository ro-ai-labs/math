"""Independent 128-bit Arb evaluation of the sufficient test in Paper 21.

Run with:
  PYTHONPATH=/home/mihai/ai-labs/math/.pylibs python3 -B check_power_free_arb.py

Reads Table 1 directly from `power_free_values_divisor_projection.tex`.
Uses no functions or constants from `src/certify_paper21.py` or `verify_paper21.py`.
Checks all 1,598 table cases, all 36 first excluded degrees, and the exact
ceilings of the uniform logarithmic threshold for 5 <= d <= 511.
"""

from functools import lru_cache
from math import comb
from pathlib import Path

from flint import arb, ctx


def rows():
    source = Path(__file__).with_name("power_free_values_divisor_projection.tex").read_text(encoding="utf-8")
    table = source.split(r"\begin{tabular}", 1)[1].split(r"\end{tabular}", 1)[0]
    powers = []
    for line in table.splitlines():
        if "&" not in line:
            continue
        label, *fields = line.split(r"\\", 1)[0].split("&")
        label = label.strip()
        if label == "$k$":
            powers = [int(x) for x in fields if x.strip()]
            continue
        r = {"$d_1(k)$": 1, "$d_2(k)$": 2}[label]
        for k, field in zip(powers, fields):
            f = field.strip()
            if f and f != "--":
                yield r, k, int(f)


@lru_cache(maxsize=None)
def divisor(h):
    return sum(comb(h, i) * comb(h - 1, i - 1) for i in range(1, h + 1))


@lru_cache(maxsize=None)
def corrections(h):
    return [(comb(h, h - 1 - j), j + 1 + c)
            for j in range(1, h) if (c := comb(h - 1, j)) < 511]


def cost(r, k, d):
    if not 5 <= d <= 511:
        raise ValueError(d)
    current = arb(0)
    total = arb(0)
    for h in range(d, 0, -1):
        if h == d:
            coefficient = sum(comb(d, i) * comb(d - 2, i - 1)
                              for i in range(1, d))
        elif h == 1:
            coefficient = 2 * k
        else:
            extra = sum(weight * max(0, d - start)
                        for weight, start in corrections(h))
            coefficient = min(divisor(h) + extra, k * divisor(h))
        value = (arb(k) / coefficient).root(h) * (4 * (h + r - 1)) / h
        current = current.max(value)
        total += current
    return total / (4 * k)


def main():
    ctx.prec = 128
    checked = 0
    first_excluded = 0
    for r, k, last in rows():
        for d in range(5, last + 1):
            bound = cost(r, k, d)
            if not bound < r:
                raise ArithmeticError(("table", r, k, d, bound))
            checked += 1
        if not cost(r, k, last + 1) > r:
            raise ArithmeticError(("endpoint", r, k, last + 1))
        first_excluded += 1
    if (checked, first_excluded) != (1598, 36):
        raise ArithmeticError(("table size", checked, first_excluded))
    print("ARB PASS: table cases =", checked, "first excluded endpoints =", first_excluded)
    for r in (1, 2):
        peak = arb(0)
        for d in range(5, 512):
            lower = (d + arb(d).log()**2 * 5 / 4 + 6) / (4 * r)
            k = int(lower.ceil().unique_fmpz())
            bound = cost(r, k, d)
            if not bound < r:
                raise ArithmeticError(("uniform", r, k, d, bound))
            peak = peak.max(bound)
        print(f"ARB PASS: r={r} maximum at prescribed ceilings =", peak)
    print("ARB PASS: binary degree 50 at k=12 =", cost(2, 12, 50))


if __name__ == "__main__":
    main()
