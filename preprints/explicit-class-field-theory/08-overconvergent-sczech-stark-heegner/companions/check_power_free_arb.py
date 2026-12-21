"""Independent Arb evaluation of the sufficient test in power_free_values.tex.

Run with python3 -B check_power_free_arb.py and python-flint. This reads the
table from the manuscript. It uses no functions or constants from the integer
verifier. The uniform range is checked at the actual ceiling of the formula.
"""

from functools import lru_cache
from math import comb
from pathlib import Path

from flint import arb, ctx


def rows():
    source = Path(__file__).with_name("power_free_values.tex").read_text()
    table = source.split(r"\begin{tabular}", 1)[1].split(r"\end{tabular}", 1)[0]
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
            if field != "--":
                yield r, k, int(field)


@lru_cache(maxsize=None)
def divisor(h):
    # The two unrefined divisor totals are equal by reflection.
    return sum(comb(h, i) * comb(h - 1, i - 1) for i in range(1, h + 1))


@lru_cache(maxsize=None)
def corrections(h):
    # For d <= 511, only coefficients smaller than 511 can improve.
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
        # Work with 4k times the local exponent, avoiding large powers of k.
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
    print("Table cases", checked, "excluded endpoints", first_excluded)
    for r in (1, 2):
        peak = arb(0)
        for d in range(5, 512):
            lower = (d + arb(d).log()**2 * 5 / 4 + 6) / (4 * r)
            k = int(lower.ceil().unique_fmpz())
            bound = cost(r, k, d)
            if not bound < r:
                raise ArithmeticError(("uniform", r, k, d, bound))
            peak = peak.max(bound)
        print(f"r={r} maximum at the prescribed ceilings", peak)
    print("Binary degree 50 at k=12", cost(2, 12, 50))


if __name__ == "__main__":
    main()
