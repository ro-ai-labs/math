"""Independent 128-bit Arb evaluation of the sufficient test in Paper 21.

Run with:
  PYTHONPATH=/home/mihai/ai-labs/math/.pylibs python3 -B check_power_free_arb.py

Reads Table 1 directly from `power_free_values_divisor_projection.tex`.
Uses no functions or constants from `src/certify_paper21.py` or `verify_paper21.py`.
Checks both degree-4 quartic endpoints, all 1,598 table cases, all 746 excluded
degrees d_r(k) < d <= 4rk in populated rows plus the 12 cases in the two dashed
univariate rows (k=2,3), and the exact ceilings of the uniform logarithmic
threshold for 5 <= d <= 511.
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
            if f == "--":
                yield r, k, None
            elif f:
                yield r, k, int(f)


@lru_cache(maxsize=None)
def divisor(h):
    return sum(comb(h, i) * comb(h - 1, i - 1) for i in range(1, h + 1))


@lru_cache(maxsize=None)
def corrections(h):
    return [(comb(h, h - 1 - j), j + 1 + c)
            for j in range(1, h) if (c := comb(h - 1, j)) < 511]


def cost(r, k, d):
    if not 4 <= d <= 511:
        raise ValueError(d)
    current = arb(0)
    total = arb(0)
    for h in range(d, 0, -1):
        if h == d:
            coefficient = sum(comb(d, i) * comb(d - 2, i - 1)
                              for i in range(1, d))
        elif h == 1:
            coefficient = (2 * k - 1) if d == 4 else (2 * k)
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
    # Internal degree-4 quartic endpoints
    q_bin = cost(2, 2, 4)
    q_uni = cost(1, 4, 4)
    if not (q_bin < 2 and q_uni < 1):
        raise ArithmeticError(("quartic", q_bin, q_uni))
    print(f"ARB PASS: quartic endpoints L_2(4,2) = {q_bin}, L_1(4,4) = {q_uni}")

    checked = 0
    excluded_populated = 0
    excluded_dashed = 0
    for r, k, last in rows():
        if last is None:
            for d in range(5, 4 * r * k + 1):
                if not cost(r, k, d) > r:
                    raise ArithmeticError(("dashed_excluded", r, k, d))
                excluded_dashed += 1
            continue
        for d in range(5, last + 1):
            bound = cost(r, k, d)
            if not bound < r:
                raise ArithmeticError(("table", r, k, d, bound))
            checked += 1
        for d in range(last + 1, 4 * r * k + 1):
            if not cost(r, k, d) > r:
                raise ArithmeticError(("excluded", r, k, d))
            excluded_populated += 1
    if (checked, excluded_populated, excluded_dashed) != (1598, 746, 12):
        raise ArithmeticError(("table size", checked, excluded_populated, excluded_dashed))
    print(
        "ARB PASS: table cases =", checked,
        "excluded populated =", excluded_populated,
        "excluded dashed =", excluded_dashed,
    )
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
    # Independent 128-bit Arb check of the d = 512 analytic endpoint constants (Proposition 5.1 Part 2)
    L512 = arb(512).log()
    H512 = 2 * L512
    u512 = H512.log()
    T512 = L512 + arb(32) / 100 + u512 / 2
    s4_arb = (
        arb(4)
        + 4 * (arb(1) / 3).root(2) * arb(3) / 2
        + 4 * (arb(1) / 10).root(3) * arb(4) / 3
        + 4 * (arb(1) / 35).root(4) * arb(5) / 4
    )
    rem512 = (
        arb(485) / 100
        + (arb(291) / 100 - u512) * L512
        - arb(32) / 100 * u512
        - u512**2 / 4
    )
    if not (
        L512 > arb(62) / 10
        and u512 > arb(251) / 100
        and T512 / H512 < arb(63) / 100
        and T512 / L512 < arb(126) / 100
        and s4_arb < arb(121) / 10
        and rem512 < 5
    ):
        raise ArithmeticError(("d512_analytic", L512, u512, T512 / H512, T512 / L512, s4_arb, rem512))
    print(f"ARB PASS: d=512 analytic endpoints s4 = {s4_arb}, remainder = {rem512}")


if __name__ == "__main__":
    main()
