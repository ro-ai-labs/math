"""Exact cyclic-group tests for metric_descent.tex. Uses only the standard library."""
from fractions import Fraction
from itertools import combinations, product
from math import lcm


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def units(m):
    return [i for i in range(m) if i % 3]


def inverse_fourier(t, k):
    """m times T_k. Trace of a root of unity via the Ramanujan sum."""
    m = 3 ** len(t)
    row = [1] * m
    for s, step in enumerate(t, 1):
        d = 3**s
        for i in range(m):
            x = i - step * k
            row[i] += d * (x % d == 0) - (d // 3) * (x % (d // 3) == 0)
    return row


def coset_formula(t, k):
    """Recover T_k independently by averaging on nested subgroups."""
    n = len(t)
    m = 3**n
    row = [Fraction()] * m
    row[t[-1] * k % m] = Fraction(1)
    for s in range(1, n):
        d = 3**s
        for a, sign in ((t[s - 1], 1), (t[s], -1)):
            for i in range(a * k % d, m, d):
                row[i] += Fraction(sign * d, m)
    return row


def component(row, d):
    """Reduce a polynomial modulo 1 + x^(d/3) + x^(2d/3)."""
    collapsed = [sum(row[i::d]) for i in range(d)]
    a = d // 3
    return [collapsed[i] - collapsed[2 * a + i % a] for i in range(2 * a)]


def test_row(t, k):
    n = len(t)
    m = 3**n
    row = inverse_fourier(t, k)
    rational = coset_formula(t, k)
    check(sum(row) == m and [x * m for x in rational] == row, t, k)
    for s, step in enumerate(t, 1):
        d = 3**s
        monomial = [0] * d
        monomial[k * step % d] = m
        check(component(row, d) == component(monomial, d), t, k, d)
    lower = [sum(row[i::m // 3]) for i in range(m // 3)]
    check(lower == [3 * x for x in inverse_fourier(t[:-1], k)], t, k)
    first = next((s for s in range(1, n)
                  if k * (t[s] - t[s - 1]) % (3**s)), n)
    denominator = lcm(*(x.denominator for x in rational))
    check(denominator == 3 ** (n - first), t, k)
    if t == (1, 2):
        check(denominator == (3 if k % 3 else 1), k)
    return denominator


def test_tuples():
    count = 0
    for n in range(1, 4):
        m = 3**n
        for t in product(*(units(3**s) for s in range(1, n + 1))):
            denominators = [test_row(t, k) for k in range(m)]
            count += m
            aligned = all(t[-1] % 3**s == a for s, a in enumerate(t, 1))
            for k in units(m):
                check((denominators[k] == 1) == aligned, t, k)
    # At higher levels test all distinct locations of a single mismatch.
    for n in (4, 5, 6):
        for split in range(1, n):
            t = (1,) * split + (2,) * (n - split)
            for k in [0, 3**n - 1] + [3**s for s in range(n)]:
                test_row(t, k)
                count += 1
    return count


def test_missing():
    checked = 0
    for n in range(1, 5):
        m = 3**n
        s = m // 3
        # All maximal patterns through 27. For 81 fix one omission at zero
        # and use translation invariance.
        omissions = (combinations(range(m), n) if n < 4 else
                     ((0,) + rest for rest in combinations(range(1, m), n - 1)))
        seen = False
        for missing in omissions:
            counts = [len({j % 3**i for j in missing}) for i in range(n)]
            if counts != list(range(1, n + 1)):
                continue
            seen |= missing == (0,) + tuple(3**i for i in range(n - 1))
            for i in range(1, n):
                d = 3**i
                children = {j % d for j in missing}
                splits = [(a, b) for a, b in combinations(children, 2)
                          if (a - b) % (d // 3) == 0]
                check(len(splits) == 1, missing, i)
                a, b = splits[0]
                check(all(k * (a - b) % d for k in units(d)), missing, i)
            if s > 1:
                def start(a):
                    return next(j for j in range(a, m, s)
                                if j not in missing and (j + s) % m not in missing)

                step = start(1) - start(0)
                check({k * step % m for k in units(m)} == set(units(m)), missing)
            checked += 1
        check(seen, n)
    return checked


if __name__ == "__main__":
    print(f"PASS {test_tuples()} translations and {test_missing()} omission patterns")
