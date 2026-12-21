"""Independent exact check of the counting exponents in degrees six to nine.

The geometric lower bounds on multidegrees are inputs. The parameter i
ranges from 1999 to 500*d-1 in degree d >= 7. On intervals
between changes of the minimizing weight in any row, the sum of the
running maxima is convex. Checking the endpoints proves the continuous
bound. Rounding the breakpoints both ways also checks the discrete maximum.
"""

from fractions import Fraction as Q
from math import ceil, floor


def degree(row, u):
    """Evaluate the mixed degree by successive linear interpolation."""
    while len(row) > 1:
        row = [(1-u)*a + u*b for a, b in zip(row, row[1:])]
    return row[0]


def sextic():
    delta = list(map(Q, ("1", "1.061", ".840", ".750", ".720", ".720")))
    # Compare the worst of the finite and positive-fibre alternatives.
    half = Q(1, 2)
    mixed = [Q(16*h, 2**h) for h in (1, 2, 3)] + [
        min(32*4*half**4, (16*4 + 32*6)*half**4),
        min(32*Q(4, 5)**4, 80*Q(2, 5)*Q(3, 5)**4 + 320*Q(2, 5)**2*Q(3, 5)**3),
        degree([0, 16, 32, 24, 8, 1, 0], half),
    ]
    for h, (bound, D) in enumerate(zip(delta, mixed), 1):
        if h < 6:
            D = min(D, max(2, 2**(h-1)))
        if D * bound**h < Q(h+1, h)**h:
            raise ArithmeticError(f"sextic failure in dimension {h}")
    total = sum(max(delta[j:]) for j in range(6))
    if total != Q("5.152"):
        raise ArithmeticError(total)
    print("Sextic exponent", total)


def round_root(q, h):
    """Ceiling of the h-th root of a positive rational by integer Newton."""
    n = ceil(q)
    x = 1 << ceil(Q(n.bit_length(), h))
    while True:
        y = ((h-1)*x + n//x**(h-1))//h
        if y >= x:
            result = x + int(x**h < n)
            if not (result-1)**h < q <= result**h:
                raise ArithmeticError((q, h, result))
            return result
        x = y


def interpolate(h, constraints):
    """Propagate integral log-concavity using every pair of positive entries."""
    b = [0]*(h+1)
    for j, lower in constraints:
        b[j] = max(b[j], lower)
    while True:
        prev = b.copy()
        for l in range(h):
            for r in range(l+2, h+1):
                if prev[l] and prev[r]:
                    for j in range(l+1, r):
                        z = prev[l]**(r-j) * prev[r]**(j-l)
                        b[j] = max(b[j], round_root(z, r-l))
        if b == prev:
            return b


def rows():
    yield [0, 32, 80, 80, 40, 10, 1, 0]
    for h in range(6, 1, -1):
        base = [(0, max(3, 2**(h-1)))]
        for extra in ([(h, 2)], [(h, 1), (h-1, 10)],
                      [(h-2, 8), (h-1, 1)], [(h-2, 4), (h-1, 6)]):
            yield interpolate(h, base + extra)
        if h == 6:
            yield interpolate(h, [(1, 32), (2, 80), (5, 1)])
            yield interpolate(h, [(1, 64), (5, 1)])
        else:
            yield interpolate(h, [(1, 32), (h-1, 1)])
    yield from ([3, 1], [2, 2], [0, 32])


def octic_rows():
    ambient = [0, 64, 192, 240, 160, 60, 12, 1, 0]
    yield ambient
    for h in range(7, 1, -1):
        finite = (0, 1 << (h-1))
        for start in [finite, (1, 64)]:
            yield interpolate(h, [start, (h-1, 12), (h, 1)])
            yield interpolate(h, [start, (h-1, 1), (h, 7 if h >= 6 else 6)])
            if h in (2, 3):
                yield interpolate(h, [start, (h-1, 8), (h, 3)])
        yield interpolate(h, [finite, (h-2, 36), (h-1, 3)])
        if h == 2:
            yield interpolate(h, [finite, (0, 12), (1, 7)])
        else:
            yield interpolate(h, [finite, (h-2, 28), (h-1, 7)])
        yield ambient[8-h:]
    yield from ([3, 1], [2, 3], [0, 64])


def general_rows():
    """Lower rows in descending dimension, without a seven-cycle assumption."""
    yield [0, 64, 192, 240, 160, 60, 12, 1, 0]
    for h in range(7, 1, -1):
        positive = [(0, 1 << (h-1))]
        if h == 2:
            yield [12, 1, 0]
        elif h <= 4:
            yield interpolate(h, positive + [(h-3, 20), (h-2, 12), (h-1, 1)])
        else:
            yield interpolate(h, positive + [(h-3, 60), (h-2, 12), (h-1, 1)])
            yield interpolate(h, positive + [(h-3, 20), (h-2, 24), (h-1, 2)])

        for initial in (positive, [(1, 64)]):
            if h == 2:
                yield interpolate(2, initial + [(1, 8), (2, 1)])
                yield interpolate(2, initial + [(1, 6), (2, 2)])
                yield interpolate(2, initial + [(1, 1), (2, 4)])
            elif h == 3:
                yield interpolate(3, initial + [(2, 8), (3, 1)])
                yield interpolate(3, initial + [(2, 7), (3, 2)])
                yield interpolate(3, initial + [(1, 8), (2, 6), (3, 2)])
                yield interpolate(3, initial + [(2, 1), (3, 4)])
            else:
                yield interpolate(h, initial + [(h-1, 12), (h, 1)])
                yield interpolate(h, initial + [(h-1, 11 if h >= 5 else 9), (h, 2)])
                yield interpolate(h, initial + [(h-1, 1), (h, 7)])
                s = h-1
                yield interpolate(h, initial + [(s-1, 2*s*(s-1)), (s, 2*s), (h, 2)])
    yield from ([4, 1], [2, 3], [0, 64])


def nonic_rows():
    # Read the ruled rows directly after expanding the binomials, before
    # log-concavity. Build the divisor rows by multiplying by H2+2H1
    # in reverse index order, starting with the line in dimension two.
    ruled = {
        2: [[14, 1, 0]],
        3: [[52, 14, 1, 0], [24, 20, 2, 0]],
        4: [[40, 44, 14, 1, 0], [40, 24, 20, 2, 0]],
        5: [[64, 104, 60, 14, 1, 0], [64, 56, 36, 26, 2, 0]],
        6: [[96, 208, 176, 72, 14, 1, 0], [96, 144, 128, 56, 26, 2, 0]],
        7: [[128, 352, 400, 240, 80, 14, 1, 0],
            [128, 352, 400, 240, 80, 26, 2, 0]],
    }
    proj = [0, 1, 0]
    for h in range(2, 9):
        proj = [2*x+y for x, y in zip(proj+[0], [0]+proj)]
        if h == 8:
            yield proj
            yield proj[1:]
            yield proj[:-1]
            break
        for row in ruled[h]:
            yield interpolate(h, list(enumerate(row)))
        yield [a*(128 >> (h-1)) for a in proj[:-1]]
        base = [(j, x+y) for j, (x, y) in enumerate(zip(proj, proj[1:]))]
        yield interpolate(h, base+[(h-1, 10), (h, 1)])
        yield interpolate(h, base+[(h-1, 8), (h, 2)]+([(1, 12)] if h == 3 else []))
        if h == 3:
            yield interpolate(h, base+[(2, 8), (3, 3)])
        yield interpolate(h, base+[(h, 4)])
    yield from ([5, 1], [2, 4], [0, 128])


def envelope(row, d=7):
    """Increasing start points of active lines in the minimum over weights."""
    h = len(row)-1
    lines = set()
    for j in range(41):
        D = degree(row, Q(j, 40))
        if D:
            m = round_root((10**6 * Q(h+1, h))**h / D, h)
            # Multiply by 40*10^9, then collect the coefficient of i.
            lines.add((m*(3*j-80), m*(1000*d*(40-j) + j)))
    hull = []
    for slope, intercept in sorted(lines, key=lambda pair: (-pair[0], pair[1])):
        if hull and hull[-1][0] == slope:
            continue
        while hull:
            a, b, start = hull[-1]
            crossing = Q(intercept-b, a-slope)
            if start is None or crossing > start:
                break
            hull.pop()
        hull.append((slope, intercept, crossing if hull else None))
    return hull


def check_envelopes(d, tuples, label, limit, expected, continuous):
    hulls = [(len(row)-1, envelope(row, d)) for row in tuples]
    last = 500*d - 1
    ends = {Q(1999), Q(last)}
    for _, hull in hulls:
        ends.update(x for _, _, x in hull[1:] if 1999 < x < last)

    def cost(i):
        # All lines at a given breakpoint share the denominator of i.
        n, den = i.numerator, i.denominator
        peak = [0]*(d+1)
        for h, hull in hulls:
            peak[h] = max(peak[h], min(a*n+b*den for a, b, _ in hull))
        total = sum(max(peak[h:]) for h in range(1, d+1))
        return Q(total, den)

    bound = max(cost(i) for i in ends)/(40*10**9)
    candidates = {j for x in ends for j in (floor(x), ceil(x))}
    worst = max((cost(j), j) for j in candidates)
    if bound >= limit or worst != expected or (bound, len(ends)-1) != continuous:
        raise ArithmeticError((bound, len(ends)-1, worst))
    print(label, "continuous bound", bound, "on", len(ends)-1, "intervals")
    print(label, "discrete maximum", Q(worst[0], 40*10**9), "at", worst[1])


def septic():
    check_envelopes(7, rows(), "Septic", Q("13.98"), (558897104814, 2047),
                    (Q(1376237880250569, 98496687500000), 604))


def octic():
    check_envelopes(8, octic_rows(), "Seven-cycle", Q("15.98"), (638697297952, 2237),
                    (Q(10014297433865311, 627169750000000), 1290))
    check_envelopes(8, general_rows(), "All octics", Q("15.95"), (637647598092, 2315),
                    (Q(2331920802143913, 146282687500000), 1614))


if __name__ == "__main__":
    sextic()
    septic()
    octic()
    check_envelopes(9, nonic_rows(), "All nonics", Q("17.96"), (718277826344, 2046),
                    (Q(1570336858859, 87450000000), 1126))

    # Compare inputs only after both calculations have their own certificates.
    # Missing a non-maximizing case need not change the answer.
    from collections import Counter
    from verify_binary_forms import nonic

    rows_by_dimension = Counter(tuple(v) for h in range(1, 10) for v in nonic(h))
    rows_by_case = Counter(map(tuple, nonic_rows()))
    if rows_by_dimension != rows_by_case or sum(rows_by_case.values()) != 42:
        raise ArithmeticError((rows_by_dimension - rows_by_case, rows_by_case - rows_by_dimension))
    print("Both nonic calculations use the same 42 tuples")
