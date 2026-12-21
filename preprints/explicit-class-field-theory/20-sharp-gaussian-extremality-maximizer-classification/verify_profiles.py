#!/usr/bin/env python3
"""Paper 20. Exact angular profiles for primary Gaussian multiples of five.

Use X=|r|, Y=|s|. A line (a,b) represents a*X+b*Y, and a breakpoint
is a value of Y/X. We compare the signed slopes from all small splits
with the proposed envelope, and check its witnesses in both orientations.
Weights are conditional on primarity and divisibility by five.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import prod

from verify_multiples import _mul, _norm, _splits
from verify_paper20 import (
    IndepGaussianEngine,
    _indep_divmod_down,
    _indep_egcd,
    _indep_phi,
    _indep_s5_tags,
    require,
    verify_zero_assert_and_float_ast,
)

ZERO, ONE, LEVEL = (0, 0), (1, 0), (2, 2)
SPLIT = ((3, 2), (1, 4), (1, 6))
PRIMES = ((3, 0),) + tuple((a, sign * b) for a, b in SPLIT for sign in (1, -1))
LINES = {
    "A": (F(4, 50), F(3, 50)),
    "B": (F(0), F(1, 4)),
    "C": (F(1, 12), F(1, 12)),
    "D+": (F(5, 52), F(1, 52)),
    "D-": (F(5, 52), F(-1, 52)),
    "H": (F(2, 26), F(3, 26)),
    "F+": (F(4, 34), F(1, 34)),
    "F-": (F(4, 34), F(-1, 34)),
    "G+": (F(6, 74), F(1, 74)),
    "G-": (F(6, 74), F(-1, 74)),
}
BREAKS = {
    ("F+", "H", "B"): (F(9, 19), F(4, 7)),
    ("F-", "H", "B"): (F(9, 32), F(4, 7)),
    ("D+", "H", "B"): (F(1, 5), F(4, 7)),
    ("F+", "B"): (F(8, 15),),
    ("F-", "C", "B"): (F(7, 23), F(1, 2)),
    ("D-", "C", "B"): (F(1, 8), F(1, 2)),
    ("C", "B"): (F(1, 2),),
    ("F-", "B"): (F(8, 19),),
    ("D-", "A", "B"): (F(21, 103), F(8, 19)),
    ("G+", "A", "B"): (F(1, 43), F(8, 19)),
    ("G-", "A", "B"): (F(1, 68), F(8, 19)),
    ("A", "B"): (F(8, 19),),
}


def divides(p, z):
    return _indep_divmod_down(z, p)[1] == ZERO


def crt_modulus(blocked, eps):
    """Choose one large primary multiple of five in the requested sector.

    A blocked prime has residue zero. For each unblocked prime choose
    residue one out of the N(prime) - 1 possible nonzero residues.
    """
    conditions = [(LEVEL, ONE), ((5, 0), ZERO)]
    conditions.extend((p, ZERO if p in blocked else ONE) for p in PRIMES)
    c, period = ZERO, ONE
    for p, target in conditions:
        (g, h), u, _ = _indep_egcd(period, p)
        require(g * g + h * h == 1, f"Noncoprime CRT factors {period}, {p}")
        diff = target[0] - c[0], target[1] - c[1]
        step = _mul(period, _mul(_mul(u, (g, -h)), diff))
        period = _mul(period, p)
        _, c = _indep_divmod_down((c[0] + step[0], c[1] + step[1]), period)
    shift = _norm(period)
    c = c[0] + shift, c[1] + eps * shift
    require(c[0] > 10000 and eps * c[1] > 0, f"Bad CRT sector at {c}")
    for p, target in conditions:
        require(divides(p, (c[0] - target[0], c[1] - target[1])), f"CRT failed at {p}")
    return c


def shear_table(engine):
    table = {}
    for i, (a, _, n, _) in enumerate(engine.states):
        vector = engine.l1[i], engine.li[i]
        require(table.setdefault((a, n), vector) == vector, "Shear depends on second column")
    return table


def slope(table, n, d):
    """Since a and c are primary, mc-na=d gives m = n+d modulo the level."""
    m = _indep_phi(n[0] + d[0], n[1] + d[1])
    v = table[m, _indep_phi(*n)]
    w = _mul(n, d)
    x, y = _mul(w, v)
    return F(x, 4 * _norm(w)), F(y, 4 * _norm(w))


def split_rows(table):
    """Compare the congruence enumerator with a direct list of norm products."""
    indexed = {
        (n, d)
        for n, rows in _splits()
        for pairs in rows.values()
        for _, d in pairs
        if _norm(n) % 2 or _norm(d) % 2
    }
    rows = {}
    for x, y, u, v in product(range(1, 7), range(7), range(-6, 7), range(-6, 7)):
        n, d = (x, y), (u, v)
        if not 5 <= _norm(n) * _norm(d) <= 37:
            continue
        if not (_norm(n) % 2 or _norm(d) % 2):
            continue
        if any(divides(p, n) != divides(p, d) for p in ((1, 2), (1, -2))):
            continue
        rows[n, d] = slope(table, n, d)
        for unit in ((-1, 0), (0, 1), (0, -1)):
            rotated = slope(table, _mul(unit, n), _mul(unit, d))
            require(rotated == rows[n, d], f"Unit rotation changed slope at {n}, {d}")
    require(rows.keys() == indexed and len(rows) == 200, "Incomplete split list")
    return rows


def full_lines(rows, blocked, eps):
    """Outer bound. We deliberately retain both primes over 29 even
    when one divides c. Neither is needed for the matching lower bound.
    """
    yield LINES["B"]
    for (n, d), (a, b) in rows.items():
        if any(divides(p, n) != divides(p, d) for p in blocked):
            continue
        yield a, eps * b
        yield -a, -eps * b


def witnesses(blocked, eps):
    """Give d for n=1 and k=-d. Prefer the favorable prime when available."""
    if (3, 0) not in blocked:
        yield "C", (0, -3 * eps)
    for a, b in SPLIT:
        for sigma in (-eps, eps):
            if (a, sigma * b) in blocked:
                continue
            sign = "+" if sigma == -eps else "-"
            if b == 2:
                yield "D" + sign, (2, -3 * sigma)
                if sign == "+":
                    yield "H", (3, 2 * sigma)
            elif b == 4:
                yield "F" + sign, (1, 4 * sigma)
            else:
                yield "G" + sign, (-1, -6 * sigma)
            break


def check_witness(engine, table, c, eps, name, n, d, k):
    """Check the actual column, its signed slope, and exclusion from S5."""
    x, y = _mul(n, k)
    m, rem = _indep_divmod_down((x + d[0], y + d[1]), c)
    require(rem == ZERO and _norm(_indep_egcd(m, n)[0]) == 1, f"Bad split for {name}")
    value = engine.eval_k_plus_full_matrix(k, c)
    require(value is not None, f"Nonunit {k} at {c}")
    require(not _indep_s5_tags(k, c), f"Collision with S5 at {k}, {c}")
    a, b = slope(table, n, d)
    require(LINES[name] in ((a, eps * b), (-a, -eps * b)), f"Wrong orientation for {name}")
    # Keep the split fixed and test the signed increments on two independent
    # steps in the progression. Here c increases by nd*t and k by md*t.
    for t in (LEVEL, (-2, 2)):
        dr, ds = _mul(_mul(n, d), t)
        dx, dy = _mul(_mul(m, d), t)
        new_k, new_c = (k[0] + dx, k[1] + dy), (c[0] + dr, c[1] + ds)
        observed = engine.eval_k_plus_full_matrix(new_k, new_c)
        require(observed == value + a * dr + b * ds, f"Bad increment at {k}, {c}, {t}")


def simple_lines(engine, table, blocked, eps):
    c = crt_modulus(blocked, eps)
    # The base contribution comes from an inverse of 1+i.
    (g, h), u, _ = _indep_egcd((1, 1), c)
    require(g * g + h * h == 1, "Even modulus")
    check_witness(engine, table, c, eps, "B", (1, 1), (-1, 0), _mul(u, (g, -h)))
    yield "B"

    # For n=d=π choose m=±2 with m(c/π) != 1 modulo π. The two
    # candidates cannot both be forbidden, and give the same shear.
    pi = 1, 2 * eps
    z, rem = _indep_divmod_down(c, pi)
    require(rem == ZERO, "Missing prime above five")
    choices = ((m * z[0] - 1, m * z[1]) for m in (2, -2))
    k = next((candidate for candidate in choices if not divides(pi, candidate)), None)
    require(k is not None and _indep_phi(*k) == ONE, "No primary witness for norm product 25")
    check_witness(engine, table, c, eps, "A", pi, pi, k)
    yield "A"

    for name, d in witnesses(blocked, eps):
        require(
            any(_norm(p) == _norm(d) and divides(p, d) for p in PRIMES),
            f"Unknown prime associate {d}",
        )
        require(not any(divides(p, d) for p in blocked), f"Unavailable {name}")
        check_witness(engine, table, c, eps, name, ONE, d, (-d[0], -d[1]))
        yield name


def envelope(lines):
    """Exact upper envelope on t >= 0. Keep one intercept per slope and
    remove each segment whose interval becomes empty at the next crossing.
    """
    intercepts = {}
    for a, b in lines:
        intercepts[b] = max(a, intercepts.get(b, a))
    segments = []
    for b, a in sorted(intercepts.items()):
        while segments:
            start, (x, y) = segments[-1]
            crossing = F(x - a, b - y)
            if crossing > start:
                break
            segments.pop()
        else:
            crossing = F(0)
        segments.append((crossing, (a, b)))
    return tuple(segments)


def verify_two_rays():
    """Compare the equality patterns on every face of the line arrangement.

    On an open cell the order of the ten lines is fixed, so the set of
    indistinguishable pairs of profiles is constant. Retain the vertices
    separately because a tie at a single slope matters for injectivity.
    """
    vertices = {F(0)}
    for (a, b), (c, d) in combinations(LINES.values(), 2):
        if b != d:
            root = F(c - a, b - d)
            if root > 0:
                vertices.add(root)
    cuts = sorted(vertices)
    probes = vertices | {F(s + t, 2) for s, t in zip(cuts, cuts[1:])} | {cuts[-1] + 1}
    ties = {}
    for t in probes:
        values = [max(LINES[k][0] + LINES[k][1] * t for k in row) for row in BREAKS]
        ties[t] = {(i, j) for i, j in combinations(range(len(values)), 2)
                   if values[i] == values[j]}
    for s, t in combinations_with_replacement(sorted(probes), 2):
        separate = ties[s].isdisjoint(ties[t])
        criterion = 0 < s < F(1, 68) and F(9, 19) < t < F(1, 2)
        require(separate == criterion, f"Two-ray criterion failed at {s}, {t}")
    return len(probes)


def verify_profiles():
    engine = IndepGaussianEngine()
    table = shear_table(engine)
    rows = split_rows(table)
    labels = {line: name for name, line in LINES.items()}
    weights = Counter()
    # Each Gaussian prime gives one zero and N(p)-1 nonzero classes.
    # The CRT factors for the level and five are fixed by conditioning.
    total = prod(_norm(p) for p in PRIMES)
    require(len(PRIMES) == 7 and total == 601769961, "Unexpected CRT period")
    for bits in product((False, True), repeat=len(PRIMES)):
        blocked = {p for p, bit in zip(PRIMES, bits) if bit}
        count = prod(1 if p in blocked else _norm(p) - 1 for p in PRIMES)
        for eps in (1, -1):
            names = tuple(simple_lines(engine, table, blocked, eps))
            hull = envelope(LINES[name] for name in names)
            actual = envelope(full_lines(rows, blocked, eps))
            require(hull == actual, f"Envelope mismatch {bits}, {eps}")
            profile = tuple(labels[v] for _, v in hull)
            require(profile in BREAKS, f"Unexpected profile {profile}")
            require(tuple(t for t, _ in hull[1:]) == BREAKS[profile], f"Breaks for {profile}")
            weights[eps, profile] += F(count, total)
    require(len(weights) == 24, "Missing profile or orientation")
    result = {key: weights[1, key] for key in BREAKS}
    require(all(w == weights[-1, key] for key, w in result.items()), "Conjugate masses differ")
    require(sum(result.values()) == 1, "CRT weights do not sum to one")
    return result


def main():
    verify_zero_assert_and_float_ast()
    result = verify_profiles()
    print("128 divisibility patterns, both orientations, 12 angular profiles")
    print(f"Two-ray criterion verified on all ordered pairs of {verify_two_rays()} slope cells")
    print("Winners       Breakpoints     Conditional weight")
    for names, weight in result.items():
        breaks = ", ".join(map(str, BREAKS[names]))
        print(f"{' '.join(names):14}{breaks:16}{weight}")


if __name__ == "__main__":
    main()
