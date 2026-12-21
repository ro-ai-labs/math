"""Finite checks for the one-moving-branch lemma.

Count transposition products in degrees 4, 5 and 6. Independently traverse
the moving-point orbits in degrees 4 and 5 (also 6 with --full), and verify the cubic example.
The general monodromy and arithmetic arguments are in nonic_covers.tex.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def append_edge(state, edge):
    # Right multiplication swaps two arguments of a permutation.
    # Record the connected components of the transposition graph as well.
    perm, blocks = state
    i, j = edge
    values = list(perm)
    values[i], values[j] = perm[j], perm[i]
    if blocks[i] != blocks[j]:
        a, b = sorted((blocks[i], blocks[j]))
        blocks = tuple(a if x == b else x for x in blocks)
    return tuple(values), blocks


def counts(m):
    identity = tuple(range(m))
    edges = list(combinations(identity, 2))
    r = 2*m-2
    partial = Counter({(identity, identity): 1})
    for _ in range(r-2):
        new = Counter()
        for state, count in partial.items():
            for s in edges:
                new[append_edge(state, s)] += count
        partial = new

    # For each possible last pair, its reversed product is the permutation
    # required from the prefix. Keep only connected completed graphs.
    endings = {}
    for s in edges:
        for t in edges:
            target, _ = append_edge(append_edge((identity, identity), t), s)
            endings.setdefault(target, []).append((s, t))
    totals = Counter()
    for state, count in partial.items():
        for s, t in endings.get(state[0], ()):
            perm, blocks = append_edge(append_edge(state, s), t)
            require(perm == identity, "product")
            if blocks == (0,)*m:
                totals[len(set(s) & set(t))] += count
    # Connected transposition tuples generate S_m, so relabelling acts freely.
    require(all(n % factorial(m) == 0 for n in totals.values()), "labelling")
    total = sum(totals.values())//factorial(m)
    share = totals[1]//factorial(m)
    require(total*factorial(m) == factorial(r)*m**(m-3), "identity profile")
    fraction = Fraction(share, total)
    require(fraction == Fraction(27*(m-2), 4*m*(2*m-3)), "three-cycle profile")
    excess = Fraction(2*(r-1), 3)*fraction-2
    require(excess == Fraction(5*m-18, 2*m) > 0, "Riemann-Hurwitz excess")
    print(f"Degree {m}: {total} covers, {share} sharing, excess {excess}")
    return total, share


def conjugate(s, t):
    # Encode a transposition by its two bits. Conjugate s by t.
    return s ^ t if s != t and s & t else s


def push(state, i):
    # Bring the last strand next to i, turn once about i, and return.
    edges = list(state)
    last = len(edges)-1
    for k in range(last-1, i, -1):
        s, t = edges[k], edges[k+1]
        edges[k], edges[k+1] = t, conjugate(s, t)
    for _ in range(2):
        s, t = edges[i], edges[i+1]
        edges[i], edges[i+1] = t, conjugate(s, t)
    for k in range(i+1, last):
        s, t = edges[k], edges[k+1]
        edges[k], edges[k+1] = conjugate(t, s), s
    return bytes(edges)


def moving_orbit(m, total, share):
    # Take the least simultaneous relabelling. Its first edge must be 0b11.
    tables = {}
    for perm in permutations(range(m)):
        table = bytearray(range(256))
        for i, j in combinations(range(m), 2):
            edge = (1 << i) | (1 << j)
            table[edge] = (1 << perm[i]) | (1 << perm[j])
            if table[edge] == 3:
                tables.setdefault(edge, []).append(table)

    def canonical(edges):
        return min(edges.translate(table) for table in tables[edges[0]])

    # The doubled path is connected and has product one.
    seed = canonical(bytes(3 << i for i in range(m-1) for _ in range(2)))
    seen, pending = {seed}, [seed]
    moved = [0]*(len(seed)-1)
    while pending:
        state = pending.pop()
        for i in range(len(moved)):
            raw = push(state, i)
            if raw == state:
                continue
            image = canonical(raw)
            if image != state:
                require(push(push(raw, i), i) == state,
                        ("meridian cycle length", m, i))
                moved[i] += 1
            if image not in seen:
                seen.add(image)
                pending.append(image)
    require(len(seen) == total, ("moving orbit", m, len(seen)))
    require(moved == [share]*len(moved), ("meridian counts", m, moved))
    genus = 1 - len(seen) + Fraction(sum(moved), 3)
    require(genus == {4: 16, 5: 2941, 6: 544321}[m], ("moving genus", m))
    print(f"Degree {m}: one moving-point orbit of size {len(seen)}, genus {genus}")


def cubic():
    # N(z)/D(z) has local degree two at infinity. Check the derivative
    # numerator by interpolation in z and b (degrees at most 3 and 2).
    values = set()
    for b in range(1, 11):
        a = 2*b+3
        d = b*(b+2)
        for z in range(4):
            num = z**2*(a-(b+2)*z)
            deriv = 2*a*z-3*(b+2)*z**2
            require(deriv*(b*z+1)-b*num == 2*z*(1-z)*(d*z+a),
                    ("critical polynomial", b, z))
        c = Fraction(-a, d)
        value = c**2*(a-(b+2)*c)/(b*c+1)
        # Clearing b^3(b+2) d^3 (bc+1) gives degree at most nine in b.
        require(value == Fraction(-a**3, b**3*(b+2)), ("critical value", b))
        require(value not in (0, 1), "collision with fixed values")
        values.add(value)
    require(len(values) == 10, "varying fourth branch value")
    print("Cubic critical polynomial and fourth value verified by interpolation")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also traverse all 1088640 degree-six covers")
    args = parser.parse_args()
    for degree in (4, 5):
        moving_orbit(degree, *counts(degree))
    sextic = counts(6)
    require(sextic == (1088640, 544320), "sextic Hurwitz fibre")
    if args.full:
        moving_orbit(6, *sextic)
    cubic()
