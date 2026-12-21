"""Rational bounds for the two specified flagged-phase circuits (Python 3.10+)."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def closing_fibers(D, centered, z, i, j):
    """Count x in Z/D for which (z,i,j) closes with nonzero displacement."""
    r = D//2
    if centered:
        if i % r or (i+j) % D:
            return 0
        reflects = (i//r) % 2
    else:
        if (i+(D-1)*j) % (D*r):
            return 0
        reflects = i % 2
    if reflects:
        return 2*(z % 2)
    return D if z % D == 0 and (z or i or j) else 0


@cache
def walk_sums(D, centered, extra=6):
    """Weight each step by its incidence, before any factors of q."""
    require(D >= 4 and D % 2 == 0 and extra >= 0)
    r = D//2
    rows = r if centered else 1
    base_starts_per_row = D*r//rows
    counts = [0]*(D+extra+1)
    for start in range(rows):
        layer = {(0, 0, 0): 1}
        for length in range(1, len(counts)):
            following = defaultdict(int)
            for (z, i, j), weight in layer.items():
                row = (start+i) % rows
                # Choose w incidence three at row zero. Reflecting the row
                # labels sends the other marginal to this one.
                h = 2 + (row in (0, r-1)) if centered else 4
                w = 2 + (row == 0) if centered else 3
                for sign in (-1, 1):
                    following[z+sign, i, j] += h*weight
                    following[z, i+sign, j] += 2*weight
                    following[z, i, j+sign] += w*weight
            layer = following
            counts[length] += base_starts_per_row * sum(
                val * closing_fibers(D, centered, *delta) for delta, val in layer.items()
            )
    require(not any(counts[:D]), D, centered, counts)
    return tuple(Q(val, 2*length) for length, val in enumerate(counts) if length >= D)


def trace_check(D, centered, extra=6):
    """Check all short coefficients using weighted adjacency on the quotient.

    Subtract the weight of walks with zero lift displacement. This does not
    use the period test, closing-fiber counts or the lifted walk recurrence.
    """
    r, b = D//2, D**2//2
    rows, width = (r, D) if centered else (1, b)
    m = b*D

    def vertex(x, row, j):
        return (x % D)*b + row*width + j % width

    graph = [[] for _ in range(m)]
    for x in range(D):
        for row in range(rows):
            for j in range(width):
                a = vertex(x, row, j)
                if centered:
                    v = (vertex(x, row+1, j) if row+1 < r else
                         vertex(-1-x, 0, j+r))
                    w = vertex(x, row, j+1)
                    # Use the other exceptional w row in this calculation.
                    h_cost, w_cost = 2+(row in (0, r-1)), 2+(row == r-1)
                else:
                    v = vertex(-1-x, 0, j+1)
                    w = vertex(x, 0, j+D-1)
                    h_cost, w_cost = 4, 3
                for target, cost in ((vertex(x+1, row, j), h_cost), (v, 2), (w, w_cost)):
                    graph[a].append((target, cost))
                    graph[target].append((a, cost))

    closed = [0]*(D+extra+1)
    for start in range(rows):
        # Translation in j preserves all edge incidences.
        for x in range(D):
            origin = vertex(x, start, 0)
            layer = {origin: 1}
            for length in range(1, len(closed)):
                following = defaultdict(int)
                for a, val in layer.items():
                    for target, cost in graph[a]:
                        following[target] += val*cost
                closed[length] += width*following.get(origin, 0)
                layer = following

        # A contractible walk needs net zero in each axis on the cover.
        # Keep the signed v height but only the unsigned h and w counts.
        # Both sets of signs can be chosen independently at the end.
        counts = {(0, 0, 0): 1}
        for length in range(1, len(closed)):
            following = defaultdict(int)
            for (height, h, w), val in counts.items():
                row = (start+height) % rows
                h_cost = 2 + (row in (0, r-1)) if centered else 4
                w_cost = 2 + (row == r-1) if centered else 3
                following[height+1, h, w] += 2*val
                following[height-1, h, w] += 2*val
                following[height, h+1, w] += h_cost*val
                following[height, h, w+1] += w_cost*val
            counts = following
            closed[length] -= width*D*sum(
                val * comb(h, h//2) * comb(w, w//2)
                for (height, h, w), val in counts.items()
                if height == 0 and h % 2 == w % 2 == 0
            )
    padded = (0,)*D + walk_sums(D, centered, extra)
    require(all(a == 2*i*c for i, (a, c) in enumerate(zip(closed, padded, strict=True))),
            "trace mismatch", D, centered)


def minimum_sum(D, centered, p2, p3, p4):
    """Sum over minimum supports in one block with the given weights."""
    r = D//2
    b = r*D
    if centered:
        # Fibers, pure v cycles and pure w cycles, respectively.
        return D*(2*p3**D + (r-2)*p2**D) + b*p2**D + D*(p3**D + (r-1)*p2**D)
    v = 2*(r//2)
    return b*(p4**D + comb(D, v)*p2**v*p3**(D-v))


def interval(D, centered, q):
    """Lower and upper bounds for the whole three-block operation."""
    ceiling = 3 if centered else 4
    m = D**3//2
    a = minimum_sum(D, centered, 1, 1, 1)
    pts = [1-(1-q)**j for j in (2, 3, 4)]
    single = minimum_sum(D, centered, *pts)
    lower = single*(1-a*(ceiling*q)**D-20*D*(ceiling*q)**2)
    weights = walk_sums(D, centered)
    require(weights[0] == minimum_sum(D, centered, 2, 3, 4), D, centered, weights[0])
    short = sum(c*q**length for length, c in enumerate(weights, D))
    L = D+len(weights)
    ratio = 5*ceiling*q
    require(0 < ratio < 1)
    tail = Q(6*m, 10*L)*ratio**L/(1-ratio)
    upper = 3*(short+tail)
    require(0 < lower <= upper < 1, D, centered, q, lower, upper)
    return lower, upper


# Strict, outward bounds for the whole interval [0.00485, 0.005].
# The manuscript displays the entries as (low, high)*10^(-exponent).
# The order in each row is centered, cyclic.
BOUNDS = {
    4: ((621, 2480, 9), (198, 753, 8)),
    6: ((190, 926, 12), (193, 804, 11)),
    8: ((501, 3280, 16), (138, 643, 14)),
    10: ((124, 1260, 19), (110, 620, 17)),
    12: (None, (628, 12800, 21)),
}


def check_targets():
    lower_q, upper_q = Q(97, 20000), Q(1, 200)
    certified = {}
    for D, row in BOUNDS.items():
        for centered, bounds in zip((True, False), row, strict=True):
            if bounds is None:
                continue
            trace_check(D, centered)
            lo, hi, exponent = bounds
            lo, hi = Q(lo, 10**exponent), Q(hi, 10**exponent)
            lower = interval(D, centered, lower_q)[0]
            upper = interval(D, centered, upper_q)[1]
            require(lo < lower <= upper < hi, D, centered, lower, upper)
            certified[D, centered] = (lo, hi)

    for power, first in ((9, 6), (12, 8), (15, 10)):
        target = Q(1, 10**power)
        for centered, D in ((True, first), (False, first+2)):
            require(all(certified[d, centered][0] > target for d in range(4, D, 2)))
            require(certified[D, centered][1] < target)
            m = D**3//2
            gates = 6*m + 6*m//D if centered else 9*m
            print(f"target=1e-{power} centered={centered} first D={D} n={3*m} gates={gates}")


if __name__ == "__main__":
    check_targets()
