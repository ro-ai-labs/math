"""Verify two centered-grid CCZ schedules. Run with Python 3.10+.

The local checks exhaust the coboundaries of one cube in all three slots.
The global checks use the entire CSS space in each slot for r = 2, 3, 4.
"""

from collections import Counter
from itertools import permutations, product

from verify_ccz import require, rowspace


REGULAR = "Pbr Plt BQr LUt BRV LTV".split()
SEAM_A = "LTU RVt Prt BRV BQr Pbl Pbb BVt TTU".split()
SEAM_B = "LTU RVt Qrt BRU BQr Pbl Pbb BQt TTU".split()

# Vertex order LL, LR, UL, UR, then the same corners one w step later.
# Edge orientations do not affect evaluation of binary coboundaries.
CORNERS = {
    "B": (0, 1), "T": (2, 3), "L": (0, 2), "R": (1, 3),
    "b": (4, 5), "t": (6, 7), "l": (4, 6), "r": (5, 7),
    "P": (0, 4), "Q": (1, 5), "U": (2, 6), "V": (3, 7),
}


def local_checks():
    # Fix the last vertex potential to zero. The other seven bits give
    # all 128 distinct exact edge cochains on the cube.
    exact = [frozenset(e for e, (u, v) in CORNERS.items()
                       if ((word >> u) ^ (word >> v)) & 1)
             for word in range(128)]
    require(len(set(exact)) == 128, "cube coboundary count")
    # Evaluate the third slot on all 128 cochains simultaneously.
    column = {e: sum(1 << i for i, row in enumerate(exact) if e in row)
              for e in CORNERS}
    old = REGULAR + "Vtt TUt TTV".split()
    boundary = "BTT RTT btt rtt".split()
    for seam, terms in ((SEAM_A, boundary), (SEAM_B, boundary + ["BRT", "brt"])):
        residual = old + seam + terms
        for first, second in product(exact, repeat=2):
            bits = 0
            for x, y, z in residual:
                if x in first and y in second:
                    bits ^= column[z]
            require(bits == 0, ("seam identity", seam, first, second, bits))
    print("Both telescoping identities verified on", 128**3, "triples each")


def pattern(r, depth, x, i):
    """Return horizontal orientation, ordered triples, and their colors."""
    wrap = i == r-1
    if depth == 3:
        if wrap:
            return True, SEAM_A, "010102122"
        return True, REGULAR, "100210" if i == r-2 else "100110"
    require(depth == 4, ("unsupported depth", depth))
    if x < r-1:
        return True, REGULAR, "210031" if wrap else "100210"
    if x == r-1:
        return (True, SEAM_A, "212101030") if wrap else (True, REGULAR, "123123")
    if x < 2*r-1:
        return False, REGULAR, "211203" if wrap else "032001"
    return (True, SEAM_B, "020203013") if wrap else (True, REGULAR, "120312")


def verify(r, depth):
    """Build cells by their vertex sets, including the wrap translation."""
    D = 2*r
    vertices = list(product(range(D), range(r), range(D)))
    number = {q: i for i, q in enumerate(vertices)}
    m = len(vertices)

    def h(q):
        x, i, j = q
        return ((x+1) % D, i, j)

    def v(q):
        x, i, j = q
        if i == r-1:
            return (D-1-x, 0, (j+r) % D)
        return (x, i+1, j)

    def w(q):
        x, i, j = q
        return (x, i, (j+1) % D)

    # Row numbers m, m+1, m+2 represent the logical cochains F,Y,Z.
    # Earlier rows are the X checks at each vertex.
    rows = [0]*(m+3)
    edge = {}
    columns = []
    for axis, step in enumerate((h, v, w)):
        for q in vertices:
            x, i, j = q
            end = step(q)
            endpoints = frozenset((q, end))
            require(len(endpoints) == 2 and endpoints not in edge,
                    ("loop or repeated edge", q, end))
            idx = len(edge)
            edge[endpoints] = idx
            active = [number[q], number[end]]
            if axis == 0 and x == D-1:
                active.append(m)
            if (axis == 2 and j == D-1) or (axis == 1 and i == r-1 and j >= r):
                active.append(m+1)
            if axis == 1 and i == r-1:
                active.append(m+2)
            for row in active:
                rows[row] |= 1 << idx
            columns.append(active)
    require(len(edge) == 3*m, ("edge count", r, len(edge)))
    faces = set()
    gates = set()
    occupied = [set() for _ in range(depth)]
    for q in vertices:
        x, i, _ = q
        positive, triples, colors = pattern(r, depth, x, i)
        ll, lr = (q, h(q)) if positive else (h(q), q)
        ul, ur = v(ll), v(lr)
        # A change in the horizontal orientation across this square
        # is precisely where a seam correction is required.
        top = v(h(q)) if i == r-1 else v(q)
        top_positive = pattern(r, depth, top[0], top[1])[0]
        directed_top = (top, h(top)) if top_positive else (h(top), top)
        require(directed_top == ((ul, ur) if triples == REGULAR else (ur, ul)),
                ("seam orientation", r, depth, q))
        lower = (ll, lr, ul, ur)
        cube = lower + tuple(w(point) for point in lower)
        require(len(set(cube)) == 8, ("degenerate cube", r, q))
        ids = {e: edge[frozenset((cube[left], cube[right]))]
               for e, (left, right) in CORNERS.items()}
        for face in ("BLRT", "blrt", "BbPQ", "TtUV", "LlPU", "RrQV"):
            faces.add(sum(1 << ids[e] for e in face))
        for triple, color in zip(triples, colors, strict=True):
            gate = tuple(ids[e] for e in triple)
            require(gate not in gates, ("repeated gate", r, depth, gate))
            gates.add(gate)
            layer = occupied[int(color)]
            for slot, qubit in enumerate(gate):
                require((slot, qubit) not in layer,
                        ("layer conflict", r, depth, q, triple, color, slot, qubit))
                layer.add((slot, qubit))
    expected = 6*m + (3*m//r if depth == 3 else 12*r)
    require(len(gates) == expected, ("gate count", r, depth, len(gates), expected))
    require(all(occupied) and sum(map(len, occupied)) == 3*expected,
            ("layer occupancy", r, depth))
    if depth == 3:
        # Test each marginal used by the flagged phase fault comparison.
        for slot in range(3):
            incidence = Counter(gate[slot] for gate in gates)
            for idx, (_, i, _) in enumerate(vertices):
                require(incidence[idx] == 2 + (i in (0, r-1)), ("h incidence", slot, idx))
                require(incidence[m+idx] == 2, ("v incidence", slot, idx))
                require(incidence[2*m+idx] == 2 + (i == (r-1 if slot == 0 else 0)),
                        ("w incidence", slot, idx))
    require(len(faces) == 3*m and all(f.bit_count() == 4 for f in faces),
            ("face count or weight", r))
    require(all(row.bit_count() == 6 for row in rows[:m]), ("star weight", r))
    require(all((row & f).bit_count() % 2 == 0 for row in rows for f in faces),
            ("face pairing", r))
    require(len(rowspace(rows[:m])) == m-1, ("star rank", r))
    require(len(rowspace(rows)) == 3*m-len(rowspace(faces)) == m+2,
            ("kernel dimension", r))

    # The rows span ker H_Z by the dimension check. Evaluate all triples
    # of rows, including every check in every slot. A set contains exactly
    # the nonzero entries of the binary tensor after cancellation.
    actual = set()
    for a, b, c in gates:
        actual.symmetric_difference_update(product(columns[a], columns[b], columns[c]))
    target = set(permutations((m, m+1, m+2))) | set(permutations((m, m, m+1)))
    require(actual == target, ("logical tensor", r, depth, len(actual ^ target)))
    print(f"r={r} n={3*m} depth={depth} CCZs={len(gates)}",
          "layers", [len(touched)//3 for touched in occupied],
          "full descent and nine logical entries verified")


if __name__ == "__main__":
    for grid in (2, 3, 4):
        for layers in (3, 4):
            verify(grid, layers)
    local_checks()
