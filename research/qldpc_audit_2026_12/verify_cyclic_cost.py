"""Direct cyclic-grid check of the seam move in cyclic_cost.tex (Python 3.10+)."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb

from verify_target import closing_fibers
from itertools import permutations, product

from verify_glide import TARGET, rank, require


def color_count(gates):
    # Color the conflict graph in order of decreasing saturation, degree,
    # then increasing triple index. Each queue entry is kept until used.
    import heapq
    uses = defaultdict(list)
    for i, gate in enumerate(gates):
        for hit in enumerate(gate):
            uses[hit].append(i)
    neighbors = [set(j for hit in enumerate(gate) for j in uses[hit])-{i}
                 for i, gate in enumerate(gates)]
    colors, blocked = [-1]*len(gates), [set() for _ in gates]
    heap = [(0, -len(row), i) for i, row in enumerate(neighbors)]
    heapq.heapify(heap)
    while heap:
        _, _, i = heapq.heappop(heap)
        if colors[i] >= 0:
            continue
        c = 0
        while c in blocked[i]:
            c += 1
        colors[i] = c
        for j in neighbors[i]:
            if colors[j] == -1 and c not in blocked[j]:
                blocked[j].add(c)
                heapq.heappush(heap, (-len(blocked[j]), -len(neighbors[j]), j))
    require(all(len({colors[i] for i in row}) == len(row) for row in uses.values()), "conflict")
    return max(colors)+1


def longer_cycles(D, q, maxima):
    """Cover counts from D+1 to D+10, then the nonbacktracking bound."""
    b = D*D//2
    h, v, w = maxima
    layer = {(0, 0, 0): 1}
    total = Q(0)
    L = D+11
    for length in range(1, L):
        next_layer = defaultdict(int)
        for (x, y, z), count in layer.items():
            for sign in (-1, 1):
                next_layer[x+sign, y, z] += h*count
                next_layer[x, y+sign, z] += v*count
                next_layer[x, y, z+sign] += w*count
        layer = next_layer
        if length > D:
            coeff = sum(t*closing_fibers(D, False, *key) for key, t in layer.items())
            total += Q(3*b, 2*length)*coeff*q**length
    top = 5*max(maxima)*q
    return total + Q(18*b*D, 10*L)*top**L/(1-top)


def verify(r):
    D, b, d = 2*r, 2*r*r, 2*r-1
    m = b*D
    vertices = list(product(range(D), range(b)))
    index = {v: i for i, v in enumerate(vertices)}
    steps = (lambda x, j: ((x+1) % D, j),
             lambda x, j: (D-1-x, (j+1) % b),
             lambda x, j: (x, (j+d) % b))
    edges, columns, rows = {}, [], [0]*(m+3)
    for vertex in vertices:
        x, j = vertex
        for direction, fn in enumerate(steps):
            end = fn(x, j)
            pair = frozenset((vertex, end))
            require(len(pair) == 2 and pair not in edges, "edge collision")
            col = [index[vertex], index[end]]
            if direction == 0 and x == d:
                col.append(m)
            if direction and j+(1 if direction == 1 else d) >= b:
                col.append(m+1)
            if direction == 2:
                col.append(m+2)
            for i in col:
                rows[i] |= 1 << len(edges)
            edges[pair] = len(edges)
            columns.append(col)
    require(rank(rows) == m+2 and rank(rows[:m]) == m-1, "wrong X basis")

    def edge(p, q):
        return edges[frozenset((p, q))]

    def move(p, axis):
        return steps[axis](*p)

    # A shortest unreflected cycle, recorded in the orientation cover.
    iv, iw = (r, r) if r % 2 == 0 else (1-r, r+1)
    seam, j, flip = {}, 0, False
    for axis, sign in [(1, 1 if iv > 0 else -1)]*abs(iv) + [(2, 1)]*iw:
        if sign < 0:
            j, flip = (j-1) % b, not flip
        seam[axis, j] = flip
        if sign > 0:
            j, flip = (j+(1 if axis == 1 else d)) % b, flip ^ (axis == 1)
    require((j, flip, len(seam)) == (0, False, D), "seam did not close")

    # For every dual step solve the frame transition across the shared edge.
    signs = {0: False}
    queue = [0]
    for j in queue:
        for delta, axis in ((1, 2), (d, 1)):
            k = (j+delta) % b
            expected = signs[j] ^ (axis == 2) ^ ((axis, k) in seam)
            if k not in signs:
                queue.append(k)
                signs[k] = expected
            require(signs[k] == expected, "orientation mismatch")

    faces, mixed, extra = set(), [], []
    for x, j in vertices:
        reverse = signs[j] if x in (r-1, d) else x >= r
        low = (x, j)
        base = (low, move(low, 0))
        if reverse:
            base = base[::-1]

        def corner(bits):
            here = base[bits & 1]
            for a in (1, 2):
                if bits & (1 << a):
                    here = move(here, a)
            return here

        for order in permutations(range(3)):
            i, _, k = order
            path = [corner(t) for t in (0, 1 << i, 7-(1 << k), 7)]
            mixed.append(tuple(edge(a, b1) for a, b1 in zip(path, path[1:])))
            for side in (0, 7):
                path = [corner(side ^ t) for t in (0, 1 << i, (1 << i)+(1 << k), 1 << k, 0)]
                faces.add(sum(1 << edge(a, b1) for a, b1 in zip(path, path[1:])))

    for x in (r-1, d):
        for (axis, j), flip in seam.items():
            left, right = (x, j), ((x+1) % D, j)
            if flip:
                left, right = right, left
            p, q = move(left, axis), move(right, axis)
            start, end = edge(left, right), edge(p, q)
            a, b1 = edge(left, p), edge(right, q)
            extra.extend([(start, start, b1), (start, a, end), (b1, end, end)])

    require(len(faces) == 3*m and rank(faces) == 2*m-2, "wrong Z basis")
    require(all((g & f).bit_count() % 2 == 0 for g in rows for f in faces), "CSS inputs")
    gates = mixed+extra
    require(len(gates) == len(set(gates)) == 6*m+6*D, "wrong count")
    entries = set()
    for gate in gates:
        entries.symmetric_difference_update(product(*(columns[e] for e in gate)))
    require(entries == {tuple(m+i for i in perm) for perm in TARGET},
            "failure of full descent or logical action")
    loads = Counter(hit for gate in gates for hit in enumerate(gate))
    # Sum incidence products over all shortest cycles.
    def score(slot):
        def weight(x, j, axis):
            start = (x, j)
            return loads[(slot, edge(start, move(start, axis)))]
        horizontal = 0
        for j in range(b):
            q = 1
            for x in range(D):
                q *= weight(x, j, 0)
            horizontal += q
        paths = 0
        for x, j in vertices:
            table = {}
            for u, v in product(range(abs(iv)+1), range(iw+1)):
                t = (j+(u if iv > 0 else -u)+v*d) % b
                h = x if u % 2 == 0 else d-x
                value = int(u == v == 0)
                if u:
                    cost = weight(d-h, (t-1) % b, 1) if iv > 0 else weight(h, t, 1)
                    value += cost * table[u-1, v]
                if v:
                    value += weight(h, (t-d) % b, 2)*table[u, v-1]
                table[u, v] = value
            paths += table[abs(iv), iw]
        require(paths % D == 0, "rooted count")
        return horizontal + paths//D
    scores = [score(k) for k in range(3)]
    outer, middle = {
        4: (3426, 1282), 6: (167634, 24930), 8: (13730250, 691698),
        10: (775559874, 12940354), 12: (60871436050, 314022274),
    }[D]
    require(scores == [outer, middle, outer], "incidence-product table")
    maxima = tuple(max(loads[k, 3*j+a] for j in range(m) for k in range(3)) for a in range(3))
    require(maxima == ((6, 4, 4) if r % 2 else (4, 4, 5)), "incidence caps")
    J = max(maxima)
    require(color_count(gates) == J, "color certificate")
    A = b*(1+comb(D, abs(iv)))
    q, top = Q(97, 20000), Q(1, 200)
    lower = max(scores)*(q*(1-q)**(J-1))**D * (1-20*D*(J*q)**2-A*(J*q)**D)
    upper = sum(scores)*top**D + longer_cycles(D, top, maxima)
    expected = {4: (1, 6), 6: (1, 9), 8: (3, 12), 10: (3, 15), 12: (6, 18)}
    c, power = expected[D]
    require(lower > Q(c, 10**power), "cyclic lower bound")
    if D >= 8:
        require(upper < Q({8: 7, 10: 12, 12: 6}[D], 10**{8: 11, 10: 14, 12: 16}[D]),
                "cyclic upper bound")
    print(f"D={D} n={3*m} gates={len(gates)} corrections={len(extra)} "
          f"depth={J} incidence products={scores} logical entries={len(entries)}")


if __name__ == "__main__":
    for size in (2, 3, 4, 5, 6):
        verify(size)
