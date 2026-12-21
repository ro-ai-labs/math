"""Enumerate every minimum cube-local realization of T on the 48-edge glide.

Run python3 -BO verify_exception.py. Only the standard library is needed.
All tests raise explicitly. See glide_exception.tex for the reduction to
one gate per cube and direction assignment, and for the quotient filters.
"""

from collections import Counter
from functools import reduce
from itertools import permutations, product
from operator import xor


AXES = (0, 1, 2)
ORDERS = tuple(permutations(AXES))
POINTS = [(s, u, z) for s, u, z in product(range(4), range(4), range(2))
          if s % 2 == u % 2]
ANCHORS = (0, 1, 2)
TARGET = sum(1 << (19*(19*(16+i)+16+j)+16+k)
             for i, j, k in set(ORDERS) | set(permutations((0, 0, 1))))


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def corner(point, bits):
    """Vertex number and binary exponents of U, A, G for a lifted corner."""
    s, u, z = point
    dx, dy, dz = ((bits >> i) & 1 for i in AXES)
    g, z = divmod(z+dz, 2)
    a, s = divmod(s+dx+dy-2*g, 4)
    u += dx-dy
    f, u = divmod(2-u if g else u, 4)
    # When g=1 the fibre exponent is -f, with the same parity.
    return POINTS.index((s, u, z)), (f & 1) | ((a & 1) << 1) | (g << 2)


def data():
    """Enumerate the six lists of 64 physical triples at each cube."""
    edges = {}
    support = []
    for p in POINTS:
        start, start_label = corner(p, 0)
        require(not start_label, "bad choice of vertex lift")
        for axis in AXES:
            end, label = corner(p, 1 << axis)
            edge = tuple(sorted((start, end)))
            require(start != end and edge not in edges, "edge collision")
            edges[edge] = len(edges)
            support.append([start, end]+[16+i for i in AXES if label >> i & 1])

    gates, columns = [], []
    for p in POINTS:
        sides = [[] for _ in AXES]
        for axis in AXES:
            bit = 1 << axis
            for b in range(8):
                if b & bit:
                    continue
                start, l1 = corner(p, b)
                end, l2 = corner(p, b+bit)
                e = edges[tuple(sorted((start, end)))]
                label = sum(1 << (i-16) for i in support[e][2:])
                require(l1 ^ l2 == label, "inconsistent edge pairing")
                sides[axis].append(e)
        triples = [gate for order in ORDERS
                   for gate in product(*(sides[i] for i in order))]
        gates.append(triples)
        columns.append([sum(1 << (19*(19*i+j)+k) for i, j, k in
                            product(*(support[e] for e in triple)))
                        for triple in triples])
    require(len({g for row in gates for g in row}) == 16*6*64,
            "a mixed gate was assigned to more than one cube or direction list")
    return gates, columns


def project(columns, target, keep):
    """Quotient by columns in every cube outside keep, via binary elimination."""
    pivots = {}
    for i, row in enumerate(columns):
        if i in keep:
            continue
        for v in row:
            while v:
                k = v.bit_length()-1
                if k not in pivots:
                    pivots[k] = v
                    break
                v ^= pivots[k]

    # Assign compact bit positions to the nonpivot coordinates.
    free = {}

    def image(v):
        result = 0
        while v:
            k = v.bit_length()-1
            if k in pivots:
                v ^= pivots[k]
            else:
                result |= 1 << free.setdefault(k, len(free))
                v ^= 1 << k
        return result

    return image(target), [[image(v) for v in columns[i]] for i in keep]


def one_cube(columns, i):
    """Match the first and last three assignments, retaining all collisions."""
    target, (row,) = project(columns, TARGET, (i,))
    blocks = [range(j, j+64) for j in range(0, 384, 64)]
    left = {}
    for a, b, c in product(*blocks[:3]):
        key = row[a] ^ row[b] ^ row[c]
        left.setdefault(key, []).append((a, b, c))
    result = []
    for d, e, f in product(*blocks[3:]):
        key = target ^ row[d] ^ row[e] ^ row[f]
        for triple in left.get(key, ()):
            result.append(triple+(d, e, f))
    return result


def affine_data(columns, choices):
    """Translate each local choice list to contain zero. Adjust the target."""
    rows = [[reduce(xor, (row[j] for j in choice)) for choice in options]
            for row, options in zip(columns, choices)]
    target = reduce(xor, (v[0] for v in rows), TARGET)
    return [[h ^ row[0] for h in row] for row in rows], target


def survivors(columns):
    choices = [one_cube(columns, i) for i in range(16)]
    require([len(c) for c in choices] == [100 if s % 2 == 0 else 224
                                          for s, u, z in POINTS], "first filter")
    print("Choices per cube by parity of s", 100, 224)
    rows, target = affine_data(columns, choices)
    for i in range(16):
        t, (images,) = project(rows, target, (i,))
        choices[i] = [c for c, h in zip(choices[i], images) if h == t]
    require([len(c) for c in choices] == [40 if s % 2 == 0 else 220
                                          for s, u, z in POINTS], "second filter")
    print("After affine filter", 40, 220)
    rows, target = affine_data(columns, choices)
    require(POINTS[:3] == [(0, 0, 0), (0, 0, 1), (0, 2, 0)], "anchor labels")
    t, (x, y, z) = project(rows, target, ANCHORS)
    matches = [[a, b, c] for a, b, c in product(range(40), repeat=3)
               if x[a] ^ y[b] ^ z[c] == t]
    require(len(matches) == 1300, "anchor triple count")
    for i in range(3, 16):
        t, (x, y, z, w) = project(rows, target, ANCHORS+(i,))
        lookup = {h: j for j, h in enumerate(w)}
        require(len(lookup) == len(w), "nonunique extension")
        for match in matches:
            a, b, c = match[:3]
            key = t ^ x[a] ^ y[b] ^ z[c]
            require(key in lookup, "missing extension")
            match.append(lookup[key])
    for match in matches:
        yield [options[j] for options, j in zip(choices, match)]


def bipartite(incidences):
    graph = [[] for _ in range(96)]
    for a, b in incidences.values():
        graph[a].append(b)
        graph[b].append(a)
    color = {}
    for root in range(96):
        if root in color:
            continue
        color[root] = 0
        queue = [root]
        for v in queue:
            for w in graph[v]:
                if w not in color:
                    color[w] = 1-color[v]
                    queue.append(w)
                elif color[v] == color[w]:
                    return False
    return True


def ordered_choices():
    """Predictions of the three slot orders on a single cube."""
    result = set()
    for orders in product(ORDERS, repeat=3):
        choice = []
        for j, directions in enumerate(ORDERS):
            code = 0
            for slot, axis in enumerate(directions):
                lower = sum(1 << d for d in AXES if d != axis and
                            orders[d].index(slot) > orders[d].index(directions.index(d)))
                sides = [b for b in range(8) if not b & (1 << axis)]
                code = 4*code+sides.index(lower)
            choice.append(64*j+code)
        result.add(tuple(choice))
    require(len(result) == 216, "local order count")
    return result


def verify():
    gates, columns = data()
    ordered = ordered_choices()
    count = Counter()
    for assignment in survivors(columns):
        # Re-evaluate the whole tensor in the original coordinates.
        value = reduce(xor, (columns[i][j] for i, locations in enumerate(assignment)
                             for j in locations))
        require(value == TARGET, "spurious solution")
        regular = all(locations in ordered for locations in assignment)
        count["all", regular] += 1
        physical = [gates[i][j] for i, locations in enumerate(assignment)
                    for j in locations]
        incidences = {}
        for i, gate in enumerate(physical):
            for qubit in enumerate(gate):
                incidences.setdefault(qubit, []).append(i)
        if max(map(len, incidences.values())) > 2:
            continue
        require(len(incidences) == 144 and all(len(row) == 2 for row in incidences.values()),
                "degree saturation")
        count["degree two", regular] += 1
        require(not bipartite(incidences), "two-layer solution")
    require(count == {("all", True): 1296, ("all", False): 4,
                      ("degree two", True): 36, ("degree two", False): 4},
            f"unexpected classification {count}")
    print("Minimum patterns 1300 (1296 ordered and 4 exceptional)")
    print("Degree two 40 (36 ordered and 4 exceptional), two layers 0")


if __name__ == "__main__":
    verify()
