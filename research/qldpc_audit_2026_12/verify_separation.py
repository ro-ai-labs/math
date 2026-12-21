"""Finite checks for the separation between minimum depth and gate count.

Usage: python3 -BO verify_separation.py. Only the standard library is needed.
Cube vertices are integers with three bits in h, v, w order. A gate of
known direction assignment is a tuple of three lower edge endpoints.
"""

from collections import defaultdict
from itertools import permutations, product


AXES = (0, 1, 2)
ORDERS = tuple(permutations(AXES))
ASSIGNMENTS = ORDERS  # Entry s is the axis of the edge in slot s.
VERTICES = tuple(range(8))


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def words(points):
    """Three axis words, each with a bit for every slot."""
    return tuple(sum(((vertex >> axis) & 1) << slot
                     for slot, vertex in enumerate(points)) for axis in AXES)


def endpoint_triples(directions, gate):
    return product(*((lower, lower + (1 << axis))
                     for lower, axis in zip(gate, directions)))


def signature(directions, gate):
    """Contraction on triples of vertex coboundaries spanning the cube."""
    result = 0
    for points in endpoint_triples(directions, gate):
        a, b, c = words(points)
        if all(1 <= word <= 6 for word in (a, b, c)):
            result ^= 1 << (36*(a-1) + 6*(b-1) + (c-1))
    return result


def choices(directions):
    return tuple(product(*(tuple(v for v in VERTICES if not v & (1 << axis))
                           for axis in directions)))


def half_table(indices):
    table = {}
    options = []
    for i in indices:
        directions = ASSIGNMENTS[i]
        options.append([(signature(directions, gate), gate)
                        for gate in choices(directions)])
    for (a, x), (b, y), (c, z) in product(*options):
        table[a ^ b ^ c] = (x, y, z)
    require(len(table) == 64**3, "repeated half signature")
    return table


def ordered_pattern(orders):
    """Use one order of the slots along each coordinate interval."""
    pattern = []
    for directions in ASSIGNMENTS:
        starts = [0]*3
        for axis, order in enumerate(orders):
            active = order.index(directions.index(axis))
            for slot in order[active+1:]:
                starts[slot] |= 1 << axis
        pattern.append(tuple(starts))
    return tuple(pattern)


def check_faces(pattern, orders):
    """Recover the h order from either face transverse to v or w."""
    support = set()
    for directions, gate in zip(ASSIGNMENTS, pattern):
        support.symmetric_difference_update(endpoint_triples(directions, gate))
    require(all(any(word in (0, 7) for word in words(triple))
                for triple in support), "nonzero interior contraction")
    first, middle, _ = orders[0]
    expected = {1 << middle | 1 << orders[0][2], 1 << orders[0][2]}
    require(all(not word & (1 << first) for word in expected), "first slot")
    for normal in (1, 2):
        for side in (0, 7):
            recovered = {h for h, v, w in map(words, support)
                         if (h, v, w)[normal] == side
                         and 0 < (h, v, w)[3-normal] < 7 and 0 < h < 7}
            require(recovered == expected, "face order mismatch")


def check_classification():
    left, right = half_table(range(3)), half_table(range(3, 6))
    actual = {left[key] + right[key] for key in left.keys() & right.keys()}
    require(len(actual) == 216, "unexpected number of six-gate patterns")
    predicted = set()
    for orders in product(ORDERS, repeat=3):
        pattern = ordered_pattern(orders)
        predicted.add(pattern)
        check_faces(pattern, orders)
    require(actual == predicted, "cube classification mismatch")
    print("Distinct half signatures", len(left), len(right))
    print("Six-gate patterns", len(actual), "face restrictions", 4*len(actual))


def check_small_grid():
    """Identify all cubes meeting each vertex triple on the D=4 grid."""
    r, D = 2, 4
    vertices = list(product(range(D), range(r), range(D)))

    def corner(origin, bits):
        x, i, j = origin
        x += bits & 1
        if bits & 2:
            i += 1
            if i == r:
                x, i, j = -x-1, 0, j+r
        if bits & 4:
            j += 1
        return x % D, i, j % D

    cubes = {origin: tuple(corner(origin, i) for i in VERTICES)
             for origin in vertices}
    membership = defaultdict(set)
    for origin, points in cubes.items():
        require(len(set(points)) == 8, "collapsed cube")
        for triple in product(points, repeat=3):
            membership[triple].add(origin)

    nonfixed = {origin for origin in vertices if origin[0] not in (r-1, D-1)}
    counts = [0, 0]
    for origin in nonfixed:
        for local in product(VERTICES, repeat=3):
            h, v, w = words(local)
            if h in (0, 7):
                continue
            fixed_axes = int(v in (0, 7)) + int(w in (0, 7))
            if fixed_axes == 2:
                continue
            triple = tuple(cubes[origin][i] for i in local)
            hits = membership[triple]
            require(hits <= nonfixed and len(hits) == 1+fixed_axes,
                    f"unexpected lift for {origin}, {local}, {hits}")
            counts[fixed_axes] += 1
    require(counts == [16*216, 16*144], "incomplete D=4 enumeration")
    print("D=4 spanning triples", counts[0], "shared face tests", counts[1])


if __name__ == "__main__":
    check_classification()
    check_small_grid()
