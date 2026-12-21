"""Exact finite checks for the reflected glide grids, using the standard library.

Run with Python 3.10+ as python3 -BO verify_glide.py.
The axes of a word in the cover retain their order as the word crosses
the glide. The quotient swaps the two horizontal coordinate names there.
"""

from collections import Counter, deque
from itertools import combinations, permutations, product
from math import comb


X, Y, Z = range(3)
ORDERS = tuple(permutations((X, Y, Z)))
TARGET = set(ORDERS) | set(permutations((0, 0, 1)))


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            index = value.bit_length()-1
            if index not in pivots:
                pivots[index] = value
                break
            value ^= pivots[index]
    return len(pivots)


def step(point, axis, sign=1):
    """Steps in lifted coordinates (s = x+y, u = x-y, z)."""
    s, u, z = point
    if axis == X:
        return s+sign, u+sign, z
    if axis == Y:
        return s+sign, u-sign, z
    return s, u, z+sign


def reduce_point(point, r):
    s, u, z = point
    turns, z = divmod(z, r)
    if turns % 2:
        u = r-u
    return (s-turns*r) % (2*r), u % (2*r), z


def winding(lift, representative, r):
    """Fibre period, diagonal period and glide exponent, reduced modulo two."""
    s, u, z = lift
    a, b, c = representative
    g, rem = divmod(z-c, r)
    require(not rem and g in (0, 1), "expected at most one glide per edge")
    # The lift equals F^f A^d G^g applied to the chosen endpoint.
    f, rem = divmod(u-(r-b if g else b), 2*r)
    require(not rem, "fibre closing equation")
    d, rem = divmod(s-a-g*r, 2*r)
    require(not rem, "diagonal closing equation")
    return (f & 1) | ((d & 1) << 1) | (g << 2)


def shortest_failures(graph, r):
    """BFS in the cover labelled by the three logical pairings.

    A shortest closed walk with a nonzero pairing must be simple. Each
    undirected support is rooted and oriented in exactly 2D ways. Count
    shortest paths to every nonzero lift of the root to recover the
    leading coefficient of the uncorrectable-erasure probability.
    """
    D = 2*r
    total = 0
    for root in range(len(graph)):
        start = 8*root
        distances = [-1]*(8*len(graph))
        paths = [0]*len(distances)
        distances[start] = 0
        paths[start] = 1
        queue = deque([start])
        while queue:
            node = queue.popleft()
            length = distances[node]+1
            if length > D:
                break
            vertex, tag = divmod(node, 8)
            for neighbor, label in graph[vertex]:
                dest = 8*neighbor + (tag ^ label)
                if distances[dest] < 0:
                    distances[dest] = length
                    queue.append(dest)
                if distances[dest] == length:
                    paths[dest] += paths[node]
        for end in range(start+1, start+8):
            require(distances[end] in (-1, D), "nontrivial loop shorter than D")
            total += paths[end]
    count, remainder = divmod(total, 2*D)
    central = comb(D, r)
    horizontal = r*r*(2*central+2)
    vertical = r*r
    glide = 2*r*(2**r)*central
    require(not remainder and count == horizontal+vertical+glide,
            f"unexpected shortest-cycle count {total}/{2*D}")
    return count


def two_layers_possible(gates):
    """Test bipartiteness of the conflict graph of this specific pattern."""
    peers = {}
    adjacency = {gate: set() for gate in gates}
    for gate in gates:
        for qubit in enumerate(gate):
            if qubit in peers:
                other = peers[qubit]
                adjacency[gate].add(other)
                adjacency[other].add(gate)
            else:
                peers[qubit] = gate
    color = {}
    for start in gates:
        if start in color:
            continue
        color[start] = 0
        stack = [start]
        while stack:
            gate = stack.pop()
            for other in adjacency[gate]:
                if other not in color:
                    color[other] = 1-color[gate]
                    stack.append(other)
                elif color[other] == color[gate]:
                    return False
    return True


def verify(r):
    D, b, m = 2*r, 2*r*r, 2*r**3
    vertices = [(s, u, z) for s, u, z in product(range(D), range(D), range(r))
                if (s-u) % 2 == 0]
    number = {vertex: i for i, vertex in enumerate(vertices)}
    require(len(number) == m, "wrong vertex count")
    stars = [0]*m
    logical = [0]*3
    graph = [[] for _ in vertices]
    edge = {}
    tags = []
    columns = []
    for origin in vertices:
        for axis in (X, Y, Z):
            lift = step(origin, axis)
            end = reduce_point(lift, r)
            key = frozenset((origin, end))
            require(len(key) == 2 and key not in edge, "repeated or collapsed edge")
            i = len(edge)
            edge[key] = i
            tag = winding(lift, end, r)
            tags.append(tag)
            u, v = number[origin], number[end]
            graph[u].append((v, tag))
            graph[v].append((u, tag))
            stars[u] |= 1 << i
            stars[v] |= 1 << i
            active = [u, v]
            for k in range(3):
                if (tag >> k) & 1:
                    logical[k] |= 1 << i
                    active.append(m+k)
            columns.append(active)
    require(len(edge) == 3*m and all(row.bit_count() == 6 for row in stars),
            "edge or X check count")

    def walk(start, word):
        """Use endpoints of each projected step to identify the physical edge."""
        here = start
        path = []
        for axis, sign in word:
            there = step(here, axis, sign)
            key = frozenset((reduce_point(here, r), reduce_point(there, r)))
            path.append(edge[key])
            here = there
        return path, reduce_point(here, r)

    faces = set()
    for vertex in vertices:
        for i, j in combinations((X, Y, Z), 2):
            path, end = walk(vertex, ((i, 1), (j, 1), (i, -1), (j, -1)))
            require(vertex == end and len(set(path)) == 4, "bad face")
            faces.add(sum(1 << e for e in path))
    require(len(faces) == 3*m, "face count")
    require(all((star & face).bit_count() % 2 == 0
                for star in stars+logical for face in faces), "CSS orthogonality")
    rx, rz = rank(stars), rank(faces)
    require(rx == m-1 and rz == 2*m-2 and rank(stars+logical) == 3*m-rz,
            "logical cochains do not complete the X basis")

    # Each nonzero class pairs to one with every path of some family.
    # A qubit belongs to at most r of its m paths, forcing weight >= m/r.
    for family in ("fibre", "diagonal", "glide"):
        load = Counter()
        for vertex in vertices:
            if family == "glide":
                n = (r-vertex[1]) % r
                word = [(Z, 1)]*r + [(X, 1)]*n + [(Y, 1)]*(r-n)
            else:
                sign = 1 if family == "diagonal" else -1
                word = [(X, 1)]*r + [(Y, sign)]*r
            path, end = walk(vertex, word)
            require(vertex == end and len(set(path)) == D, "bad congestion path")
            tag = 0
            for e in path:
                tag ^= tags[e]
            if family == "glide":
                require(tag & 4, "missing glide pairing")
            else:
                require(tag == (1 if family == "fibre" else 2), "torus pairing")
            load.update(path)
        require(max(load.values()) == r, "wrong path congestion")
    require(logical[Z].bit_count() == b == m//r, "X-distance witness")
    minimum = shortest_failures(graph, r)

    gates = set()
    occupied = [set() for _ in range(3)]
    for vertex in vertices:
        z = vertex[2]
        for order in ORDERS:
            parity = sum(order[i] > order[j] for i, j in combinations(range(3), 2)) % 2
            color = parity
            if (z == r-1 and order[0] == Z and parity == 0) or (
                    z == 0 and order[2] == Z and parity == 1):
                color = 2
            path, _ = walk(vertex, ((axis, 1) for axis in order))
            gate = tuple(path)
            require(gate not in gates, "duplicate gate")
            gates.add(gate)
            for slot, i in enumerate(path):
                require((slot, i) not in occupied[color], "layer collision")
                occupied[color].add((slot, i))
    require(len(gates) == 6*m, "gate count")
    for slot in range(3):
        incidence = Counter(gate[slot] for gate in gates)
        require(len(incidence) == 3*m and set(incidence.values()) == {2},
                "physical incidence")
    layers = [len(layer)//3 for layer in occupied]
    require(layers == [3*m-b, 3*m-b, 2*b], "three-layer sizes")
    require(not two_layers_possible(gates), "unexpected bipartite conflict graph")

    # Evaluate the physical tensor on all triples of rows of the complete
    # CSS input basis. Any surviving entry involving a star is an error.
    support = set()
    for a, b1, c in gates:
        support.symmetric_difference_update(product(columns[a], columns[b1], columns[c]))
    require(support == {(m+i, m+j, m+k) for i, j, k in TARGET},
            f"trilinear descent or logical tensor at r={r}")
    print(f"r={r} n={3*m} ranks=({rx},{rz}) k=3 d_X={b} d_Z={D} "
          f"minimum_erasures={minimum} gates={len(gates)} layers={layers} "
          "incidence=2 two_layers=False logical_entries=9")


if __name__ == "__main__":
    for size in (2, 3, 4):
        verify(size)
