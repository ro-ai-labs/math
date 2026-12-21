"""Two-layer glide circuits, distance witnesses and flagged-phase bounds.

Use Python 3.10+ and the standard library. The logical rows have coordinates
F, Y, Z dual to the fiber, the P coefficient and the reflection character.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

from verify_glide import ORDERS, TARGET, X, Y, Z, rank, require, step


class Grid:
    def __init__(self, r):
        self.r = r
        self.e = e = r % 2
        self.p = r+e, e-r
        self.q = r-e, r+e
        self.index = 2*(r*r+e)
        # Discover the quotient directly by walking from the origin.
        self.vertices = [(0, 0, 0)]
        self.ids = {self.vertices[0]: 0}
        for v in self.vertices:
            for axis in (X, Y, Z):
                w, _ = self.reduce(step(v, axis))
                if w not in self.ids:
                    self.ids[w] = len(self.vertices)
                    self.vertices.append(w)
        self.m = len(self.vertices)
        require(self.m == r*self.index, "wrong vertex count")

    def coords(self, s, z):
        x, y = self.p
        a, b = self.q
        return s*b-z*a, z*x-s*y

    def reduce(self, v):
        s, u, z = v
        i, j = (a//self.index for a in self.coords(s, z))
        s -= i*self.p[0]+j*self.q[0]
        z -= i*self.p[1]+j*self.q[1]
        flip = (self.e*i+j) % 2
        f, u = divmod(-u if flip else u, 2*self.r)
        return (s, u, z), (f % 2) + 2*(i % 2) + 4*flip

    def edges(self):
        m = self.m
        self.graph = [[] for _ in self.vertices]
        self.stars = [0]*m
        self.logical = [0]*3
        self.tags = []
        self.edges_by_vertices = {}
        self.columns = []
        for v in self.vertices:
            for axis in (X, Y, Z):
                w, tag = self.reduce(step(v, axis))
                i, j = self.ids[v], self.ids[w]
                key = frozenset((i, j))
                require(i != j and key not in self.edges_by_vertices, "collapsed edges")
                bit = 1 << len(self.tags)
                self.edges_by_vertices[key] = len(self.tags)
                self.tags.append(tag)
                self.graph[i].append(j)
                self.graph[j].append(i)
                self.stars[i] |= bit
                self.stars[j] |= bit
                active = [i, j]
                for k in range(3):
                    if tag & (1 << k):
                        self.logical[k] |= bit
                        active.append(m+k)
                self.columns.append(active)
        require(len(self.tags) == 3*m and all(x.bit_count() == 6 for x in self.stars),
                "incorrect number of edges or star size")

    def walk(self, start, word):
        v, label = start, 0
        path = []
        for axis, sign in word:
            w = step(v, axis, sign)
            key = frozenset(self.ids[self.reduce(x)[0]] for x in (v, w))
            edge = self.edges_by_vertices[key]
            label ^= self.tags[edge]
            path.append(edge)
            v = w
        return path, self.reduce(v)[0], label

    def checks(self):
        m = self.m
        faces = set()
        for v in self.vertices:
            for i, j in combinations(range(3), 2):
                path, w, tag = self.walk(v, [(i, 1), (j, 1), (i, -1), (j, -1)])
                require(v == w and tag == 0 and len(set(path)) == 4, "bad face")
                faces.add(sum(1 << e for e in path))
        require(len(faces) == 3*m and rank(faces) == 2*m-2, "face span")
        require(rank(self.stars) == m-1 and rank(self.stars+self.logical) == m+2,
                "star or logical span")

    def congestion(self):
        r, e = self.r, self.e
        lengths = set()
        for family in range(3):
            load = Counter()
            pairings = set()
            for s, u, z in self.vertices:
                for start in ((s, u, z), (s+self.q[0], -u, z+self.q[1])):
                    if family == 0:
                        word = [(X, 1)]*r + [(Y, -1)]*r
                    elif family == 1:
                        h, t = (r, 2) if e else (r//2, -r)
                        word = [(X, 1)]*h + [(Y, 1)]*h + [(Z, 1 if t > 0 else -1)]*abs(t)
                    else:
                        width, t = self.p if e else self.q
                        j = e+(width//2-start[1]-e) % r
                        word = ([(Z, 1 if t > 0 else -1)]*abs(t)
                                + [(X, 1)]*j + [(Y, 1)]*(width-j))
                    path, w, tag = self.walk(start, word)
                    require(w == (s, u, z), "projected path failed to close")
                    load.update(path)
                    pairings.add(tag)
                    lengths.add(len(path))
            require(max(load.values()) <= 2*r, "projected congestion")
            if family < 2:
                require(pairings == {1 << family}, "unexpected translation class")
            else:
                require(all(t & 4 for t in pairings), "missing reflection")
        require(min(lengths) == 2*r, "missing distance witness")

    def circuit(self):
        layers = [set(), set()]
        gates = set()
        active = set()
        g = 2 if self.e else 2*self.r
        for v in self.vertices:
            s, u, z = v
            for order in ORDERS:
                parity = sum(order[i] > order[j] for i, j in combinations(range(3), 2))
                color = (parity+(s+z)//g) % 2
                path, _, _ = self.walk(v, [(a, 1) for a in order])
                key = tuple(path)
                require(key not in gates, "duplicate gate")
                gates.add(key)
                for q in enumerate(path):
                    require(q not in layers[color], "layer collision")
                    layers[color].add(q)
                active.symmetric_difference_update(product(*(self.columns[i] for i in path)))
        require(len(gates) == 6*self.m and all(len(t) == 9*self.m for t in layers),
                "layer size")
        require(active == {tuple(self.m+i for i in perm) for perm in TARGET},
                "logical tensor or descent")

    def check_distance(self):
        def potential(point):
            s, u, z = point
            if self.e:
                k, t = divmod(u, 2*self.r)
                return k if t else k+(z+self.r*s)//(self.r**2+1)
            return z//self.r

        marked = 0
        for v in self.vertices:
            for axis in (X, Y, Z):
                w = step(v, axis)
                edge = self.edges_by_vertices[frozenset((self.ids[v], self.ids[self.reduce(w)[0]]))]
                if (potential(v)-potential(w)) % 2:
                    marked |= 1 << edge
        require(marked.bit_count() == self.index+self.e, "X witness weight")
        require(rank(self.stars+[marked]) == self.m, "trivial X witness")
        require(rank(self.stars+self.logical+[marked]) == self.m+2, "X witness not closed")

    def quotient_check(self, coeff):
        """Trace of finite adjacency powers minus contractible walks.

        Translations in (1,1,0) and (0,0,1) act transitively on vertices
        at any fixed u in the lift. The number of return walks in Z^3
        follows from the multinomial identity, independent of the grid.
        """
        D = 2*self.r
        totals = [0]*(D+len(coeff))
        for u in range(D):
            origin = self.ids[self.reduce((u, u, 0))[0]]
            layer = {origin: 1}
            for length in range(1, len(totals)):
                following = defaultdict(int)
                for v, val in layer.items():
                    for w in self.graph[v]:
                        following[w] += val
                layer = following
                totals[length] += (self.index//2)*layer.get(origin, 0)
        for length in range(1, len(totals)):
            trivial = 0
            if length % 2 == 0:
                k = length//2
                trivial = comb(2*k, k)*sum(comb(k, j)**2 * comb(2*j, j) for j in range(k+1))
            rhs = 0 if length < D else 2*length*coeff[length-D]
            require(totals[length]-self.m*trivial == rhs, "finite trace and cover disagree")

    def closings(self, v):
        s, u, z = v
        i, j = self.coords(s, z)
        if i % self.index or j % self.index or not (s or u or z):
            return 0
        if ((self.e*i+j)//self.index) % 2:
            return self.index if u % 2 == 0 else 0
        return self.m if u % (2*self.r) == 0 else 0

    def walk_sums(self, extra=6):
        result = []
        D = 2*self.r
        layer = {(0, 0, 0): 1}
        for length in range(1, D+extra+1):
            following = defaultdict(int)
            for v, val in layer.items():
                for axis, sign in product(range(3), (-1, 1)):
                    following[step(v, axis, sign)] += val
            layer = following
            cnt = sum(self.closings(v)*val for v, val in layer.items())
            if length < D:
                require(cnt == 0, "earlier noncontractible loop")
            else:
                result.append(Q(cnt, 2*length))
        require(result[0].denominator == 1 and result[0] > 0, "minimum count")
        return tuple(result)


def minimum_count(r):
    D = 2*r
    B = comb(D, r)
    if r % 2:
        value = (2*r*r+2)*(r*B + comb(D, r-1)*(2**(r+1)+2**(r-1)))
    else:
        value = 2*r*r*(r*B*(1+comb(r, r//2)) + B*2**r + 2**D + 1)
    require(value % D == 0, "fractional count")
    return value//D


def check_odd_lattices():
    """Exhaust (h,c),(0,d) at each possible index up to the claimed optimum."""
    count = 0
    for D in range(6, 103, 4):
        for det in (D*D, D*D+2, D*D+4):
            solutions = set()
            for h in range(1, det//D+1):
                d, rem = divmod(det, h)
                if rem or d % 4:
                    continue
                for c in range(h % 2, d, 2):
                    count += 1
                    if all(D <= (k*c) % d <= d-D for k in range(1, (D-1)//h+1)):
                        solutions.add((h, c, d))
            d = (D*D+4)//2
            expected = {(2, D, d), (2, d-D, d)} if det == D*D+4 else set()
            require(solutions == expected, f"unexpected base lattice: {D} {det} {solutions}")
    print("Odd half-distance bases checked through D=102:", count)


def interval(g, bounds, q):
    D = 2*g.r
    p = 2*q-q*q
    A = bounds[0]
    require(A == minimum_count(g.r), "minimum counts disagree")
    err = A*p**D + 20*D*p**2
    lower = A*p**D*(1-err)
    if D >= 6:
        k = next(t for t in range(D+1) if t*(t+1) >= 2*D)
        unique_flag = 2*q*(1-q)/p
        absence = (unique_flag**D*(1-Q(1, 2**k))*(1-p)**(5*D)
                   * (1-50*D*p**2-A*p**D))
        lower = A*p**D*(1+absence-2*err)
    L = D+len(bounds)
    upper = 3*(sum(c*p**l for l, c in enumerate(bounds, D))
               + Q(6*g.m, 10*L)*(5*p)**L/(1-5*p))
    require(0 < lower <= upper <= 1, "invalid target bounds")
    return lower, upper


def check_targets():
    # Strict bounds in units of 10^(-exponent) for q in [0.00485,0.005].
    table = {4: (134, 459, 8), 6: (157, 357, 11), 8: (161, 396, 14),
             10: (101, 278, 17), 12: (70, 318, 20)}
    for r in range(2, 8):
        D = 2*r
        g = Grid(r)
        g.edges()
        g.checks()
        g.congestion()
        g.check_distance()
        g.circuit()
        sums = g.walk_sums()
        g.quotient_check(sums)
        lo = interval(g, sums, Q(97, 20000))[0]
        hi = interval(g, sums, Q(1, 200))[1]
        if D in table:
            low, high, power = table[D]
            require(Q(low, 10**power) < lo <= hi < Q(high, 10**power), "table enclosure")
        print(f"D={D} n={3*g.m} d_X={g.index+g.e} CCZs={6*g.m} "
              f"minimum supports={sums[0]} depth=2")
    for exponent, first in ((9, 8), (12, 10), (15, 12)):
        for D in range(4, first+1, 2):
            lo, hi, power = table[D]
            if D == first:
                require(hi*10**exponent < 10**power, "threshold not met")
            else:
                require(lo*10**exponent > 10**power, "smaller distance not excluded")


if __name__ == "__main__":
    check_odd_lattices()
    check_targets()
