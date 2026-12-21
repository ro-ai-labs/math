"""Four-layer CCZ on oblique and centered circle bundles. Python 3.10+."""
from collections import Counter
from itertools import product, combinations, permutations
from fractions import Fraction
from math import comb
from verify_ccz import kernel, require, rowspace


def logical_cycles(edges, logical_x, vertex_count, distance):
    """Enumerate undirected simple cycles through the claimed distance.

    Start only at the smallest vertex and accept one of the two directions.
    Labels record intersections with a cohomology basis.
    """
    graph = [[] for _ in range(vertex_count)]
    for i, (x, y) in enumerate(edges):
        tag = sum(((word >> i) & 1) << j for j, word in enumerate(logical_x))
        graph[x].append((y, tag))
        graph[y].append((x, tag))
    count = 0
    seen = set()

    def visit(x, parity):
        nonlocal count
        for y, tag in graph[x]:
            if y == start:
                if x > first and parity ^ tag:
                    require(len(seen) == distance, "shorter nontrivial cycle")
                    count += 1
            elif y > start and len(seen) < distance and y not in seen:
                seen.add(y)
                visit(y, parity ^ tag)
                seen.remove(y)

    for start in range(vertex_count):
        for first, tag in graph[start]:
            if first > start:
                seen = {start, first}
                visit(first, tag)
    return count


def erasure_comparison(r, odd, even):
    """Bounds divided by p^(2r), uniform for 0 < p <= 1/1000."""
    D, b = 2*r, 2*r*r
    m = b*D
    p = Fraction(1, 1000)
    lower = odd - comb(odd, 2)*p**2
    # One horizontal step in a loop of length D+1. Pick a base orientation,
    # the starting fibre, the direction and one of two possible lifts.
    longer = 4*b*sum(comb(D, abs(i)) for i in (1-D, 1-r, r) if i % 2)
    tail = Fraction(6*m*5**(D+1), 2*(D+2))*p**2/(1-5*p)
    upper = even + longer*p + tail + comb(3*m, b)*p**(b-D)
    require(0 < upper < lower, ("erasure bounds", r, upper, lower))
    print("Odd lower and even upper bounds scaled by p^(-2r)",
          float(lower), float(upper))


# For odd a the vertex (x,j) represents R^(2x) s^j. For even a the
# construction uses a reflected grid directly, with no group labelling.
def run(a,b,d,*,centered=False):
    r = (d+1)//2
    require(r >= 2 and d == 2*r-1 and b == 2*r*r and a in (2*r, 2*r+1),
            ("grid parameters", a, b, d))
    if centered:
        require(a == 2*r, ("centered fiber size", a, r))
    shift = 0 if a % 2 else -1
    m = a*b
    vertices = range(m)
    def h(q):
        x,j = divmod(q,b)
        return b*((x+1)%a) + j
    # Centered base vertices are flattened as i*(2*r)+j. Crossing
    # the last i row translates j by r and reverses the fibre.
    def reflected(q):
        return not centered or q%b >= b-2*r
    def v(q):
        x,j = divmod(q,b)
        if centered:
            if not reflected(q):
                return q+2*r
            return b*((shift-x)%a) + (j+r)%(2*r)
        return b*((shift-x)%a) + (j+1)%b
    def w(q):
        if centered:
            return q-q%(2*r)+(q+1)%(2*r)
        x,j = divmod(q,b)
        return b*x + (j+d)%b
    V = lambda q: m+q
    W = lambda q: 2*m+q
    edges = [(q,f(q)) for f in (h,v,w) for q in vertices]
    def mask(values):
        return sum(1 << x for x in values)
    HX = [mask(i for i,e in enumerate(edges) if q in e) for q in vertices]
    HZ = []
    gates = set()
    def step(e):
        return (e//m)*m+w(e%m)
    for q in vertices:
        bottom, right = q, V(h(q))
        left, upper_right = V(q), v(h(q))
        top = upper_right if reflected(q) else v(q)
        require(h(top) == (v(q) if reflected(q) else upper_right),
                ("top orientation", q))
        require(v(w(q)) == w(v(q)) and h(w(q)) == w(h(q)), ("commuting steps", q))
        HZ.append(mask((bottom,right,top,left)))
        for f in (bottom,left):
            start,end = edges[f]
            HZ.append(mask((f,step(f),W(start),W(end))))
        # The reflected top edge adds top tensor top to the usual square diagonal.
        # Tensor with the interval in direction w and retain tridegree (1,1,1).
        pairs = [(bottom,right),(left,top)]
        if reflected(q):
            pairs.append((top,top))
        for e,f in pairs:
            gates ^= {(W(edges[e][0]),step(e),step(f)),
                      (e,W(edges[e][1]),step(f)),
                      (e,f,W(upper_right))}
    require(all(t.bit_count()==6 for t in HX) and all(t.bit_count()==4 for t in HZ),
            "star or face weight")
    require(all((a&b).bit_count()%2==0 for a,b in product(HX,HZ)), "CSS commutation")
    N = list(kernel(HZ,3*m))
    require(len(N)-len(rowspace(HX))==3, "logical dimension")
    # Fiber seam and two base classes.
    seam = a//2 if a % 2 else a-1
    require((shift-seam-1) % a == seam, "fiber seam reflection")
    F = mask(b*seam+j for j in range(b))
    if centered:
        Y = (mask(W(q) for q in vertices if q%(2*r)==2*r-1)
             ^ mask(V(q) for q in vertices if reflected(q) and q%(2*r)>=r))
        Z = mask(V(q) for q in vertices if reflected(q))
    else:
        Y = mask([V(q) for q in vertices if q%b==b-1] + [W(q) for q in vertices if q%b>=b-d])
        Z = mask(W(q) for q in vertices)
    L = (F,Y,Z)
    require(all((a&b).bit_count()%2==0 for a,b in product(L,HZ)), "logical cocycles")
    require(len(rowspace(HX+list(L)))==len(N), "logical basis")
    def columns(rows):
        return [sum(((r>>q)&1)<<i for i,r in enumerate(rows)) for q in range(3*m)]
    def xor(seq):
        s = 0
        for v0 in seq:
            s ^= v0
        return s
    def outer(a,b,step):
        return xor(b << (i*step) for i in range(a.bit_length()) if (a>>i)&1)
    C = columns(N)
    for c in range(3):
        for row in HX:
            require(xor(outer(C[g[(c+1)%3]],C[g[(c+2)%3]],len(N))
                        for g in gates if (row>>g[c])&1)==0, ("descent", c, row))
    tensor = [(i,j,k) for i,j,k in product(range(3),repeat=3)
              if xor(((L[i]>>a)&(L[j]>>b)&(L[k]>>c)&1) for a,b,c in gates)]
    require(set(tensor)==set(permutations((0,1,2))) | set(permutations((0,0,1))),
            ("logical tensor", tensor))
    # Base lattice shortest l1 vector. The dual square cellulation is a translate.
    def is_period(i,j):
        if centered:
            return i%r==0 and (i+j)%(2*r)==0
        return (i+d*j)%b==0
    require(min(abs(i)+abs(j) for i,j in product(range(-b,b+1),repeat=2)
                if (i or j) and is_period(i,j))==2*r, "shortest base period")
    # Lift a basis of shortest periods from every vertex. The sum of
    # traversals of an individual base-direction edge is at most 2r.
    inverse_v = {v(q): q for q in vertices}
    periods = [(-r, r), (r, r)] if centered else [(-d, 1), (r, r)]
    require(abs(periods[0][0]*periods[1][1]-periods[0][1]*periods[1][0]) == b,
            ("period determinant", periods))
    for i,j in periods:
        require(is_period(i,j), ("invalid period", i, j))
        y_val, z_val = ((i+j)//(2*r), i//r) if centered else ((i+d*j)//b, j)
        hits = [0]*(3*m)
        for start in vertices:
            path, q = [], start
            for _ in range(abs(i)):
                if i < 0:
                    q = inverse_v[q]
                    path.append(V(q))
                else:
                    path.append(V(q))
                    q = v(q)
            for _ in range(j):
                path.append(W(q))
                q = w(q)
            require(q % b == start % b and len(path) == 2*r,
                    ("period lift", i, j, start))
            for edge in path:
                hits[edge] += 1
            require(sum((Y >> e) & 1 for e in path) % 2 == y_val % 2,
                    ("Y evaluation", i, j, start))
            require(sum((Z >> e) & 1 for e in path) % 2 == z_val % 2,
                    ("Z evaluation", i, j, start))
        require(max(hits) <= 2*r, ("edge traversal count", i, j))
        require(all(2*k*(2*r)+a*(b-k) >= b*(2*r) for k in range(b+1)),
                "cocycle weight bound")
    # Check the dual-distance hypothesis separately from the winding bound.
    D = columns(HX)
    columns_set = set(D)
    require(len(columns_set)==3*m and 0 not in D, "zero or repeated column")
    require(not any((x^y in columns_set) for x,y in combinations(D,2)),
            "three-column dependency")
    if a % 2:
        loop = mask([V(j) for j in range(d)]+[W(0)])
    else:
        loop = mask(b*x for x in range(a))
    require(loop.bit_count() == 2*r and F.bit_count() == b, "distance witnesses")
    require(all((row&loop).bit_count()%2==0 for row in HX), "loop boundary")
    require(any((row&loop).bit_count()%2==1 for row in L), "nontrivial loop")
    if centered:
        expected = 3*b
    else:
        expected = r*sum(comb(2*r, abs(i))*(a if i % 2 == 0 else a % 2)
                         for i in (1-2*r, 1-r, r))
        if a == 2*r:
            expected += b
    require(logical_cycles(edges, L, m, 2*r) == expected,
            ("minimum erasure count", a, b, d, centered))
    # The even permutations share a color. For each odd permutation,
    # use the location of its horizontal edge as the color. An extra
    # (w,h,h) or permutation uses the location of its w edge.
    def color(g):
        t = tuple(q//m for q in g)
        if t.count(0)==2:
            return t.index(2)
        return 3 if t in ((0,1,2),(1,2,0),(2,0,1)) else t.index(0)
    occupied = [set() for _ in range(9*m)]
    for g in sorted(gates):
        for i,e in enumerate(g):
            q = e+i*3*m
            require(color(g) not in occupied[q], ("layer conflict", g, q))
            occupied[q].add(color(g))
    expected_gates = 6*m + 3*(m//r) if centered else 9*m
    require(len(gates)==expected_gates and max(map(len,occupied))==4,
            ("gate count or depth", len(gates), expected_gates))
    if not centered:
        for slot in range(3):
            incidence = Counter(gate[slot] for gate in gates)
            require(all(incidence[i] == (4, 2, 3)[i//m] for i in range(3*m)),
                    ("cyclic gate incidence", slot))
    print("Centered" if centered else "Oblique", "fibre size", a)
    print("n k rankX rankZ",3*m,len(L),len(rowspace(HX)),len(rowspace(HZ)))
    print("Minimum uncorrectable erasures per block", expected)
    print("Physical CCZ count, maximum degree, scheduled depth",len(gates),max(map(len,occupied)),1+max(map(color,gates)))
    print("Nonzero logical entries",tensor)
    return expected

if __name__ == "__main__":
    for r in (2, 3, 4):
        odd = run(2*r+1, 2*r*r, 2*r-1)
        even = run(2*r, 2*r*r, 2*r-1)
        erasure_comparison(r, odd, even)
        run(2*r, 2*r*r, 2*r-1, centered=True)
