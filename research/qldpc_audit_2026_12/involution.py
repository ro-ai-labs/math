"""An involutive 4+2+2 example. Run with Python 3.10+."""
from itertools import combinations, permutations, product
from verify_ccz import kernel, require, rowspace

m = 16
n = 3*m
P = [[0, 2, 8, 10], [0, 1], [0, 5]]
HX = [sum(1 << (i*m + (g-x)%m) for i in range(3) for x in P[i])
      for g in range(m)]
HZ = [sum(1 << (i*m + (g+x)%m) for i,j in [(u,v), (v,u)] for x in P[j])
      for g in range(m) for u,v in combinations(range(3), 2)]
require(all((a & b).bit_count()%2 == 0 for a in HX for b in HZ), "CSS commutation")
require(n-len(rowspace(HX))-len(rowspace(HZ)) == 3, "logical dimension")

def xor(words):
    s = 0
    for v in words:
        s ^= v
    return s

def distance(checks, opposite, radius):
    # A nontrivial logical splits into two parts with equal syndromes and
    # unequal evaluations against the opposite normalizer. List every half.
    normalizer = list(kernel(opposite, n))
    def columns(rows):
        return [sum(((r >> q) & 1) << i for i,r in enumerate(rows)) for q in range(n)]
    h, v = columns(checks), columns(normalizer)
    seen = {}
    best = n+1
    witness = None
    for size in range(radius+1):
        for part in combinations(range(n), size):
            syn, tag = xor(h[q] for q in part), xor(v[q] for q in part)
            if syn not in seen:
                seen[syn] = tag, part
                continue
            t, p = seen[syn]
            # The first part in a bucket has minimum weight. If any two
            # tags differ, at least one of them differs from that first tag.
            if t != tag and len(p)+size < best:
                best = len(p)+size
                witness = sorted(set(p)^set(part))
    require(best <= 2*radius and len(witness)==best, ("distance witness", radius, best))
    return best, witness

dx, x = distance(HZ, HX, 4)
dz, z = distance(HX, HZ, 2)
print("n k dX dZ", n, 3, dx, dz, "X witness", x, "Z witness", z)
require((dx,dz) == (8,4), ("distances", dx, dz))
require(xor(HZ[3*i] for i in range(8)) == (1 << 8) | 1, "weight-two stabilizer")

# Symmetric triple cup formula, Menon et al. arXiv:2508.10714v2,
# Proposition 5, with coordinates inverted to match HX above.
N = list(kernel(HZ,n))
for shift in (8,2):
    incoming = [[0,shift], [0], [0]]
    outgoing = [[2,10] if shift==8 else [8,10], [1], [5]]
    gates = set()
    for i,j,k in permutations(range(3)):
        for g in range(m):
            for a,b,c,d,e,f in product(outgoing[j], outgoing[k], incoming[i],
                                      outgoing[k], incoming[i], incoming[j]):
                gates ^= {(m*i+(g+a+b)%m, m*j+(g+c+d)%m, m*k+(g+e+f)%m)}
    # Vanishing on the whole computational support is stronger than descent.
    require(not any(xor((u >> p) & (v >> q) & (w >> r) & 1 for p,q,r in gates)
                    for u,v,w in product(N,repeat=3)),
            ("nonzero phase on computational support", shift))
    print("offset",shift,"physical gates",len(gates),"zero phase on N^3")
