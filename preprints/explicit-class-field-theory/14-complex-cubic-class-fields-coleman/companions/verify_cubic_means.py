"""Finite conditional means for K = Q(theta), theta^3+theta=1, at 27.

Run python3 -IBO verify_cubic_means.py.  Integer arithmetic only.  The
orientation comes from the two ninth-power residue symbols, not a ray
field or conductor table.  Character values are powers of exp(2*pi*i/18),
with None reserved for zero.
"""

from collections import Counter, defaultdict
from itertools import product
from math import gcd, lcm

def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


# In F_q[Z]/Phi_9, the transferred residue at q is determined by
# prod_Delta u(Z^a)^floor(q*[a^-1]_9/9) = Z^(q*j). This works even
# for nonsplit q. No choice of a particular prime above q is needed.
def residue(q, t, first):
    def mul(X, Y):
        p = [0] * 11
        for i, x in enumerate(X):
            for j, y in enumerate(Y):
                p[i + j] += x * y
        for i in range(10, 5, -1):
            p[i - 3] -= p[i]
            p[i - 6] -= p[i]
        return tuple(v % q for v in p[:6])

    def power(X, n):
        out = one
        for _ in range(n):
            out = mul(X, out)
        return out

    one = (1, 0, 0, 0, 0, 0)
    root = (0, 1, 0, 0, 0, 0)
    z = [power(root, a) for a in range(9)]
    check(power(root, 9) == one and len(set(z)) == 9, "cyclotomic basis")
    acc = one
    for a in (1, 2, 4, 5, 7, 8):
        if first:
            # Integral expression for (1+t*Z^a)/(1+t*Z^-a).
            cs = [(t*t, 1), (t*t, 5), (-t*t, 3),
                  (t-1, 4), (1-t, 2), (-t, 6)]
            u = tuple(sum(c * z[a*k % 9][i] for c, k in cs) % q
                      for i in range(6))
            top = tuple((x + t*y) % q for x, y in zip(one, z[a]))
            bot = tuple((x + t*y) % q for x, y in zip(one, z[-a]))
            check(mul(u, bot) == top, "anti-unit formula")
        else:
            u = z[a]
        acc = mul(acc, power(u, q * pow(a, -1, 9) // 9))
    return z.index(acc) * pow(q, -1, 9) % 9


# CRT at 27. The root 20 gives the linear component. On the other
# component theta^2 = 7 theta + 4. Local elements are tuples of length f.
def crt(x, y, z):
    return ((x + 20*y + 400*z) % 27,), ((x + 4*z) % 27, (y + 7*z) % 27)


def mul(a, b):
    if len(a) == 1:
        return (a[0]*b[0] % 27,)
    x, y = a
    u, v = b
    return ((x*u + 4*y*v) % 27, (x*v + y*u + 7*y*v) % 27)


def power(a, n):
    t = (1,) + (0,) * (len(a)-1)
    for _ in range(n):
        t = mul(t, a)
    return t


def isunit(a):
    return any(x % 3 for x in a)


def ell(a):
    t = power(a, 8)
    d = tuple((v - (i == 0)) // 3 for i, v in enumerate(t))
    # log(1+3d)/3 = d - 3d^2/2 + 3d^3 mod 9; the cubic term matters.
    return tuple((x + 3*y + 3*z) % 9
                 for x, y, z in zip(d, power(d, 2), power(d, 3)))


def log_vector(pair):
    (l,), (x, y) = map(ell, pair)
    C = (l - x - 20*y) * pow(256, -1, 9) % 9
    return (x - 4*C) % 9, (y - 7*C) % 9, C


def norm(pair):
    (a,), (b, c) = pair
    return a * (b*b + 7*b*c - 4*c*c) % 27


def label(pair):
    A, B, C = log_vector(pair)
    n = norm(pair)
    v = (3*A + 4*C) % 9
    check(v == (n**6 - 1)//9 % 9, "cyclotomic norm formula")
    return (2*A-B-C) % 9, v, int(n % 3 == 2)


def phase(chi, lab):
    a, b, c = chi
    u, v, e = lab
    return (2*(a*u + b*v) + 9*c*e) % 18


# The nonzero terms form the image of a group coset with uniform counting
# measure. Check this before using cancellation of nontrivial roots.
def mean(vals):
    counts = Counter(vals)
    if len(counts) == 1:
        return next(iter(counts))
    counts.pop(None, 0)  # vanished nonunits in a whole-ring mean
    check(len(counts) > 1 and len(set(counts.values())) == 1, "weights")
    step = 18 // len(counts)
    u = next(iter(counts))
    check(set(counts) == set(range(u % step, 18, step)), "root coset")
    return None


def reduce_mod(a, j):
    return tuple(x % 3**j for x in a)


def local_data(f):
    ring = list(product(range(27), repeat=f))
    units = [u for u in ring if isunit(u)]
    blocks = []
    for j in range(4):
        buckets = defaultdict(list)
        for t in ring:
            buckets[reduce_mod(t, j)].append(t)
        check(len(buckets) == 3**(j*f), "local fibre count")
        blocks.append(buckets)
    return ring, units, blocks


def gauss_check(V, f, d):
    # The additive autocorrelation at t depends only on the valuation
    # of t by unit equivariance. Use one shift of each valuation. Its
    # Fourier transform is the squared unnormalised Gauss sum.
    q = 3**f
    for j in range(4):
        coeff = [0]*18
        for x, val in V.items():
            y = ((x[0] + 3**j) % 27,) + x[1:]
            if val is not None and V[y] is not None:
                coeff[(V[y]-val) % 18] += 1
        for k in range(17, 5, -1):  # Phi_18 = X^6-X^3+1
            coeff[k-3] += coeff[k]
            coeff[k-6] -= coeff[k]
        goal = q**3
        if d:
            goal = q**(3-d)*(q**d*(j >= d)-q**(d-1)*(j >= d-1))
        check(coeff[:6] == [goal,0,0,0,0,0], "Gauss support and norm")


def local_means(data, phases, gammas):
    ring, units, blocks = data
    replacement = mean(phases.values())
    V = {x: phases.get(x, replacement) for x in ring}
    one = (1,) + (0,) * (len(ring[0])-1)
    out = []
    for j, buckets in enumerate(blocks):
        proj = {t: mean(V[u] for u in fibre) for t, fibre in buckets.items()}
        at_one = proj[reduce_mod(one, j)]
        check(at_one in (0, None), "projection at one")
        keep = at_one == 0
        for x in ring:
            check(proj[reduce_mod(x, j)] == (V[x] if keep else None),
                  "projected value")
        nz = sum(x is not None for x in proj.values())
        check(nz * len(ring) == len(proj) * (len(ring) if replacement == 0
              else len(units)) * keep, "squared mean norm")
        fibre = buckets[reduce_mod(one, j)]
        for g in gammas:
            check(mean(V[mul(g, u)] for u in fibre) == (V[g] if keep else None),
                  "ideal orientation or support deletion")
        out.append(keep)
    gauss_check(V, len(one), out.index(True))
    return out, V


def expected_cond(chi):
    a, b, c = chi
    return tuple(3 if v % 3 else 2 if v % 9 else c
                 for v in (4*a + 7*b, gcd(a, b)))


def main():
    check(gcd(256, 27) == 1 and (20**3 + 20 - 1) % 27 == 0 and
          all((x*x - 7*x - 4) % 3 for x in range(3)), "CRT")
    primes = [(13, 6, (1,2,0)), (37, 12, (1,3,0)),
              (43, 5, (1,2,3)), (11, 9, (2,1,0))]
    prime_labels = []
    for q, t, alpha in primes:
        a, b, c = alpha
        check(a*((a-c)**2-b*(c-b)) - c*(b*(a-c)-c*(c-b))
              + b*(b*b-c*(a-c)) == q, "absolute ideal norm")
        check((t**3+t-1) % q == 0 and
              sum(x * t**i for i, x in enumerate(alpha)) % q == 0, "prime")
        j = (residue(q, t, True), residue(q, t, False), int(q % 3 == 2))
        check(j == label(crt(*alpha)) and norm(crt(*alpha)) == q % 27,
              "Frobenius orientation")
        prime_labels.append(j)
    check(prime_labels == [(3,2,0), (4,6,0), (2,1,0), (8,1,1)], "labels")
    print("q=13,37,43,11 labels:", prime_labels)

    A, B = local_data(1), local_data(2)
    theta = crt(0, 1, 0)
    check(label(theta) == (0,0,0), "positive unit")
    chars = list(product(range(9), range(9), range(2)))
    pairs = list(product(A[1], B[1]))
    # Enumerate directly from the first two Frobenius rows, the positive
    # unit theta, and -1 (a positive lift is 26). No conductor input.
    gens = (theta, crt(1,2,0), crt(1,3,0), crt(-1,0,0))
    powers = [[tuple(power(x, k) for x in g) for k in range(n)]
              for g, n in zip(gens, (72,9,9,2))]
    labels = {}
    for h, a, b, c in product(range(72), range(9), range(9), range(2)):
        p = powers[0][h]
        for j, k in enumerate((a,b,c), 1):
            p = tuple(mul(s,t) for s,t in zip(p,powers[j][k]))
        check(p not in labels, "duplicate residue")
        labels[p] = tuple((a*x+b*y+c*z) % n for x,y,z,n in
                          zip(prime_labels[0],prime_labels[1],(0,0,1),(9,9,2)))
    check(set(labels) == set(pairs) and all(labels[p] == label(p) for p in pairs),
          "independent logarithmic labels")
    check(Counter(labels.values()) == Counter({chi: 72 for chi in chars}),
          "full ray quotient")
    for g in [theta, crt(-1,0,0), crt(1,2,0), crt(1,3,0)]:
        for p in pairs:
            v = tuple(mul(s,t) for s,t in zip(p,g))
            check(labels[v] == tuple((x+y) % n for x,y,n in
                  zip(labels[p],labels[g],(9,9,2))), "multiplicative labels")
    levels = list(product(range(4), repeat=2))
    orders = {}
    for i, j in levels:
        rows = {(reduce_mod(u,i),reduce_mod(v,j)) for u,v in pairs}
        orbit = {(reduce_mod(power(theta[0], k), i),
                  reduce_mod(power(theta[1], k), j)) for k in range(72)}
        orders[i,j] = len(rows) // len(orbit)
        check(len(orbit) == lcm(1 if i == 0 else 2*3**(i-1),
                                1 if j == 0 else 8*3**(j-1)), "unit order")
        # Reduce the principal congruence units at this modulus;
        # their labels form the kernel under reduction to this level.
        kernel = {labels[p] for p in pairs if
                  all(reduce_mod(u,e) == reduce_mod(t,e)
                      for u,t,e in zip(p,crt(1,0,0),(i,j)))}
        check(len(kernel)*orders[i,j] == 162, "quotient labels")
        for chi in chars:
            d, e = expected_cond(chi)
            check(all(phase(chi,s)==0 for s in kernel) == (d<=i and e<=j),
                  "principal kernel test")

    primes_and_bad = [crt(*a) for _,_,a in primes]
    primes_and_bad += [crt(1,1,0), crt(2,-1,1), crt(3,0,0)]
    seen = Counter()
    kept = defaultdict(list)
    ordinary = Counter()
    for chi in chars:
        d, e = expected_cond(chi)
        proj = []
        V = []
        for ix, data in enumerate((A,B)):
            def lift(x):
                return (x,(1,0)) if ix == 0 else ((1,),x)
            ans, values = local_means(data,
                    {x: phase(chi,labels[lift(x)]) for x in data[1]},
                    [g[ix] for g in primes_and_bad])
            proj.append(ans)
            V.append(values)
        for i,j in levels:
            keep = proj[0][i] and proj[1][j]
            check(keep == (d<=i and e<=j), "conductor projection")
            seen[i,j] += keep
            if keep:
                kept[i,j].append(chi)
            ordinary[i,j] += keep and chi[2]==0
        for g, j in zip(primes_and_bad, prime_labels):
            check((V[0][g[0]] + V[1][g[1]]) % 18 == phase(chi,j),
                  "joint Frobenius")
        for ix, g in enumerate(primes_and_bad[4:]):
            vanishes = (d>0, e>0, d+e>0)[ix]
            check((None in (V[0][g[0]],V[1][g[1]])) == vanishes,
                  "ramified coordinate")
    for i,j in levels:
        columns = {tuple(phase(c, lab) for c in kept[i,j]) for lab in chars}
        check(len(columns) == orders[i,j], "distinct projected labels")
        check(seen[i,j] == orders[i,j] and
              ordinary[i,j]*(2 if i*j else 1)==orders[i,j],"group orders")
    print("signed orders:", [[seen[i,j] for j in range(4)] for i in range(4)])
    print("PASS 162 characters, 16 divisors, 2592 projections, all labels, "
          "mean and Gauss norms, 7 ideal actions")

if __name__ == "__main__":
    main()
