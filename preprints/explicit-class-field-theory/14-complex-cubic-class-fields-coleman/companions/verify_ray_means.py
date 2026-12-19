#!/usr/bin/env python3
"""Bohr means in two ideal charts of Q(sqrt(-5)). Run python3 -IBO."""
from collections import Counter
from itertools import product


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def mul(x, y):                         # O/4O, s^2=-5
    a, b = x
    c, d = y
    return ((a*c-5*b*d) % 4, (a*d+b*c) % 4)


def chart(j, t):                       # coordinates of t or t(1+s)/2
    a, b = t
    return t if not j else (-3*b % 4, (a+b) % 4)


A = list(product(range(4), repeat=2))
HALF = list(product(range(8), repeat=2))  # x represents x/2 modulo 4
BITS = list(product(range(2), repeat=3))
# Units s^a(1+2s)^b modulo 4. The element -1=s^2 acts trivially.
U = {}
t = (1, 0)
for a in range(4):
    for b in range(2):
        U[mul(t, (1, 2*b))] = (a, b)
    t = mul(t, (0, 1))
check(set(U) == {x for x in A if sum(x) % 2}, "units")
P = [A, [x for x in A if x not in U], [(0, 0), (0, 2), (2, 0), (2, 2)],
     [(0, 0), (2, 2)], [(0, 0)]]       # powers of (2,1+s) modulo 4


def phase(bits, j, t):                  # exponent of i on a generator
    u, v, w = bits
    a, b = U[t]
    return (j*(u+v+2*w)+2*(a*u+b*v)) % 4


# Vectors in Z[z]/(z^4+1), z=exp(2*pi*i/8). All denominators suppressed.
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def accumulate(terms):
    out = [0]*4
    for vec, exp, scale in terms:
        for i, c in enumerate(vec):
            k = (exp+i) % 8
            out[k % 4] += scale*c*(1 if k < 4 else -1)
    return tuple(out)


def roots(exps):
    return accumulate((ONE, k, 1) for k in exps)


def test(j):
    H = [{chart(j, t) for t in h} for h in P]
    dual = [{k for k in A if all(dot(k, t) % 4 == 0 for t in h)} for h in H]
    check([len(d) for d in dual] == [1, 2, 4, 8, 16], "dual sizes")
    out = {m: {t: [] for t in U} for m in range(5)}
    counts = Counter()
    for bits in BITS:
        # Find the smallest level on whose unit classes this restriction factors.
        r = next(m for m in range(5) if all(phase(bits, 0, t) == 0 for t in U
                 if ((t[0]-1) % 4, t[1]) in P[m]))
        counts[r] += 1
        n = 2**r
        # Inflate to the common additive chart modulo 4. For r=0 all
        # residues of this chart map to the sole generator modulo O.
        f = {chart(j, t): 2*phase(bits, j, t if r else (1, 0))
             for t in (U if r else A)}
        ft = {k: roots(a-2*dot(k, t) for t, a in f.items()) for k in A}
        supp = {k for k in A if ft[k] != ZERO}
        check(supp == (dual[r]-dual[r-1] if r else dual[0]), "primitive", bits, j)
        check(all(n*sum(x*x for x in ft[k]) == 16**2 for k in supp), "Gauss norm")

        # Evaluate D(y/2)D(-y/2) directly, suppressing the factor 1/n^2.
        F = [tuple((a+2) % 4-2 for a in k) for k in dual[r]]
        D2 = {y: roots(dot(a, y)-dot(b, y) for a in F for b in F) for y in HALF}
        # Independently group actual frequencies (including distinct lifts).
        mult = Counter((a[0]-b[0], a[1]-b[1]) for a in F for b in F)
        spec = [(k, ft[k[0] % 4, k[1] % 4], w) for k, w in mult.items()
                if (k[0] % 4, k[1] % 4) in supp]
        values = {}
        for x, y in HALF:
            # Common denominator 16*n, because every coset occurs 16/n times.
            value = accumulate((D2[(x-2*a) % 8, (y-2*b) % 8], p, 1)
                               for (a, b), p in f.items())
            fourier = accumulate((z, dot(k, (x, y)), w) for k, z, w in spec)
            check(value == fourier, "interpolation", bits, j, x, y)
            values[x, y] = value
        for t in A:
            target = accumulate([(ONE, f[t], 16*n)]) if t in f else ZERO
            check(values[2*t[0], 2*t[1]] == target, "lattice", bits, j, t)

        for m, h in enumerate(H):
            for (x, y), val in values.items():
                avg = accumulate((values[(x+2*a) % 8, (y+2*b) % 8], 0, 1) for a, b in h)
                want = tuple(len(h)*z for z in val) if r <= m else ZERO
                check(avg == want, "mean", bits, j, m, x, y)
            for t in U:
                a, b = chart(j, t)
                if r <= m:
                    out[m][t].append(tuple(z//(16*n) for z in values[2*a, 2*b]))
    check(counts == {0: 2, 2: 2, 4: 4}, "conductor census")
    return out


if __name__ == "__main__":
    labels = list(product(range(2), U))
    for (j, t), (k, u) in product(labels, repeat=2):
        v = mul(t, u)
        if j*k:
            v = mul(v, (2, 1))          # a_0^2 = (s-2)
        for bits in BITS:
            check((phase(bits, j, t)+phase(bits, k, u)) % 4 == phase(bits, j ^ k, v),
                  "ideal multiplication")
    tables = [test(j) for j in range(2)]
    orders = []
    for m in range(5):
        cols = {tuple(tables[j][m][t]) for j, t in labels}
        orders.append(len(cols))
        check(all(len(x) == len(cols) for x in cols), "ray labels", m)
    check(orders == [2, 2, 4, 4, 8], "orders")
    print("PASS 2 ideal charts, 8 characters, ray group orders", orders)
    print("PASS 16 primitive spectra, 1024 half-lattice values, 5120 mean identities")
