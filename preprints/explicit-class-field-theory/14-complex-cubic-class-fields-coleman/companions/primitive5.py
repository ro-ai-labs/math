"""Projection certificates for the least primitive logarithms of period five.

Run python3 -BO primitive5.py. Only the arithmetic of the local elements
from stark_index5.py and the standard library are used in the test.
"""
from fractions import Fraction
from itertools import product
from math import gcd, lcm

from stark_index5 import INDEX, MODULI, ONE, PRIMES, local, mul, power, require


def project(a, b):
    # Signed quotient H -> C_a x C_b, with the second index varying fastest.
    inertia, frob = local()
    dim = a*b
    basis = list(product(range(a), range(b)))

    def index(g):
        i = INDEX[g[1]]
        return (i//270 % a)*b+i % b

    def add(i, j):
        x, y = basis[i]
        u, v = basis[j]
        return ((x+u) % a)*b+(y+v) % b

    for p, I in inertia.items():
        edges = [(g[0], index(g)) for g in I]
        if (a, b) == (3, 27):
            if p == 19:
                require((-1, 0) in edges, "vanishing projection")
            else:
                size = 3 if p == 61 else 27
                expected = {27*j if p == 61 else j for j in range(size)}
                require({i for s, i in edges} == expected and
                        all(s == 1 for s, i in edges), "complementary factors")
                require(frob[p][0] == -1, "odd Frobenius lift")

    def vector(m):
        kernel = {ONE}
        for p in PRIMES:
            if m % p:
                kernel = {mul(x, y) for x in kernel for y in inertia[p]}
        z = [Fraction(0)]*dim
        for g in kernel:
            z[index(g)] += g[0]
        for p, I in inertia.items():
            if m % p == 0:
                v = z.copy()
                for h in I:
                    u = mul(h, power(frob[p], -1))
                    for j, t in enumerate(z):
                        v[add(index(u), j)] -= u[0]*t/len(I)
                z = v
        return z

    return {m: vector(m) for m in MODULI}


def subgroups(orders):
    # Enumerate subgroups by adjoining one element at a time.
    points = set(product(*(range(n) for n in orders)))
    zero = (0,)*len(orders)
    initial = frozenset([zero])
    generated = {initial}
    todo = [initial]
    while todo:
        h = todo.pop()
        for x in points-h:
            coset = h
            extension = set(h)
            while True:
                coset = {tuple((u+v) % n for u, v, n in zip(x, y, orders)) for y in coset}
                if zero in coset:
                    break
                extension.update(coset)
            k = frozenset(extension)
            if k not in generated:
                generated.add(k)
                todo.append(k)
    return generated


def all_fields():
    two = subgroups((2, 4, 2))
    fixed = sum((1, 0, 0) in h for h in two)
    odd = len(subgroups((3, 27)))*len(subgroups((5,)))
    require((len(two)*odd, fixed*odd) == (756, 224), "intermediate fields")
    print("PASS 532 fields with real inertia and 224 fixed fields")

    # The odd faithful characters on each cyclic quotient must use this level.
    inertia, frob = local()
    for t, v, order, level in ((3, 135, 4, 314089), (4, 15, 18, 16531), (6, 0, 2, 1159)):
        def trivial(g):
            i = INDEX[g[1]]
            return (270*(g[0] == -1)+45*t*(i//270)+2*v*(i % 270)) % 540 == 0

        require(540//gcd(270, 45*t, 2*v) == order, "cyclic quotient order")
        ramified = {p for p in PRIMES if not all(map(trivial, inertia[p]))}
        support = [m for m in MODULI if all(m % p == 0 for p in ramified)
                   and not any(m % p == 0 and trivial(frob[p]) for p in PRIMES.keys()-ramified)]
        require(support == [level], ("necessary norm level", t, v))
    print("PASS three cyclic quotient witnesses for minimality")


def main():
    all_fields()
    c = project(4, 1)
    w = (1, 269, -539, -271)
    for m, z in c.items():
        for i in range(4):
            t = sum(v*z[(j-i) % 4] for j, v in enumerate(w))
            require(t % 1080 == 0, ("weight", m, i))
    print("PASS divisibility by 1080 on the order-four quotient")
    project(3, 27)
    require(lcm(1080, 81) == 3240, "minimum")
    print("PASS complementary inertia factors on the order-81 quotient")
    c = project(4, 2)
    left = [x-3*y for x, y in zip(c[19], c[271])]
    z = [3*x-45*y for x, y in zip(c[1159], c[16531])]
    require(left == [x+z[i-2] for i, x in enumerate(z)], "parity relation")
    print("PASS parity relation on the order-eight quotient")


if __name__ == "__main__":
    main()
