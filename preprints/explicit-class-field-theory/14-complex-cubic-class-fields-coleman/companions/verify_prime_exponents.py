#!/usr/bin/env python3
"""Finite checks for the odd-prime intersection examples. Run with python3 -IBO.

Use the integral basis 1, lambda, ..., lambda^(p-2) for Z[zeta_p],
lambda = zeta_p - 1. Since (lambda^(p-1)) = (p), the modulus ideal is
p^(n-1) (lambda^2). Reduction modulo lambda^2 gives F_p[lambda]/lambda^2.
Thus the first two coefficients are taken modulo p^n, the rest modulo
p^(n-1). We work throughout with integers.
"""

from itertools import product
from math import comb, gcd


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def subgroup_size(rows, q):
    """Order of the span of integer rows modulo q, a power of one prime."""
    rows = [list(row) for row in set(rows) if any(row)]
    size = 1
    while rows:
        pivot = min((row for row in rows if row[0]),
                    key=lambda row: gcd(q, row[0]), default=None)
        if pivot is None:
            rows = [row[1:] for row in rows]
            continue
        d = gcd(q, pivot[0])
        size *= q // d
        unit = pow(pivot[0] // d, -1, q)
        tail = [a*unit % q for a in pivot[1:]]
        # Pass to the kernel of projection on the first coordinate.
        # Retain multiples of the pivot whose first coordinate vanishes.
        rest = []
        for row in rows:
            require(row[0] % d == 0, "pivot divisibility")
            factor = row[0] // d
            y = ([(a-factor*b) % q for a, b in zip(row[1:], tail)]
                 if factor else row[1:])
            if any(y):
                rest.append(y)
        carry = [(q//d)*b % q for b in tail]
        if any(carry):
            rest.append(carry)
        rows = rest
    return size


def check(p, n, compute_indices):
    q = p**n
    length = (p-1)*(n-1) + 2
    orders = [q, q] + [q//p]*(p-3)
    # Columns of the expansion of zeta^j, reducing the one possible
    # lambda^(p-1) term by Phi_p(1+lambda).
    powers = [[(comb(j, k) - (j == p-1)*comb(p, k+1)) % orders[k]
               for k in range(p-1)] for j in range(p)]
    top = [sum((-1)**(length-1-j) * comb(length-1, j) * powers[j % p][k]
               for j in range(length)) % orders[k] for k in range(p-1)]
    require(top == [0, (-1)**(n-1)*(q//p) % q] + [0]*(p-3), "last power")
    require(all(sum(row[k] for row in powers) % orders[k] == 0
                for k in range(p-1)), "cyclotomic relation")
    basis = [tuple(int(i == j) for j in range(n+1)) for i in range(n+1)]
    A = list(product(range(p), repeat=n+1))
    B = [h for h in A if h[0] == 0]
    labels = [(1, x, *u) for x in range(3)
              for u in product(range(p), repeat=n-1)]
    weights = [(1, -2, 1)[e[1]] for e in labels]
    require(labels[0] == basis[0] and len(set(labels)) == 3*p**(n-1), "labels")

    def dot(h, e):
        return sum(a*b for a, b in zip(h, e)) % p

    def add(h, b):
        return tuple((x+y) % p for x, y in zip(h, b))

    def scaled_sub(h, b, t):
        return tuple((x-t*y) % p for x, y in zip(h, b))

    # Full Fourier array including the deleted label. Test its factorization
    # before reducing modulo the ideal, by comparing coefficients of zeta^j.
    def spectrum(h):
        coeff = [0]*p
        for e, v in zip(labels, weights):
            coeff[dot(h, e)] += v
        reduced = [x-coeff[-1] for x in coeff]
        predicted = [0]*p
        if not any(h[2:]):
            for x, v in enumerate([1, -2, 1]):
                predicted[(h[0]+x*h[1]) % p] += v*(q//p)
        require(reduced == [x-predicted[-1] for x in predicted], ("Fourier", h))
        require(all(sum(c*row[k] for c, row in zip(coeff, powers)) % mod == 0
                    for k, mod in enumerate(orders)), ("valuation", h))

    # Omit f. All its differences at h and h+b vanish for b in B.
    for h in A:
        spectrum(h)
    labels, weights = labels[1:], weights[1:]
    r = len(labels)
    evaluations = {h: [dot(h, e) for e in labels] for h in A}
    require(all(len({evaluations[b][i] for b in B}) == p for i in range(r)),
            "trivial restriction to B")

    # Directly enumerate all conjugates of all basic commutators and
    # the character given by the coefficient of lambda.
    linear = {h: [v*powers[a][1] % q for v, a in zip(weights, evaluations[h])]
              for h in A}
    divisors = [q]*r
    for h in A:
        for b in B:
            diff = [u-v for u, v in zip(linear[h], linear[add(h, b)])]
            require(sum(diff) % q == 0, ("commutator sum", h, b))
            divisors = [gcd(g, a) for g, a in zip(divisors, diff)]
    require(divisors == [1]*r, ("character orders", divisors))

    line = f"p={p}  n={n}  r={r}  conjugates={len(A)*len(B)}  exponent={q}"
    if compute_indices:
        # Embed all coordinates in (Z/q)^(r*(p-1)) for direct group orders.
        vectors = {h: tuple((v*x % mod)*(q//mod)
                            for v, a in zip(weights, evaluations[h])
                            for x, mod in zip(powers[a], orders))
                   for h in A}

        def difference(x, y):
            return tuple((a-b) % q for a, b in zip(x, y))

        def delta(h, b):
            return difference(vectors[h], vectors[add(h, b)])

        comm = {(h, b): delta(h, b) for h in A for b in basis[1:]}
        size = subgroup_size(comm.values(), q)
        index = p**(length-1)
        for i, e in enumerate(labels):
            # U_e projects onto ker(e). Its commutators with P' are
            # differences of translates by generators of ker(e).
            ker = [scaled_sub(z, basis[0], dot(z, e)) for z in basis[1:]]
            rows = {difference(comm[h, b], comm[add(h, z), b])
                    for h in A for b in basis[1:] for z in ker}
            # To these add the commutators of lifts of a basis of ker(e):
            # one lift s*(0,-t) with e(t)=1, and B intersect ker(e).
            a = next(z for z in basis[1:] if dot(z, e))
            inv = pow(dot(a, e), -1, p)
            sub = [scaled_sub(z, a, inv*dot(z, e)) for z in basis[1:] if z != a]
            rows.update(delta(h, b) for h in A for b in sub)
            block = slice(i*(p-1), (i+1)*(p-1))
            require(all(not any(row[block]) for row in rows), "coordinate descent")
            image = subgroup_size([row[block] for row in comm.values()], q)
            require(image == index and image*subgroup_size(rows, q) == size,
                    ("derived index", e, image, size))
        line += f"  |P'|={size}  [P':U_e']={index} for all targets"
    print(line)


def ternary_support():
    """Enumerate all X wedge B(X) on the projective plane for linear B over F3."""
    points = [x for x in product(range(3), repeat=3) if next((i for i in x if i), 0) == 1]
    require(len(points) == 13, "projective plane")
    # Scalar maps do not affect the wedge. Set the last diagonal entry to zero.
    smallest = len(points)
    for a, b, c, d, e, f, g, h in product(range(3), repeat=8):
        support = []
        for x, y, z in points:
            u, v, w = a*x + b*y + c*z, d*x + e*y + f*z, g*x + h*y
            if (x*v-y*u) % 3 or (x*w-z*u) % 3 or (y*w-z*v) % 3:
                support.append((x, y, z))
        if support:
            smallest = min(smallest, len(support))
        if len(support) == 8:
            require(any(sum((a0*x+b0*y+c0*z) % 3 == 0 for x, y, z in support) == 2
                        for a0, b0, c0 in points), "no two-point line")
    require(smallest == 8, ("projective support", smallest))


if __name__ == "__main__":
    ternary_support()
    print("All 6561 ternary sections checked, minimum support 8.")
    for p0, n0 in [(3, 1), (5, 1), (7, 1), (3, 2), (5, 2),
                   (3, 3), (3, 4), (7, 2), (11, 2)]:
        check(p0, n0, p0**n0 <= 27)
    print("All finite checks passed.")
