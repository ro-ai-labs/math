"""Check the label partition and index bijections for complex norm descent.

Run with python3 -IBO. No transcendental evaluations or number field library.
"""

from collections import Counter
from itertools import product


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def coordinates(p, x, y, z):
    # The two integral bases of Paper 14.
    if p == 13:
        return z, -x-3*z, 3*x-y+6*z
    return z, x+2*z, 2*x+y+6*z


def norm(a, b, c):
    # Determinant of multiplication by a+b*theta+c*theta^2, theta^3=1-theta.
    return (a*((a-c)**2-b*(c-b)) - c*(b*(a-c)-c*(c-b))
            + b*(b*b-c*(a-c)))


def log_table(R):
    m = R//3
    table = {sign*pow(2, j, R) % R: j for j in range(m) for sign in (-1, 1)}
    require(len(table) == 2*m, "discrete indices")
    return table


def base(p):
    v = (-2, 1, 5) if p == 13 else (-1, 6, 5)
    return {tuple(h*i % 11 for i in v) for h in (1, 3, 4, 5, 9)}


def base_exclusion(p):
    # Reduction from the raw modulus 3 to 1, before the unit condition.
    counts = Counter()
    samples = base(p)
    for x, y, z in samples:
        for i, j, k in product(range(3), repeat=3):
            a, b, c = coordinates(p, x+11*i, y+11*j, z+11*k)
            one = (a-b+c) % 3 == 0  # theta = -1
            two = (a+c) % 3 == (b+c) % 3 == 0  # theta^2 = theta+1
            require((norm(a, b, c) % 3 == 0) == (one or two), "prime factors")
            counts[one, two] += 1
    require(counts == {(True, True): 5, (True, False): 40,
                       (False, True): 10, (False, False): 80}, "base counts")
    # Positive generators of (3)/J have values 1,10,8,3 modulo q_11.
    for u in (1, 10, 8, 3):
        image = {tuple(u*x % 11 for x in t) for t in samples}
        sign = 1 if u in (1, 3) else -1
        require(image == {tuple(sign*x % 11 for x in t) for t in samples},
                "reflection at 11")


def compose(row, multiplier):
    a, b, c = multiplier
    columns = ((a, b, c), (c, a-c, b), (b, c-b, a-c))
    return tuple(sum(u*v for u, v in zip(row, column)) for column in columns)


def cross(a, b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def dot(a, b):
    return sum(u*v for u, v in zip(a, b))


def check_edges(p):
    from math import gcd

    A = (-3, -1, 0) if p == 13 else (-2, 1, 0)
    inverse = (1, 0, 1)
    B = compose(A, inverse)
    gamma = coordinates(p, 0, 0, 1)
    require(cross(A, B) == gamma, "edge orientation")
    for factor, residue in [((2, -1, 1), 8), ((1, 1, 0), 10)]:
        require(dot(factor, (1, 9, 81)) % 11 == residue, "transport multiplier")
        U = compose(A, factor)
        V = compose(U, inverse)
        if residue == 8:
            triangles = [(A, B, V, -p), (A, U, V, -3*p)]
        else:
            triangles = [(A, B, U, -p), (B, U, V, -p)]
        for a, b, c, determinant in triangles:
            require(dot(cross(a, b), c) == determinant, "triangle")
            for x, y in ((a, b), (b, c), (a, c)):
                require(gcd(*x) == 1 and gcd(*y) == 1, "primitive row")
                require(dot(x, gamma) % p == dot(y, gamma) % p == 0, "upper lattice")
                require(any(t % p for t in cross(x, y)), "good edge")


def check_fibres(p):
    # Enumerate independently at each level, without constructing high
    # labels by lifts of accepted lower labels.
    count = 0
    for R in (9, 27, 81):
        table = log_table(R)
        prev = log_table(R//3) if R > 9 else None
        bins = Counter()
        for x0, y0, z0 in base(p):
            for i, j, k in product(range(R), repeat=3):
                x, y, z = x0+11*i, y0+11*j, z0+11*k
                n, rem = divmod(norm(*coordinates(p, x, y, z)), 121)
                require(not rem, "norm divisibility")
                if n % 3 == 0:
                    continue
                shift = table[n % R]
                bins[shift] += 1
                if prev:
                    Q = 11*(R//3)
                    old = norm(*coordinates(p, x % Q, y % Q, z % Q))//121
                    require(prev[old % (R//3)] == shift % (R//9), "wrong fibre")
                count += 1
        require(bins == {j: 80*R*R//9 for j in range(R//3)}, "bin counts")
    return count


def check_product_indices():
    checks = 0
    for d, p in product((2, 3, 5, 9), (13, 17)):
        # Integer shifts in the smoothed denominator permute the roots.
        require({p*c % d for c in range(d)} == set(range(d)), "root order")
        for cutoff in (1, 4):
            expected = set(product(range(d*cutoff), repeat=2))
            pairs = list(product(range(cutoff), range(cutoff), range(d), range(d)))
            lower = {(d*j+d-1-r, d*k+s) for j, k, r, s in pairs}
            upper = {(d*j+r, d*k+d-1-s) for j, k, r, s in pairs}
            require(len(pairs) == len(lower) == len(upper), "multiplicity")
            require(lower == upper == expected, "index partition")
            checks += 2*len(pairs)
    return checks


if __name__ == "__main__":
    total = 0
    for prime in (13, 17):
        base_exclusion(prime)
        check_edges(prime)
        total += check_fibres(prime)
    print("PASS.", total, "unit labels at R=9,27,81 and",
          check_product_indices(), "gamma indices. Both base partitions checked.")
