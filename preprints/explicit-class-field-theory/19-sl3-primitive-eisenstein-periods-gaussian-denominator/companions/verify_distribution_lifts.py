"""Exact finite distribution and period checks for the Paper 15/19 companion.

Run python3 -IBO verify_distribution_lifts.py. Compute both components of
Gaussian rational periods separately. This verifies finite residue identities,
not the passage to cohomology or the inverse limit.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def character(N):
    """Values are exponents of i. Entries at the nonunit zero are unused."""
    if N == 13:
        return {pow(2, j, N): j % 4 for j in range(12)}
    return {j: 0 if pow(j, (N-1)//2, N) == 1 else 2 for j in range(1, N)}


def bernoulli(n, x):
    if n == 3:
        return x * (x - 1) * (x - Q(1, 2))
    if n == 4:
        return x*x * (x-1)**2 - Q(1, 30)
    raise ValueError(n)


def line(v, p, modulus):
    pivot = next(a for a in v if a % p)
    inverse = pow(pivot, -1, modulus)
    return tuple(a * inverse % modulus for a in v)


def check_annuli(p):
    """Check all neighbours of the standard vertex, at projective level 2.

    Each B corresponds to a line or plane in F_p^3. Keep B minus pA fixed
    and multiply A minus B by p. Count on the target modulo p^3 A.
    """
    zero = (0, 0, 0)
    vectors = list(product(range(p), repeat=3))
    directions = {line(v, p, p) for v in vectors if v != zero}
    spaces = []
    for u in directions:
        spaces.append({tuple(a*x % p for x in u) for a in range(p)})
        spaces.append({v for v in vectors if sum(a*b for a, b in zip(u, v)) % p == 0})
    m = p*p
    require(len({frozenset(s) for s in spaces}) == 2*(m+p+1), "neighbours")
    source = Counter(line(v, p, m) for v in product(range(m), repeat=3)
                     if any(a % p for a in v))
    for space in spaces:
        images = Counter()
        for v in product(range(m*p), repeat=3):
            reduced = tuple(a % p for a in v)
            if reduced not in space:
                continue
            if reduced == zero:
                v = tuple(a//p for a in v)
                if tuple(a % p for a in v) in space:
                    continue
            images[line(v, p, m)] += 1
        expected = {key: count * (p**3 if tuple(x % p for x in key) in space else 1)
                    for key, count in source.items()}
        require(images == expected, ("annulus", p, space))
    print(f"p={p} checked {len(spaces)} neighbours and {len(source)} cylinders per edge")


def check(n, N, p, depth):
    chi = character(N)
    require(chi[N-1] == 2*(n % 2), "parity")
    parts = (1, 0, -1, 0)
    # Sum all primitive translates using their first coordinates. A full
    # transverse fibre accounts for the factor N^(n-1). For a nonfixed
    # line the summand is only a weight, not a U-coordinate period.
    def weight(j, b, component):
        return Q(N**(n-1), n) * sum(
            parts[(chi[a] + j*chi[p % N] - component) % 4] *
            bernoulli(n, (Q(a, N) + Q(b, p**j)) % 1)
            for a in chi
        )

    base = tuple(weight(0, 0, c) for c in range(2))
    require(any(base), ("period", N))
    if N == 11:
        require(base == (6, 0), base)
    previous = None
    periods = []
    for j in range(1, depth+1):
        m = p**j
        phi = m - m//p
        counts = defaultdict(Counter)
        reduced = Counter()
        for v in product(range(m), repeat=n):
            if all(a % p == 0 for a in v):
                continue
            key = line(v, p, m)
            counts[key][v[0]] += 1
            if j > 1:
                reduced[tuple(a % (m//p) for a in v)] += 1
        require(len(counts)*phi == m**n - (m//p)**n, (n, p, j))
        require(all(sum(row.values()) == phi for row in counts.values()), "generators")
        if j > 1:
            require(len(reduced) == len(previous[0])*(phi//p), "fibre count")
            require(set(reduced.values()) == {p**n}, "pullback")
        fixed = (0, 1) + (0,)*(n-2)
        current = []
        for c in range(2):
            by_first = [weight(j, b, c) for b in range(m)]
            sums = {key: sum(mult * by_first[b] for b, mult in row.items())
                    for key, row in counts.items()}
            rotated = sum(parts[(j*chi[p % N] + k - c) % 4]*base[k]
                          for k in range(2))
            require(sums[fixed] == phi * rotated, ("fixed", p, j, c))
            if previous is None:
                require(sum(sums.values()) == base[c]-rotated, ("mass", N, p, c))
            else:
                pushed = defaultdict(int)
                for key, value in sums.items():
                    pushed[line(key, p, m//p)] += value
                require(pushed == previous[c], ("transition", N, p, j, c))
            current.append(sums)
        previous = current
        periods.append(tuple(str(row[fixed]) for row in current))
    if n == 3:
        # gA_1 is the union of p^3 level-four cylinders with x_1=0
        # and x_3 a multiple of p, normalized by x_2=1.
        lifts = len(range(0, p**4, p))
        generators = sum(bool(a % p) for a in range(p**4))
        actual = tuple(lifts * generators * sum(
            parts[(4*chi[p % N] + k - c) % 4]*base[k] for k in range(2))
                       for c in range(2))
        if depth >= 4:
            require(actual == tuple(lifts*Q(v) for v in periods[3]), "cylinders")
        required = tuple(p**6 * sum(
            parts[(2*chi[p % N] + k - c) % 4]*Q(periods[0][k]) for k in range(2))
                         for c in range(2))
        require((actual == required) == (chi[p % N] == 0), "diagonal obstruction")
    print(f"n={n} N={N} p={p} real and imaginary parts at e2: {periods}")


if __name__ == "__main__":
    for prime in (2, 3):
        check_annuli(prime)
    for parameters in ((3, 11, 3, 3), (3, 11, 2, 4), (3, 13, 2, 4),
                       (3, 13, 3, 3), (4, 5, 2, 3)):
        check(*parameters)
