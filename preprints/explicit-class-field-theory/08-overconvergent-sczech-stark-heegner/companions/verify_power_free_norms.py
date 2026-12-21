"""Exact finite checks for the Gaussian nonic. Run python3 -IBO verify_power_free_norms.py.

Put E = Q(i, theta), theta^9 = 3. Eisenstein at the Gaussian prime 3 gives
degree nine over Q(i). For s = a+bi, t = c+di, the relative norm of
x = s-t*theta is s^9-3t^9. These examples do not test an asymptotic error.
"""

from collections import Counter
from itertools import product
from math import gcd, isqrt, prod


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def ninth(a, b):
    x, y = 1, 0
    for _ in range(9):
        x, y = a*x - b*y, b*x + a*y
    return x, y


def local(p):
    """Counts of pairs mod p² failing the ideal test and the rational norm test."""
    m = p*p
    powers = Counter()
    for a, b in product(range(m), repeat=2):
        x, y = ninth(a, b)
        powers[x % m, y % m] += 1

    def equal_image(project):
        left, right = Counter(), Counter()
        for (x, y), count in powers.items():
            left[project(x, y)] += count
            right[project(3*x, 3*y)] += count
        return sum(n * right[z] for z, n in left.items())

    # Inert p divides the norm to even order. At 2, (1+i)^2 generates (2).
    if p == 2 or p % 4 == 3:
        both = equal_image(lambda x, y: (x % p, y % p))
        if p == 2:
            return both, both
        return equal_image(lambda x, y: (x % m, y % m)), both

    # A split ideal square tests one component mod p². A norm square
    # also allows both components to vanish just mod p.
    i = next(k for k in range(m) if (k*k+1) % m == 0)
    ideal = norm = 0
    for (a, b), u in powers.items():
        for (c, d), v in powers.items():
            x, y = a-3*c, b-3*d
            if (x+i*y) % m == 0 or (x-i*y) % m == 0:
                ideal += u*v
            if (x*x+y*y) % m == 0:
                norm += u*v
    return ideal, norm


def predicted(p):
    if p == 2:
        # Modulo 2 the ninth-power fibers have sizes 2, 1, 1.
        return (6 * 4**2,) * 2
    if p == 3:
        # Modulo 3 need s = 0, modulo 9 need both s = t = 0 mod 3.
        return p**4, p**6
    q = p if p % 4 == 1 else p*p
    # In the cyclic residue group, count ninth roots of 3 by its order.
    g = gcd(9, q-1)
    roots = g if pow(3, (q-1)//g, p) == 1 else 0
    simple = (q-1)*roots
    first = (1+simple)*q*q
    second = q*q + simple*q  # all lifts of (0,0), q per smooth point
    if q == p*p:  # Both Frobenius-conjugate factors vanish together.
        return second, first
    ideal = q**8 - (q**4-second)**2
    return ideal, ideal + (first-second)**2


def norm(a, b, c, d):
    x, y = ninth(a, b)
    z, w = ninth(c, d)
    return (x-3*z)**2 + (y-3*w)**2


def primes_through(n):
    sieve = bytearray([1]) * (n+1)
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2, n+1) if sieve[p]]


def factor(n, primes):
    """Trial division through the square root certifies the last prime too."""
    factors = []
    for p in primes:
        if p*p > n:
            break
        while n % p == 0:
            factors.append(p)
            n //= p
    if n > 1:
        factors.append(n)
    return factors


def determinant(matrix):
    """Fraction-free elimination, with row pivoting and exact division."""
    sign = previous = 1
    for k in range(len(matrix)-1):
        pivot = next(i for i in range(k, len(matrix)) if matrix[i][k])
        if k != pivot:
            matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
            sign = -sign
        top = matrix[k]
        for row in matrix[k+1:]:
            for j in range(k+1, len(matrix)):
                row[j], rem = divmod(row[j]*top[k] - row[k]*top[j], previous)
                require(rem == 0, ("inexact division", k, j))
        previous = top[k]
    return sign * matrix[-1][-1]


def discriminant(a, b, c, d):
    """Trace matrix on i^j theta^k u^l, where u = (1+sqrt(x))/2."""
    require((a % 4, b % 4, c % 4, d % 4) == (1, 0, 0, 0), "x mod 4")
    basis = list(product(range(2), range(9), range(2)))

    def trace(j, k):
        return 0 if j % 2 or k % 9 else 18*(-1)**(j//2)*3**(k//9)

    def entry(j, k, l):
        if l < 2:
            return (2-l)*trace(j, k)
        # Tr(u²) over E is (1+x)/2.
        return ((1+a)*trace(j, k) + b*trace(j+1, k)
                - c*trace(j, k+1) - d*trace(j+1, k+1)) // 2

    return abs(determinant([[entry(j+r, k+s, l+t) for j, k, l in basis]
                            for r, s, t in basis]))


def quintic_witnesses():
    """Find a diagonal valuation minor for three quadratic fields per pair."""
    bound = 50
    primes = primes_through(isqrt(5 * bound**5))
    taken = set()
    rows = []
    for s, t in product(range(25, bound+1), repeat=2):
        if gcd(s, t) != 1:
            continue
        triple = [factor(abs(s**5-q*t**5), primes) for q in (2, 3, 5)]
        if any(not ps or max(ps) <= bound**2 or len(set(ps)) != len(ps)
               for ps in triple):
            continue
        support = {p for ps in triple for p in ps if p > 5}
        if support.intersection(taken):
            continue
        taken.update(support)
        # Evaluation at s/t changes each square class by the factor t.
        rows.extend((max(ps), t * (s**5-q*t**5))
                    for ps, q in zip(triple, (2, 3, 5)))
    require(len(rows) == 96, "quintic family size")
    for i, (p, value) in enumerate(rows):
        require(value % p == 0 and value % (p*p) != 0, ("valuation", i))
        require(all(other % p for j, (_, other) in enumerate(rows) if i != j),
                ("collision", i))
    print("Three quintics: 32 pairs, 96 independent quadratic classes")


def main():
    quintic_witnesses()
    for p in (2, 3, 5, 7, 11):
        ideal, rational = local(p)
        require((ideal, rational) == predicted(p), ("local", p, ideal, rational))
        print(f"p={p}: ideal {ideal}, norm {rational}, extra {rational-ideal} of {p**8}")

    counts = Counter(norm(*row) for row in product(range(-3, 4), repeat=4))
    require(counts.pop(0) == 1, "zero fiber")
    family = [(1, 4, 4, 0), (1, 4, 0, -4), (-3, 4, 4, 0), (-3, 4, 0, 4)]
    values = [norm(*row) for row in family]
    all_values = set(counts).union(values)
    primes = primes_through(isqrt(max(all_values)))
    factors = {n: factor(n, primes) for n in all_values}
    require(all(prod(ps) == n for n, ps in factors.items()), "factorization")
    good = {n for n, ps in factors.items() if len(set(ps)) == len(ps)}
    hits = sum(counts[n] for n in good)
    distinct = len(good.intersection(counts))
    require((hits, distinct) == (964, 121), ("global", hits, distinct))
    print(f"[-3,3]^4: {hits}/2401 squarefree, {distinct} distinct norms")

    # The pure nonic is Eisenstein at 3 and its polynomial discriminant
    # is 3^26. Coprimality with -4 gives the integral product basis of E.
    # Squarefree N(x) then makes the relative order of discriminant (x) maximal.
    discs = set()
    for row, n in zip(family, values):
        require(n > 1 and n in good and gcd(n, 6) == 1, ("radicand", row))
        p = max(factors[n])
        require(p > 500000 and sum(v % p == 0 for v in values) == 1, ("prime", p))
        disc = discriminant(*row)
        require(disc == (4**9 * 3**52)**2 * n, ("discriminant", row))
        discs.add(disc)
        print(f"{row}: norm {n} factors {factors[n]}, prime unique to this row {p}, |disc| {disc}")
    require(len(discs) == len(family), "duplicate discriminant")


if __name__ == "__main__":
    main()
