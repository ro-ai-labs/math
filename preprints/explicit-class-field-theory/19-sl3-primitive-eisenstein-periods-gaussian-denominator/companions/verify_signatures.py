"""Finite arithmetic checks for the real tori in the Paper 19 companion.

Run with Python 3.9+ and the standard library, e.g. python3 -IBO verify_signatures.py.
The tests cover norm-one units, signatures, local orders and the weighted
torsion-pair count. They do not compute class groups, group cohomology or
a torus period. The passage from base signatures to all layers uses the
class-number theorem of Ichimura and Nakajima in the companion.
"""

from math import isqrt


LIMIT = 1000
TOWER_LIMIT = 509


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def cubic_power(unit, exponent, b, p):
    """Power in F_p[X]/(X(X-1)(X-b)-2X+1), in the basis 1, X, X^2."""
    def multiply(left, right):
        coeff = [0] * 5
        for i, x in enumerate(left):
            for j, y in enumerate(right):
                coeff[i + j] += x * y
        for i in (4, 3):
            c = coeff.pop()
            coeff[i - 1] += (b + 1) * c
            coeff[i - 2] -= (b - 2) * c
            coeff[i - 3] -= c
        return tuple(x % p for x in coeff)

    result = (1, 0, 0)
    while exponent:
        if exponent & 1:
            result = multiply(result, unit)
        exponent //= 2
        unit = multiply(unit, unit)
    return result


def check_cubic(p):
    excluded = {(t + (1 - 2 * t) * pow(t * (t - 1), -1, p)) % p
                for t in range(2, p)}
    b = next(j for j in range(p) if j not in excluded)

    def f(x):
        return x * (x - 1) * (x - b) - 2 * x + 1

    require(all(f(t) % p for t in range(p)), ("reducible cubic", p, b))
    require(f(-3) < 0 and f(0) == 1 and f(1) == -1 and f(b + 3) > 0,
            ("three real roots and unit norms", p, b))
    # Columns of signs for the negative root, the root in (0,1), and the root above 1.
    check_top_class([0b110, 0b011], 3)
    exponent = p * p + p + 1
    require(exponent % 2, ("even powering", p))
    for unit in [(0, -1, 0), (-1, 1, 0)]:  # -X and X-1
        require(cubic_power(unit, exponent, b, p) == (1, 0, 0),
                ("unit congruence", p, b, unit))

    # Write m for the full 2-part of p-1 and e=phi(m). In O/2 for
    # O=Z[zeta_m], X^e=1. Use one representative g^j per pair of
    # opposite first coordinates. Each has p^2 transverse choices.
    m = (p - 1) & -(p - 1)
    e = m // 2
    counts = [0] * e
    for j in range((p - 1) // 2):
        counts[j % e] += p * p
    require(all(c == p * p * ((p - 1) // m) and c % 2 for c in counts),
            ("weighted pair count", p, counts))


def rank(rows):
    """Binary row rank with columns packed into an integer."""
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length() - 1
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def check_top_class(rows, n):
    """Each deletion minor contributes to w_(n-1) on an (n-1)-torus."""
    require(len(rows) == n - 1, ("number of rows", n))
    odd_minors = sum(rank(x & ~(1 << j) for x in rows) == n - 1
                     for j in range(n))
    require(odd_minors == n and odd_minors % 2, ("top pairing", n, odd_minors))


def check_cyclotomic(n, primes):
    q = 3 * n
    reps = [a for a in range(1, q // 2 + 1) if a % 3]
    require(len(reps) == n, ("number of embeddings", n))

    # Compute the norm product of X^a + X^(-a) first modulo X^q - 1
    # then modulo Phi_q(X) = X^(2n) + X^n + 1.
    coeff = [1] + [0] * (q - 1)
    for a in reps:
        coeff = [coeff[(j - a) % q] + coeff[(j + a) % q] for j in range(q)]
    norm = [coeff[j] - coeff[2 * n + j % n] for j in range(2 * n)]
    require(norm == [-1] + [0] * (2 * n - 1), ("norm", n))

    # cos(2 pi ab/q) is negative exactly on the middle half of the circle.
    rows = [sum(1 << j for j, b in enumerate(reps)
                if q < 4 * (a * b % q) < 3 * q) for a in reps]
    require(rank(rows) == n, ("signature rank", n))
    # Quotients by the first conjugate are norm-one units.
    check_top_class([x ^ rows[0] for x in rows[1:]], n)

    inert = 0
    for p in primes:
        if p == 3:
            continue
        x = 1
        orbit = []
        for _ in range(n):
            orbit.append(min(x, q - x))
            x = x * p % q
            if x in (1, q - 1):
                break
        require(x in (1, q - 1), ("order modulo sign", p, n))
        maximal = p % 9 in (2, 4, 5, 7)
        require((len(orbit) == n) == maximal, ("inertness", p, n))
        if maximal:
            # The Frobenius orbit gives the same product as the norm above.
            require(sorted(orbit) == reps, ("Frobenius orbit", p, n))
            inert += 1
    return inert


def base_signature_rank(q, d, g):
    """Rank from -1 and conjugates of a circular unit norm in degree d."""
    # For the odd lift a of the primitive root g, the sign bit at t is
    # floor(at/q) mod 2 for sin(a*pi*t/q)/sin(pi*t/q), 0 < t < q.
    # The norm groups the embeddings g^i modulo sign by i modulo d.
    a = g if g % 2 else g + q
    row = 0
    for i in range((q - 1) // 2):
        t = pow(g, i, q)
        row ^= ((a * t // q) % 2) << (i % d)
    ones = (1 << d) - 1
    # Multiplication by -1 flips the norm sign because d is odd.
    if bin(row).count("1") % 2:
        row ^= ones
    shifts = [((row << i) & ones) | (row >> (d - i)) for i in range(d)]
    r = rank([ones] + shifts)
    if r == d and d > 1:
        # The sum of the even-weight shifts is zero. At full rank it is
        # their only relation, so any d-1 of them give a torus basis.
        check_top_class(shifts[:-1], d)
    return r


def check_inertness(q, d, primes):
    """Compare the congruence criterion with Frobenius orders for k=0,...,5."""
    divisors = [ell for ell in primes if d % ell == 0]
    for p in primes:
        if p == q:  # Totally ramified, no Frobenius element.
            continue
        base = all(pow(p, (q - 1) // ell, q) != 1 for ell in divisors)
        lifts = pow(p, q - 1, q * q) != 1
        # The kernel of raising to (q-1)/d modulo q^(k+1) fixes the
        # field of degree d*q^k. Compute the order of the image directly.
        x = pow(p, (q - 1) // d, q ** 6)
        order = 1
        y = x % q
        while y != 1 and order < d:
            y = y * x % q
            order += 1
        require(y == 1, ("base order", q, d, p))
        for k in range(6):
            modulus = q ** (k + 1)
            # Each reduction step has kernel of order q.
            if pow(x, order, modulus) != 1:
                order *= q
            require(pow(x, order, modulus) == 1, ("lifted order", q, d, k, p))
            require((order == d * q ** k) == (base and (k == 0 or lifts)),
                    ("inertness criterion", q, d, k, p, order))


def check_towers(primes):
    towers = [q for q in primes if 2 < q <= TOWER_LIMIT]
    ranks = {}
    for q in towers:
        g = next(a for a in range(2, q)
                 if len({pow(a, i, q) for i in range(q - 1)}) == q - 1)
        for d in range(1, q, 2):
            if (q - 1) % d == 0:
                ranks[q, d] = base_signature_rank(q, d, g)
                check_inertness(q, d, primes)
    full = sum(r == d for (q, d), r in ranks.items())
    require((len(towers), len(ranks), full) == (96, 335, 302),
            ("base signature counts", len(towers), len(ranks), full))
    require(all(ranks[q, 1] == 1 for q in towers), "prime-power towers")
    print(f"Base signatures for {len(towers)} odd primes q through {TOWER_LIMIT}: "
          f"{full}/{len(ranks)} full ranks")
    print("Inconclusive circular-unit tests (q, d, rank):",
          [(q, d, r) for (q, d), r in ranks.items() if r < d])
    print(f"Frobenius orders for all {len(ranks)} pairs: "
          f"k = 0,...,5, all primes p through {LIMIT} except q")


def main():
    primes = [p for p in range(2, LIMIT + 1)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    for p in primes[1:]:
        check_cubic(p)
    print(f"Cubic units and weighted pairs: {len(primes) - 1} odd primes through {LIMIT}")
    for k in range(1, 6):
        n = 3 ** k
        inert = check_cyclotomic(n, primes)
        print(f"Degree {n}: norm -1, signature rank {n}, {n} odd minors, "
              f"{inert} inert primes through {LIMIT} ({inert - 1} odd)")
    check_towers(primes)


if __name__ == "__main__":
    main()
