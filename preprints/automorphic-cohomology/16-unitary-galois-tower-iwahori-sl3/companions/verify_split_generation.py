"""Reproduce the finite arithmetic in split_generation.tex with python3 -IBO.

The only Hecke inputs are the quadratic equation for a_2 and the expression
for a_s.  No package, certificate file or maximal-subgroup list is read.
"""

from itertools import combinations_with_replacement
from math import isqrt


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def divisors(n):
    """Include both partners of each factor up to the square root."""
    result = set()
    for i in range(1, isqrt(n) + 1):
        if n % i == 0:
            result.update((i, n // i))
    return sorted(result)


def check_sylow(p):
    q, remainder = divmod(p * p + p + 1, 3)
    require(p % 3 == 1 and remainder == 0, f"invalid split case at {p}")
    for prime in (p, q):
        require(divisors(prime) == [1, prime], f"{prime} is not prime")
    d = (p - 1) ** 2 * (p + 1) // 3
    r = p**3 * d
    # Compute the projective group order directly from ordered bases.
    gl = (p**3 - 1) * (p**3 - p) * (p**3 - p**2)
    require(gl == 3 * (p - 1) * (3 * q * r), "group order")
    require(r % q == 1 and q > 2 * (p + 1), "Singer arithmetic")
    require(q - 2 > p + 2 and d < p * q, "fixed-point or divisor bound")
    ds = divisors(r)
    candidates = [a for a in ds if a % q == 1]
    require(candidates == [1, d, p**3, r], f"unexpected Sylow counts at {p}")
    # Recheck the projective-line obstruction by exhausting all possible
    # stabilizer signatures with |X| = p^2-1.  These are integer equalities
    # obtained by clearing denominators in the fixed-point formula.
    order = p * p - 1
    sizes = [s for s in divisors(order) if 2 <= s <= p + 1]
    for length in (2, 3):
        for signature in combinations_with_replacement(sizes, length):
            total = sum(order - order // s for s in signature)
            require(total != 2 * (order - 1), f"possible signature {signature}")
    print(f"p={p}, q={q}: {len(ds)} divisors, Sylow counts {candidates}")
    return q


def projective_order(p, t, a, b, expected):
    """Multiply 1 by Z repeatedly modulo Z^3 - (a/t) Z^2 + (b/t) Z - 1."""
    inv = pow(t, -1, p)
    a, b = a * inv % p, b * inv % p
    roots = [x for x in range(p) if (x**3 - a * x**2 + b * x - 1) % p == 0]
    x, y, z = 1, 0, 0
    for exponent in range(1, expected + 1):
        x, y, z = z, (x - b * z) % p, (y + a * z) % p
        if y == z == 0:
            require(x != 0 and exponent == expected, f"wrong order at {p}, {t}")
            require(exponent % p != 0, "separability test failed")
            return roots
    raise ArithmeticError(f"no scalar power at p={p}, t={t}")


def check_hecke(p, q, c, s, u, v, even_order):
    roots = [x for x in range(p) if (x * x + c * x + 4) % p == 0]
    require(len(roots) == 2, "quadratic must split with distinct roots")
    for a in roots:
        b = (-c - a) % p
        require(b in roots and b != a, "conjugate root")
        projective_order(p, 2, a, b, even_order)
        singer_roots = projective_order(p, s, u + v * a, u + v * b, q)
        require(not singer_roots, "Singer cubic must be irreducible")
    print(f"  a_2 in {roots}: orders at 2 and {s} are {even_order} and {q}")


def main():
    for p in (7, 13, 19, 43):
        q = check_sylow(p)
        # a_2^2 + c a_2 + 4 = 0, a_s = u + v a_2.
        if p == 19:
            check_hecke(p, q, c=1, s=5, u=0, v=-2, even_order=12)
        elif p == 43:
            check_hecke(p, q, c=3, s=11, u=-4, v=-6, even_order=14)
    print("All split generation checks passed.")


if __name__ == "__main__":
    main()
