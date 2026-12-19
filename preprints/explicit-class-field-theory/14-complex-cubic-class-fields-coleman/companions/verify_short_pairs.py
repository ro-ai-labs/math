"""Short pairs in Z[theta] for the cubic theta^3 + theta = 1.

Run python3 -BO verify_short_pairs.py with python-flint 0.9.0.
The default range is 2 <= l < 4096. Use --limit for a different
exclusive bound or --table to print every certified pair.

FLINT finds candidates. Exact integer arithmetic independently checks the
prime powers, irreducibility, orders and norms needed for each certificate.
"""

import argparse
from collections import Counter
from itertools import combinations
from math import isqrt, prod

from flint import fmpz, fmpz_mat, fmpz_mod_poly_ctx, fq_default_ctx


# Coordinates in the order (1, theta, theta^2). These fixed examples are
# certified separately so a different reduced basis can still be used.
EXAMPLES = {
    (2, 7): ((0, -1, 0), (1, 0, 0), -2),
    (5, 31): ((2, 1, 0), (1, 0, 0), 10),
    (7, 19): ((0, 0, 2), (1, 0, 0), 7),
    (19, 127): ((0, -1, -3), (1, 0, 0), -38),
    (41, 1723): ((-1, -4, 0), (1, 0, 0), -82),
    (59, 3541): ((-2, -3, 2), (1, 0, 0), -118),
    (71, 5113): ((4, -2, 0), (1, 0, 0), 71),
    (1733, 343): ((1, -35, 20), (-11, -6, -6), -45058),
    (3491, 12190573): ((2, 27, -27), (25, 0, 2), 13964),
}


def check(ok, *message):
    if not ok:
        raise ArithmeticError(message)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def cases(l):
    n = l*l + l + 1
    factors = [(int(p), int(e)) for p, e in fmpz(n).factor()]
    check(prod(p**e for p, e in factors) == n and len(dict(factors)) == len(factors)
          and all(prime(p) and e > 0 for p, e in factors), "factorization", l)
    for p, e in factors:
        if p >= 5:
            for j in range(1, e + 1):
                yield p, j


def norm(v):
    a, b, c = v
    n = a**3 + b**3 + c**3 + a*(b*b - 3*b*c + c*c) - 2*a*a*c + b*c*c
    # Columns are v, theta*v and theta^2*v in the integral power basis.
    mat = [[a, c, b], [b, a-c, c-b], [c, b, a-c]]
    check(n == int(fmpz_mat(mat).det()), "norm", v)
    return n


def multiply(x, y, l):
    a, b, c = x
    d, e, f = y
    u, v = b*f + c*e, c*f
    return ((a*d + u) % l, (a*e + b*d - u + v) % l, (a*f + b*e + c*d - v) % l)


def power(x, n, l):
    result = (1, 0, 0)
    while n:
        if n & 1:
            result = multiply(result, x, l)
        x = multiply(x, x, l)
        n //= 2
    return result


def certify(l, p, j, a, b):
    m = p**j
    check(prime(p) and p >= 5 and j >= 1 and (l*l+l+1) % m == 0,
          "prime power", l, p, j)
    na, nb = norm(a), norm(b)
    gap = na - nb
    check(na % l and nb % l and 0 < abs(gap) < l*l and gap % l == 0,
          "norm difference", l, m, a, b, na, nb)
    check(power(a, m, l) == power(b, m, l) and
          power(a, m//p, l) != power(b, m//p, l), "exact order", l, m, a, b)
    return gap


def roots(field, l, p, m):
    # Representatives up to nonzero rational scalars, which the projection
    # kills since m divides l^2+l+1. The constant class projects to one.
    for i in range(l*l + l):
        coefficients = [i, 1, 0] if i < l else [i % l, i//l - 1, 1]
        z = field(coefficients)**((l**3 - 1)//m)
        if z**(m//p) != 1:
            for j in range(1, m):
                if j % p:
                    yield z**j
            return
    raise ArithmeticError(("primitive root", l, m))


def lattice(field, l, z):
    # Row span of (l I, 0) and (multiplication by z, I).
    rows = []
    for i in range(3):
        v = [int(x) for x in (z * field.gen()**i).to_list()]
        rows.append(v + [int(i == j) for j in range(3)])
    rows.extend([[l*int(i == j) for j in range(6)] for i in range(3)])
    return [tuple(map(int, row)) for row in fmpz_mat(rows).lll().tolist()]


def candidates(basis):
    for v in basis:
        yield v, "row"
    for v, w in combinations(basis, 2):
        for sign in (-1, 1):
            yield tuple(x + sign*y for x, y in zip(v, w)), "sum"


def find_pair(field, l, p, j):
    m = p**j
    for attempt, z in enumerate(roots(field, l, p, m), 1):
        for v, kind in candidates(lattice(field, l, z)):
            a, b = v[:3], v[3:]
            if not any(x % l for x in b):
                continue
            if 0 < abs(norm(a) - norm(b)) < l*l:
                return a, b, kind, attempt
    raise ArithmeticError(("no short pair in search", l, m))


def small_table():
    other_roots = iter((-1, -2, 6, 6, -4, 3, -3, 12, 5, 12, 17, 24, 4, -23, -11))
    for l in range(2, 81):
        if not prime(l):
            continue
        if all((x**3+x-1) % l for x in range(l)):
            for p, j in cases(l):
                x, y, d = EXAMPLES[l, p**j]
                check(certify(l, p, j, x, y) == d, "table", l)
        else:
            x = next(other_roots)
            check((x**3+x-1) % l == 0, "root", l)
    check(next(other_roots, None) is None, "unused root")
    for l, m, c in ((7, 19, (1, 0, -2)), (19, 127, (0, 6, 2))):
        x = EXAMPLES[l, m][0]
        check(norm(c) % l == 1 and power(c, 3, l) == tuple(a % l for a in x),
              "cube", l)


def main():
    small_table()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=4096)
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    check(args.limit > 2, "empty range")
    count, samples = Counter(), []
    primes = set()
    for l in range(2, args.limit):
        if not prime(l):
            continue
        # A cubic is irreducible exactly when it has no root, equivalently
        # when theta^l - theta is invertible in F_l[x]/(x^3+x-1).
        a0, a1, a2 = power((0, 1, 0), l, l)
        inert = norm((a0, a1-1, a2)) % l != 0
        if l < 4096:
            check(inert == all((x**3+x-1) % l for x in range(l)), "inertness", l)
        if not inert:
            continue
        count["inert"] += 1
        field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(l)([-1, 1, 0, 1]),
                               fq_type="FQ_NMOD")
        for p, j in cases(l):
            a, b, kind, attempt = find_pair(field, l, p, j)
            gap = certify(l, p, j, a, b)
            count[kind] += 1
            count["pairs"] += 1
            count["extra roots"] += attempt - 1
            count["powers"] += int(j > 1)
            primes.add(p)
            if (l, p**j) in EXAMPLES:
                x, y, d = EXAMPLES[l, p**j]
                check(certify(l, p, j, x, y) == d, "example", l, p**j)
                count["examples"] += 1
                if not args.table:
                    samples.append((l, p**j, x, y, d))
            if args.table:
                samples.append((l, p**j, a, b, gap))
    check(count["examples"] == sum(l < args.limit for l, _ in EXAMPLES), "examples")
    if args.limit == 4096:
        check((count["inert"], count["pairs"], count["powers"], len(primes))
              == (193, 415, 10, 212), "coverage", count)
    print("l m alpha beta N(alpha)-N(beta)")
    for row in samples:
        print(*row)
    print("Distinct p", len(primes), "counts", dict(count))
    print("PASS short pairs for every inert l <", args.limit)


if __name__ == "__main__":
    main()
