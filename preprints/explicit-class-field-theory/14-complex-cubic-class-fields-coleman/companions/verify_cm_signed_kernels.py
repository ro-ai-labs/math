#!/usr/bin/env python3
"""Check all signed product-one kernels for the eight exceptional discriminants.

Place next to verify_cm_products.py. Run
python3 -BO verify_cm_signed_kernels.py.
The preceding verifier proves that every rational-product relation on the
88 rows (one root per discriminant) is supported on these eight rows.
"""

from collections import Counter
from itertools import combinations, product
from math import gcd, prod

from flint import fmpz_mat, fmpz_poly
from verify_cm_products import TABLE, check, class_data, conjugate, multiply, power

ORDER = (15, 20, 35, 40, 60, 75, 115, 235)
GENERATORS = {
    "++++-+-+": (32, 238, 32, -238, 238, 405, -199, -238),
    "+++-++--": (236, -238, 236, 238, -238, -3, -471, 238),
    "++-+-+-+": (32, 190, 32, -190, 190, 333, -175, -190),
    "++--++--": (236, -190, 236, 190, -190, 69, -495, 190),
}


def exact_product(relative, signs, powers):
    """Return numerator and denominator in Z[sqrt(5)] by cross multiplication."""
    num = den = (1, 0)
    for d, s, e in zip(ORDER, signs, powers):
        root = relative[d, 5]  # 2*x for the principal root
        factor = power(5, root if s == 1 else conjugate(root), abs(e))
        scale = (2**abs(e), 0)
        if e < 0:
            factor, scale = scale, factor
        num = multiply(5, num, factor)
        den = multiply(5, den, scale)
    return num, den


def rational_supports(relative, rows):
    # A minimal linearly dependent support has nullity one. Doubling a
    # primitive kernel vector if necessary meets the extra sign condition.
    circuits = Counter()
    triples = set()
    for size in range(1, len(ORDER)+1):
        for cols in combinations(range(len(ORDER)), size):
            A = fmpz_mat([[r[i] for i in cols] for r in rows])
            if A.rank() != size-1:
                continue
            K, n = A.nullspace()
            check(n == 1, "circuit nullity")
            v = [0]*len(ORDER)
            for i, j in enumerate(cols):
                v[j] = int(K[i, 0])
            if not all(v[j] for j in cols):
                continue
            g = gcd(*v)
            if v[cols[0]] < 0:
                g = -g
            v = [e//g for e in v]
            if sum(v[:3]) % 2:
                v = [2*e for e in v]
            num, den = exact_product(relative, (1,)*8, v)
            check(num[0]*den[1] == num[1]*den[0], ("rational product", v))
            circuits[size] += 1
            if size == 3:
                ds = tuple(ORDER[j] for j in cols)
                triples.add(ds)
                print("Rational triple", ds, tuple(v[j] for j in cols))
    check(circuits == {3: 10, 4: 1, 5: 6}, "minimal supports")
    check(triples == set(combinations((15, 20, 35, 75, 115), 3)), "triple list")
    print("Inclusion-minimal supports for rational products", dict(circuits))


def rational_inputs():
    """Enumerate all products with at least one rational input."""
    import numpy as np
    from verify_cm_mixed import class_numbers, norm_data

    h = class_numbers()
    one = [int(d) for d in np.flatnonzero(h == 1) if d != 3]
    two = list(map(int, np.flatnonzero(h == 2)))
    check(len(one) == 12 and len(two) == 29, "small degrees")
    vals = {d: norm_data(d, int(h[d]))[0] for d in one+two}

    def matrix(ds):
        primes = sorted(set().union(*(vals[d] for d in ds)))
        return fmpz_mat([[vals[d].get(p, 0) for d in ds] for p in primes])

    for ds in (*combinations(one, 2), *product(one, two)):
        check(matrix(ds).rank() == 2, ("rational pair or quadratic norm", ds))
    found = {}
    for ds in combinations(one, 3):
        ker, n = matrix(ds).nullspace()
        if not n:
            continue
        v = [int(ker[i, 0]) for i in range(3)]
        check(n == 1 and all(v), ("rational triple", ds))
        g = gcd(*v)*(1 if v[0] > 0 else -1)
        v = [e//g for e in v]
        roots = [-int(fmpz_poly.hilbert_class_poly(-d)[0]) for d in ds]
        if sum(e for x, e in zip(roots, v) if x < 0) % 2:
            v = [2*e for e in v]
        check(prod(x**e for x, e in zip(roots, v) if e > 0)
              == prod(x**(-e) for x, e in zip(roots, v) if e < 0), ("product one", ds))
        found[ds] = tuple(v)
    check(found == {(4, 11, 19): (5, 3, -5), (7, 11, 12): (30, 8, -30),
                    (7, 11, 43): (5, 6, -5), (7, 12, 43): (14, -18, 4),
                    (11, 12, 43): (28, 30, -30)}, "dependent list")
    print("Rational dependent triples", found)


def main():
    rational_inputs()
    fields, norms, relative = class_data()
    check(tuple(TABLE) == ORDER, "column order")
    doubles = [(d, 4*d) for d in fields if 4*d in fields]
    same = [pair for pair in doubles if fields[pair[0]] == fields[pair[1]]]
    check(len(doubles) == 20 and same == [(15, 60)], "conductor doubling")
    patterns = Counter(frozenset(v) for v in fields.values())
    check(sum(n > 1 for n in patterns.values()) == 11, "coincident fields")
    print("Conductor doubles", len(doubles), "with equal real field", same)

    primes = sorted(set().union(*(norms[d] for d in ORDER)))
    check(primes == [2, 3, 5, 11, 29, 41], "support of the norms")
    V = [[norms[d].get(p, 0) for d in ORDER] for p in primes]
    rows = list(zip(*TABLE.values()))[:4]
    rational_supports(relative, rows)
    for cols in combinations(range(8), 3):
        check(fmpz_mat([[r[i] for i in cols] for r in V]).rank() == 3,
              ("triple norm rank", cols))
    # Independently check the example x_35^4 / (x_75*x_115).
    num, den = exact_product(relative, (1,)*8, (0, 0, 4, 0, 0, -1, -1, 0))
    check(all(970299*a == 671088640000*b for a, b in zip(num, den)), "triple example")

    ranks = Counter()
    for signs in product([1, -1], repeat=8):
        signs_text = "".join("+" if s == 1 else "-" for s in signs)
        key = signs_text if signs[0] == 1 else signs_text.translate(str.maketrans("+-", "-+"))
        matrix = V + [[s*x for s, x in zip(signs, r)] for r in rows]
        rank = fmpz_mat(matrix).rank()
        ranks[rank] += 1
        if key not in GENERATORS:
            check(rank == 8, ("unexpected relation", signs_text))
            continue
        v = GENERATORS[key]
        check(rank == 7 and all(v) and gcd(*v) == 1, ("primitive generator", key))
        check(all(sum(x*e for x, e in zip(row, v)) == 0 for row in matrix), ("kernel", key))
        # Direct equality certifies the positive sign, including conjugate choices.
        num, den = exact_product(relative, signs, v)
        check(num == den and num != (0, 0), ("product one", signs_text))
        if signs[0] == 1:
            print(key, v)
    check(ranks == {8: 248, 7: 8}, "all root choices")
    print("All 256 root choices checked. Rank counts", dict(ranks))


if __name__ == "__main__":
    main()
