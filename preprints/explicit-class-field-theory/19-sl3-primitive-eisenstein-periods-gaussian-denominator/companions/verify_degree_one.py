#!/usr/bin/env python3
"""Finite checks for Mass in degree one for projective distributions.

Run with python3 -IBO verify_degree_one.py. No dependency or input files.
These checks do not compute infinite group cohomology.
"""

from collections import Counter
from itertools import product
from math import gcd


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def lines(p, d, r):
    """Normalize at the first unit coordinate of a projective vector."""
    modulus = p**r
    for i in range(d):
        yield from product(*([range(0, modulus, p)] * i + [(1,)]
                             + [range(modulus)] * (d - 1 - i)))


def diagonal_image(x, p):
    """Apply diag(p,1/p,1,...) to a level-three line and reduce to level one."""
    y = (p * p * x[0], x[1], *(p * z for z in x[2:]))
    for _ in range(3):
        pivot = next((z for z in y if z % p), None)
        if pivot is not None:
            inverse = pow(pivot, -1, p)
            return tuple(z * inverse % p for z in y)
        y = tuple(z // p for z in y)
    raise ArithmeticError("primitive vector lost")


def check(p, d):
    q = sum(p**j for j in range(d))
    h = d - 1
    base = set(lines(p, d, 1))
    require(len(base) == q, "level one")
    if p != 2:
        # The sign twist at p swaps these lines after projective normalization.
        pair = {(1, 0, t) + (0,) * (d - 3): s for t, s in ((1, 1), (p - 1, -1))}
        require(pair.keys() <= base and sum(pair.values()) == 0, "sign support")
        for x, value in pair.items():
            image = (*x[:2], *((-a) % p for a in x[2:]))
            require(pair[image] == -value, "sign action")
    for r in (1, 2):
        parents = Counter(tuple(a % (p**r) for a in x) for x in lines(p, d, r + 1))
        require(parents.keys() == set(lines(p, d, r)), "parents")
        require(set(parents.values()) == {p**h}, "number of children")

    # Compare preimages of *every* cylinder with the uniform distribution.
    counts = Counter(diagonal_image(x, p) for x in lines(p, d, 3))
    require(counts.keys() == base, "image partition")
    require(counts[(1,) + (0,) * h] == p**(d - 2), "distinguished cylinder")
    differences = [n - p**(2 * h) for n in counts.values()]
    order = gcd(*differences)
    require(order > 0, "missing obstruction")
    while order % p == 0:
        order //= p
    require(order == p**d - 1, "prime-to-p diagonal obstruction")

    for ell in (2, 3, 5, 7, 13):
        if ell == p:
            continue
        fixed = [t for t in range(ell) if all(t * a % ell == 0 for a in differences)]
        require(len(fixed) == gcd(ell, order), "twisted invariants")
        require(sum(t * len(base) % ell == 0 for t in fixed) == gcd(ell, q),
                "twisted invariants of mass zero")

    # In Z/q x (1/(p-1))Z with second coordinate u/(p-1),
    # take 0 <= u < p-1 as representatives modulo the connecting class.
    residues = set()
    for c, u in product(range(q), range(p - 1)):
        numerator = (u - (p - 1) * c) % order
        require((numerator * q - u * q) % order == 0, "mass compatibility")
        require((u + p - 1 - (p - 1) * ((c + 1) % q)) % order == numerator,
                "translation by connecting class")
        residues.add(numerator)
    require(residues == set(range(order)), "quotient by connecting class")
    print(f"d={d} p={p} lines={sum(counts.values())} torsion={q} mass quotient={order}")


def check_characters(p, d, r):
    """Compare stabilizer tests with rank-one flags for every primitive character.

    Coordinates of a character are its values on E_ij and E_ii-E_last,last.
    This includes p dividing d. No trace normalization by division is used.
    """
    q = p**r
    positions = [(i, j) for i in range(d) for j in range(d) if i != j]
    size = d*d - 1
    flags = {}
    conditions = {}
    for v in lines(p, d, r):
        pivot = next(i for i, a in enumerate(v) if a % p)
        require(v[pivot] == 1, "line normalization")
        # Construct the predicted set, using outer products v * row.
        for row in product(range(q), repeat=d):
            if all(a % p == 0 for a in row) or sum(a*b for a, b in zip(row, v)) % q:
                continue
            coeff = tuple(row[i]*v[j] % q for i, j in positions)
            coeff += tuple((row[i]*v[i] - row[-1]*v[-1]) % q for i in range(d-1))
            require(coeff not in flags, "nonunique flag")
            flags[coeff] = v

        # Independently generate the line stabilizer from the trace-zero basis.
        # For each B, cancel Bv away from the pivot with E_{i,pivot}.
        tests = []
        for j in range(size):
            w = [0]*d
            if j < len(positions):
                a, b = positions[j]
                w[a] = v[b]
            else:
                a = j-len(positions)
                w[a], w[-1] = v[a], -v[-1]
            test = [0]*size
            test[j] = 1
            for i in range(d):
                if i != pivot:
                    test[positions.index((i, pivot))] -= w[i] - v[i]*w[pivot]
            sparse = [(i, a % q) for i, a in enumerate(test) if a % q]
            if sparse:
                tests.append(sparse)
        conditions[v] = sorted(tests, key=len)

    # A finite character is trivial on a stabilizer iff all its tests vanish.
    def passes(char, tests):
        for terms in tests:
            value = 0
            for i, a in terms:
                value += a*char[i]
            if value % q:
                return False
        return True

    count = 0
    for char in product(range(q), repeat=size):
        if all(a % p == 0 for a in char):
            continue
        count += 1
        found = [v for v, tests in conditions.items() if passes(char, tests)]
        require(found == ([flags[char]] if char in flags else []), (char, found))
    expected = len(conditions)*(q**(d-1) - (q//p)**(d-1))
    require(len(flags) == expected, "flag count")
    print(f"d={d} modulus={q} primitive characters={count} surviving={len(flags)}")


def check_neon_example():
    """Directly act on every line mod 4 by every I+2B of determinant one."""
    points = tuple(lines(2, 3, 2))
    surviving = set(points)
    matrices = 0
    for b in product(range(2), repeat=9):
        if (b[0]+b[4]+b[8]) % 2:
            continue
        matrices += 1
        for x in points:
            # Contragredient action is I-2B^t modulo 4.
            y = [(x[i]-2*sum(b[j*3+i]*x[j] for j in range(3))) % 4 for i in range(3)]
            scale = next(a for a in y if a % 2)
            result = tuple(scale*a % 4 for a in y)
            if result == x and b[3]:
                surviving.discard(x)
    require(matrices == 256, "matrix count")
    require(surviving == {(a, 1, b) for a, b in product((0, 2), repeat=2)},
            "unique dual orbit over e2")
    print(f"level 12: {matrices} local matrices, {len(surviving)} lines over e2")


if __name__ == "__main__":
    for prime, rank in product((2, 3), (3, 4)):
        check(prime, rank)
    for case in ((2, 3, 1), (3, 3, 1), (2, 3, 2), (2, 4, 1)):
        check_characters(*case)
    check_neon_example()
