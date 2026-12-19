"""Finite checks for the group-ring identities in cubic_ray_tower.tex.

Vectors are in Z[X]/(X^m + 1), in ascending order. No floating point
or number-field data are used. Run with python3 -IBO verify_cubic_twist.py.
"""

from math import gcd


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def shift(v, k):
    """Multiply by X^k, with the sign from each wraparound."""
    turns, offset = divmod(k, len(v))
    result = [-x for x in v[len(v) - offset :]] + v[: len(v) - offset]
    return [-x for x in result] if turns % 2 else result


def difference(g, v):
    return [g * x - y for x, y in zip(v, shift(v, 1))]


def weighted(g, m):
    h = [1]
    for _ in range(m - 1):
        h.append(h[-1] * g)
    return h[::-1]


def verify(p, g, n, seen):
    q = p**n
    m = q // p * (p - 1) // 2
    indices = [pow(g, j, q) for j in range(2 * m)]
    units = {i for i in range(q) if gcd(i, q) == 1}
    require(set(indices) == units, "primitive eigenvalues")
    # Earlier trace components restrict through lambda_{n+1} -> lambda_n.
    seen = {p * i for i in seen} | units
    require(seen == set(range(q)), "normal basis support")

    h, big = weighted(g, m), weighted(g, p * m)
    b, rem = divmod(g**m + 1, q)
    upper_b, upper_rem = divmod(g ** (p * m) + 1, p * q)
    require(rem == upper_rem == 0, "integral exponents")
    require(difference(g, h) == [q * b] + [0] * (m - 1), "Kummer lift")
    require(difference(g, big) == [p * q * upper_b] + [0] * (p * m - 1),
            "upper lift")
    # The full twist by inverse powers reduces to -2g H_m modulo q.
    require(all((pow(g, -j, q) - pow(g, -j - m, q) + 2 * g * x) % q == 0
                for j, x in enumerate(h)), "full and half twists")

    def norm(v):
        padded = v + [0] * ((p - 1) * m)
        return list(map(sum, zip(*(shift(padded, 2 * m * i) for i in range(p)))))

    c = norm([1] + [0] * (m - 1))
    require(shift(c, m) == [-x for x in c], "norm and inversion")
    ch = norm(h)
    require(ch == [(-1)**i * x for i in range(p) for x in h], "norm signs")
    diff = [x - y for x, y in zip(big, ch)]
    require(all(x % q == 0 for x in diff), "integral correction G")
    correction = [x // q for x in diff]
    expected = [-b * x for x in c]
    expected[0] += p * upper_b
    require(difference(g, correction) == expected, "compatible splittings")
    # A missing correction term can leave the power relation true mod q
    # while breaking the equality in the integral group ring.
    correction[-1] += 1
    require(difference(g, correction) != expected, "corruption undetected")
    return seen


def main():
    count = 0
    for p, g, depth in [(3, 2, 7), (3, 5, 6), (5, 2, 5), (7, 3, 4),
                        (11, 2, 3), (13, 2, 3), (17, 3, 2), (19, 2, 2)]:
        seen = {0}
        for n in range(1, depth + 1):
            seen = verify(p, g, n, seen)
            count += 1
    try:
        verify(3, 8, 2, {0, 1, 2})  # Primitive mod 3, of order only two mod 9.
    except ArithmeticError as error:
        require(str(error) == "primitive eigenvalues", "unexpected rejection")
    else:
        raise ArithmeticError("nonprimitive generator accepted")
    print(f"PASS: {count} adjacent layers, twist and lift identities, "
          "normal basis supports and negative controls")


if __name__ == "__main__":
    main()
