"""Finite data for the Paper 14 companion on abelian intersections.

Run with python3 -IBO. No dependency outside the standard library.
"""

from itertools import permutations, product
from math import gcd


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def discriminant(poly):
    """Resultant with the derivative for a monic polynomial, high part first."""
    n = len(poly) - 1
    derivative = [(n - i) * c for i, c in enumerate(poly[:-1])]
    rows = []
    for coefficients, count in ((poly, n - 1), (derivative, n)):
        for i in range(count):
            rows.append([0] * i + coefficients + [0] * (count - i - 1))

    def determinant(matrix):
        if not matrix:
            return 1
        return sum((-1) ** i * c * determinant([r[:i] + r[i + 1:] for r in matrix[1:]])
                   for i, c in enumerate(matrix[0]) if c)

    return (-1) ** (n * (n - 1) // 2) * determinant(rows)


def polynomial_data():
    check(discriminant([1, 0, 1, -1]) == -31, "cubic discriminant")
    check(all(t**3 + t - 1 for t in (-1, 1)), "rational cubic root")
    a, b, c = 2, -8, 9
    check(discriminant([1, 0, a, b, c]) == 448**2, "quartic discriminant")
    res = [1, -a, -4 * c, 4 * a * c - b**2]
    check(res == [1, -2, -36, 8], "pairing resolvent")
    check(all(t**3 - 2*t**2 - 36*t + 8 for t in range(-8, 9)), "resolvent root")
    check(discriminant(res) == 448**2, "resolvent discriminant")
    for p, r in ((3, 2), (31, 28)):
        check((r**3 + r - 1) % p == 0 and (3*r*r + 1) % p, "simple root")
    check(2*500 > 3**4 and 2*10**148 > 3**300, "ray-field separation")
    print("Cubic, quartic, pairing resolvent and ray-field bounds checked")


def eleven():
    # If t is a root of X^2 - 2X + 5, its conjugate is 2 - t.
    for x in range(11):
        q = x*x - 2*x + 5
        check(q % 11 and (x**3 + x - 1 - (x + 2)*q) % 11 == 0, "factorization")
        check((x*x + 1) % 11, "-1 is a square")
    check(-((-2)**3 + (-2) - 1) == 11, "norm of 2 + theta")
    units = [(a, b) for a, b in product(range(11), repeat=2)
             if (a*a + 2*a*b + 5*b*b + 1) % 11 == 0]
    check(len(units) == 12, "residue norm fibre at -1")
    print("11 splits as 1+2, residue norm -1 has 12 preimages")


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % 3, (a*f+b*h) % 3, (c*e+d*g) % 3, (c*f+d*h) % 3)


def inv(x):
    a, b, c, d = x
    return d, (-b) % 3, (-c) % 3, a


def derived(group):
    result = {mul(mul(x, y), mul(inv(x), inv(y))) for x in group for y in group}
    while True:
        enlarged = result | {mul(x, y) for x in result for y in result}
        if enlarged == result:
            return result
        result = enlarged


def quaternion():
    # Compute independently with SL(2, 3) on the four projective lines.
    group = {(a, b, c, d) for a, b, c, d in product(range(3), repeat=4)
             if (a*d - b*c) % 3 == 1}
    lines = [(1, 0), (0, 1), (1, 1), (1, 2)]

    def line(x, y):
        return lines.index((1, y*x % 3) if x % 3 else (0, 1))

    actions = {(a, b, c, d): tuple(line(a*u+b*v, c*u+d*v) for u, v in lines)
               for a, b, c, d in group}
    even = {p for p in permutations(range(4))
            if sum(p[i] > p[j] for i in range(4) for j in range(i)) % 2 == 0}
    check(len(group) == 24 and set(actions.values()) == even, "A4 quotient")
    center = {g for g in group if all(mul(g, h) == mul(h, g) for h in group)}
    check(center == {g for g in group if actions[g] == tuple(range(4))}, "kernel")
    for j in range(4):
        stab = {g for g in group if actions[g][j] == j}
        check(len(stab) == 6 and len(derived(stab)) == 1, "stabilizer lift")
    comm = derived(group)
    check(len(comm) == 8 and derived(comm) == center, "derived groups")
    check(all(mul(g, g) == (2, 0, 0, 2) for g in comm - center), "quaternion squares")
    print("SL(2,3) induces A4, with abelian stabilizers and quaternion derived group")


def denominators():
    # Use integer upper bounds for the odd parts of the integral indices.
    indices = {3: 1, 9: 1, 27: 176 * 10**25}
    limits = {3: 16 * 10**150, 9: 16 * 10**130, 27: 1408 * 10**142}
    for t in indices:
        generators = {a for a in range(t) if gcd(a, t) == 1
                      and len({pow(a, i, t) for i in range(t)}) == 2*t // 3}
        expected = {a for a in range(t) if a % 9 in (2, 5)}
        check(generators == expected, "unique prime criterion")
        for d, m in ((3, 16 * 10**150), (9, 16 * 10**130), (27, 8 * 10**117)):
            if d % t == 0:
                check(m * indices[t] <= limits[t], "denominator bound")
    print("PASS all six denominator comparisons and residue orders")


if __name__ == "__main__":
    polynomial_data()
    eleven()
    quaternion()
    denominators()
