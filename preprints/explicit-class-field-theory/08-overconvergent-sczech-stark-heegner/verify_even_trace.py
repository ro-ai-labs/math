#!/usr/bin/env python3
"""Verify the four cubic points and their trace reductions in Paper 08.

Run with python3 -BO verify_even_trace.py. Only the standard library is used.
The curve is Y^2 = X^3 - D*X^2 + D^3/4. The trace is taken over the three
roots of P_D, all rational over the chosen residue field.
"""

from fractions import Fraction
from math import isqrt


# P_D(t) = t^3 - t^2 + a*t + b. Coordinate and polynomial coefficients
# are in descending degree order. Each coordinate has a common denominator.
# The remaining data are q, roots, group order, trace, and [order/3]trace.
CASES = {
    316: (
        (-4, 2), ((237, 158, 158), 1), ((-10981, -8374, 8690), 1),
        227, (26, 67, 135), 210, (205, 26), (164, 212),
    ),
    321: (
        (-4, 1), ((214, 856, 3424), 9), ((168632, 50504, -274669), 54),
        353, (70, 294, 343), 375, (48, 90), (222, 278),
    ),
    469: (
        (-5, 4), ((10395, 2401, -11459), 64), ((-1485267, -2218713, 5127003), 512),
        97, (44, 70, 81), 105, (34, 15), (51, 1),
    ),
    568: (
        (-6, -2), ((-44, 64, 80), 1), ((-960, -824, 6496), 1),
        53, (21, 41, 45), 60, (24, 6), (27, 9),
    ),
}


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


def check_equation(D, a, b, X, Y):
    """Reduce Y^2 - X^3 + D*X^2 - D^3/4 modulo P_D over Q."""
    def ascending(coord):
        coeffs, denominator = coord
        return [Fraction(c, denominator) for c in reversed(coeffs)]

    def mul(f, g):
        product = [0] * (len(f) + len(g) - 1)
        for i, u in enumerate(f):
            for j, v in enumerate(g):
                product[i+j] += u*v
        return product

    x, y = ascending(X), ascending(Y)
    xx = mul(x, x)
    remainder = [-c for c in mul(xx, x)]
    for i, c in enumerate(mul(y, y)):
        remainder[i] += c + D*xx[i]
    remainder[0] -= Fraction(D**3, 4)
    while len(remainder) > 3:
        c = remainder.pop()
        remainder[-1] += c
        remainder[-2] -= a*c
        remainder[-3] -= b*c
    check(not any(remainder), (D, "cubic point equation", remainder))


def add(D, q, P, Q):
    """Addition on the displayed twist over F_q. None denotes infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if (y+v) % q == 0:
            return None
        slope = (3*x*x - 2*D*x) * pow(2*y, -1, q) % q
    else:
        slope = (v-y) * pow(u-x, -1, q) % q
    z = (slope**2 + D - x - u) % q
    return z, (slope*(x-z) - y) % q


def verify(D):
    (a, b), X, Y, q, roots, m, expected, witness = CASES[D]
    check(a*a - 4*a**3 + 4*b - 27*b*b - 18*a*b == D, (D, "discriminant"))
    check(all(t**3 - t*t + a*t + b for t in range(-abs(b), abs(b)+1)),
          (D, "reducible cubic"))
    check_equation(D, a, b, X, Y)
    check(q > 3 and all(q % k for k in range(2, isqrt(q)+1)) and 11*D % q,
          (D, q, "bad prime"))
    actual = tuple(t for t in range(q) if (t**3 - t*t + a*t + b) % q == 0)
    check(actual == roots and len(roots) == 3, (D, q, "splitting"))

    def rhs(x):
        return (x**3 - D*x*x + D**3 * pow(4, -1, q)) % q

    squares = [0] * q
    for y in range(q):
        squares[y*y % q] += 1
    check(1 + sum(squares[rhs(x)] for x in range(q)) == m and m % 3 == 0,
          (D, q, "group order"))

    def evaluate(coord, t):
        (u, v, w), denominator = coord
        return ((u*t + v)*t + w) * pow(denominator, -1, q) % q

    trace = None
    for t in roots:
        x, y = evaluate(X, t), evaluate(Y, t)
        check(y*y % q == rhs(x), (D, q, t, "reduced equation"))
        trace = add(D, q, trace, (x, y))
    check(trace == expected, (D, q, "wrong trace", trace))
    R = None
    for _ in range(m//3):
        R = add(D, q, R, trace)
    check(R is not None and R == witness, (D, q, "trace test", R))
    check(add(D, q, R, R) == (R[0], -R[1] % q), (D, q, "order three"))
    print(f"D={D}  q={q}  m={m}  trace={trace}  [m/3]trace={R}")


if __name__ == "__main__":
    for discriminant in (316, 321, 469, 568):
        verify(discriminant)
