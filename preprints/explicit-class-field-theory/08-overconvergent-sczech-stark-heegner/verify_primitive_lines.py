#!/usr/bin/env python3
"""Verify the finite calculations for the three primitive lines in Paper 08.

Only the Python standard library is needed. Coordinates X,Y below are on
Y^2 = X^3 - d*X^2 - 10*d^2*X - 79*d^3/4, where X=d*x and d=d* in the text.
"""

from fractions import Fraction
from math import gcd, isqrt, prod


# d, coefficients of P_D(t), coefficients of the numerator and denominator
# of x(P_1) as a function of t, and the polynomial of x(P_1).
# Polynomial coefficients are in descending order.
CURVES = {
    316: (-1, (1, -1, -4, 2), (7, -6, -34), 4, (4, 45, 86, 2)),
    321: (-3, (1, -1, -4, 1), (-1, 8, -4), 3, (3, 13, -58, -47)),
    568: (-71, (1, -1, -6, -2), (-8, 31, 21), 71, (71, 10, -35, 4)),
}

# m, h (the denominator of the bound log(2)/h), and the places (q, t mod q).
HEIGHT = {
    316: (20, 120, [(17, 4), (19, 8)]),
    321: (10, 120, [(7, 3)]),
    568: (5, 50, [(5, 2)]),
}

# q, t mod q, original abscissa x, group order, prime divisors excluded.
TESTS = {
    316: [(31, 27, 10, 39, (3, 13)), (43, 13, 42, 38, (2, 19)),
          (743, 81, 21, 748, (11, 17)), (829, 377, 488, 805, (5, 7, 23))],
    321: [(1193, 552, 910, 1173, (3, 17, 23)), (953, 666, 367, 988, (2, 13, 19)),
          (367, 248, 99, 385, (5, 7, 11))],
    568: [(83, 58, 23, 90, (2, 3, 5)), (97, 72, 87, 91, (13,)),
          (367, 325, 83, 385, (7, 11))],
}


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def prime(q):
    return q >= 2 and all(q % j for j in range(2, isqrt(q) + 1))


def evaluate(coeffs, x):
    result = 0
    for a in coeffs:
        result = result * x + a
    return result


def rhs(q, d, x):
    return (x**3 - d*x*x - 10*d*d*x - 79*d**3*pow(4, -1, q)) % q


def group_order(D, q, t):
    """Check the degree-one place and count points including infinity."""
    d, cubic, *_ = CURVES[D]
    check(prime(q) and (22*D*d) % q != 0, (D, q, "bad prime"))
    check(evaluate(cubic, t) % q == 0, (D, q, t, "not a root"))
    return twist_order(q, d)


def twist_order(q, d):
    check(prime(q) and (22*d) % q, (q, d, "bad reduction"))
    squares = [0] * q
    for y in range(q):
        squares[y*y % q] += 1
    return 1 + sum(squares[rhs(q, d, x)] for x in range(q))


def multiple(q, d, point, n):
    """Repeated addition on the twist over F_q. None denotes infinity."""
    u, v = point
    result = None
    for _ in range(n):
        if result is None:
            result = point
            continue
        x, y = result
        if x == u:
            if (y + v) % q == 0:
                result = None
                continue
            slope = (3*x*x - 2*d*x - 10*d*d) * pow(2*y, -1, q) % q
        else:
            slope = (y-v) * pow(x-u, -1, q) % q
        a = (slope*slope + d - x - u) % q
        result = a, (slope*(u-a) - v) % q
    return result


def verify(D):
    d, _, numerator, denominator, polynomial = CURVES[D]
    m, h, places = HEIGHT[D]
    for q, t in places:
        check(group_order(D, q, t) == m, (D, q, "height prime order"))
    product = prod(q for q, _ in places)
    check(m % 5 == 0 and product**(2*h) > 2**(3*h + 3*m*m), (D, "lower bound"))
    check(200 * sum(map(abs, polynomial)) < 2**15, (D, "upper bound"))

    rows = TESTS[D]
    q1, _, _, m1, _ = rows[0]
    q2, _, _, m2, _ = rows[1]
    check(gcd(q1*m1, q2*m2) == 1, (D, "torsion test"))
    excluded = set()
    for q, t, x, order, divisors in rows:
        check(group_order(D, q, t) == order, (D, q, "group order"))
        check(evaluate(numerator, t)*pow(denominator, -1, q) % q == x and
              evaluate(polynomial, x) % q == 0, (D, q, "abscissa"))
        X = d*x % q
        ys = [y for y in range(q) if y*y % q == rhs(q, d, X)]
        check(len(ys) == 2, (D, q, "twist ordinates"))
        P = X, ys[0]  # Either sign has the same order.
        check(multiple(q, d, P, order) is None, (D, q, "group law"))
        for ell in divisors:
            check(prime(ell) and order % ell == 0 and
                  multiple(q, d, P, order//ell) is not None, (D, q, ell, "divisibility"))
            excluded.add(ell)
    check(excluded == {ell for ell in range(2, isqrt(5*h) + 1) if prime(ell)},
          (D, "incomplete list of primes"))
    print(f"D={D}: torsion trivial, n^2 < {5*h}, excluded {sorted(excluded)}")


# e, x(T), w(T)/sqrt(e), upper cutoff for |n|, (prime, reduction order).
TRACES = {
    316: (-79, Fraction(0), Fraction(-1), 7,
          [(13, 10), (3, 3), (5, 5), (47, 56)]),
    321: (-107, Fraction(353, 196), Fraction(1573, 1372), 16,
          [(13, 10), (29, 30), (3, 5), (5, 7), (103, 88), (31, 39)]),
    568: (-2, Fraction(-1, 2), Fraction(-11, 2), 18,
          [(7, 6), (7, 6), (3, 5), (5, 7), (59, 55), (31, 39), (127, 136)]),
}


def verify_trace(D):
    e, x, w, limit, rows = TRACES[D]
    check(4*x**3 - 4*x**2 - 40*x - 79 == e*w*w, (D, "trace equation"))
    m = 10 if e == -2 else 5
    H = max(abs(x.numerator), x.denominator)
    check((200*H**3)**(m*m) < 2**(3*(limit+1)**2), (D, "trace height"))
    a, b = twist_order(7, e), twist_order(23, e)
    check((a, b) == (6, 23 if e == -2 else 25) and gcd(7*a, 23*b) == 1,
          (D, "trace torsion"))
    primes = [p for p in range(2, limit+1) if prime(p)]
    check(len(primes) == len(rows), (D, "missing trace tests"))
    for ell, (q, size) in zip(primes, rows):
        check(size == twist_order(q, e) and size % ell == 0, (D, q, "trace order"))
        X, Y = (int(z.numerator)*pow(z.denominator, -1, q) % q
                for z in (e*x, e**2*w/2))
        check(Y*Y % q == rhs(q, e, X), (D, q, "trace reduction"))
        check(multiple(q, e, (X, Y), size//ell) is not None, (D, q, ell, "trace"))
    print(f"D={D}: primitive trace, |n| <= {limit}, excluded {primes}")


if __name__ == "__main__":
    for discriminant in CURVES:
        verify(discriminant)
        verify_trace(discriminant)
