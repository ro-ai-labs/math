"""Exact finite checks for the two rank-two twists in Paper 07.

Run with python3 -IBO verify_rank_two_twists.py. No dependencies.
The paper gives the descent arguments. This verifies their arithmetic
inputs, the twist models and the independent-point certificates.
"""

from itertools import product


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def value(model, x):
    a, b, c = model
    return ((x + a) * x + b) * x + c


def discriminant(model):
    a, b, c = model
    return a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c


def twist(coeffs, d):
    a1, a2, a3, a4, a6 = coeffs
    b2, b4, b6 = a1*a1 + 4*a2, a1*a3 + 2*a4, a3*a3 + 4*a6
    return b2*d, 8*b4*d**2, 16*b6*d**3


def translate(model, r):
    a, b, _ = model
    return a + 3*r, b + 2*a*r + 3*r*r, value(model, r)


def count(model, p):
    check(discriminant(model) % p != 0 and p % 2, ("bad reduction", p))
    return 1 + sum((y*y - value(model, x)) % p == 0
                   for x, y in product(range(p), repeat=2))


def multiple(model, p, k, point):
    """Repeated addition on a good odd reduction. None denotes infinity."""
    a, b, _ = model
    x, y = (t % p for t in point)
    result = None
    for _ in range(k):
        if result is None:
            result = (x, y)
            continue
        u, v = result
        if u == x and (y + v) % p == 0:
            result = None
            continue
        if u == x:
            slope = (3*x*x + 2*a*x + b) * pow(2*y, -1, p)
        else:
            slope = (y - v) * pow(x - u, -1, p)
        w = (slope**2 - a - x - u) % p
        z = (slope*(x - w) - y) % p
        check((z*z - value(model, w)) % p == 0, "addition")
        result = (w, z)
    return result


def independent(model, points, ell, order3, witnesses):
    """Two maps into ell-torsion annihilate torsion and separate P,Q."""
    for x, y in points:
        check(value(model, x) == y*y, ("point", x, y))
    check(ell != 3 and order3 % ell != 0 and count(model, 3) == order3,
          "rational ell-torsion")
    for i, (p, order, expected) in enumerate(witnesses):
        check(count(model, p) == order and order % ell == 0, ("order", p))
        images = tuple(multiple(model, p, order//ell, t) for t in points)
        check(images == expected, ("reduction", p, images))
        check(images[i] is not None and images[1-i] is None, ("separation", p))
        check(multiple(model, p, ell, images[i]) is None, ("order of image", p))
        print(f"  p={p}, #E={order}, [{order//ell}](P,Q)={images}")


def first():
    print("14a1 twisted by -23")
    model = twist((1, 0, 1, 4, -6), -23)
    check(model == (-23, 38088, 4477456), "14 twist")
    independent(model, ((-60, 1376), (0, 2116)), 5, 6, (
        (61, 70, ((35, 38), None)),
        (37, 40, (None, (31, 32))),
    ))
    a, b, c = translate(model, -92)
    check((a, b, c) == (-299, 2**7*23**2, 0), "shift")
    check((-2*a, a*a - 4*b) == (598, -7**3*23**2), "dual model")
    # Kummer generators on A and A', and the image of the dual generator.
    check(-60+92 == 2*4**2 and 92 == 23*2**2, "A generators")
    X, Y = -23, 2116
    check(Y**2 == value((598, -7**3*23**2, 0), X), "dual generator")
    check(-7**3*23**2 == -7*(7*23)**2, "dual torsion squareclass")
    check(Y**2 == 2116*4*X**2 and b == 2116*32, "dual image equals P+T up to sign")
    # The dual quartic for the class -1. Reduction first forces 23|x,
    # then division by 23^2 gives z'^2 = 7^3*y^4 (mod 23).
    squares = {i*i % 23 for i in range(23)}
    check(598 % 23 == 0 and -1 % 23 not in squares and 7**3 % 23 not in squares,
          "dual obstruction")


def roots(model, p):
    return [x for x in range(p) if value(model, x) % p == 0]


def second():
    print("11a1 twisted by -47")
    coeffs = (0, -1, 1, -10, -20)
    model = twist(coeffs, -47)
    check(model == (188, -353440, 131232272), "11 twist")
    independent(model, ((376, 8836), (188, 8836)), 2, 5, (
        (17, 20, ((16, 0), None)),
        (7, 10, (None, (1, 0))),
    ))
    g = (-1, 1, 1)
    h = twist(coeffs, 1)
    check(translate(g, 1) == (2, 2, 2), "Eisenstein at 2")
    check(discriminant(g) == -44, "cubic discriminant")
    # Minkowski bound < 2 using pi > 3.
    check(8**2*44 < (2*27)**2, "class number one")
    check(h == (-4, -160, -1264) and discriminant(h) == -2**8*11**5,
          "discriminant of h")

    def t(s):
        return 8 - 14*s + 6*s*s

    # h(t(s)) = g(s) times a cubic. Check at 7 distinct integers.
    for s in range(7):
        check(value(h, t(s)) == value(g, s)*(216*s**3 - 1296*s*s + 2736*s - 2288),
              ("polynomial identity", s))
    check(roots(g, 11) == [3, 6], "11 primes")
    check([t(s) % 11 for s in roots(g, 11)] == [9, 8], "11 values")
    check(roots(g, 47) == [9, 11, 28], "47 primes")
    places = [11, 9, -19]
    check([t(s) % 47 for s in places] == [16, 39, 43], "47 values")
    for x, expected in ((376, [1, 0, 1]), (188, [1, 1, 0])):
        # Two valuations are exactly 1, the square norm forces the third even.
        check(x % 47 == 0, "47-divisibility")
        bits = [int((x//47 + t(s)) % 47 != 0) for s in places]
        check(bits == expected and sum(bits) == 2, "valuation parities")
    check([pow(-s, 23, 47) for s in roots(g, 47)] == [46, 1, 46],
          "unit at 47")


if __name__ == "__main__":
    first()
    second()
    print("PASS")
