#!/usr/bin/env python3
"""Exact finite arithmetic for the discriminant 469 descent in Paper 08.

Requires python-flint. Run with python3 verify_469.py. No cache or external
number-field database is used. LLL only supplies candidates for ideal
reduction. Each candidate is checked by exact multiplication and norm.
"""
from fractions import Fraction
from itertools import product
from math import factorial, gcd, isqrt

from flint import fmpz_mat, nmod_mat, nmod_poly


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def cubic(x):
    return x**3 - x*x - 5*x + 4


def division(x):
    return x**3 - x*x + x + 1


def primes(m):
    return [q for q in range(2, m + 1) if all(q % j for j in range(2, isqrt(q) + 1))]


def value(v, t, z):
    return sum(v[i + 3*j] * t**i * z**j for i in range(3) for j in range(3))


# Columns of the multiplication table in the basis t^i z^j numbered i+3j.
def generator(rel, step):
    m = fmpz_mat(9, 9)
    for j in range(9):
        if j // step % 3 < 2:
            m[j + step, j] = 1
        else:
            for i, c in enumerate(rel):
                m[j + (i - 2)*step, j] = c
    return m


T = generator((-4, 5, 1), 1)
Z = generator((-1, -1, 1), 3)
BASIS = [Z**j * T**i for j in range(3) for i in range(3)]
I = BASIS[0]


def matrix(v):
    return sum((int(k)*m for k, m in zip(v, BASIS) if k), fmpz_mat(9, 9))


def local_generator(g):
    powers = fmpz_mat([[(g**j)[i, 0] for i in range(9)] for j in range(9)])
    return g, int(powers.det()), [int(x) for x in g.charpoly()]


# Integer weights for the search, approximating the archimedean embeddings.
WEIGHT = fmpz_mat([
    [100, 100, 0, 100, 100, 0, 100, 100, 0],
    [-216, -216, 0, 77, 77, 0, 239, 239, 0],
    [468, 468, 0, 60, 60, 0, 572, 572, 0],
    [-54, 77, 112, -54, 77, 112, -54, 77, 112],
    [118, -167, -241, -42, 60, 86, -130, 185, 267],
    [-255, 362, 522, -33, 46, 67, -311, 441, 637],
    [30, -65, 172, 30, -65, 172, 30, -65, 172],
    [-64, 140, -373, 23, -50, 133, 71, -155, 412],
    [139, -303, 806, 18, -39, 103, 169, -370, 984],
])

# For these small degree-one ideals give generators directly.
SMALL = {
    (2, 1): (0, 1, [-1, 0, 1, 1, -2, 0, 0, 1, 0]),
    (7, 5): (3, 2, [0, 0, 1, 1, 0, -1, -2, 0, 1]),
    (7, 1): (6, 2, [3, -2, -4, -7, 1, 4, 1, -1, -2]),
    (11, 1): (6, 6, [1, -1, 0, -1, 1, 0, -1, 0, 0]),
}


def reduce_ideal(g, q, h, norm):
    """Find a nonzero principal subideal of index strictly below norm."""
    key = (q, -int(h[0]) % q)
    if norm == q and key in SMALL:
        a, b, v = SMALL[key]
        check(g == T + Z and cubic(a) % q == division(b) % q == 0, key)
        check(int(h(a + b)) == 0 and value(v, a, b) % q == 0, key)
        check(abs(matrix(v).det()) == q, key)
        return
    a = fmpz_mat(9, 9)
    for c in reversed(list(h)):
        a = a*g + int(c)*I
    # The rows span the ideal (q, h(g)). The transformation has integer
    # entries, so every candidate belongs to the ideal by construction.
    rows = fmpz_mat((q*I).tolist() + a.transpose().tolist())
    _, transform = (rows * WEIGHT).lll(transform=True)
    for v in (transform * rows).tolist():
        if any(v):
            k = abs(matrix(v).det())
            if 0 < k < norm*norm and k % norm == 0:
                return
    raise ArithmeticError(f"No reduction found at {q}, factor {h}")


def check_class_number():
    # Minkowski with pi > 31/10. The smaller cubic also has class number 1.
    check((40**3 * factorial(9))**2 * (44*469)**3 < (31**3 * 9**9 * 6000)**2,
          "Minkowski bound in L")
    check((40 * 6)**2 * 44 < (31 * 27 * 2)**2, "Minkowski bound in C")
    generators = [local_generator(g) for g in (T + Z, T + 2*Z, T*T + Z + Z*T)]
    count = 0
    for q in primes(6000):
        g, _, poly = next(row for row in generators if row[1] % q)
        # The determinant test proves that Z[g] is maximal at q.
        for h, _ in nmod_poly(poly, q).factor()[1]:
            norm = q**h.degree()
            if norm <= 6000:
                reduce_ideal(g, q, h, norm)
                count += 1
    check(count == 763, "prime ideal count")
    print(f"Class number one certified by descent on {count} prime ideals.")


# Six units followed by a generator of the norm-49 prime at t=3.
CLASSES = [
    [-1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 0, 0, 1, 0, 0, -1, 0, 0],
    [5, 0, -1, 0, 0, 0, 0, 0, 0],
    [-1, -2, 1, 0, 0, 0, 0, 0, 0],
    [37, 0, -8, -32, 1, 7, 8, 10, 3],
    [17, -5, -3, -6, -10, 7, 14, -11, 1],
    [0, 5, -2, -7, 8, -2, 2, -1, 0],
]


def linear_part(v):
    # z=1+e, e^2=0 in characteristic 2. Divide the e coefficient by
    # the constant in F_2[t]/(t^3+t^2+t).
    modulus = nmod_poly([0, 1, 1, 1], 2)
    a = nmod_poly([sum(v[i::3]) for i in range(3)], 2)
    b = nmod_poly(v[3:6], 2)
    check(a.gcd(modulus).degree() == 0, "unit at 2")
    choices = [c for c in product(range(2), repeat=3)
               if not (a*nmod_poly(list(c), 2) - b) % modulus]
    check(len(choices) == 1, "unique linear part")
    return choices[0]


def isolate(f, a, b):
    check(f(a)*f(b) < 0, "root bracket")
    for _ in range(40):
        m = Fraction(a + b, 2)
        if f(m)*f(a) < 0:
            b = m
        else:
            a = m
    check(f(a)*f(b) < 0, "root bracket after bisection")
    return a, b


def sign_bit(v, t, z):
    lo = hi = 0
    for i, j in product(range(3), repeat=2):
        vals = [v[i + 3*j] * a**i * b**j for a, b in product(t, z)]
        lo += min(vals)
        hi += max(vals)
    check(lo > 0 or hi < 0, "ambiguous real sign")
    return int(hi < 0)


def check_descent():
    r = 3*Z**2 - 7*Z + 4*I
    check(r**3 - 2*r**2 - 40*r - 158*I == 0*I, "two-division root")
    check(all((a**3 - 2*a*a - 40*a - 158) % 67 for a in range(67)), "67 inert")
    check([int(matrix(v).det()) for v in CLASSES] == [-1, -1, -1, 1, 1, 1, -49],
          "S-unit norms")
    quad = nmod_poly([3, 1, 1], 7)
    zz = nmod_poly([0, 1], 7)
    check(all(int(quad(a)) for a in range(7)) and not division(zz) % quad, "quadratic over 7")
    check(cubic(3) % 7 == 0 and not value(CLASSES[-1], 3, zz) % quad, "prime at 7")
    rows = []
    for q, a, b in [(11, 6, 3), (11, 6, 6), (17, 14, 6), (19, 11, 16),
                    (47, 22, 11), (53, 32, 4)]:
        check(cubic(a) % q == division(b) % q == 0, "residue map")
        rows.append([int(pow(value(v, a, b), (q-1)//2, q) == q-1) for v in CLASSES[:6]])
    check(nmod_mat(rows, 2).rank() == 6, "unit square classes")
    real_t = [isolate(cubic, a, a + 1) for a in [-3, 0, 2]]
    real_z = isolate(division, -1, 0)
    cols = [[sign_bit(v, t, real_z) for t in real_t] + list(linear_part(v)) for v in CLASSES]
    constraints = nmod_mat(cols, 2).transpose()
    check(constraints.rank() == 5, "descent constraints")
    check(nmod_mat(cols[:6], 2).rank() == 5, "untwisted descent over F")
    check(nmod_mat(cols[:2], 2).rank() == 2, "rational twist by -67")
    print("Real signs and dyadic linear parts, rank 5 over F_2")
    print(constraints)


def R(t):
    return -33*t*t + 11*t + 163, 396*t*t - 132*t - 2033


S = (42, 266)


def g(x):
    return 4*x**3 - 4*x*x - 40*x - 79


def twist(x):
    return 4*(x**3 + 7*x*x - 490*x + 6762) + 49


def count(q, f):
    return 1 + sum(1 + (0 if f(a) % q == 0 else
                         1 if pow(f(a), (q-1)//2, q) == 1 else -1)
                   for a in range(q))


def multiply(q, k, P):
    """Repeated addition on Y^2+7Y=X^3+7X^2-490X+6762."""
    u, v = (a % q for a in P)
    check(((2*v + 7)**2 - twist(u)) % q == 0, "bad reduction")
    Q = None
    for _ in range(k):
        if Q is None:
            Q = u, v
            continue
        x, y = Q
        if x == u:
            if (y + v + 7) % q == 0:
                Q = None
                continue
            slope = (3*u*u + 14*u - 490) * pow(2*v + 7, -1, q) % q
        else:
            slope = (y - v) * pow(x - u, -1, q) % q
        a = (slope*slope - 7 - x - u) % q
        Q = a, (slope*(u - a) - v - 7) % q
    return Q


def check_saturation():
    # Basic identities over the cubic field and over Q.
    # Nonrational point on 11a1 over F. Clear denominators by 14^6.
    U = 800*T**2 + 753*T - 47*I
    V = -76800*T**2 - 72288*T + 117695*I
    check(V**2 + 14**3*V == U**3 - 14**2*U**2 - 10*14**4*U - 20*14**6*I,
          "untwisted cubic point")
    X = -33*T**2 + 11*T + 163*I
    Y = 396*T**2 - 132*T - 2033*I
    check((2*Y + 7*I)**2 == 4*(X**3 + 7*X**2 - 490*X + 6762*I) + 49*I, "R")
    check(-X**3 + 137*X**2 + 2254*X - 1372*I == 0*I, "polynomial of x(R)")
    check((2*S[1] + 7)**2 == twist(S[0]), "S")
    check(494*200 < 2**17 and 25*17 < 3*12**2, "height cutoff")
    for q, size in [(107, 90), (149, 160), (389, 405)]:
        check(sum(cubic(a) % q == 0 for a in range(q)) == 3 and
              pow(-7, (q-1)//2, q) == 1, "splitting in H")
        check(count(q, g) == count(q, twist) == size, "point count")
    check(gcd(160, 405) == 5, "torsion bound")
    for l, q, t, size, order in [(2, 17, 14, 16, 16), (3, 79, 5, 90, 9),
                                (5, 19, 11, 20, 10), (7, 89, 29, 105, 105),
                                (11, 103, 8, 88, 44)]:
        check(cubic(t) % q == 0 and count(q, twist) == size, "R prime")
        check(multiply(q, size//l, R(t)) is not None, "R divisible")
        check(multiply(q, order, R(t)) is None and all(
            multiply(q, order//d, R(t)) is not None for d in primes(order) if order % d == 0),
            "R order")
    for l, q, size in [(2, 19, 20), (3, 13, 18), (5, 19, 20), (7, 5, 7), (11, 103, 88)]:
        check(count(q, twist) == size and multiply(q, size//l, S) is not None, "S divisible")
    check(all(cubic(a) % 107 == 0 for a in (22, 42, 44)), "roots at 107")
    check([multiply(107, 30, P) for P in [S, R(22), R(42), R(44)]] ==
          [(38, 36), (38, 36), None, (38, 64)], "saturation at 3")
    print("Both primitive lines, torsion and the common 3-index test passed.")


if __name__ == "__main__":
    check_class_number()
    check_descent()
    check_saturation()
