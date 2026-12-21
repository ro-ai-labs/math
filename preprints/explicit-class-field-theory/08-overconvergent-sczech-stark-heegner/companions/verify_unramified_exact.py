"""Verify finite inputs for the unramified exact restriction kernel on 45529a1.

Run with Python 3 and SymPy. All interval endpoints are rational. Deep inputs,
including the height-independent sieve and the rank-zero bound, are cited in
the accompanying proof and are not part of this finite verification.
"""

from fractions import Fraction as Q
from math import factorial, isqrt

from sympy import Poly, hessian, isprime, lambdify, symbols


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


N = 45529
C4, C6 = 53367856, 390734548552
DISC = -(11**3) * 4139**4


def rhs(x):
    return x**3 - x*x - 1111830*x - 451868451


def ap(p):
    # a_p = p + 1 - #E(F_p), including the singular point at bad p.
    counts = [0]*p
    for y in range(p):
        counts[(y*y + y) % p] += 1
    return p - sum(counts[rhs(x) % p] for x in range(p))


def check_curve():
    b2, b4, b6 = -4, -2*1111830, 1-4*451868451
    require(C4 == b2*b2 - 24*b4 and C6 == -b2**3 + 36*b2*b4 - 216*b6,
            "Weierstrass invariants")
    require(C4**3 - C6**2 == 1728*DISC, "discriminant")
    require(N == 11*4139 and isprime(4139), "conductor factors")
    for p, expected in ((11, 1), (4139, -1)):
        require(C4 % p and ap(p) == expected, f"multiplicative reduction at {p}")
        require(pow(-C6, (p-1)//2, p) == expected % p, f"split test at {p}")
    a = {p: ap(p) for p in (2, 3, 5, 13)}
    require(a == {2: 2, 3: -1, 5: 1, 13: 0}, "good-prime coefficients")
    # Mazur's list, grouped by the good prime ruling out an invariant line.
    for p, primes in ((2, (3, 7, 11, 19, 43, 67, 163)),
                      (3, (2, 13, 17)), (5, (37,)), (13, (5,))):
        for ell in primes:
            require(p != ell and all((x*x-a[p]*x+p) % ell for x in range(ell)),
                    f"Frobenius at {p} modulo {ell}")


def coefficients(bound):
    result = [0]*(bound+1)
    result[1] = 1
    for p in range(2, bound+1):
        if not isprime(p):
            continue
        trace = ap(p)
        # A coefficient is final when the largest prime divisor has been used.
        for m in range(p, bound+1, p):
            result[m] = trace*result[m//p]
            if N % p and m % (p*p) == 0:
                result[m] -= p*result[m//(p*p)]
    return result


def central_interval():
    # Machin's identity, with alternating sums above and below arctan(1/n).
    def atan(n, terms):
        return sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(terms))

    pi_low, pi_high = Q(3141592, 10**6), Q(3141593, 10**6)
    require(pi_low < 16*atan(5, 8)-4*atan(239, 9)
            < 16*atan(5, 9)-4*atan(239, 8) < pi_high, "pi bounds")
    require(213375**2 < N*10**6 < 213376**2, "square root bounds")
    low, high = 2000*pi_low/213376, 2000*pi_high/213375

    def exp_neg(x, degree):
        return sum((-x)**i/factorial(i) for i in range(degree+1))

    q0, q1 = Q(9709826, 10**7), Q(9709829, 10**7)
    require(0 < low < high < 1 and q0 < exp_neg(high, 5) < exp_neg(low, 6) < q1,
            "exponential bounds")
    bound, scale = 500, 10**12
    coeffs = coefficients(bound)

    def rounded_sum(pos, neg):
        total = 0
        for n in range(1, bound+1):
            c = coeffs[n]
            q = pos if c > 0 else neg
            total += (2*c*scale*q**n)//n
        return Q(total, scale)

    # |a_n| <= tau(n) sqrt(n) <= 2n. Each rounded term loses < 1/scale.
    tail = 4*q1**(bound+1)/(1-q1)
    left = rounded_sum(q0, q1)-tail
    right = rounded_sum(q1, q0)+Q(bound, scale)+tail
    require(Q(39689, 10000) < left < right < Q(39692, 10000), "central interval")
    return left, right


def period_interval():
    require(4*rhs(1218)+1 < 0 < 4*rhs(1219)+1 and DISC < 0, "real root")
    parts, split, scale = 1000, 40, 10**9

    def riemann(e, right):
        a, b = 3*e-1, 3*e*e-2*e-1111830
        require(a > 0 and b > 0, "monotone integrands")
        total = 0
        for i in range(right, parts+right):
            u, v = split*i, split*parts
            # t = u/parts for the first integral, t = i/v for the second.
            denom1 = u**4 + a*u*u*parts**2 + b*parts**4
            denom2 = v**4 + a*v*v*i*i + b*i**4
            numerator = (split*parts**2*scale)**2
            total += isqrt(numerator//denom1) + isqrt(numerator//denom2)
        if not right:
            total += 2*parts  # round every left-endpoint summand upwards
        return Q(2*total, parts*scale)

    left, right = riemann(1219, 1), riemann(1218, 0)
    require(Q(734468, 10**7) < left < right < Q(735317, 10**7), "real period")
    return left, right


def check_ratio():
    low, high = central_interval()
    small, large = period_interval()
    require(Q(5397, 100) < low/large < 54 < high/small < Q(5405, 100),
            "unique integer in the interval")
    require(54 % 27 == 0 and 54 % 81 != 0, "3-adic order")
    print("45529a1  3.9689 < L(1) < 3.9692,  53.97 < L(1)/Omega < 54.05")


# T. Fisher, sha3eqns.40000-49999, entry 45529 a 1.
COEFFICIENTS = (
    (1, 15, 99, 8, 7, -2, -64, 10, 67, -20),
    (1, 1, 19, -1, 36, 2, 47, -41, -23, -6),
    (6, 15, 31, 7, 7, -17, -28, 21, 39, -22),
    (3, 27, 33, 11, 4, -8, -65, 16, 36, -26),
)

# Witnesses, in order, at the primes 2, 3, 11 and 4139.
LOCAL = (
    ((1, 1, 0), (0, 0, 1), (0, 0, 1), (1, 2542, 1)),
    ((0, 1, 1), (1, 0, 1), (0, 1, 1), (0, 786, 1)),
    ((1, 0, 0), (0, 1, 0), (0, 6, 1), (0, 1877, 1)),
    ((1, 0, 1), (0, 0, 1), (0, 0, 1), (0, 2451, 1)),
)

x, y, z, t, u, v, w = symbols("x y z t u v w")
XYZ = (x, y, z)
MONOMIALS = (x**3, y**3, z**3, x*x*y, x*x*z, y*y*x, y*y*z, z*z*x, z*z*y, x*y*z)
FORMS = [sum(a*b for a, b in zip(row, MONOMIALS)) for row in COEFFICIENTS]


def fisher_hessian(g):
    return (-hessian(g, XYZ).det()/2).expand()


def projective_plane(p):
    for a in range(p):
        for b in range(p):
            yield (a, b, 1)
        yield (a, 1, 0)
    yield (1, 0, 0)


def check_cubics():
    for index, g in enumerate(FORMS):
        name = f"G{index+1}"
        h = fisher_hessian(g)
        expected = 3*(C4*t + 2*C6*t**2 + C4**2*t**3)*g + (1-3*C4*t**2-2*C6*t**3)*h
        require((fisher_hessian(g+t*h)-expected).expand() == 0, f"{name} invariants")
        for p, point in zip((2, 3, 11, 4139), LOCAL[index]):
            sub = dict(zip(XYZ, point))
            require(g.subs(sub) % p == 0 and any(g.diff(a).subs(sub) % p for a in XYZ),
                    f"{name} local point at {p}")
        value = lambdify(XYZ, g, modules="math")
        det = lambdify(XYZ, hessian(g, XYZ).det().expand(), modules="math")
        counts = []
        for j, p in enumerate((53, 109, 41, 7)):
            count = sum(value(*P) % p == det(*P) % p == 0 for P in projective_plane(p))
            require(count == (3 if index == j else 0), f"{name} rational flexes at {p}")
            counts.append(count)
        print(f"{name}  flex counts at 53, 109, 41, 7 are {counts}")


def check_triangle(index, line, node, regular, constant, det):
    """Verify the two intersections and the ordinary double point over 11."""
    g = FORMS[index-1]
    conic, remainder = Poly(g, *XYZ, modulus=11).div(Poly(line, *XYZ, modulus=11))
    require(remainder.is_zero and conic.total_degree() == 2, "line times conic")
    conic = conic.as_expr()
    require(hessian(conic, XYZ).det() % 11 != 0, "smooth conic")
    require(node != regular, "distinct intersection points")
    for a, b in (node, regular):
        sub = {x: a, y: b, z: 1}
        require(line.subs(sub) % 11 == conic.subs(sub) % 11 == 0, "intersection")
    require(g.subs({x: regular[0], y: regular[1], z: 1}) % 121 == 11*constant != 0,
            "regular node on the total space")

    expansion = Poly(g.subs({x: node[0]+u, y: node[1]+v, z: 1}), u, v)
    cone = 0
    for i in range(3):
        for j in range(3-i):
            k = 2-i-j
            coefficient = int(expansion.nth(i, j))
            require(coefficient % 11**k == 0, "order at the singular point")
            cone += (coefficient//11**k) * u**i * v**j * w**k
    require(hessian(cone, (u, v, w)).det() % 11 == det != 0, "tangent cone")
    print(f"G{index}  regular node {regular}, blow up {node}, cone determinant {det}")


def check_no_local_flex(g):
    """Independent check of the obstruction using all lifts mod 11^3."""
    value = lambdify(XYZ, g, modules="math")
    det = lambdify(XYZ, hessian(g, XYZ).det().expand(), modules="math")
    points = list(projective_plane(11))
    modulus = 1
    for expected in (12, 121, 0):
        modulus *= 11
        points = [P for P in points if value(*P) % modulus == det(*P) % modulus == 0]
        require(len(points) == expected, f"possible flexes mod {modulus}")
        lifted = []
        for P in points:
            # Keep the last unit coordinate normalized to one.
            fixed = max(i for i, a in enumerate(P) if a % 11)
            for a in range(11):
                for b in range(11):
                    delta = [a, b]
                    delta.insert(fixed, 0)
                    lifted.append(tuple(s + modulus*h for s, h in zip(P, delta)))
        points = lifted


def check_at_eleven():
    inert = FORMS[1].subs({x: t, y: 1, z: 0})
    require(inert == t**3 - t**2 + 2*t + 1, "section at infinity")
    require(all(inert.subs(t, a) % 11 for a in range(11)), "irreducible section")
    check_triangle(1, x-y, (2, 2), (10, 10), 4, 6)
    check_triangle(3, x+y+5*z, (3, 3), (5, 1), 9, 5)
    check_triangle(4, x+5*y, (4, 8), (7, 3), 1, 9)
    for index in (1, 3, 4):
        check_no_local_flex(FORMS[index-1])


if __name__ == "__main__":
    check_curve()
    check_ratio()
    check_cubics()
    check_at_eleven()
