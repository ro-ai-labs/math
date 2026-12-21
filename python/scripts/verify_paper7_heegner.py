"""Verify the conductor-359 Heegner height estimates used in Paper 07.

The curve is y^2 + xy + y = x^3 - 23x + 39. The analytic input is the
finite L-function, with center 1. The period area is the covolume for
dx/(2y+x+1). The Gross--Zagier formula, modular parametrization and
Manin constant are manuscript inputs. Here we enclose the resulting
height, bound the height of every nonzero rational point from below
and isolate the square of the trace index at conductor 359.
"""

from fractions import Fraction
from math import gcd, isqrt

from flint import arb, ctx, fmpz_poly
from sympy import primerange


P, H = 359, 19
F = fmpz_poly([467, -314, 45, 0, 1])
G = fmpz_poly([157, -90, 1, 4])


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def character(n, q):
    """Legendre symbol at an odd prime."""
    t = pow(n % q, (q-1)//2, q)
    return -1 if t == q-1 else t


def check_arithmetic():
    b2, b4, b6 = 1, 1-2*23, 1+4*39
    b8 = (b2*b6-b4**2)//4
    c4, c6 = b2*b2-24*b4, -b2**3+36*b2*b4-216*b6
    check(c4**3-c6**2 == 1728*P and c4 % P, "Bad discriminant or c4")
    check(character(-c6, P) == -1, "The reduction must be nonsplit")
    d = -P
    check(d % 4 == 1 and (c4*d**2)**3-(c6*d**3)**2 == 1728*P**7,
          "Twisted discriminant or integrality")
    check(G == fmpz_poly([b6, 2*b4, b2, 4]), "Bad completed square")
    check(F == fmpz_poly([-b8, -2*b6, -b4, 0, 1]), "Bad duplication numerator")
    check(all(G(i) % 5 for i in range(5)), "Possible rational 2-torsion")
    # Reduced positive definite forms of discriminant -359.
    forms = []
    for a in range(1, isqrt(P//3)+1):
        for b in range(-a, a+1):
            c, rem = divmod(b*b+P, 4*a)
            if rem or a > c or (b < 0 and (abs(b) == a or a == c)):
                continue
            forms.append((a, b, c))
    check(len(forms) == H, "Class number mismatch")
    check(character(1-4*2, H) == -1, "Frobenius at 2 must be irreducible")


def coefficients(limit):
    """Point counts followed by the weight-two recurrences."""
    values = [1]*(limit+1)
    for prime in primerange(2, limit+1):
        q = int(prime)
        if q == 2:
            trace = 2-sum((y*y+x*y+y-x**3+23*x-39) % 2 == 0
                          for x in range(2) for y in range(2))
        else:
            squares = [character(t, q) for t in range(q)]
            trace = -sum(squares[(((4*x+1)*x-90)*x+157) % q] for x in range(q))
        old, cur, power = 1, trace, q
        while power <= limit:
            for m in range(1, limit//power+1):
                if m % q:
                    values[m*power] *= cur
            power *= q
            old, cur = cur, trace*cur - (q if q != P else 0)*old
    check((values[2], values[3], values[P]) == (1, -2, -1), "Trace mismatch")
    check(values[H] == -1 and character(H, P) == -1, "Twist trace at 19")
    # Mazur's list of odd rational prime isogeny degrees.
    excluded = {2: (3, 5, 13, 17, 19), 3: (7, 37), 5: (67,),
                7: (11,), 11: (43, 163)}
    for s, degrees in excluded.items():
        check(all(character(values[s]**2 - 4*s, ell) == -1 for ell in degrees),
              f"Frobenius at {s} does not exclude every listed degree")
    return values


def central_estimates():
    # Odd sign at level P and even sign for the twist at level P^2.
    # By quadratic reciprocity (-359/n) = (n/359) also for even n.
    n1, n2 = 120, 2000
    a = coefficients(n2)
    alpha, beta = 2*arb.pi()/arb(P).sqrt(), 2*arb.pi()/P
    deriv = 2*sum(a[n]*(alpha*n).expint(1)/n for n in range(1, n1+1))
    twist = 2*sum(character(n, P)*a[n]*(-beta*n).exp()/n for n in range(1, n2+1))
    # |a_n| <= tau(n) sqrt(n) <= 2n and E_1(x) <= exp(-x)/x.
    r, s = (-alpha).exp(), (-beta).exp()
    tail1 = 4*r**(n1+1)/((1-r)*alpha*(n1+1))
    tail2 = 4*s**(n2+1)/(1-s)
    deriv += arb(0, tail1.upper())
    twist += arb(0, tail2.upper())
    check(1699672 < 10**6*deriv < 1699673, "Derivative enclosure")
    check(925344 < 10**6*twist < 925345, "Twisted value enclosure")
    return deriv, twist, tail1, tail2


def period_data():
    """Covolume and length of a primitive imaginary period."""
    roots = G.complex_roots()
    check(len(roots) == 3 and all(m == 1 and z.imag.is_zero() for z, m in roots),
          "Expected three simple real roots")
    e3, e2, e1 = sorted(z.real for z, _ in roots)
    check(e3 < e2 < e1, "Could not separate the roots")
    a, b, c = (e1-e3).sqrt(), (e1-e2).sqrt(), (e2-e3).sqrt()
    imaginary = arb.pi()/a.agm(c)
    area = arb.pi()/a.agm(b)*imaginary
    check(2880665 < 10**6*area < 2880666, "Period area enclosure")
    return area, imaginary


def double_x(a, b):
    """Homogeneous duplication on an affine rational point."""
    return (a**4+45*a*a*b*b-314*a*b**3+467*b**4,
            4*a**3*b+a*a*b*b-90*a*b**3+157*b**4)


def height_floor():
    """Prove lim h(x(2^n Q))/4^n > 19/100 for all affine rational Q."""
    # A common divisor cannot divide the denominator of x, since F is
    # monic. At the only candidate prime the singular residue cannot lift
    # to a rational point, because G(x) is a square on the curve.
    check(fmpz_poly([1441, -8, -48])*F + fmpz_poly([-4284, 450, -1, 12])*G == P,
          "Bezout identity failed")
    common = [j for j in range(P) if F(j) % P == G(j) % P == 0]
    check(common == [269] and G.derivative()(269) % P == 0
          and G(269) % P**2 == 180*P, "Possible cancellation in duplication")

    # F'' >= 90. Its quadratic minorant at t gives F >= 1/5. For x >= 4
    # the coefficients of 2F(x)-x^4 in powers of x-4 are positive.
    # For x <= -4 the same inequality follows termwise.
    t = Fraction(85, 32)
    lower = t**4+45*t*t-314*t+467 - (4*t**3+90*t-314)**2/180
    check(lower > Fraction(1, 5), "Failed convexity bound")
    x = fmpz_poly([4, 1])
    check(all(j > 0 for j in (2*F(x)-x**4).coeffs()), "Large x bound failed")

    # Hence h(x(2Q)) >= 4 h(x(Q)) - log(5*4^4). Summing over doublings
    # bounds h(x(Q)) by the limiting height plus log(1280)/3.
    loss = arb(1280).log()/3
    threshold = arb(19)/100
    check((threshold+loss).exp() < 14, "Small x search range")
    candidates = []
    for b in range(1, 14):
        for a in range(-13, 14):
            if gcd(a, b) != 1:
                continue
            square = 4*a**3*b+a*a*b*b-90*a*b**3+157*b**4
            if square >= 0 and isqrt(square)**2 == square:
                candidates.append((a, b))
    check(candidates == [(3, 1), (11, 4)], "Small x candidates")
    for a, b in candidates:
        for _ in range(2):
            a, b = double_x(a, b)
        check(gcd(a, b) == 1 and (arb(max(abs(a), abs(b))).log()-loss)/16 > threshold,
              "Small x candidate survives the height bound")
    return threshold


def trace_index(height, floor):
    """Use the BSD pairing over K, rank one and torsion vanishing from the text."""
    check(G(3) == (2*(-1)+3+1)**2, "The proposed generator is off the curve")
    check(max(sum(abs(c) for c in f.coeffs()) for f in (F, G)) <= 1280,
          "Upper height loss")
    a, b = 3, 1
    for _ in range(5):
        a, b = double_x(a, b)
        check(b > 0 and gcd(a, b) == 1, "Cancellation in duplication")
    loss = arb(1280).log()/3
    regulator = (arb(max(abs(a), b)).log()+arb(0, loss.upper()))/4**5
    check(321 < 1000*regulator < 327 and regulator < 4*floor,
          "Rational generator height")
    square = height/(2*regulator)
    check(15 < square < 17, "The square of the trace index is not isolated")
    check(pow(2, 9, H) == H-1 and pow(2, 6, H) != 1, "Order of 2 modulo 19")
    return regulator, square


def main():
    with ctx.workprec(224):
        check_arithmetic()
        deriv, twist, tail1, tail2 = central_estimates()
        area, imaginary = period_data()
        # Integrality of this multiple follows from the cusp paths in the paper.
        multiple = arb(P).sqrt()*twist/imaginary
        check(abs(multiple-16)*10**12 < 3, "Twisted period multiple")
        # One ramified prime contributes 1/2 in Cai--Shu--Tian, Thm 1.1.
        # The Manin constant 1 gives 4*pi^2 <g,g> = deg(phi) * area.
        height = arb(P).sqrt()*deriv*twist/area
        check(10344826 < 10**6*height < 10344827, "Heegner height enclosure")
        # Even half the limiting x-height suffices as a lower bound for
        # the Neron--Tate height over K of a nonzero rational point.
        floor = height_floor()
        check(0 < height < H**2*floor/2, "Height does not exclude divisibility")
        regulator, square = trace_index(height, floor)
        print(f"Discriminant {P}, class number {H}, a_2=1, a_3=-2, a_{P}=-1")
        print(f"L'(E,1) = {deriv}, tail <= {tail1.upper()}")
        print(f"L(E twisted by -{P},1) = {twist}, tail <= {tail2.upper()}")
        print(f"Period area = {area}")
        print(f"Twisted period multiple = {multiple}, full real period ratio = 8")
        print(f"Gross-Zagier height = {height}")
        print("Limiting x-height > 19/100. The trace is nonzero modulo 19.")
        print(f"Generator height = {regulator}, squared trace index = {square}")


if __name__ == "__main__":
    main()
