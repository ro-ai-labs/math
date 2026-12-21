"""Exact inputs for the conductor-359 norm and Cassels–Tate calculations.

Recompute Fisher's covariants from three quartics. Global descent, the
pairing theorem and the argument at all other primes are in the paper.
"""

from sympy import Poly, diff, expand, isprime, legendre_symbol, rem, symbols

P = 359
D = -P
x, z, phi = symbols("x z phi")
QUARTICS = (
    (5, 2, -17, -2, 13),
    (-2, 2, -17, 8, -35),
    (-3, 2, -17, 6, -23),
)
I, J = 1081*D**2, -71066*D**3
RESOLVENT = phi**3-3*I*phi+J


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def norm_check():
    a = -90
    f = 4*x**3+x**2-90*x+157
    check(isprime(P) and D % 8 == 1, "Conductor and dyadic splitting")
    check(Poly(f-(x-a)**2*(4*x-1), x, modulus=P).is_zero, "Node")
    check((4*a-1) % P == -2 % P and legendre_symbol(-2, P) == -1, "Nonsplit")
    check(expand(f.subs(x, x+3)) == 4+24*x+37*x**2+4*x**3, "Real component")
    # Divide f(a+7*pi) by pi^2, where pi^2 = -359, and reduce modulo pi.
    check(f.subs(x, a) == -8077*P and diff(f, x).subs(x, a) % P == 0,
          "Valuations at the node")
    reduced = -f.subs(x, a)//P + 7**2*(12*a+1)
    check(reduced % P == 9**2 and (2*9) % P, "Simple Hensel root")
    check((9**2+7**2*(-1-12*a)) % P == 179 and legendre_symbol(179, P) == -1,
          "Norm outside the doubles")


def covariants(row):
    """Fisher (1), (3), (4), with the Hessian obtained by differentiation."""
    a, b, c, d, e = (D*n for n in row)
    i = 12*a*e-3*b*d+c**2
    j = 72*a*c*e-27*a*d**2-27*b**2*e+9*b*c*d-2*c**3
    check((i, j) == (I, J), "Invariants")
    g = sum(D*n*x**(4-k)*z**k for k, n in enumerate(row))
    h = (diff(g, x, z)**2-diff(g, x, 2)*diff(g, z, 2))/3
    big_g = expand((4*phi*g+h)/3)
    big_h = expand(diff(big_g, x, 2)/12+2*(I-phi**2)*z**2/9)
    invariant = big_g.subs({x: 1, z: 0})
    check(invariant == (4*a*phi+3*b**2-8*a*c)/3, "Cubic invariant")
    check(rem(expand(invariant*big_g-big_h**2), RESOLVENT, phi) == 0,
          "Covariant square identity")
    return invariant, big_h


def pairing_form():
    check(16*(4*I**3-J**2) == 27*2**12*P**7, "Discriminant")
    u = 9*x+3*D
    cubic = x**3+D*x**2-360*D**2*x+2512*D**3
    check(expand(u**3-27*I*u-27*J-27**2*cubic) == 0, "Twist equation")
    (a, h), (b, _), (c, _) = map(covariants, QUARTICS)
    m = -8*D*(phi+31*D)**2/9
    check(rem(expand(m**2-a*b*c), RESOLVENT, phi) == 0, "Product of cubic invariants")
    # b*c/m = m/a. Invert the linear polynomial modulo the resolvent.
    modulus = Poly(RESOLVENT, phi, domain="QQ")
    check(modulus.is_irreducible, "Resolvent field")
    inverse = Poly(a, phi, domain="QQ").invert(modulus).as_expr()
    gamma = expand(rem(expand(m*inverse*h), RESOLVENT, phi)).coeff(phi, 2)
    check(expand(9*gamma-4*D*(3*z**2-2*x**2)) == 0, "Pairing form")
    return expand(9*gamma/(4*D))


def value(row, point):
    a, b = point
    return D*sum(n*a**(4-k)*b**k for k, n in enumerate(row))


def local_checks(form):
    real = ((-3, 2), (0, 1), (0, 1))
    dyadic = ((1, 1), (2, 1), (0, 1))
    ramified = ((-15, 7), (9, 5), (-12, 5))
    for j, row in enumerate(QUARTICS):
        check(value(row, real[j]) > 0, "Real solubility")
        check(value(row, dyadic[j]) % 8 == 1, "Dyadic solubility")
        unit, remainder = divmod(value(row, ramified[j]), P**2)
        root = (132, 35, 133)[j]
        check(not remainder and unit == (-167, 148, 457)[j] and
              (unit-root**2) % P == 0 and root % P, "Ramified solubility")

    def gamma(point):
        return int(form.subs({x: point[0], z: point[1]}))

    first = value(QUARTICS[1], (1, 0))
    check(first == 2*P and gamma(real[0]) != 0, "Real symbol")
    check(gamma(dyadic[0]) == 1, "Dyadic symbol")
    for p, point in ((3, (1, 1)), (5, (1, 1)), (7, (0, 1))):
        check(legendre_symbol(value(QUARTICS[0], point), p) == 1 and
              gamma(point) % p and first % p, f"Symbol at {p}")
    check(gamma(ramified[0]) == -303 and legendre_symbol(-303, P) == -1,
          "Hilbert symbol at 359")


def main():
    norm_check()
    form = pairing_form()
    local_checks(form)
    print("Norm witness at 359 and all three quartics verified.")
    print(f"Pairing form up to rational scaling: {form}")
    print("Hilbert symbols at infinity, 2, 3, 5, 7, 359: + + + + + -")


if __name__ == "__main__":
    main()
