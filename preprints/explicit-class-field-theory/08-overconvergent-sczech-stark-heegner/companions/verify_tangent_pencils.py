"""Verify the tangent-pencil identities, two line sections, and sieve exponents.

Run with Python and SymPy. The finite checks use integer or rational arithmetic.
The uniform curve bound and the analytic rank implication are theorem inputs.
"""

from fractions import Fraction
from math import comb, gcd

from sympy import Matrix, Poly, discriminant, expand, isprime, symbols
from sympy.matrices.normalforms import hermite_normal_form


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def plane_cubic(x, y, z, a, b):
    return x**3 + a*x*z**2 + b*z**3 - y**2*z


def dual_sextic(a, b, l, m, n):
    """Compute Delta(l,m,n) on two charts of the dual plane."""
    x = symbols("X")
    line = Matrix([l, m, n])
    charts = (
        (Matrix([m, -l, 0]), Matrix([0, -n, m]), -m),
        (Matrix([-m, l, 0]), Matrix([-n, 0, l]), l),
    )
    forms = []
    for v, w, scale in charts:
        require(v.cross(w) == scale*line, "incorrect line minors")
        # The binary cubic is evaluated at (X,1). Its leading coefficient
        # is generically nonzero. Rescaling the minors costs a sixth power.
        g = plane_cubic(*(x*v + w), a, b)
        delta = expand(discriminant(g, x)/scale**6)
        require(Poly(delta, l, m, n).is_homogeneous, "nonhomogeneous dual")
        require(Poly(delta, l, m, n).total_degree() == 6, "wrong dual degree")
        forms.append(delta)
    require(expand(forms[0] - forms[1]) == 0, "projective charts disagree")
    return forms[0]


def identities():
    a, b, l, m, n, s, t, u, v, x = symbols("a b l m n s t u v X")
    delta = dual_sextic(a, b, l, m, n)
    # Flex tangent z=0. Remove its double factor in the pencil.
    q = expand(delta.subs({l: -t*u, m: t*v, n: s})/t**2)
    g = (u*t*x - s)**2 - v**2*t**2*(x**3 + a*x + b)
    require(expand(discriminant(g, x) - v**2*t**4*q) == 0, "flex chart")
    require(q.subs(t, 0) == -27*v**2*s**4, "flex leading term")
    A, B, C, D, E = Poly(q.subs(t, 1), s).all_coeffs()
    i = 12*A*E - 3*B*D + C**2
    j = 72*A*C*E + 9*B*C*D - 27*A*D**2 - 27*B**2*E - 2*C**3
    num = (a*u**8 + 18*b*u**6*v**2 - 18*a**2*u**4*v**4
           - 54*a*b*u**2*v**6 - (27*a**3 + 243*b**2)*v**8)
    den = u**8 + 18*a*u**4*v**4 + 108*b*u**2*v**6 - 27*a**2*v**8
    require(expand(i + 48*num) == 0, "quartic I")
    j_form = (b*u**12 - 4*a**2*u**10*v**2 - 45*a*b*u**8*v**4
              - 270*b**2*u**6*v**6 + 135*a**2*b*u**4*v**8
              - (108*a**4 + 486*a*b**2)*u**2*v**10
              - (243*a**3*b + 1458*b**3)*v**12)
    require(expand(j + 1728*j_form) == 0, "quartic J")
    require(expand(4*i**3 - j**2 + 110592*(4*a**3 + 27*b**2)*den**3) == 0,
            "quartic invariant discriminant")
    require(expand(4*i**3 - j**2 - 27*discriminant(q.subs(t, 1), s)) == 0,
            "quartic polynomial discriminant")
    # Proportionality would force num=a*den, then b=0 and a=0.
    diff = Poly(num - a*den, u, v)
    require(diff.coeff_monomial(u**6*v**2) == 18*b, "cross-ratio b term")
    require(diff.coeff_monomial(u**4*v**4) == -36*a**2, "cross-ratio a term")

    # Nonflex tangent x=0 on y^2=x^3-x. Its factor is simple.
    example = delta.subs({a: -1, b: 0})
    r = expand(example.subs({l: s, m: t*v, n: -t*u})/t)
    require(r.subs(t, 0) == -4*u*s**5, "nonflex leading term")
    h = 27*u**8 - 270*u**4*v**4 - v**8
    require(expand(discriminant(r.subs(t, 1), s) + 16384*v**4*h**3) == 0,
            "quintic discriminant")
    print("Dual sextic, quartic invariants, cross-ratio and quintic verified.")
    return example, (l, m, n)


def residue_degree(f, prime):
    require(isprime(prime) and f.discriminant() % prime != 0, "bad reduction")
    roots = sum(f.eval(i) % prime == 0 for i in range(prime))
    return {0: 3, 1: 2, 3: 1}[roots]


def reduction_order(prime, degree):
    size = 1 + sum((y*y - x**3 + x) % prime == 0
                   for x in range(prime) for y in range(prime))
    trace = prime + 1 - size
    prev, term = 2, trace
    for _ in range(1, degree):
        prev, term = term, trace*term - prime*prev
    return prime**degree + 1 - term


def examples(delta, coords):
    x = symbols("X")
    # The tangent equations follow by restricting the cubic to x=0 and z=0.
    y, z = symbols("y z")
    require(plane_cubic(0, y, z, -1, 0) == -y*y*z, "contact at T")
    require(plane_cubic(x, y, 0, -1, 0) == x**3, "contact at O")
    cases = (
        ("nonflex", (1, 1, -2), (1, -1, 0), (0, 2, 1),
         (1, -1, 3, -4), 5, (331,), 1, (19, 3, 6860)),
        ("flex", (-5, 5, 2), (1, 1, 0), (0, -2, 5),
         (1, -5, -5, -20), 13, (31, 37), 5, (43, 1, 44)),
    )
    for name, line, left, right, coefficients, prime, factors, t, other in cases:
        v, w = Matrix(left), Matrix(right)
        require(w.cross(v) == Matrix(line) and gcd(*line) == 1, "primitive basis")
        f = Poly(plane_cubic(*(x*v + w), -1, 0), x)
        require(tuple(f.all_coeffs()) == coefficients, f"{name} polynomial")
        require(residue_degree(f, prime) == 3, f"{name} irreducibility")
        disc = int(f.discriminant())
        require(delta.subs(dict(zip(coords, line))) == disc, f"{name} dual")
        d = -1
        require(len(factors) == len(set(factors)), "repeated prime")
        for p in factors:
            require(isprime(p), "nonprime factor")
            d *= p
        require(d % 8 == 5 and gcd(t, d) == 1 and disc == t*t*d,
                f"{name} discriminant and quadratic character at two")
        if t != 1:
            # Eisenstein forces total ramification at t. Since t>3, its
            # field discriminant exponent is two, so the order is maximal.
            require(isprime(t) and t > 3 and coefficients[0] == 1
                    and all(c % t == 0 for c in coefficients[1:])
                    and coefficients[-1] % (t*t) != 0, "Eisenstein at t")
        # The rational points of order two already give a subgroup of
        # size four. Two good reductions exclude any additional torsion.
        # Each residue characteristic is prime to the OTHER reduction
        # order, so prime-to-characteristic injectivity suffices.
        require(gcd(3, other[2]) == gcd(other[0], 16) == 1, "cross-primality")
        bound = 0
        for p, degree, size in ((3, 2, 16), other):
            require(residue_degree(f, p) == degree, f"{name} residue degree at {p}")
            require(reduction_order(p, degree) == size, f"{name} count at {p}")
            bound = gcd(bound, size)
        require(bound == 4, f"{name} torsion bound")
        print(f"{name}: {f.as_expr()}, disc(F)={disc}, D_K={d}, torsion size={bound}")


def complementary_minors():
    """Test the gcd identity independently via the column lattice.

    The primitive test equation 6s^4 = (s')^3 t' is chosen for its
    parametrization. The minor identity is purely linear algebra and
    needs no smoothness. The point count on smooth quartics is separate.
    """
    for m in (4, 5):
        monomials = [(a, b, m-a-b-d, d) for a in range(m+1)
                     for b in range(m-a+1) for d in range(m-a-b+1)]
        basis = [i for i, (a, _, _, _) in enumerate(monomials) if a < 4]
        nodes = [(i+1, j) for j in range(m+1)
                 for i in range(sum(monomials[k][1] == j for k in basis))]
        evaluation = Matrix([[x**a * y**b * (6*x**4)**d
                              for a, b, c, d in monomials] for x, y in nodes])
        minor = abs(evaluation[:, basis].det(method="domain-ge"))
        require(minor > 0, "nonzero evaluation minor")
        # A nonzero maximal minor is a multiple of the column index.
        # Supplying this multiple allows modular HNF without coefficient growth.
        hnf = hermite_normal_form(evaluation, D=int(minor))
        require(hnf.shape == (len(basis), len(basis)), "full rank of evaluations")
        index = abs(hnf.det())
        require(index > 1 and minor == index * 6**comb(m-1, 3),
                "leading coefficient in complementary minor")
        print(f"degree {m} evaluations: basis minor / gcd = {minor // index}")


def exponents():
    # The large-square loss is measured in powers of Y, with B=Y^b.
    # In the quartic case b=7/2 is the endpoint before logarithmic savings.
    for n, b, class_cost, classes, loss, target in (
        (5, Fraction(5), Fraction(4), Fraction(17, 2),
         Fraction(143, 16), Fraction(11, 30)),
        (4, Fraction(7, 2), 8*Fraction(28, 100), Fraction(131, 25),
         Fraction(473, 80), Fraction(8, 21)),
    ):
        r = 6 - n
        main = 2*b - 1
        twist = n*b + r - 2*main
        amplified = twist + r
        require(amplified <= 9, "range of the coset estimate")
        require(max(amplified, class_cost + n) - Fraction(r, 2) == classes,
                "ideal amplification")
        degree = 2**(n - 2)
        packing = Fraction(1, n*degree)
        actual = ((b + r)/degree - r*(n-1)*packing + classes*(1-packing))
        require(actual == loss < main, "weighted projective curve and packing")
        require((2 + 1/b)/6 == target, "field count exponent")
        print(f"degree {n}: classes {classes}, loss {loss} < {main}, "
              f"field exponent {target}" + (" with log power -7" if n == 4 else ""))

    # Off-line collision estimates in powers of B.
    require(9*25 < 6*7**2, "3/sqrt(6) < 2 - 3/5")
    eta = Fraction(2, 7)
    auxiliary = Fraction(3, 4)*(1 - (Fraction(2, 3) + Fraction(1, 6))*eta)
    require(auxiliary == Fraction(4, 7), "quartic determinant")
    require(Fraction(3, 2) + Fraction(1, 10) + 2*eta < 2 + eta,
            "same-pencil collisions")
    require(1 < auxiliary + Fraction(1, 2) < 2*auxiliary == 2 - 3*eta,
            "quartic off-line collision threshold")
    # The bound w^2 log^12 B is critical. Use Y=B^(2/7) log^(-7) B.
    slope = 3 - 2*Fraction(5, 8)
    require(12 - 7*slope == -Fraction(1, 4), "logarithmic collision margin")
    # Change of ordering from cubic to quadratic discriminant.
    for power, log_power, expected in (
        (Fraction(7, 32), 0, (Fraction(1), Fraction(5, 32))),
        (Fraction(49, 16), -7, (Fraction(0), Fraction(147, 16))),
    ):
        y = eta*power + log_power
        require((4*power + 2*y, power-y) == expected, "quadratic ordering")
    for m in (4, 5, 11, 31):
        size = comb(m + 3, 3) - comb(m - 1, 3)
        basis = [(a, b, c, m-a-b-c) for a in range(4)
                 for b in range(m-a+1) for c in range(m-a-b+1)]
        require(len(basis) == size == 2*m**2 + 2, "quartic Hilbert function")
        short = sum(b + d for a, b, c, d in basis)
        require(3*short == 2*sum(m-a for a, b, c, d in basis),
                "weight of short coordinates")
    print("Sextic and quartic collision margins verified.")


if __name__ == "__main__":
    examples(*identities())
    complementary_minors()
    exponents()
