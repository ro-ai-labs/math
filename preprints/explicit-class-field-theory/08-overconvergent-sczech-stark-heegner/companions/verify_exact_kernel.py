"""Local certificates for exact capitulation on 49379b2.

The computations are over Z or finite prime fields. The identification of
the four classes uses Fisher's tables and the arithmetic results in Paper 08.
"""

from sympy import Poly, diff, hessian, isprime, lambdify, symbols


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# T. Fisher, sha3eqns.40000-49999, entry 49379 b 2, in file order.
COEFFICIENTS = (
    (1, 5, 1, -7, 5, -8, 5, 21, -22, 18),
    (1, 5, 9, -6, -9, -1, -19, -12, 28, -14),
    (2, 1, 89, -2, 3, -4, -6, -29, 67, 4),
    (1, 5, 9, -3, -14, 7, -1, -21, 4, 24),
)

# q, affine flex, first two partial derivatives, leading coefficient
# and constant term divided by q for the integral tangent lift, modulo q.
CASES = (
    (7, 3, 3, 4, 4, 2, 1),
    (127, 30, 91, 92, 31, 63, 117),
    (109, 6, 52, 30, 106, 91, 14),
    (31, 2, 11, 15, 2, 10, 29),
)

x, y, z, t = symbols("x y z t")
VARIABLES = (x, y, z)
MONOMIALS = (x**3, y**3, z**3, x*x*y, x*x*z, y*y*x, y*y*z, z*z*x, z*z*y, x*y*z)


def check_curve():
    d = -67
    X = x - 22
    rhs = X**3 - d*X**2 - 10*d*d*X - (79*d**3 + 1)//4
    require(rhs.expand() == x**3 + x**2 - 46386*x + 6949429, "twisted model")
    # 3-division polynomial on y^2 + y = x^3 - x^2 - 10x - 20.
    b2, b4, b6 = -4, -20, -79
    b8 = (b2*b6 - b4**2)//4
    polynomial = 3*x**4 + b2*x**3 + 3*b4*x**2 + 3*b6*x + b8
    require(polynomial == 3*x**4 - 4*x**3 - 60*x**2 - 237*x - 21,
            "division polynomial")
    require(Poly(polynomial, x, modulus=2).is_irreducible, "Galois hypothesis")


def jacobian_rows(cubic):
    """Degree-four part of the ideal of the three partial derivatives."""
    quartics = [(i, j, 4-i-j) for i in range(5) for j in range(5-i)]
    rows = []
    for var in VARIABLES:
        for term in (x*x, x*y, x*z, y*y, y*z, z*z):
            coeffs = Poly(term * diff(cubic, var), *VARIABLES).as_dict()
            rows.append([int(coeffs.get(m, 0)) for m in quartics])
    return rows


def rank_mod(rows, q):
    """Row reduction over the prime field."""
    basis = {}
    for row in rows:
        vector = [a % q for a in row]
        for i in range(len(vector)):
            a = vector[i]
            if not a:
                continue
            if i not in basis:
                inv = pow(a, -1, q)
                basis[i] = [(b * inv) % q for b in vector]
                break
            vector = [(b - a*c) % q for b, c in zip(vector, basis[i])]
    return len(basis)


def projective_plane(q):
    for u in range(q):
        for v in range(q):
            yield (u, v, 1)
        yield (u, 1, 0)
    yield (1, 0, 0)


def check_local_certificates():
    forms = [sum(a*b for a, b in zip(row, MONOMIALS)) for row in COEFFICIENTS]
    tests = []
    for cubic in forms:
        det = hessian(cubic, VARIABLES).det().expand()
        tests.append((jacobian_rows(cubic), lambdify(VARIABLES, cubic, modules="math"),
                      lambdify(VARIABLES, det, modules="math")))
    for i, (q, u, v, a, b, leading, constant) in enumerate(CASES):
        require(isprime(q) and q % 3 == 1 and q not in (11, 67), f"bad prime {q}")
        counts = []
        for j, (rows, form, det) in enumerate(tests):
            # Every quartic monomial is in the Jacobian ideal, so there is
            # no singular geometric point, including over extension fields.
            require(rank_mod(rows, q) == 15, f"smoothness of G{j+1} at {q}")
            flexes = {P for P in projective_plane(q) if form(*P) % q == det(*P) % q == 0}
            counts.append(len(flexes))
            require(len(flexes) == (3 if i == j else 0), f"flex count of G{j+1} at {q}")
            if i == j:
                require((u, v, 1) in flexes, f"specified flex at {q}")
        cubic = forms[i]
        grad = [int(diff(cubic, w).subs({x: u, y: v, z: 1})) % q for w in (x, y)]
        require(grad == [a, b], f"tangent at {q}")
        section = Poly(cubic.subs({x: u+b*t, y: v-a*t, z: 1}), t)
        require(section.degree() == 3, f"section degree at {q}")
        c3, c2, c1, c0 = map(int, section.all_coeffs())
        require(c3 % q == leading != 0 and c1 % q == c2 % q == 0,
                f"leading or middle terms at {q}")
        require(c0 % q == 0 and (c0//q) % q == constant != 0, f"constant term at {q}")
        print(f"q={q:3d}  flex counts {counts}  Eisenstein section on G{i+1}")


if __name__ == "__main__":
    check_curve()
    check_local_certificates()
