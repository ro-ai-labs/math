"""Paper 06. Exact cancellation on the Eisenstein torus of level 3 - 2*omega.

This check uses SymPy only. It checks the flag expansion and Fourier arguments
for the small triangles, then the torsion identity in a degree-six algebra.
It uses no floating point approximations, division-point choices or L-values.
"""
from sympy import Matrix, Poly, QQ, cancel, expand, eye, invert, rem, symbols

w, eps, u, v, h = symbols("w eps u v h")
q = -2-w  # conjugate of -1 + omega
r = 16


def eisenstein(poly):
    return expand(rem(expand(poly), w*w+w+1, w))


def check_planes():
    # Reduction modulo (3-2w). The test with the two relevant columns and
    # the torsion vector also excludes dependent pairs of columns mod 19.
    assert (11**2+11+1) % 19 == (3-2*11) % 19 == 0
    C = Matrix([[0, 0, 1], [1, 0, 2+11], [0, 1, -2*11]])
    I = eye(3)
    U = C + 10*I
    p = Matrix([1, 0, r])
    assert (C*p-r*p) % 19 == (11*U*p-p) % 19 == 0*p
    assert (11**2*r**3) % 19 == 1
    for A, B in ((C, U), (C**3, U)):
        for M in (A, B):
            flags = [I, M, A*B]
            for j, F in enumerate(flags):
                for col in (F[:, 1], flags[(j+1) % 3][:, 0]):
                    assert Matrix.hstack(F[:, 0], col, p).det() % 19


def check_laurent_table():
    # V has the columns v, C v, C² v for the conjugate companion matrix C.
    C = Matrix([[0, 0, 1], [1, 0, 1-w], [0, 1, 2+2*w]])
    V = eye(3) + eps*C + eps**2*C**2
    numerator = eisenstein(q*V.det())

    def check(m, expected, order):
        # The difference of the two flags is q*det(V)/(Y_eps H_eps J_eps).
        X, Y, Z = m
        x, y, z = Matrix([m])*V
        H, J = q*X+Y, q*Y+Z
        H1, J1 = q*x+y, q*y+z
        den = eisenstein(y*H1*J1)
        assert not any(den.coeff(eps, j) for j in range(order))
        lead = den.coeff(eps, order)
        assert lead != 0
        # Coefficients of eps^order times the flag, scaled by lead^(j+1).
        coeff = []
        for j in range(order+1):
            t = numerator.coeff(eps, j)*lead**j
            for k in range(1, j+1):
                t -= den.coeff(eps, order+k)*lead**(k-1)*coeff[j-k]
            coeff.append(eisenstein(t))
        # Remove the two full first-column terms, each zero on its own poles.
        value = expected
        if eisenstein(X*Y*J) != 0:
            value += 1/(X*Y*J)
        if eisenstein(X*H*J) != 0:
            value -= 1/(X*H*J)
        n, d = cancel(value).as_numer_denom()
        assert eisenstein(d) != 0 and eisenstein(d*coeff[-1]-n*lead**(order+1)) == 0

    # Planes X=0, Y=0, H=0, J=0, with their intersections omitted.
    check((0, u, v-q*u), q/(u**2*v), 0)
    check((u, 0, v), -2/v**3-w/(u*v**2), 1)
    check((u, -q*u, v+q*q*u), 2/v**3+w/(u*v**2), 1)
    check((u, v-q*u, -q*(v-q*u)), -q/(u**2*v), 1)
    # At the four lines the residual kernel is the coefficient times u^(-3).
    check((0, 0, u), 3/u**3, 2)
    check((u, 0, 0), (-3-2*w)/u**3, 3)
    check((u, -q*u, q*q*u), (-4+2*w)/u**3, 3)
    check((0, u, -q*u), (1+2*w)/u**3, 2)


def check_fourier_arguments():
    # In the (u,v) coordinates above, dual arguments are computed with bar q.
    assert (-10*r) % 19 == 11 and (1+10**2*r) % 19 == 5 == (11*r) % 19
    a, b, c, d, e, f = symbols("a b c d e f")  # S_1,S_2,S_3 at z and rz
    # S_k(w z) = w^(-k) S_k(z). The two pure-cube corrections cancel.
    full = (a-w**2*d)*w**2*a*d
    planes = q*w*b*d + (2*f-w*a*e) + (-2*f+w*w**2*d*e) - q*w*e*w**2*a + c
    lines = 3*f + (-3-2*w)*c + (-4+2*w)*f + (1+2*w)*c
    assert eisenstein(full+planes+lines-tile(a, b, c, d, e, f, w, 1)) == 0


def tile(a, b, c, d, e, f, omega, scale):
    return (scale*(a-omega**2*d)*omega**2*a*d - c + (-1+2*omega)*f
            + (1-omega)*b*d + 2*e*a + e*d)


def check_torsion_sum():
    # Scale the lattice so wp(z)=1. Let y=wp'(z)/2, h=y². The coordinates
    # X=wp and Y=wp'/(2y) satisfy hY²=X³+h−1, and k denotes completed zeta/y.
    g = 4096*h**6-27648*h**5+124416*h**4-248832*h**3+233280*h**2-104976*h+19683
    s0 = 3/(2*h)
    D0 = h*s0**2-2
    E0 = -1+s0*(1-D0)
    t0 = (E0-1)/(D0-1)
    X3 = h*t0**2-1-D0
    Y3 = -1+t0*(1-X3)
    # 3z=2*w*z implies Y3=E0 and X3=w*D0.
    assert cancel(Y3-E0+g/(216*h**2*(4*h-3)**3)) == 0

    def reduce(poly):
        n, d = cancel(poly).as_numer_denom()
        return rem(n*invert(d, g, h), g, h, domain=QQ)

    omega = reduce(X3/D0)
    assert reduce(omega**2+omega+1) == 0
    omega2 = -1-omega
    k = reduce(((omega2-1)*s0-t0)/(3-2*omega2))
    X = Y = 1
    values = []
    for j in range(4):
        assert reduce(h*Y**2-X**3-h+1) == 0
        values.append((-k, reduce((X-h*k**2)/2), reduce((-h*k**3+3*X*k+2*Y)/6)))
        if j == 3:
            break
        # rz=-2*w*z. Apply duplication, the CM action and negation.
        s = reduce(3*X**2/(2*h*Y))
        D = reduce(h*s**2-2*X)
        E = reduce(-Y+s*(X-D))
        X, Y, k = reduce(omega*D), -E, reduce(-omega2*(2*k+s))
    assert reduce(X-omega) == Y-1 == reduce(k+omega2*values[0][0]) == 0
    # The three reduced values are T(r^j z)/y.
    terms = [reduce(tile(*values[j], *values[j+1], omega, h)) for j in range(3)]
    assert sum(terms) == 0
    assert all(invert(t, g, h) != 0 for t in terms)
    # l=4*h/9 in the manuscript. Compare the entire table, including sign.
    rows = []
    for t in terms:
        p = Poly(19**3*t.subs(h, 9*h/4), h)
        assert p.degree() == 5 and p.domain.is_ZZ
        rows.append([int(a) for a in reversed(p.all_coeffs())])
    assert rows == [
        [-23722, 222406, -817494, 1213740, -635220, 245016],
        [22196, -236790, 909378, -1356456, 711342, -274410],
        [1526, 14384, -91884, 142716, -76122, 29394],
    ]
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The exact verification requires assertions")
    check_planes()
    check_laurent_table()
    check_fourier_arguments()
    check_torsion_sum()
    print("Paper 06: nonresonance, Laurent table, Fourier reduction and exact zero verified.")
