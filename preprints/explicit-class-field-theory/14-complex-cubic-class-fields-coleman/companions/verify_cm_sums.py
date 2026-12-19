#!/usr/bin/env python3
"""Verify finite examples of primitive sums of singular moduli.

Tested with python-flint 0.9.0. Run python3 -BO verify_cm_sums.py.

The class polynomials come from FLINT and are independently reconstructed
from the complete list of reduced forms, using Acb enclosures and the CM
integrality theorem. All subsequent polynomial identities, factorizations
and degrees are exact. No values from a class field table are needed.
As an optional separate PARI/GP cross-check, for each listed D compare
quadclassunit(D)[2] and polclass(D) with the printed group and polynomial.
"""

from math import gcd, isqrt

from flint import acb, acb_poly, arb, ctx, fmpz_mat, fmpz_poly

X = fmpz_poly([0, 1])


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def reduced_forms(d):
    """Primitive positive forms, with b >= 0 on the two reduction boundaries."""
    for a in range(1, isqrt((-d)//3) + 1):
        for b in range(-a, a+1):
            c, rem = divmod(b*b-d, 4*a)
            if rem or c < a or gcd(a, b, c) != 1:
                continue
            if b < 0 and (abs(b) == a or a == c):
                continue
            yield a, b, c


def class_polynomial(d, h):
    fundamental = -11 if d == -275 else d
    rad = fundamental if fundamental % 4 == 1 else fundamental//4
    require(fundamental == (rad if rad % 4 == 1 else 4*rad), ("discriminant", d))
    require(d == fundamental*(25 if d == -275 else 1), ("conductor", d))
    require(all(rad % (i*i) for i in range(2, isqrt(-rad)+1)), ("squarefree", d))
    forms = list(reduced_forms(d))
    require(len(forms) == h and forms[0][0] == 1, ("class number", d, forms))
    if h == 4:
        # Distinct reduced inverse classes exclude C2 x C2.
        require(any(b and (a, -b, c) in forms for a, b, c in forms), ("C4", d))
    roots = [(acb(-b, arb(-d).sqrt()) / (2*a)).modular_j() for a, b, _ in forms]
    balls = acb_poly.from_roots(roots)
    H = fmpz_poly.hilbert_class_poly(d)
    require(H.degree() == h and H[h] == 1, ("degree", d))
    for k in range(h+1):
        require(balls[k].real.unique_fmpz() == H[k] and
                balls[k].imag.unique_fmpz() == 0, ("coefficient enclosure", d, k))
    require(H.factor() == (1, [(H, 1)]), ("irreducibility", d))
    print(f"D={d:4d}   class group C{h}   H_D = {H}")
    return H, roots[0]


def common_quadratic(H):
    """Certify sqrt(17) = +/- (2*x^2+A*x+r)/(u*x+v) at every root x."""
    D, C, B, A, _ = H
    # The rational root of the cubic resolvent supplies a candidate r.
    resolvent = X**3 - B*X**2 + (A*C-4*D)*X + (4*B*D-A*A*D-C*C)
    roots = resolvent.roots()
    require(len(roots) == 1, "resolvent")
    r = roots[0][0]
    u = isqrt((A*A-4*B+4*r)//17)
    v = (A*r-2*C)//(17*u)
    numerator, denominator = 2*X**2 + A*X + r, u*X + v
    require(numerator**2 - 17*denominator**2 == 4*H, "quadratic identity")
    require(H.gcd(denominator) == 1, "quadratic denominator")
    print(f"  sqrt(17) certificate (r,u,v) = ({r}, {u}, {v})")


def power_matrix(H, exponent, coeff):
    """Multiplication by coeff*x^exponent in Z[x]/H on the power basis."""
    n = H.degree()
    A = fmpz_mat(n, n)
    for i in range(n):
        if i:
            A[i, i-1] = 1
        A[i, n-1] = -H[i]
    require(A.charpoly() == H, "companion matrix")
    return coeff * (A**exponent)


def tensor_sum(A, B):
    """A tensor I + I tensor B evaluates all pairs of conjugates."""
    m, n = A.nrows(), B.nrows()
    M = fmpz_mat(m*n, m*n)
    for i in range(m):
        for j in range(n):
            for k in range(m):
                M[i*n+j, k*n+j] = A[i, k]
            for k in range(n):
                M[i*n+j, i*n+k] += B[j, k]
    return M


def verify_degrees(name, terms, expected):
    M = fmpz_mat(1, 1)
    for term in terms:
        M = tensor_sum(M, power_matrix(*term))
    P = M.charpoly()
    require(P.gcd(P.derivative()) == 1, ("colliding conjugate sums", name))
    unit, factors = P.factor()
    check = fmpz_poly([1])
    for F, mult in factors:
        require(mult == 1 and F[F.degree()] == 1, ("factor", name))
        check *= F
    degrees = sorted(F.degree() for F, _ in factors)
    require(unit == 1 and check == P and degrees == expected, ("degree", name, degrees))
    print(f"{name}   irreducible degrees {degrees}")


def main():
    ctx.prec = 384
    data = {d: class_polynomial(d, h) for d, h in
            [(-68, 4), (-136, 4), (-23, 3), (-31, 3), (-59, 3), (-15, 2), (-20, 2),
             (-55, 4), (-275, 4)]}
    H = {d: pair[0] for d, pair in data.items()}
    for d in (-68, -136):
        common_quadratic(H[d])

    # The common subfield bounds every quartic pair compositum by 8.
    # Both irreducible factors attain that degree for every choice of roots.
    verify_degrees("x[-68]+x[-136]", [(H[-68], 1, 1), (H[-136], 1, 1)], [8, 8])
    S = [(H[-68], 1, 2), (H[-136], 2, -3)]
    verify_degrees("S = 2*x[-68]-3*x[-136]^2", S, [8, 8])

    # Degree 27 forces joint linear disjointness of the three cubic fields.
    verify_degrees("2*x[-23]-3*x[-31]^2+5*x[-59]^3",
                   [(H[-23], 1, 2), (H[-31], 2, -3), (H[-59], 3, 5)], [27])

    # For principal forms write 2*x[d] = trace[d] + b[d]*sqrt(5).
    # The discriminant certifies the magnitude. Acb selects the sign.
    trace, b = {}, {}
    for d, sign in [(-15, -1), (-20, 1)]:
        trace[d] = -H[d][1]
        b[d] = sign*isqrt(H[d].discriminant()//5)
        require(5*b[d]**2 == H[d].discriminant(), ("quadratic formula", d))
        require(sign*(2*data[d][1].real - trace[d]) > 0, ("principal root", d))
    a, c = b[-20], -b[-15]
    g = gcd(a, c)
    a, c = a//g, c//g
    value, rem = divmod(a*trace[-15] + c*trace[-20], 2)
    require(a*b[-15]+c*b[-20] == 0 and rem == 0, "elementary cancellation")
    print(f"Principal roots   {a}*x[-15]+{c}*x[-20] = {value}")
    # Appending x[-15] gives degree 16, proving sqrt(5) was absent.
    # Appending the cancelling combination instead gives S + value, degree 8.
    verify_degrees("S+x[-15]", S + [(H[-15], 1, 1)], [16, 16])
    print("All checks passed. The four-root compositum has degree 16 "
          "and the sum with the cancelling pair has degree 8.")


if __name__ == "__main__":
    main()
