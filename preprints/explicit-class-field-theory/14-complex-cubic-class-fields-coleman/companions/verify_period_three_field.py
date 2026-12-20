"""Exact field certificate for the period-three roots.

Run with python3 -BO verify_period_three_field.py and python-flint 0.9.0.
No numerical root enclosures or gamma products are used in this file.
"""

import json
from math import gcd, prod
from pathlib import Path

from flint import (
    fmpq_mat, fmpz, fmpz_mat, fmpz_mod_poly_ctx, fmpz_poly as fp,
    fq_default_poly_ctx, nmod_poly,
)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def read_data():
    data = json.loads(Path(__file__).with_name("period_three_field.json").read_text())
    require([len(v) for v in data] == [37, 36, 36], "polynomial lengths")
    require(all(len(c) == 3 and all(type(t) is int for t in c)
                for v in data for c in v), "integer triples")
    require(data[0][-2:] == [[-10, -1, 9], [1, 0, 0]], "leading coefficients")
    return data


p, a, b = read_data()


def trans(poly):
    return tuple(fp(list(col)) for col in zip(*poly))


# P is monic in T. Triples of polynomials represent 1,beta,beta^2 coordinates.
P, A, B = map(trans, (p, a, b))
D = tuple(f.derivative() for f in P)
X = (fp([0, 1]), fp(), fp())
ZERO = (fp(), fp(), fp())
ONE = (fp([1]), fp(), fp())
BASIS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def add(x, y):
    return tuple(u + v for u, v in zip(x, y))


def sub(x, y):
    return tuple(u - v for u, v in zip(x, y))


def raw(x, y):
    # Multiplication modulo beta^3 - beta - 1, before reduction in T.
    u, v, w = x
    r, s, t = y
    h = v*t + w*s
    return (u*r + h, v*r + u*s + h + w*t, w*r + u*t + v*s + w*t)


def rem(value):
    x, y, z = value
    for i in range(max(x.degree(), y.degree(), z.degree()), 35, -1):
        u, v, w = raw(P, (x[i], y[i], z[i]))
        x -= u.left_shift(i-36)
        y -= v.left_shift(i-36)
        z -= w.left_shift(i-36)
    return x, y, z


def mul(x, y):
    return rem(raw(x, y))


def mat(vec):
    # Multiplication on the integral order in the basis beta^i T^j, rows as images.
    rows = []
    for _ in range(36):
        for basis in BASIS:
            cols = raw(vec, basis)
            rows.append([poly[j] for j in range(36) for poly in cols])
        vec = mul(vec, X)
    return fmpz_mat(rows)


def polynomial_identities():
    require(mul(B, B) == raw(mul(mul(D, D), sub(mul(X, X), raw(ONE, (4, 0, 0)))),
                             (-4, 1, 1)), "B^2 = (lambda-1)(T^2-4)D^2")
    value = den = ONE
    for k in range(35, -1, -1):
        den = mul(den, D)
        value = add(mul(value, A), raw(den, p[k]))
    require(value == ZERO, "D^36 P(A/D) = 0")
    print("PASS both exact polynomial identities")


def norm(x, y, z):
    return (x*((x+z)**2 - y*(y+z)) - z*(y*(x+z)-z*(y+z))
            + y*(y*y-z*(x+z)))


def real_roots():
    # A norm has the sign of the only real embedding. Test P(m/2000)
    # after multiplication by 2000^36 at 37 rational endpoints.
    cuts = [-4000, -3957, -3906, -3885, -3775, -3667, -3609, -3504, -3420,
            -2929, -2067, -1638, -1607, -1523, -1420, -1371, -1343, -1090,
            -693, -425, -265, -216, 543, 1324, 1450, 1718, 2086, 2570,
            3099, 3365, 3397, 3417, 3478, 3538, 3650, 3804, 4000]
    require(len(cuts) == len(set(cuts)) == 37 and cuts == sorted(cuts), "cuts")
    for j, m in enumerate(cuts):
        coords = [sum(v*m**i*2000**(36-i) for i, v in enumerate(col)) for col in zip(*p)]
        require((-1)**j*norm(*coords) > 0, ("sign", m))
    print("PASS 36 disjoint real-root intervals in (-2,2)")


def reduction(poly, beta, modulus):
    return nmod_poly([(x+y*beta+z*beta**2) % modulus for x, y, z in poly], modulus)


def frobenius():
    require((6**3-6-1) % 11 == 0, "chosen prime of degree one")
    f = reduction(p, 6, 11)
    require(f.factor()[1] == [(f, 1)] and f.degree() == 36, "irreducible at (11,beta-6)")
    x = nmod_poly([0, 1], 11)
    y = x
    for _ in range(25):
        y = y.pow_mod(11, f)
    require(f.gcd(f.derivative()).degree() == 0, "unramified at eleven")
    require((reduction(a, 6, 11)-f.derivative()*y) % f == 0, "tau = Frob^25")
    require((13*25) % 36 == 1, "inverse modulo 36")
    # Positive generator of this prime and its two residues.
    require(norm(-4, 2, 1) == 11 and (-4+2*6+36) % 11 == 0, "generator")
    require((-4 + 2*6 + 36) % 19 == 6 and (-4 + 2*26 + 26**2) % 109 == 70,
            "residues at q and r")
    require(70*pow(26, -1, 109) % 109 == 53 and
            53*pow(6, -13, 109) % 109 in {1, 45, 45**2 % 109}, "Frob label")
    require(pow(26, -9, 109) == 45 and pow(45, 3, 109) == 1, "lambda")
    require(len({pow(6, i, 19) for i in range(18)}) == 9, "positive units at q")
    require(len({pow(26, i, 109) for i in range(108)}) == 27, "positive units at r")
    require(len({pow(6, i, 109) for i in range(108)}) == 108, "ray generator")
    print("PASS irreducibility, cyclicity and Frobenius exponent 13 at (11,beta-6)")


def other_primes():
    for m, h, z in ((19, 6, 16), (109, 26, 21)):
        f = nmod_poly([z, h, 1], m)
        require(f*nmod_poly([-h, 1], m) == nmod_poly([-1, -1, 0, 1], m)
                and f.factor()[1] == [(f, 1)], ("prime splitting", m))
        # Pass the same quadratic modulus via flint's arbitrary precision context.
        R = fq_default_poly_ctx(modulus=fmpz_mod_poly_ctx(m)([z, h, 1]))
        beta = R.base_field().gen()
        g = R([x+y*beta+w*beta**2 for x, y, w in p])
        require(g.degree() == 36 and g.gcd(g.derivative()).degree() == 0,
                ("separable at degree-two prime", m))
    print("PASS unramified at degree-two primes over 19 and 109")


def discriminants():
    deriv = mat(D)
    d1 = abs(int(deriv.det()))
    require(d1 != 0, "norm of relative polynomial discriminant")
    image = deriv.solve(mat(A))
    poly = (fmpq_mat(mat(X)) + image).charpoly()
    f = fp([int(x) for x in poly])
    require(f == poly and f.degree() == 108, "integral characteristic polynomial")
    d2 = abs(int(f.resultant(f.derivative())))
    require(d2 != 0, "primitive element")
    factors = {19: 142, 109: 35, 1151: 4, 2351: 2, 3313: 2, 11593: 2, 182561: 2}
    require(all(fmpz(r).is_prime() for r in factors), "prime factors")
    require(gcd(d1, d2) == prod(r**e for r, e in factors.items()), "discriminant gcd")
    print("PASS gcd of discriminants", factors)


def smoothing():
    # b has norm p, beta reduces to t, Artin coordinates are (s,6^j).
    for coeff, p0, t, s, j in [
        ((1, -1, 1), 7, 5, -1, 4),
        ((0, -1, 2), 11, 6, 1, 13),
        ((2, -1, 1), 23, 10, -1, 5),
    ]:
        l, m, n = coeff

        def value(u):
            return l+m*u+n*u*u

        require(norm(*coeff) == p0 and value(t) % p0 == (t**3-t-1) % p0 == 0,
                ("prime", p0))
        require(pow(t, (p0-1)//2, p0) == p0-1, ("sign", p0))
        i, = [h for h in range(9) if (s*6**h-value(6)) % 19 == 0]
        r = s*value(26)*pow(26, -i, 109) % 109
        require(r*pow(6, -j, 109) % 109 in {1, 45, 45**2 % 109}, ("Artin", p0))
    require(gcd(11**36-1, 23+11**17) == gcd(122, 8) == 2, "exponent ideals")
    require((-31*pow(89, -1, 109)) % 109 == 7 == pow(26, 16, 109), "pure class")
    require(pow(19*89, -1, 109) == 37 == -65*26**15 % 109 and
            pow(3, -1, 19) == 13 and -37*pow(26, -1, 109) % 109 == 24*45**2 % 109,
            "mixed class")
    print("PASS identity classes, signs and smoothing ideals")


def main():
    smoothing()
    polynomial_identities()
    real_roots()
    frobenius()
    other_primes()
    discriminants()


if __name__ == "__main__":
    main()
