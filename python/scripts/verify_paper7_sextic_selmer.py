"""Verify the finite calculations in Paper 07's full 2-descent at 431.

The curve is y^2 + xy = x^3 - 1. Its two-division field J is the splitting
field of t^3 - t - 8. We use the first two factors in the Kummer map for
e_i = (t_i^2 - 1)/4, with i = 0, 1, 2. At 2 we use all six places. At
431 one necessary local condition suffices.

The class group argument, the Selmer interpretation of the local images
and the local dimension formula are manuscript inputs. All computations
here use only integers and rational numbers, including the dyadic tests.
"""

from fractions import Fraction
from itertools import permutations
from math import isqrt


P = 431
ROOTS = (32248, 48845, 49979)
PRECISION = 16


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def cubic(t):
    return t**3 - t - 8


def cubic_norm(a, b=0, c=0):
    """Norm of a + b*t + c*t^2 by the determinant of multiplication."""
    x, y, z = (a, b, c), (8*c, a+c, b), (8*b, b+8*c, a+c)
    return (x[0]*(y[1]*z[2] - y[2]*z[1])
            - x[1]*(y[0]*z[2] - y[2]*z[0])
            + x[2]*(y[0]*z[1] - y[1]*z[0]))


def check_fields():
    """Check discriminants, small primes, class number and S-unit norms."""
    check(all(P % n for n in range(2, isqrt(P)+1)), "Primality of 431")
    check(4 - 27*8**2 == -4*P, "Polynomial discriminant")
    # The basis (1,t,u), u=(t^2-t)/2, has index two over the power basis.
    # Both multiplication identities are polynomial consequences of cubic(t)=0.
    for t in range(5):
        u = Fraction(t*t-t, 2)
        check(2*(t*u + u - 4) == cubic(t), "Product t*u")
        check(4*(u*u - 2*t - u + 4) == (t-2)*cubic(t), "Product u^2")
    # Since the basis discriminant is squarefree, it is the field discriminant.
    # Minkowski gives (4/pi)*(6/27)*sqrt(431), using pi > 3.14.
    check(P < 21**2 and 4*100*6*21 < 6*314*27, "Minkowski bound below six")
    for prime in (3, 5):
        check(all(cubic(x) % prime for x in range(prime)), f"Inertness at {prime}")

    classes = 0
    for a in range(1, isqrt(P//3)+1):
        for b in range(-a, a+1):
            c, rem = divmod(b*b+P, 4*a)
            if rem or a > c or (b < 0 and (abs(b) == a or a == c)):
                continue
            classes += 1
    check(classes == 21, "Quadratic class number")
    check(all(cubic_norm(k, 1) == 8 for k in (-1, 0, 1)), "Norms of t, t+1, t-1")
    check(cubic_norm(13, -6) == 1, "Norm of the cubic unit")
    check(cubic_norm(-1, 0, 3) == 4*P, "Norm of the cubic derivative")
    check(9**2 + P == 4*2**7, "Norm of the quadratic generator above two")


def torsion_x(t):
    return (t*t-1)/4


def point_x(t):
    return (3*t*t+t)/8


def check_points():
    """Check torsion, the cubic points and their trace parabola identically."""
    check(1 - 863**2 == -1728*P, "Elliptic discriminant")
    # Each identity has degree at most six, so seven evaluations suffice.
    for t in map(Fraction, range(7)):
        e, x, y = torsion_x(t), point_x(t), (24+5*t-t*t)/16
        check(16*(4*e**3+e*e-4) == cubic(t)*(t**3-t+8), "Two-torsion")
        check(512*(y*y+x*y-x**3+1) == -cubic(t)*(27*t**3+27*t*t+46*t+208),
              "Point over the cubic field")
        check(32*(7*y-2*x*x+2*x-9) == -3*(3*t+2)*cubic(t), "Trace parabola")
        check(128*(4*x**3-3*x*x-4*x-13) == cubic(t)*(27*t**3+27*t*t-18*t+208),
              "Abscissa of the cubic point")


def bits(values):
    """Pack a binary vector with coordinate zero in the least significant bit."""
    return sum(int(z) << i for i, z in enumerate(values))


def rows_from_columns(columns, dimension):
    return [bits((v >> j) & 1 for v in columns) for j in range(dimension)]


def pivots(rows):
    """Gaussian elimination over F_2, using the highest set bit as pivot."""
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length()-1
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    return basis


def rank(rows):
    return len(pivots(rows))


def dot(v, w):
    return (v & w).bit_count() % 2


def annihilator(rows, dimension):
    """Compute and check a basis for the orthogonal complement."""
    basis = pivots(rows)
    out = []
    for i in range(dimension):
        if i not in basis:
            v = 1 << i
            for j in sorted(basis):
                v |= dot(basis[j], v) << j
            check(all(dot(r, v) == 0 for r in rows), "Orthogonality")
            out.append(v)
    check(rank(out) == len(out) == dimension-len(basis), "Annihilator dimension")
    return out


def valuation_at_two(n):
    """Exponent of two in a nonzero integer."""
    check(n != 0, "Zero dyadic argument")
    return (n & -n).bit_length()-1


def check_dyadic_roots():
    """Hensel lifts are correct modulo at least 2^15, distinct modulo four."""
    check([x % 4 for x in ROOTS] == [0, 1, 3], "Dyadic residues")
    for t in ROOTS:
        check(cubic(t) % (1 << PRECISION) == 0 and (3*t*t-1) % 4, "Hensel precision")
    for k in (0, -1, 1):
        values = [valuation_at_two(t+k) for t in ROOTS]
        check(values == {0: [3, 0, 0], -1: [0, 2, 1], 1: [0, 1, 2]}[k],
              f"Dyadic valuations of t + {k}")


def dyadic_class(x):
    """Squareclass of x in the ordered basis (2,-1,5) over Q_2."""
    x = Fraction(x)
    v = valuation_at_two(x.numerator) - valuation_at_two(x.denominator)
    # The inputs are polynomials in the roots with denominators dividing 8.
    # One bit is lost in Hensel lifting and at most three in the denominators.
    check(v+3 <= PRECISION-4, "Need three reliable unit bits")
    u = x / Fraction(2)**v
    residue = (u.numerator * pow(u.denominator, -1, 8)) % 8
    return (v % 2) + {1: 0, 3: 6, 5: 4, 7: 2}[residue]


def dyadic_matrices(order):
    """Return restriction, point-image and Selmer constraint rows at one place."""
    a, b, c = (Fraction(ROOTS[i]) for i in order)
    s = (a-b)*(a-c)*(b-c)/2
    generators = (-1, 13-6*a, 13-6*b, (9+s)/2, a, b, c,
                  a-1, b-1, s, 3*a*a-1, 3*b*b-1)
    classes = [dyadic_class(x) for x in generators]
    roots = [torsion_x(x) for x in (a, b, c)]

    def kummer(x, torsion_index=None):
        factors = [dyadic_class(x-r) if j != torsion_index else 0
                   for j, r in enumerate(roots)]
        if torsion_index is not None:
            # At a root replace the vanishing factor by the product of the others.
            factors[torsion_index] = factors[0] ^ factors[1] ^ factors[2]
        check(factors[0] ^ factors[1] ^ factors[2] == 0, "Kummer product")
        return factors[0] + (factors[1] << 3)

    points = [kummer(roots[0], 0), kummer(roots[1], 1), kummer(1),
              kummer(point_x(a)), kummer(point_x(b))]
    check(rank(points) == 3, f"Local image at {order}")
    # The five global points span the local Kummer image of dimension three.
    # Pull its annihilator back to the two copies of the global squareclasses.
    columns = classes + [z << 3 for z in classes]
    constraints = [bits(dot(v, z) for z in columns) for v in annihilator(points, 6)]
    return rows_from_columns(classes, 3), rows_from_columns(points, 6), constraints


def ramified_constraint():
    """One necessary local relation with t_0=24 and t_1=t_2=-12 modulo s."""
    a, b = 24, -12
    check((a+2*b) % P == 0 and (b*b+2*a*b+1) % P == 0
          and (a*b*b-8) % P == 0, "Simple and repeated roots")
    e0, e1 = [(t*t-1)*pow(4, -1, P) % P for t in (a, b)]
    check((e0, e1) == (36, 359), "Reduced two-torsion")
    check(pow(e1-e0, (P-1)//2, P) == P-1, "Nonsquare difference")
    # Uniformizer s satisfies s^2=-431. Only s and 3*t_1^2-1 have valuation
    # one. The latter divided by s equals -2/(t_0-t_2). The unit part of
    # the first Kummer factor is nonsquare iff the second valuation is odd.
    units = [-1, 13-6*a, 13-6*b, 9*pow(2, -1, P), a, b, b,
             a-1, b-1, 1, 3*a*a-1, -2*pow(a-b, -1, P)]
    check(all(z % P for z in units), "Ramified unit residues")
    nonsquare = bits(pow(z, (P-1)//2, P) == P-1 for z in units)
    valuation = (1 << 9) | (1 << 11)
    check((nonsquare, valuation) == (0x865, 0xa00), "Ramified masks")
    return nonsquare | (valuation << 12)


def main():
    check_fields()
    check_points()
    check_dyadic_roots()
    restrictions, images, equations = [], [], []
    print("Order   Squareclasses       Point images         Constraints")
    for order in permutations(range(3)):
        classes, points, constraints = dyadic_matrices(order)
        restrictions.extend(classes)
        images.extend(points)
        equations.extend(constraints)
        print("".join(str(i) for i in order),
              "  ", " ".join(f"{r:03x}" for r in classes),
              "     ", " ".join(f"{r:02x}" for r in points),
              "  ", " ".join(f"{r:06x}" for r in constraints))
    check(rank(restrictions) == 12, "Global squareclass basis")
    check(rank(images) == 5, "Independent global points")
    check(rank(equations) == 18, "Dyadic constraints")
    equations.append(ramified_constraint())
    check(rank(equations) == 19, "Dyadic and ramified constraints")
    print(f"One ramified row {equations[-1]:06x} raises the rank from 18 to 19.")
    print("Five independent Kummer images. The 2-Selmer dimension is 24 - 19 = 5.")


if __name__ == "__main__":
    main()
