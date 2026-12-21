"""Paper 07. Local conditions on the conductor-359 cubic descent.

For each supplied unit u of M = F(t) test the projection u*N_{M/F}(u).
We work only on the kernel of all valuation parities. The proof that this
kernel is represented by units uses oddness of the class number of M, a
separate input. The manuscript also proves the local Kummer conditions.
"""

from fractions import Fraction

from flint import fmpz_poly, nmod_mat, nmod_poly

from verify_paper7_units359 import (
    CUBIC, DEN, FIELD, check, check_fields, check_unit, load_units,
)

P = 359
G = fmpz_poly([2512, -360, 1, 1])
ROOT = fmpz_poly([7, -4, -1])


def reduce_poly(f, p):
    return nmod_poly([int(x) for x in f.coeffs()], p)


def check_models():
    check((ROOT**3+ROOT**2-360*ROOT+2512) % CUBIC == 0,
          "Two-division coordinate")
    check(G.discriminant() == 256*P, "Two-division discriminant")
    check(int(G(-1)) % 8 == 0 and G.derivative()(-1) % 2 == 1 and G[0] % 16 == 0,
          "Dyadic simple root and complementary quadratic")
    check([int(c) % 4 for c in CUBIC.coeffs()] == [0, 1, 0, 1] and DEN % 2,
          "Dyadic factorization")
    check(ROOT(297) % P == 1 and ROOT(31) % P == P-1,
          "Reduction of the two-division coordinate at 359")


def dyadic(row, modulus):
    """Simple component modulo squares and 1+4 over the unramified field."""
    # t^3-11t-12 = t(t^2+1) mod 4. In the simple component of the
    # projection, remove the squared simple factor and the denominator.
    # The remaining quadratic norm is (a-c)^2+b^2 mod 4. Its unique
    # square root mod 2 is a+b+c, nonzero since we began with a unit.
    a, b, c = (nmod_poly([x % 2 for x in row[i:i+19]], 2) for i in (0, 19, 38))
    root = a+b+c
    check(not root.is_zero(), "Zero dyadic residue")
    s = b*root.pow_mod(2**19-2, modulus) % modulus
    check(s*root % modulus == b, "Dyadic division")
    defect = (s+s*s) % modulus
    return [int(defect[i]) for i in range(19)]


def double_roots(f):
    """At each double root a, record the residue of (root-a)^2/359."""
    roots = {}
    for a in range(P):
        if f(a) % P or f.derivative()(a) % P:
            continue
        lead = int(f.derivative().derivative()(a))//2
        check(lead % P and f(a) % (P*P), "Expected simple ramification")
        roots[a] = -(int(f(a))//P)*pow(lead, -1, P) % P
    return roots


def ramified(row, a, u, v):
    """Quadratic character in the degree-two residue field at theta = a."""
    # Write alpha = theta-a, beta = t-31. The residue of alpha*beta/P
    # squares to u*v, a nonsquare in F_P. The denominator has valuation
    # one over Q, so keep every term through total degree two.
    pol = [fmpz_poly(row[i:i+19]) for i in (0, 19, 38)]
    b = 31
    h = pol[0]+b*pol[1]+b*b*pol[2]
    dt = pol[1]+2*b*pol[2]
    check(h(a) % P == h.derivative()(a) % P == dt(a) % P == 0,
          "Numerator is not divisible at the double roots")
    r = int(h(a))//P + int(h.derivative().derivative()(a))//2*u + int(pol[2](a))*v
    s = int(dt.derivative()(a))
    # The remaining scalar denominator DEN/P is a square in F_(P^2).
    norm = (r*r-u*v*s*s) % P
    check(norm != 0, "Zero residue at a ramified place")
    return int(pow(norm, (P-1)//2, P) != 1)


def check_real(modulus, roots, v):
    """Exhibit a norm-one unit invisible to both finite tests."""
    w = fmpz_poly([-55, -8, 6])
    check(CUBIC.resultant(w) == 1, "Real witness norm")
    # The two negative roots give ROOT(t) = 11-(t+2)^2 >= 10.
    # On the last interval ROOT decreases and w increases.
    def value(f, x):
        return sum(int(c)*x**j for j, c in enumerate(f.coeffs()))

    lo, hi = Fraction(15, 4), Fraction(7533, 2000)
    for a, b in ((Fraction(-5, 2), -2), (Fraction(-3, 2), -1), (lo, hi)):
        check(value(CUBIC, a)*value(CUBIC, b) < 0, "Real root isolation")
    check(value(ROOT, lo) < 0 and value(w, hi) < 0, "Real witness sign")
    row = [0]*57
    for i, c in enumerate(w.coeffs()):
        row[19*i] = DEN*int(c)
    check(not any(dyadic(row, modulus)), "Real witness at two")
    check(not any(ramified(row, a, u, v) for a, u in roots.items()),
          "Real witness at 359")


def main():
    check_fields()
    check_models()
    units = load_units()
    for row in units:
        check_unit(row)
    modulus = reduce_poly(FIELD, 2)
    check(modulus.factor() == (1, [(modulus, 1)]), "Expected inert dyadic prime")
    roots = double_roots(FIELD)
    cubic = double_roots(CUBIC)
    check(len(roots) == 9 and list(cubic) == [31] and DEN % P == 0 and DEN % (P*P),
          "Ramification data at 359")
    v = cubic[31]
    check(all(pow(u*v, (P-1)//2, P) == P-1 for u in roots.values()),
          "Expected unramified quadratic extension above every double root")
    at_two = [dyadic(row, modulus) for row in units]
    at_p = [[ramified(row, a, u, v) for a, u in roots.items()] for row in units]
    joint = [x+y for x, y in zip(at_two, at_p)]
    ranks = [nmod_mat(matrix, 2).rank() for matrix in (at_two, at_p, joint)]
    check(ranks == [18, 9, 18], "Local ranks")
    # Rows are numbered from one, columns are powers 0,...,17 of theta.
    rows = (4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28)
    minor = nmod_mat([at_two[i-1][:18] for i in rows], 2)
    check(minor.det() == 1, "Dyadic minor")
    check_real(modulus, roots, v)
    print("Projected unit ranks at 2, at 359 and jointly are 18, 9 and 18.")
    print("The real sign adds an independent condition, giving rank 19.")


if __name__ == "__main__":
    main()
