"""Paper 07. Exact and interval checks for the two Heegner traces at 431.

E is y^2 + xy = x^3 - 1. Modular parametrization, Gross--Zagier, the
class-field interpretation and the Selmer argument are manuscript inputs.
Here we certify height bounds, identify the two x-coordinates by Liouville's
inequality and test independence at 307.
"""

from math import isqrt

import numpy as np
from flint import acb, arb, ctx, fmpz_poly
from sympy import primerange

from ecdlp_barriers.fricke_rank import reduced_forms, theta


P = 431
BOUND = 30000
TRUNC = 12000
CUBIC = fmpz_poly([-13, -4, -3, 4])


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def legendre(n, l):
    a = pow(n % l, (l-1)//2, l)
    return -1 if a == l-1 else a


def coefficients():
    """Point counts, including the singular cubic at P, then Hecke recursion."""
    check(1-863**2 == -1728*P and legendre(-863, P) == -1, "Nonsplit reduction")
    check(4*BOUND**3+BOUND**2+4 < 2**63, "Point count overflow risk")
    a = [1]*(BOUND+1)
    for prime in primerange(2, BOUND+1):
        l = int(prime)
        if l == 2:
            t = l-sum((y*y+x*y-x**3+1) % l == 0 for x in range(l) for y in range(l))
        else:
            x = np.arange(l, dtype=np.int64)
            chi = -np.ones(l, dtype=np.int8)
            chi[x*x % l] = 1
            chi[0] = 0
            t = -int(chi[((4*x+1)*x*x-4) % l].sum(dtype=np.int64))
        previous, current, power = 1, t, l
        while power <= BOUND:
            for n in range(1, BOUND//power+1):
                if n % l:
                    a[n*power] *= current
            power *= l
            previous, current = current, t*current-(0 if l == P else l)*previous

    check([a[i] for i in [2, 3, 7, 13, P]] == [-1, 1, -2, -2, -1], "Traces")
    check(all((4*x**3+x*x-4) % 3 for x in range(3)), "Possible rational 2-torsion")
    for s, degrees in [(2, (3, 5, 13, 17, 19)), (3, (7,)), (7, (37, 43, 67, 163)),
                       (13, (11,))]:
        for l in degrees:
            check(legendre(a[s]**2-4*s, l) == -1, f"Possible stable line for {l}")
    return a


def class_data():
    forms = list(reduced_forms(P))
    # A prime over 2 has order seven. The two forms of each leading
    # coefficient 2,4,8 represent conjugate powers since b is odd.
    check(9**2+P == 4*2**7 and 4*2 < P, "Order of the prime above two")
    inside = [u in (1, 2, 4, 8) for u, _, _ in forms]
    check(len(forms) == 21 and sum(inside) == 7, "Wrong class group or subgroup")
    return forms, inside


def period_data():
    roots = fmpz_poly([-4, 0, 1, 4]).complex_roots()
    e, = [z.real for z, m in roots if z.imag.is_zero() and m == 1]
    check(e > 0 and all(z.imag.is_zero() or abs(z.imag) > 0 for z, _ in roots),
          "Unseparated roots")
    A = 3*e+arb(1)/4
    r = (3*e**2+e/2).sqrt()
    check(2*r > A, "Bad AGM parameters")
    w, b = [arb.pi()/r.sqrt().agm(((r+sign*A/2)/2).sqrt()) for sign in (1, -1)]
    tau = acb(1, b/w)/2
    g2, g3 = tau.elliptic_invariants()
    check((12*g2/w**4).contains(1) and (216*g3/w**6).contains(863),
          "Period convention")
    check(5 < w*b/2 < 6, "Covolume")
    return w, tau, w*b/2


def zeta_coefficients(trivial):
    """Independent check via zeta_K or zeta_F/zeta_Q, F defined by t^3-t-8."""
    x = fmpz_poly([0, 1])
    poly = x**3-x-8
    check(all(poly(i) % 3 for i in range(3)) and 4-27*8**2 == -4*P,
          "Cubic irreducibility or discriminant")
    # Twice the third basis element is t^2-t. Verify t*u=4-u, u^2=u+2t-4.
    v = x*x-x
    check((x*v+v-8) % poly == 0 and (v*v-2*v-8*x+16) % poly == 0,
          "Cubic order")
    b = [1]*(BOUND+1)
    for prime in primerange(2, BOUND+1):
        l = int(prime)
        delta = legendre(l, P)
        if trivial:
            first = 1+delta
        elif l == 2:
            first = 2  # The integral basis is idempotent modulo two.
        else:
            t = np.arange(l, dtype=np.int64)
            first = int(np.count_nonzero(((t*t-1)*t-8) % l == 0))-1
        old, cur, power = 1, first, l
        while power <= BOUND:
            for n in range(1, BOUND//power+1):
                if n % l:
                    b[n*power] *= cur
            old, cur = cur, first*cur-delta*old
            power *= l
    return b


def derivative_bounds(a, forms, inside, area):
    """Trivial and cubic character derivatives using the degree-four kernel."""
    c = 4*arb.pi()/arb(P**3).sqrt().sqrt()
    t = c*arb(BOUND).sqrt()
    tail = 64*(-t).exp()*(t*t+2*t+2)/c**3
    check(t > 23 and tail*500 < 1, "Bessel bound")
    weights = [0]+[(c*arb(n).sqrt()).bessel_k(0) for n in range(1, BOUND+1)]
    # For the two nontrivial inverse characters, use their average
    # (1 inside the subgroup, -1/2 outside).
    series = [theta(f, BOUND) for f in forms]
    heights = []
    for trivial in (True, False):
        b = [0]*(BOUND+1)
        for n, col in enumerate(zip(*series)):
            if n:
                count = sum(x*(2 if trivial or ok else -1) for ok, x in zip(inside, col))
                b[n], rem = divmod(count, 4)
                check(rem == 0, "Nonintegral class coefficient")
        check(b[1:] == zeta_coefficients(trivial)[1:], "Theta and zeta coefficients differ")
        terms = [0]*(BOUND+1)
        for k in range(1, isqrt(BOUND)+1):
            m = k*legendre(k, P)
            for i in range(1, BOUND//(k*k)+1):
                terms[i*k*k] += m*a[i]*b[i]
        value = 4*sum(weights[i]*terms[i]/i for i in range(1, BOUND+1))
        value += arb(0, tail.upper())
        heights.append(arb(P).sqrt()*value/area)
    h0, h1 = heights
    check(4 < h0 < 5 and 8 < h1 < 9 and (h0+2*h1)/9 < 3, "Height upper bounds")
    print(f"Trivial and cubic heights over K = {h0}, {h1}. Bessel tail <= {tail.upper()}")


def height_loss():
    """Two Bezout identities for homogeneous duplication, one per chart."""
    x = fmpz_poly([0, 1])
    charts = [(x**4+8*x+1, 4*x**3+x**2-4, 48*x**2+8*x-1, -12*x**3+x**2-108),
              (1+8*x**3+x**4, 4*x+x**2-4*x**4, -384*x**3+4*x**2+80*x+431,
               -96*x**3-767*x**2+4*x-20)]
    for f, g, u, v in charts:
        check(u*f+v*g == P, "Bezout identity")
        check(sum(abs(n) for n in u.coeffs()+v.coeffs()) <= 1800, "Archimedean loss")
    check(arb(1800).log()/3 < 3, "Naive height loss")
    check(3*9+arb(24).log() < 31 and 13+arb(11).log() < 31, "Polynomial height")
    check(arb(10)**(-48) < (-arb(3*31)).exp(), "Liouville separation")


def cm_integrals(a, forms, cutoff=TRUNC):
    """Enclose the individual Abelian integrals at the conductor-431 CM lifts."""
    check(cutoff < len(a), "Truncation exceeds the coefficient table")
    step = (-2*arb.pi()/arb(P).sqrt()).exp()
    for u, v, _ in forms:
        d = (v*pow(P, -1, 2*u)) % (2*u)
        check((P*d-v) % (2*u) == 0 and (P*d*d+1) % (4*u) == 0, "CM lift")
        q = (acb(-1/arb(P).sqrt(), -d)*arb.pi()/u).exp()
        radius = abs(q)
        tail = 2*radius**(cutoff+1)/(1-radius)
        check(tail < arb(10)**(-70), "CM series tail")
        err = arb(0, tail.upper())
        z = acb(err, err)
        # q^(2u) is the same positive real for all forms. Grouping by
        # residue avoids the wrapping effect in complex interval Horner.
        for i in range(1, 2*u+1):
            t = arb(0)
            for n in reversed(range(i, cutoff+1, 2*u)):
                t = step*t+arb(a[n])/n
            z += q**i*t
        yield z


def recover_abscissas(a, forms, inside, w, tau):
    """Enclose modular integrals at the CM lifts, then apply Weierstrass P."""
    full, partial = acb(0), acb(0)
    for z, in_subgroup in zip(cm_integrals(a, forms), inside):
        full += z
        if in_subgroup:
            partial += z
    x, y = [(z/w).elliptic_p(tau)/w**2-arb(1)/12 for z in (full, partial)]
    check(abs(x-10)*10**48 < 1, "Failed rational identification")
    check(abs(4*y**3-3*y*y-4*y-13)*10**48 < 1, "Failed cubic identification")
    check(all(CUBIC(i) % 3 for i in range(3)), "Reducible cubic")
    X = fmpz_poly([0, 1])
    g = 2*X**2-2*X+9
    check(g**2+7*X*g-49*X**3+49 == (X-10)*CUBIC and g(10) == 7*27,
          "Parabola trace identity")
    print(f"x(P) = {x.real}, x(R) = {y.real}")


def local_multiple(l, n, point):
    """Multiply a reduced affine point on E by a small nonnegative integer."""
    x0, y0 = point
    check(n >= 0 and (y0*y0+x0*y0-x0**3+1) % l == 0, "Invalid local test")

    def add(A, B):
        if A is None:
            return B
        if B is None:
            return A
        x, y = A
        z, w = B
        if x == z and (y+w+x) % l == 0:
            return None
        if x == z:
            d = (3*x*x-y)*pow(2*y+x, -1, l)
        else:
            d = (w-y)*pow(z-x, -1, l)
        t = (d*d+d-x-z) % l
        return t, (d*(x-t)-y-t) % l

    Q = None
    for _ in range(n):
        Q = add(point, Q)
    return Q


def reduction_test(a):
    """At three places over 307, [40] kills all sevenfold multiples."""
    l = 307

    def points(x):
        return [(x, y) for y in range(l) if (y*y+x*y-x**3+1) % l == 0]

    def image(P0):
        Q = local_multiple(l, 40, P0)
        return None if Q is None else Q[0]

    check(1+sum(len(points(i)) for i in range(l)) == 280 == 1+l-a[l], "Local order")
    roots = [i for i in range(l) if CUBIC(i) % l == 0]
    check(roots == [65, 200, 273], "Cubic splitting")
    for x, target in zip([10]+roots, (66, 66, 109, None)):
        lifts = points(x)
        check(len(lifts) == 2 and all(image(z) == target for z in lifts),
              f"Bad projection at {x}")
    print("Images of [40] at 307 have x = 66 for P and x = 66, 109, infinity for R.")


def main():
    a = coefficients()
    forms, inside = class_data()
    with ctx.workprec(224):
        w, tau, area = period_data()
        height_loss()
        derivative_bounds(a, forms, inside, area)
        recover_abscissas(a, forms, inside, w, tau)
    reduction_test(a)
    print("Class number 21. Both traces pass the independence test modulo 7.")


if __name__ == "__main__":
    main()
