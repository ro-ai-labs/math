#!/usr/bin/env python3
"""Paper 08. Rigorous derivatives at 1 for the narrow class characters.

Uses the uncompleted, finite L-function in classical normalization.
All interval operations, including K_0, are performed by Arb.
"""

from flint import arb, ctx
from primitive_coefficients import _eta11, coefficients


def derivative(D, order=6, terms=120000):
    """Enclose 4 sum_n c_n/n K_0(4 pi sqrt(n/(11 D))) with its tail."""
    data = coefficients(D, terms, order)
    if len(data) != terms + 1 or data[1] != 1:
        raise ArithmeticError("Coefficient indexing error")
    with ctx.workprec(320):
        c = 4*arb.pi()/arb(11*D).sqrt()
        root = arb(terms).sqrt()
        if not c*root > 2:
            raise ValueError("Cutoff below the range of the tail estimate")
        # d_4(n) <= 8n, K_0(x) <= exp(-x) for x >= 2. Integrate the
        # decreasing majorant 32 sqrt(t) exp(-c sqrt(t)) from terms to infinity.
        tail = 64*(-c*root).exp()*(terms/c + 2*root/c**2 + 2/c**3)
        value = arb(0)
        for n in range(1, terms + 1):
            if data[n]:
                value += (c*arb(n).sqrt()).bessel_k(0) * (4*int(data[n])) / n
        return value + arb(0, tail.upper())


def quadratic_value(d):
    """Compute L(1) or L'(1) according to the twist sign at conductor 11*d^2."""
    from sympy import kronecker_symbol

    sign = int(kronecker_symbol(d, -11))
    if sign == 0:
        raise ValueError("Twist conductor divisible by eleven")
    with ctx.workprec(192):
        terms = 11*abs(d)
        coeffs = _eta11(terms)
        c = 2*arb.pi()/(abs(d)*arb(11).sqrt())
        value = arb(0)
        for n in range(1, terms + 1):
            b = coeffs[n]*int(kronecker_symbol(d, n))
            if b:
                x = c*n
                weight = (-x).exp() if sign == 1 else x.expint(1)
                value += 2*b*weight/n
        # |a_n| <= d(n) sqrt(n) <= 2n. E_1(x) <= exp(-x) for x >= 1.
        tail = 4*(-c*(terms+1)).exp()/(1-(-c).exp())
        return int(sign < 0), value + arb(0, tail.upper())


# The displayed decimal endpoints are checked as rationals.
# For order 3 and 6 we print the floor after multiplication by 10^10.
BOUNDS = {
    316: (41932433604, 21300126073),
    321: (108654711425, 14335665684),
    469: (74108189508, 86785762789),
    568: (49731003775, 51010523716),
}


def verify():
    with ctx.workprec(128):
        for r, ds in enumerate(((1, -4, -3, -67, -71),
                                (-79, -107, -7, -8, 316, 321, 469, 568))):
            for d in ds:
                sign_order, value = quadratic_value(d)
                if sign_order != r or not 4*value > 1:
                    raise ArithmeticError(f"Quadratic twist failed at {d}")
                print(f"d={d} order={r}: {value}", flush=True)
        for D, bounds in BOUNDS.items():
            for order, lo in zip((3, 6), bounds):
                value = derivative(D, order)
                if not lo < 10**10 * value < lo + 1:
                    raise ArithmeticError(f"Derivative failed at {(D, order, value)}")
                print(f"D={D} character order={order}: {value}", flush=True)


if __name__ == "__main__":
    verify()
