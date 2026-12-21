"""Paper 07. Arb enclosures for the specializations of the two odd symbols.

Coefficient generation and Kronecker symbols are shared with modular_tower.
The exact Birch–Stevens identity supplies the two central vanishings.
"""
from math import factorial

from flint import arb, ctx

# Imports live in the functions so the tower audit can call this file.


def _interval(x):
    v = x * 10**12
    return [int(v.lower().floor().unique_fmpz()), int(v.upper().ceil().unique_fmpz())]


def _j(x):
    """Integral on (1,infinity) of exp(-x*t)*log(t)/t, 0 < x <= 88."""
    if not (x > 0 and x < 88):
        raise ValueError("Argument outside the certified interval")
    # Horner evaluation of sum (-x)^k/(k!*k^2), k=1..420.
    y = arb(0)
    for k in range(420, 0, -1):
        y = (-x/k)*(y + arb(1)/(k*k))
    rem = x**421/(factorial(421)*421**2)
    return y + ((arb.const_euler()+x.log())**2 + arb.pi()**2/6)/2 + arb(0, rem.upper())


def _check_twist(N, D, coeffs, second=False):
    from ecdlp_barriers.modular_tower import kronecker_symbol

    if kronecker_symbol(D, -N) != 1:
        raise ValueError("Even sign and coprimality are required")
    alpha = 2*arb.pi()/arb(N*D**2).sqrt()
    central, derivative = arb(0), arb(0)
    r = (-alpha).exp()
    nmax = len(coeffs)-1
    for n, a in enumerate(coeffs[1:], start=1):
        b = a*kronecker_symbol(D, n)
        if b:
            central += arb(2*b)/n * r**n
            if second:
                derivative += arb(4*b)/n * _j(n*alpha)
    tail = 4*r**(nmax+1)/(1-r)
    central += arb(0, tail.upper())
    if not second:
        if not central > 0:
            raise AssertionError("Expected a positive central value")
        return central
    if not central.contains(0):
        raise AssertionError("Central enclosure contradicts exact vanishing")
    tail2 = 2*tail/((nmax+1)*alpha)**2
    derivative += arb(0, tail2.upper())
    if not (derivative > 0 and tail2 < arb(1)/10**22):
        raise AssertionError("Second derivative enclosure failed")
    return derivative


def certify_odd_twists():
    """Signed period factors and two analytic ranks given the exact symbol sums."""
    from ecdlp_barriers.modular_tower import _eta_product_coeffs

    with ctx.workprec(320):
        a14 = _eta_product_coeffs([(1, 1), (2, 1), (7, 1), (14, 1)], 1200)
        a11 = _eta_product_coeffs([(1, 2), (11, 2)], 1200)
        return {
            "interval_denominator": 10**12,
            "lambda_14": _interval(arb(3).sqrt()*_check_twist(14, -3, a14)/2),
            "lambda_22": _interval(-arb(15).sqrt()*_check_twist(11, -15, a11)/2),
            "unscaled_L_11_minus3": _interval(_check_twist(11, -3, a11)),
            "second_derivative_14_minus23": _interval(_check_twist(14, -23, a14, True)),
            "second_derivative_11_minus47": _interval(_check_twist(11, -47, a11, True)),
        }


if __name__ == "__main__":
    print(certify_odd_twists())
