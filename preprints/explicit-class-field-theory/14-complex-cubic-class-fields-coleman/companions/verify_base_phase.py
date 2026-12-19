"""Separate the four possible base phases, conditional on the fourth power.

No cached evaluations or reference values. Direct finite products and a
rational bound for the omitted logarithms. Requires python-flint 0.9.0.
"""

from fractions import Fraction
from flint import acb, arb, ctx


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def cubic_root():
    # The unique real root of x^3+x-1 is bracketed on a dyadic mesh.
    d = 2**190
    lo, hi = 0, d
    while hi - lo > 1:
        mid = (lo + hi)//2
        if mid**3 + mid*d*d < d**3:
            lo = mid
        else:
            hi = mid
    r = arb(lo, 1)/d
    return acb(-r/2, (1+3*r*r/4).sqrt())


def gamma_box(z, tau, sigma, size):
    require(z.imag > 0 and (tau+sigma-z).imag > 0, "strip")
    q, r = (2*tau).exp_pi_i(), (2*sigma).exp_pi_i()
    a, b = (2*z).exp_pi_i(), (2*(tau+sigma-z)).exp_pi_i()
    product = acb(1)
    for _ in range(size):
        x, y = a, b
        for _ in range(size):
            product *= (1-y)/(1-x)
            x, y = x*r, y*r
        a, b = a*q, b*q
    return product


def base_product(t, p, size):
    if p == 13:
        v = (-2, 1, 5)
        gamma = 1-3*t+6*t*t
        tau, sigma = (t-3*t*t)/gamma, -t*t/gamma
    else:
        v = (-1, 6, 5)
        gamma = 1+2*t+6*t*t
        tau, sigma = (-t-2*t*t)/gamma, t*t/gamma
    require(25*tau.imag > 1 and 25*sigma.imag > 1, "decay")
    value = acb(1)
    for h in (1, 3, 4, 5, 9):
        x, y, z = (h*i % 11 for i in v)
        Z = ((11-x)*tau+y*sigma+z)/11
        value *= gamma_box(Z, tau, sigma, size)**p
        value /= gamma_box(p*Z, p*tau, p*sigma, size)
    return value


def main():
    ctx.prec = 192
    t = cubic_root()
    d = (-2-t).sqrt()
    roots = [(t+t*t+sign*d)/2 for sign in (-1, 1)]
    large = [u for u in roots if abs(u) > 1]
    require(len(large) == 1 and any(abs(u) < 1 for u in roots), "embedding")
    size = 100
    a = base_product(t, 13, size)**9 / base_product(t, 17, size)**8
    distance = abs(a/(-large[0])-1)
    require(1000*distance < 1, "finite phase")
    rho = Fraction(4, 5)
    tail = 5*(9*14+8*18)*8*rho**size/(1-rho)**2
    require(1000*tail < 1, "log tail")
    # |exp(error)-1| <= tail/(1-tail), by the exponential series.
    bound = Fraction(1, 1000) + Fraction(1001, 1000)*tail/(1-tail)
    require(500*bound < 1, "full phase")
    print("PASS. Distance for the finite product:", distance)
    print("Full |A_base/(-u)-1| < 1/500. This bound alone does not give equality.")


if __name__ == "__main__":
    main()
