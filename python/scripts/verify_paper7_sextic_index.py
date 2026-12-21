"""Paper 07. Saturation of the three trace points in the sextic example.

Tests with 2-torsion are in verify_paper7_sextic_selmer.py. This script
uses the height bounds from verify_paper7_cubic_trace.py and excludes
extra rational and cubic points by finite enumeration. The Galois descent
and conversion of a small trace-zero point to a line are manuscript proofs.
"""

from math import gcd, isqrt

from flint import arb, ctx

from verify_paper7_cubic_trace import (
    CUBIC, P, check, coefficients, height_loss, legendre, local_multiple, period_data,
    reduction_test,
)


def rational_point(a):
    """Bound the limiting x-height of U=(1,0) and its possible divisors."""
    height_loss()
    loss = arb(1800).log()/3
    upper = arb(10).log()/3
    check((loss+upper/4).exp() < 15, "Search box for a proper divisor of U")
    small = []
    for d in range(1, 15):
        for n in range(-14, 15):
            if gcd(n, d) != 1:
                continue
            z = 4*n**3*d+n*n*d*d-4*d**4
            if z >= 0 and isqrt(z)**2 == z:
                small.append((n, d))
    check(small == [(1, 1), (10, 1)], "Unexpected small rational abscissa")
    check([(x**4+8*x+1, 4*x**3+x*x-4) for x in (1, 10)] ==
          [(10, 1), (10081, 4096)] and gcd(10081, 4096) == 1, "Doubling U")
    lower = (arb(10081).log()-loss)/16
    check(100*lower > 41 and 100*upper < 78 and lower > upper/4,
          "Rational generator height")
    t = 2*arb.pi()/arb(P).sqrt()
    n = 150
    derivative = 2*sum(a[k]*(k*t).expint(1)/k for k in range(1, n+1))
    err = 4*(-t*(n+1)).exp()/((n+1)*t*(1-(-t).exp()))
    derivative += arb(0, err.upper())
    w, _, area = period_data()
    check(w > 2 and 0 < 2*derivative < 3 and derivative/(w*lower) < 2,
          "Archimedean rank-one bound")
    print(f"Rational generator, 0.41 < limiting x-height < 0.78. L'(1) = {derivative}")

    # The Gauss sum of modular integrals is an imaginary period. Its
    # integrality (proved in the paper) makes this enclosure exact.
    beta = 2*arb.pi()/P
    cutoff = 3000
    value = 2*sum(a[k]*legendre(k, P)*(-beta*k).exp()/k for k in range(1, cutoff+1))
    tail = 4*(-beta*(cutoff+1)).exp()/(1-(-beta).exp())
    value += arb(0, tail.upper())
    multiple = arb(P).sqrt()*value/(2*area/w)
    check(abs(multiple-4) < arb(1)/1000, "Twisted imaginary period multiple")
    print(f"Twisted period multiple = {multiple}.")


def index_five(a):
    """At the unique degree-one place above 67, [14]U=0 but [14]R is nonzero."""
    l = 67
    roots = [x for x in range(l) if CUBIC(x) % l == 0]
    check(roots == [19] and CUBIC.derivative()(19) % l != 0, "Cubic prime above 67")
    check(1+l-a[l] == 70, "Reduction order above 67")
    check((2*19**2-2*19+9-7*32) % l == 0, "Ordinate of R")
    check(local_multiple(l, 14, (1, 0)) is None and
          local_multiple(l, 14, (19, 32)) == (28, 15), "Index at 5")
    print("At 67, [14]U = O and [14]R = (28,15).")


def small_lines():
    """Enumerate possible rational lines through the trace-zero orbit."""
    # The manuscript gives h_K(3R-P) < 18. For [l]Y = 3R-P, l >= 11,
    # this bounds the Mahler measure of the cubic polynomial of x(Y).
    bound = 4500
    check((3*(arb(36)/121+arb(1800).log()/3)).exp() < bound, "Mahler bound")
    count, survivors = 0, []
    for d in range(1, isqrt(bound)+1):
        radius = isqrt(bound-d*d)
        for m in range(-(d//2), isqrt(3*bound)+1):
            if abs(m*(m+d)) >= 3*bound:
                continue
            for n in range(-radius, radius+1):
                if n*n+d*d >= bound or gcd(m, n, d) != 1:
                    continue
                count += 1
                a, b, c, e = d*d, -m*(m+d), -n*(2*m+d), -d*d-n*n
                disc = b*b*c*c-4*a*c**3-4*b**3*e-27*a*a*e*e+18*a*b*c*e
                if disc < 0 and disc % P == 0 and isqrt(-disc//P)**2 == -disc//P:
                    survivors.append((d, m, n))
    check(count == 685670 and survivors == [(2, -1, 0)], "Unexpected trace-zero line")
    print(f"{count:,} primitive lines checked. Only 2y = -x survives.")


def main():
    a = coefficients()
    with ctx.workprec(224):
        rational_point(a)
        small_lines()
    index_five(a)
    reduction_test(a)


if __name__ == "__main__":
    main()
