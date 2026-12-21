"""Paper 07. Certify odd class number for the degree-57 descent field.

The manuscript factors its zeta function into Hecke L-functions and proves
the formulas, tail majorants and regulator comparison used here. All
transcendental evaluations are Arb balls. No conditional class group
computation is used. Run from the repository root with PYTHONPATH=python/src.
"""

from math import factorial, isqrt

from flint import arb, arb_poly, ctx, nmod_poly
from sympy import primerange

from ecdlp_barriers.fricke_rank import theta
from verify_paper7_orbit359 import class_order
from verify_paper7_units359 import CUBIC, check, unit_regulator

P = 359
# Limits for the class characters of K, the cubic factor and their products.
LINEAR, CUBIC_LIMIT, PRODUCT = 450, 900, 180000
DEGREE = 300


def cubic_coefficients(limit):
    """Coefficients of the standard S3 representation, including at 2 and P."""
    b = [1]*(limit+1)
    for prime in primerange(2, limit+1):
        q = int(prime)
        if q in (2, P):
            # One inertia invariant, with eigenvalue +1.
            continue
        trace = len(nmod_poly([int(v) for v in CUBIC], q).roots())-1
        check(trace in (-1, 0, 2), "Unexpected cubic factorization")
        det = -1 if trace == 0 else 1
        previous, current, power = 1, trace, q
        while power <= limit:
            for n in range(1, limit//power+1):
                if n % q:
                    b[power*n] *= current
            previous, current = current, trace*current-det*previous
            power *= q
    return b


def check_bounds(linear_scale, cubic_scale, product_scale):
    """Bound all three Dirichlet tails and the Bessel series remainders."""
    for limit, scale, linear in ((LINEAR, 1/linear_scale, True),
                                 (CUBIC_LIMIT, 2/cubic_scale, True),
                                 (PRODUCT, 2/product_scale.sqrt(), False)):
        x = scale*(limit if linear else arb(limit).sqrt())
        check(140 < x < 151, "Weight range")
        d = 3 if linear else 6
        poly = sum((factorial(d-1)//factorial(k))*x**k for k in range(d))
        tail = (1 if linear else 2)*(-x).exp()*poly/scale**d
        check(tail < arb(10)**-42, "Dirichlet tail")
    check(1/cubic_scale**2 > arb(6)/1000 and 1/product_scale > arb(6)/1000,
          "Smallest argument")
    check(arb(151)**2/4 < 5800, "Largest argument")
    k = DEGREE+1
    majorant = arb(10**6)*k*k*arb(5800)**k/factorial(k)**2
    check(4*5800 < k*k and 2*majorant < arb(10)**-75, "Bessel series tail")


def bessel_weights():
    """Power series in z=x²/4, linear and quadratic in u=log(x/2)+Euler."""
    h = arb(0)
    # P0+u P1 gives x K1(x), W0+u W1+u²/2 gives integral_x^inf K0(t) dt/t.
    p0, p1 = [arb(1)], [arb(0)]
    w0, w1 = [arb.pi()**2/24], [arb(0)]
    # I0+u I1 gives integral_0^x K0(t) dt / x.
    i0, i1 = [arb(1)], [arb(-1)]
    for k in range(1, DEGREE+1):
        h += arb(1)/k
        r = arb(1)/factorial(k)**2
        p0.append((1-2*k*h)*r)
        p1.append(2*k*r)
        w0.append(-r*(h+arb(1)/(2*k))/(2*k))
        w1.append(r/(2*k))
        i0.append(r*(h+arb(1)/(2*k+1))/(2*k+1))
        i1.append(-r/(2*k+1))
    p0, p1, w0, w1, i0, i1 = map(arb_poly, (p0, p1, w0, w1, i0, i1))
    a = p0+4*w0.left_shift(1)
    b = p1+4*w1.left_shift(1)
    c, d = w0-i0, w1-i1
    euler = arb.const_euler()
    error = arb(0, (arb(10)**-75).upper())

    def product_weight(z):
        u = euler+z.log()/2
        return (a(z)+u*b(z))/z+2*u*u+error

    def cubic_weight(x):
        z = x*x/4
        u = euler+(x/2).log()
        return arb.pi()/(2*x)+c(z)+u*d(z)+u*u/2+error

    return product_weight, cubic_weight


def tensor_weights(b, weight, scale):
    """Apply the extra quadratic Euler factors before the class sums."""
    # At P the product has local factor 1/(1-X²). The class coefficient
    # is 1 on every P-power. Suppress the odd powers in the cubic sequence.
    b = b.copy()
    for n in range(P, PRODUCT+1, P):
        m, parity = n, 0
        while m % P == 0:
            parity ^= 1
            m //= P
        if parity:
            b[n] = 0

    values = [None]*(PRODUCT+1)
    w = [arb(0)]*(PRODUCT+1)
    for k in range(1, isqrt(PRODUCT)+1, 2):
        if k % P == 0:
            continue
        sign = (-1)**(k//2)
        for n in range(1, PRODUCT//(k*k)+1):
            if b[n]:
                m = n*k*k
                if values[m] is None:
                    values[m] = weight(m/scale)
                w[n] += sign*values[m]
    return [v*z for v, z in zip(b, w)]


def class_product(forms, weights):
    """Compute each of the nine factors with its own tail after transforming."""
    row = []
    for form in forms:
        counts = theta(form, len(weights)-1)
        row.append(sum(w*m for w, m in zip(weights, counts) if m)/2)
    result = arb(1)
    for j in range(1, 10):
        value = row[0]+2*sum(row[i]*(2*arb.pi()*i*j/19).cos() for i in range(1, 10))
        value += arb(0, (arb(10)**-42).upper())
        check(value > 0, "Class character factor")
        result *= value
    return result


def analytic_product():
    """Compute h_M R_M from the three kinds of Artin factors."""
    pi = arb.pi()
    a, d, b = arb(P).sqrt()/(2*pi), arb(4*P).sqrt()/pi, P/pi**2
    check_bounds(a, d, b)
    product_weight, cubic_weight = bessel_weights()
    forms = class_order()[:10]
    coeffs = cubic_coefficients(PRODUCT)
    first = [arb(0)]
    for n in range(1, LINEAR+1):
        x = n/a
        first.append((-x).exp()/x+x.expint(1))
    hrf = class_product(forms, first)
    hrt = sum(coeffs[n]*cubic_weight(2*n/d) for n in range(1, CUBIC_LIMIT+1))
    hrt += arb(0, (arb(10)**-42).upper())
    mixed = class_product(forms, tensor_weights(coeffs, product_weight, b))
    check(4771 < hrf < 4772 and 12 < hrt < 13, "Subfield residues")
    check(60102313934149 < mixed < 60102313934150, "Mixed residue factors")
    print(f"Degree 19 and cubic hR values {hrf.str(28)}, {hrt.str(28)}.")
    print(f"Product of the nine mixed factors {mixed.str(30)}.")
    return hrf*hrt*mixed


def main():
    with ctx.workprec(512):
        reg = unit_regulator()
        hr = analytic_product()
        gap = abs(hr-reg)
        print(f"Analytic hR {hr.str(40)}.")
        print(f"Regulator of 29 units {reg.str(40)}.")
        lower = arb("3642059369546912845.70628")
        check(lower < reg < lower+arb(10)**-5, "Printed regulator interval")
        check(gap < arb(10)**-18, "Class number comparison")
        print("Absolute difference below 10^-18. The class number is odd by the regulator bound.")


if __name__ == "__main__":
    main()
