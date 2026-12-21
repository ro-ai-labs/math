"""Exact local checks for the mixed-product limit laws in Paper 07.

These are identities for the local models. They do not estimate the
spectral mixing error or compute central values at finite levels.
"""

from fractions import Fraction as Q
from itertools import product
from math import isqrt


ORDER = 24
PRIMES = (2, 3, 5, 7, 23, 47, 151)


def check(actual, expected, *case):
    if actual != expected:
        raise ArithmeticError(f"{case}: {actual} != {expected}")


def old_block(p, a, delta):
    """Work in the basis (u, p V_p u), without diagonalizing U_p."""
    # Gram matrix [[p+1,a],[a,p+1]], W_p-line w=(1,delta).
    def pairing(x, y):
        return (p+1)*x + a*y + delta*(a*x + (p+1)*y)

    norm = pairing(1, delta)
    # Solve (p I + delta U_p) v = p w by the adjugate.
    A, B, C, D = p+delta*a, delta*p, -delta, p
    det = A*D - B*C
    value = Q(p*pairing(D-B*delta, A*delta-C), det*norm)
    check(value, Q(1, 2), "old resolvent", p, a, delta)

    x, y = 1, delta
    b, next_b = Q(1), Q(a + delta*(p-1), 2)
    for j in range(ORDER+1):
        check(Q(pairing(x, y), norm), b, "old recurrence", p, a, delta, j)
        if a*a == 4*p and j:
            # (U-lambda I)^2=0 gives the repeated-root formula directly.
            root = a//2
            check(b, root**j + j*root**(j-1)*Q(delta*(p-1), 2),
                  "Jordan block", p, a, delta, j)
        x, y = a*x + p*y, -x
        b, next_b = next_b, a*next_b - p*b
    return value


def density_moments(q):
    """Integrate P_j against the inert and conditional old densities.

    Write L=q+1. For the semicircle of radius 2 sqrt(q), I_j and J_j
    integrate P_j(x)/(L-x) and P_j(x)/(L-x)^2. The initial values come
    from q G(L)^2 - L G(L) + 1 = 0 and J_0 = -G'(L). Partial fractions
    at +/-L and parity then give both integrals without quadrature.
    """
    L = q+1
    prev_i, i = 0, Q(1, q)
    prev_j, j = 0, Q(1, q*(q-1))
    inert, old = [], []
    for n in range(ORDER+1):
        even = 1 + (-1)**n
        inert.append(Q(q*q-1, 4)*even*(j + i/L))
        old.append(Q(q*q-1, 4)*(2*j + even*i/L))
        prev_j, j = j, L*j - q*prev_j - i
        prev_i, i = i, L*i - q*prev_i - int(n == 0)
    return inert, old


def new_mass(p, delta, old_value, old):
    """Recover the fraction from the resolvent and check all power moments."""
    new_value = 1/(1 - Q(-delta, p)*(-delta))
    total = 1/(1 - Q(-delta, p))
    mass = (total-old_value)/(new_value-old_value)
    check(mass, 1 if delta == -1 else Q(p-1, p+1)**2, "new mass", p, delta)
    if delta == -1:
        return
    # In the odd case, b_j = (P_j + (p-1)P_{j-1} - p P_{j-2})/2 for j>=1.
    for j in range(ORDER+1):
        b = old[0]
        if j:
            b = (old[j] + (p-1)*old[j-1] - (p*old[j-2] if j >= 2 else 0))/2
        check(mass*(-delta)**j + (1-mass)*b, 1, "power mixture", p, delta, j)


def primitive(q, chi, a):
    """Weight-one Hecke recursion, deleting the scalar double cosets."""
    h = [1, a]
    while len(h) <= ORDER:
        h.append(a*h[-1] - chi*h[-2])
    return h[:2] + [h[j] - Q(chi, q)*h[j-2] for j in range(2, ORDER+1)]


def good_prime(q, chi, a, b):
    """Compare primitive cosets with the rational series and its density."""
    u, w = primitive(q, chi, a), primitive(q, chi, b)
    # The ratio q^j / psi(q^j) is q/(q+1) for every j>=1.
    terms = [1] + [Q(q, q+1)*u[j]*w[j] for j in range(1, ORDER+1)]
    moments = [sum(terms[j::-2]) for j in range(ORDER+1)]
    num = [1, Q(-a*b, q+1), Q(1, q)]
    den = [1, -a*b, a*a + b*b - 2, -a*b, 1]
    for j in range(ORDER+1):
        coeff = sum(x*moments[j-i] for i, x in enumerate(den) if i <= j)
        check(coeff, num[j] if j < len(num) else 0, "series", q, chi, a, b, j)

    # Clear the denominator of the sine expansion at z=exp(i theta)/sqrt(q).
    # Check z N(z) D(t) - t N(t) D(z) = C (z-t), t=1/(qz), coefficientwise.
    coeffs = {}
    for i, x in enumerate(num, 1):
        for j, y in enumerate(den):
            coeffs[i-j] = coeffs.get(i-j, 0) + Q(x*y, q**j)
            coeffs[j-i] = coeffs.get(j-i, 0) - Q(x*y, q**i)
    c = Q(q-1, q+1)
    for trace in (a, b):
        c *= Q((q+1)**2 - q*trace**2, q**2)
    check({k: v for k, v in coeffs.items() if v}, {1: c, -1: -c/q},
          "density", q, chi, a, b)
    return moments


def main():
    blocks = 0
    for q in PRIMES:
        inert, old = density_moments(q)
        check(good_prime(q, -1, 0, 0), inert, "inert integrals", q)
        for a, b in product(range(-2, 3), repeat=2):
            good_prime(q, 1, a, b)
        bound = isqrt(4*q)
        for delta in (-1, 1):
            values = [old_block(q, a, delta) for a in range(-bound, bound+1)]
            blocks += len(values)
            new_mass(q, delta, values[bound], old)

    # Auxiliary p=t^2 is a polynomial test, not a prime level. At a=2t
    # the j-th power identity has degree <=2j in t after cancelling the Gram
    # norm, so these 2*ORDER+2 points also cover t=+/-sqrt(p) for prime p.
    for root, sign, delta in product(range(2, ORDER+3), (-1, 1), (-1, 1)):
        old_block(root**2, 2*sign*root, delta)
    print(f"Old blocks: {blocks} prime-parameter, {4*ORDER+4} repeated-root")
    print(f"New mass fractions: {2*len(PRIMES)} sign cases")
    print(f"Good-prime series and densities: {len(PRIMES)} inert, "
          f"{25*len(PRIMES)} split trace pairs")
    print(f"Exact moment checks through degree {ORDER}")


if __name__ == "__main__":
    main()
