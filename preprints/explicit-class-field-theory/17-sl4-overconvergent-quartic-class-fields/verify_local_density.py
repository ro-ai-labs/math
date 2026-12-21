#!/usr/bin/env python3
"""Compute the local factors of Paper 17 by finite divisibility chains.

Usage: python3 -B verify_local_density.py [p m phase_order]
The phase order is the order of the class of the middle line in
F_(p^2)^*/F_p^*. Only this order matters. We allow all divisors of p+1.
"""
import argparse
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm, prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def valuation(n, p):
    s = 0
    while n % p == 0:
        s += 1
        n //= p
    return s


def chains(divisors, length, start=1):
    if length == 0:
        yield ()
        return
    for d in divisors:
        if d % start == 0:
            for tail in chains(divisors, length-1, d):
                yield (d, *tail)


def factor(p, m, order):
    """Return rho and the conditional probabilities of the initial chains."""
    if p < 3 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        raise ValueError("p must be an odd prime")
    if m < 2 or order <= 0 or (p+1) % order:
        raise ValueError("need m >= 2 and a positive order dividing p+1")
    q, s = p*p, valuation(m, p)
    div = [d for d in range(1, m+1) if m % d == 0]
    W, B, count = {}, {}, {}
    for d in div:
        W[d] = Fraction(1, q**(m*(m//d-1)//2))
        g = gcd(m//d, p+1)
        B[d] = (q**d-1)//(p+1)*g if (p+1) % (g*order) == 0 else 0
        count[d] = q**d - sum(c for a, c in count.items() if d % a == 0)
    require(sum(count.values()) == q**m, "residue degrees")
    U = {m: Fraction(1)}
    for d in reversed(div[:-1]):
        nxt = sum(c*U[lcm(a, d)] for a, c in count.items() if d % a)
        U[d] = W[d]*nxt/(q**m - W[d]*q**d)
        require(0 < U[d] < 1, "invalid continuation")
    mass = {}
    for D in chains(div, s+1):
        t = min([s] + [j+valuation(m//d, p) for j, d in enumerate(D[1:])])
        prob = Fraction(B[D[0]]*p**t, B[m]*q**sum(m-d for d in D[1:]))
        # Earlier chains include all strict predecessors in divisibility order.
        prob -= sum(x for E, x in mass.items() if all(b % a == 0 for a, b in zip(E, D)))
        require(prob >= 0, "negative initial probability")
        mass[D] = prob
    require(sum(mass.values()) == 1, "initial probabilities")
    mean = sum(x*U[D[-1]]*prod(W[d] for d in D[:-1]) for D, x in mass.items())
    return Fraction((p-1)*(q**m-1), p*m*(q-1)*q**(m-1))*mean, mass


def check_trace_digits():
    """Directly count the two trace digits at m=9, p=3.

    In a Frobenius-permuted integral normal basis, trace on A is a
    unit times the sum of the coefficients. Take a normal basis lifted
    from F_(q^9) and scale it to have trace one. One digit in A_d
    then consists of a coefficient string with period dividing d.
    Use ordinary coefficient digits in this basis, not Teichmuller
    representatives. The orbit lengths of the truncations agree.
    """
    p, m = 3, 9
    for a, b in ((1, 1), (1, 3), (1, 9), (3, 3), (3, 9), (9, 9)):
        # Only the component transverse to Z_3 matters. Enumerate one
        # coefficient string at a time and convolve their sum histograms.
        def histogram(d, weight):
            counts = [0]*9
            for z in product(range(p), repeat=d):
                counts[weight*(m//d)*sum(z) % 9] += 1
            return counts
        u, v = histogram(a, 1), histogram(b, 3)
        hits = sum(c*v[-j % 9] for j, c in enumerate(u))
        for order in (1, 2, 4):
            _, mass = factor(p, m, order)
            actual = sum(x for (_, j, k), x in mass.items() if a % j == 0 and b % k == 0)
            # d1|a already requires the residue beta to be in the degree-a
            # field. For m=9 every relevant power is prime to p+1.
            residue = Fraction(9**a-1, 9**m-1)
            expected = residue*Fraction(hits*p**(a+b), p**(4*m-2))
            require(actual == expected, "two-digit normal basis check")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", nargs="*", type=int, metavar="integer")
    args = parser.parse_args()
    if args.parameters:
        if len(args.parameters) != 3:
            parser.error("provide p, m and phase order together")
        print(factor(*args.parameters)[0])
        return
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        q = p*p
        for order in range(1, p+2):
            if (p+1) % order:
                continue
            rho, _ = factor(p, 2, order)
            square = (p+1) % (2*order) == 0
            conditional = Fraction(q*q+1, 2*q*(q+1)) if square else Fraction(q+1, 2*q)
            require(rho == Fraction(p-1, p)*conditional, "quartic density")
    for order in (1, 2, 4):
        rho, mass = factor(3, 3, order)
        require(rho == Fraction(968549036, 3922566021), "sextic density")
        require(27*mass[1, 1] == mass[1, 1]+mass[1, 3], "trace condition")
    check_trace_digits()
    print("Quartic densities, sextic density at 3 and both trace digits at m=9 passed.")


if __name__ == "__main__":
    main()
