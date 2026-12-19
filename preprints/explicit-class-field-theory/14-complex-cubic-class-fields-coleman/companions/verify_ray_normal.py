#!/usr/bin/env python3
"""Check the Frobenius test, odd self-duality and nonabelian compression.

Run python3 -BO verify_ray_normal.py using python-flint 0.9.0.
"""
from fractions import Fraction
from itertools import permutations
from math import gcd

from flint import acb, acb_mat, arb, ctx, fmpq_poly, fmpz_poly


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def signed():
    # Q, modulus 3*infinity. At the sign character A^2 = -v.
    # If the array produces the prescribed field and is integral away from
    # two, v = 3(a/b)^2 with b a power of two. Determine the first tensor.
    options = [(a, b) for b in (1, 2, 4, 8, 16, 32, 64) for a in range(1, b+1)
               if gcd(a, b) == 1 and 128*abs(3*a*a-b*b) < b*b]
    check(options == [(37, 64)], "first quadratic input")
    v = Fraction(3*37**2, 64**2)
    check(abs(1-v) < Fraction(1, 128), "small tensor")
    m = 3*8*3*37
    units = {i for i in range(1, m) if gcd(i, m) == 1}
    generated = {1}
    negative = False
    primes = []
    for q in sorted(units-{1}):
        if q in generated or any(q % j == 0 for j in range(2, q)):
            continue
        primes.append(q)
        a = v.numerator*pow(v.denominator, -1, q) % q
        expected = 1 if q % 3 == 1 else q-1
        check(pow(-a, (q-1)//2, q) == expected, ("Frobenius", q))
        negative |= pow(a, (q-1)//2, q) != expected
        while True:
            new = generated | {(i*q) % m for i in generated}
            if new == generated:
                break
            generated = new
        if generated == units:
            break
    check(negative and generated == units and len(units) == 864, "recognition")
    check((128**2*(1+v)/4).denominator == 1, "integral orbit polynomial")
    print("PASS signed ray over Q, generating primes", primes, "and wrong-sign control")


def principal_minors(rows):
    n = len(rows)
    for mask in range(1, 1 << n):
        I = [i for i in range(n) if (mask >> i) & 1]
        A = acb_mat([[rows[i][j] for j in I] for i in I])
        check(abs(A.det()) > 0, ("principal compression", I))
    return (1 << n)-1


def evaluate(poly, z):
    value = acb(0)
    for c in reversed(list(poly)):
        value = value*z+c
    return value


def odd():
    # Q(zeta_7)^+, s(t) = t^2-2. Group arrays use [s^(-j)].
    F = fmpq_poly([-1, -2, 1, 1])
    t = fmpq_poly([0, 1])
    s = t*t-2
    v = fmpq_poly([3060, 8572, 3815])/3**9
    orbit = [v, v(s) % F, v(s)(s) % F]
    check(v(s)(s)(s) % F == v and sum(orbit) == 1, "cyclic trace")
    root, = [z for z, k in fmpz_poly([-1, -2, 1, 1]).complex_roots() if z.real > 1]
    check(sum(abs(evaluate(x, root)-int(i == 0)) for i, x in enumerate(orbit))
          < arb(1)/127, "odd proximity")

    def convolution(A, B):
        return [sum(A[i]*B[(j-i) % 3] for i in range(3)) % F for j in range(3)]

    # Square root of an order-three character means its square. Thus
    # U = (v_0,v_2,v_1)/(v_0,v_1,v_2) in the group algebra.
    a, b, c = orbit
    d = (a**3+b**3+c**3-3*a*b*c) % F
    one, inv, _ = d.xgcd(F)
    check(one == 1, "invertibility")
    inverse = [(r*inv) % F for r in (a*a-b*c, c*c-a*b, b*b-a*c)]
    check(convolution(orbit, inverse) == [1, 0, 0], "inverse")
    U = convolution([a, c, b], inverse)
    check([U[j](s) % F for j in range(3)] == U[1:]+U[:1], "dual orbit")
    check(sum(U) == 1 and convolution(U, [U[0], U[2], U[1]]) == [1, 0, 0],
          "self-duality")
    Y = [evaluate(x, root) for x in U]
    count = principal_minors([[Y[(j-i) % 3] for j in range(3)] for i in range(3)])
    print("PASS odd self-duality, trace and", count, "compressions")


def nonabelian():
    # S3 closure of t^3+t=1. The distinguished root is real.
    F = fmpz_poly([-1, 1, 0, 1])
    check(F.discriminant() == -31 and F(1)*F(-1) != 0, "S3")
    roots = [z for z, k in F.complex_roots()]
    rho, = [z for z in roots if z.real > 0]
    roots = [rho]+[z for z in roots if z.real < 0]
    A = fmpz_poly([20038, 9329, 13673])
    B = fmpz_poly([3599, 1676, 2456])
    check(3*A[0]-2*A[2] == 2**15 and 3*B[0]-2*B[2] == 5885, "quadratic trace")
    w = acb(0, arb(31).sqrt())
    G = list(permutations(range(3)))

    def sign(g):
        return (-1)**sum(g[i] > g[j] for i in range(3) for j in range(i+1, 3))

    def value(g):
        z = roots[g[0]]
        return (evaluate(A, z)+sign(g)*w*evaluate(B, z))/2**16

    def target(g):
        return acb(1, sign(g))/2 if g[0] == 0 else acb(0)

    check(sum(abs(value(g)-target(g)) for g in G) < arb(1)/127, "S3 bound")
    rows = [[value(tuple(g[h.index(j)] for j in range(3))) for h in G] for g in G]
    count = principal_minors(rows)
    print("PASS S3 relative trace and", count, "principal compressions")


if __name__ == "__main__":
    ctx.prec = 256
    signed()
    odd()
    nonabelian()
