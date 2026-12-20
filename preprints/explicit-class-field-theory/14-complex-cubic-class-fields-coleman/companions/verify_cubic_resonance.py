"""Finite integer and complex ball checks for cubic_resonance.tex."""
from fractions import Fraction
from itertools import product

from flint import acb, arb, ctx

from verify_angular_nonvanishing import norm, require
from verify_lambert_ideals import character


def local():
    p = 13
    require([a for a in range(p) if (a**3+a-1) % p == 0] == [6], "degree one")
    require(norm(6, -2, -3) == 13 and character(6) == -1, "generator")
    # Fix a,b modulo p, varying the two higher digits only changes
    # which lift of a linear zero stays zero.
    inv = pow(11, -1, p)
    for a, b in product(range(p), repeat=2):
        l = -(b+2*a)*inv % p
        norms = [norm(a, l, h) for h in range(p*p)]
        same = int((b-6*a) % p == 0)
        both = int(a == b == 0)
        require(sum(t % p == 0 for t in norms) == p*(1+same-both), "local zero")
        require(sum(t % p == 0 and t % (p*p) != 0 for t in norms) ==
                (p-1)*(1-both), "local valuation one")

    def chi33(t):
        return character(t)*(0, 1, -1)[t % 3]

    for t, expected in ((1, [8712, 8712]), (13, [-1472328, -2944656])):
        m = 33*t
        v, w = (27, 20) if t == 1 else (291, 383)
        require(v % 3 == 0 and (v//3+2) % 11 == 0 and (v//3-6) % t == 0,
                "three lifts")
        require((w+1) % 3 == (w+2) % 11 == (w-6) % t == 0, "last lift")
        sums = [sum((2*j-m)*(2*k-m)*chi33((j+v0*k)//t)
                    for j in range(1, m) for k in range(1, m) if (j+v0*k) % t == 0)
                for v0 in (v, w)]
        require(sums == expected, "cotangent sums")
        print("PASS integer sums", m, sums)
    r0 = 1 - Fraction(1, p) - Fraction(1, p**3)
    r1 = Fraction(p-1, p**2)*(1+Fraction(1, p**2))
    require(r0 == Fraction(2027, 2197) and r1/r0 + Fraction(1, 13) > 0,
            "ratio response")
    for sign in (-1, 1):
        # 7/(8-z) = (8+i*sign)/9, z = (16+i*sign*63)/65.
        a, b = 8*65-16, -sign*63
        require(16**2+63**2 == 65**2 and 8*a-sign*b == 7*65*9 and
                8*b+sign*a == 0, "rotation")
    print("PASS local projections", r0, r1)


def finite_average():
    # Keep one Fejer factor at 2 of length four and the linear factor
    # at 13. Average a polynomial with frequencies n <= 26 at Q = 3^9.
    Q = 3**9
    m = Q//3
    require(26*8*13 < Q//6, "frequency cutoff")
    labels = {}
    t = 1
    for j in range(m):
        labels[t] = labels[-t % Q] = j
        t = 2*t % Q
    require(len(labels) == 2*m, "primitive parameterization")
    roots = [(acb(2*j)/m).exp_pi_i() for j in range(m)]
    z, x = acb(0, 1), acb(0, 1)/2
    indices = [n for n in range(1, 27) if n % 3]
    sums = {n: acb(0) for n in indices}
    for j in range(m):
        if j % 3 == 0:
            continue
        def value(n):
            return roots[(-j*labels[n]) % m]
        y = value(2)*z.conjugate()
        weight = abs(1+y+y*y+y**3)**2/4 * (1+2*(x*value(13).conjugate()).real)
        for n in indices:
            sums[n] += weight*value(n)
    for n in indices:
        expected = acb(0)
        for a in range(4):
            for b in range(2):
                if n == 2**a*13**b:
                    expected = z**a*x**b*(4-a)/4
        require(abs(sums[n]/(2*Q//9)-expected) < arb(10)**-44, ("weight", n))
    print("PASS 18 weighted averages at Q =", Q)


if __name__ == "__main__":
    ctx.prec = 192
    local()
    finite_average()
