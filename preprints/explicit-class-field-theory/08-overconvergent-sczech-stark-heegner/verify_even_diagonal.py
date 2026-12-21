#!/usr/bin/env python3
"""Paper 08. Check the two parity tests for the diagonal-class theorem.

Run with python3 -BO verify_even_diagonal.py. All arithmetic is integral.
The entries are logarithms of Frobenius sums divided by 11, modulo 11,
in the primitive modular-symbol normalizations of the manuscript.
"""

from math import gcd, isqrt


INF, ZERO = (1, 0), (0, 1)
# Row order (0,1), (1,0), ..., (1,10).
EVEN = (2, -2, 0, -10, -5, 5, 10, 10, 5, -5, -10, 0)
ODD = (0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0)
# T, U, power for the integral Pell convention, and b, x, y.
TESTS = {
    316: (160, 9, 2, 4, 8, 2),
    321: (430, 24, 1, 3, 5, 10),
    469: (65, 3, 3, 9, 2, 8),
    568: (286, 12, 1, 5, 7, 10),
}
# alpha = u + v*sqrt(D), field of the genus character = K(sqrt(e)).
AUXILIARY = {
    316: (0, 1, -79, 2),
    321: (107, 6, -107, 1),
    469: (21, 1, -7, 2),
    568: (142, 6, -71, 2),
}


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


def edges(start, end):
    """Signed g with sum sign*g({infinity}-{0}) = {end}-{start}."""
    for sign, (a, c) in ((1, end), (-1, start)):
        scale = gcd(a, c)
        a, c = a//scale, c//scale
        while c:
            if c < 0:
                a, c = -a, -c
            d = pow(a, -1, c)
            if 2*d > c:
                d -= c
            b = (a*d-1)//c
            check(a*d-b*c == 1 and abs(d) < c, "Farey predecessor")
            yield sign, a, b, c, d
            a, c = b, d


def symbol(table, c, d):
    if c % 11:
        return table[1 + d*pow(c, -1, 11) % 11]
    check(d % 11, "zero Manin row")
    return table[0]


def path(table, start, end):
    return sum(s*symbol(table, c, d) for s, _, _, c, d in edges(start, end))


def check_table(table, parity):
    check(gcd(*table) == 1, "nonprimitive symbol")
    for a, b, c, d in [(1, 0, 0, 1)] + [(0, -1, 1, j) for j in range(11)]:
        u = symbol(table, c, d)
        check(u + symbol(table, d, -c) == 0, "S")
        check(u + symbol(table, d, d-c) + symbol(table, d-c, -c) == 0, "ST")
        check(symbol(table, -c, d) == parity*u, "parity")
        check(path(table, (-d, 11*b), (-c, 11*a)) == -u, "W11")
        for n in (3, 11):
            total = sum(path(table, (b+j*d, n*d), (a+j*c, n*c)) for j in range(n))
            if n == 3:
                total += path(table, (n*b, d), (n*a, c))
            check(total == (-u if n == 3 else u), ("Hecke", n))


def representatives(D):
    """Number the six cycles in the same order as in Theorem 'six'."""
    reps = []
    index = {}
    s = isqrt(D)
    for B in range(1, s+1):
        for a in range(1, s+1):
            if not (s-B < 2*a <= s+B) or (B*B-D) % (4*a):
                continue
            for A in (a, -a):
                C = (B*B-D)//(4*A)
                form = (A, B, C)
                if gcd(A, B, C) != 1 or form in index:
                    continue
                Q = form
                while Q not in index:
                    index[Q] = len(reps)
                    h, j, k = Q
                    n = ((s+j)//(2*abs(k)))*(1 if k > 0 else -1)
                    Q = (k, 2*k*n-j, h-j*n+k*n*n)
                check(Q == form, "cycle")
                reps.append(form)
    inverse = [index[C, B, A] for A, B, C in reps]
    negative = [index[-C, B, -A] for A, B, C in reps]
    check(inverse == [3, 2, 1, 0, 4, 5], "inversion")
    check(negative == [2, 3, 0, 1, 5, 4], "negation")
    check([negative[i] for i in inverse] == [1, 0, 3, 2, 5, 4], "infinite class")
    return reps


def masses(table):
    # The affine coordinate is t = -z. The cusp divisor is {infinity}-{0}.
    m = [path(table, (-a, 121), INF) for a in range(121)]
    check(sum(m) == sum(m[::11]) == table[0], "total mass")
    for j in range(11):
        check(sum(m[j::11]) == path(table, (-j, 11), INF), "refinement")
    return [v*(1+(a % 11 == 0)) for a, v in enumerate(m)]


def logarithm(u):
    """log_11(u)/11 modulo 11 for an integer unit."""
    check(u % 11 != 0, "nonunit")
    return -(pow(u, 10, 121)-1)//11


def projected(Q, T, U, base, mu):
    A, B, C = Q
    r, s = base
    end = (((T-B*U)//2)*r-C*U*s, A*U*r+((T+B*U)//2)*s)

    def value(x, y):
        return A*x*x+B*x*y+C*y*y

    total = 0
    for sign, a, b, c, d in edges(base, end):
        for j, mass in enumerate(mu):
            numerator = value(a*j+b, c*j+d)
            denominator = value(b*j-a, d*j-c)
            total += sign*mass*(logarithm(numerator)-logarithm(denominator))
    return total*pow(2, -1, 11) % 11


def verify(D):
    T, U, power, b, x, y = TESTS[D]
    check(pow(D, 5, 11) == 10, "inertness")
    u, v, e, r = AUXILIARY[D]
    check(u*u-D*v*v == e*r*r < 0 and e*r % 11 != 0, "auxiliary norm")
    check(T*T-D*U*U == 4 and all(isqrt(D*v*v+4)**2 != D*v*v+4
                                 for v in range(1, U)), "fundamental unit")
    a, c = T, U
    for _ in range(1, power):
        check(a % 2 or c % 2, "smaller Pell power")
        a, c = (T*a+D*U*c)//2, (T*c+U*a)//2
    check(a % 2 == c % 2 == 0 and a*a-D*c*c == 4, "Pell power")
    forms = representatives(D)
    even = [b, b, -b, -b, 0, 0]
    odd = [x, -x, -x, x, y, -y]
    for table, expected in ((EVEN, even), (ODD, odd)):
        m = masses(table)
        for A, B, factor in ((T, U, 1), (a, c, power)):
            for base in (INF, ZERO):
                vals = [projected(Q, A, B, base, m) for Q in forms]
                check(vals == [factor*r % 11 for r in expected], (D, table, base, vals))
    check(b % 11 and (x-y) % 11 and (x+y) % 11, (D, "Fourier coefficient"))
    if D == 469:
        check(forms[4] == (1, 21, -7) and forms[0] == (5, 13, -15), "genus classes")
        check(pow(-7, 2, 5) == 4, "class 0 has nontrivial genus character")
        check(sum(odd[i] for i in (4, 1, 2)) % 11 == 4, "principal genus trace")
    print(f"D={D}  Pell power {power}  b={b}  x={x}  y={y}")


if __name__ == "__main__":
    check_table(EVEN, 1)
    check_table(ODD, -1)
    for discriminant in (316, 321, 469, 568):
        verify(discriminant)
