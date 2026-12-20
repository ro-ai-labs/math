"""Exact check of two Fourier differences in the second-trace argument.
Use Python 3.10+ without third-party packages. Triples denote elements
of Z[theta] in the basis 1, theta, theta^2.
"""

def check(test, why):
    if not test:
        raise ArithmeticError(why)


def scalar(n, a):
    return tuple(n*x for x in a)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def sub(a, b):
    return add(a, scalar(-1, b))


def mul(a, b):
    c = [0]*5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for j in (4, 3):  # theta^3 = 1-theta
        c[j-3] += c[j]
        c[j-2] -= c[j]
    return tuple(c[:3])


def power(a, n):
    check(n >= 0, "power")
    v = ONE
    for _ in range(n):
        v = mul(v, a)
    return v


ZERO = (0, 0, 0)
ONE = (1, 0, 0)
THETA = (0, 1, 0)
L = power(THETA, 5)
LINV = power((1, 0, 1), 5)


def lam(n):
    return power(L if n >= 0 else LINV, abs(n))


def h(j):
    """Return coefficient and exponent in the Laurent monomial h_j."""
    j %= 11
    return [(lam(3), -6), (LINV, 4), (scalar(-1, ONE), 1),
            (lam(2), -4), (ONE, 0), (LINV, 2)][min(j, 11-j)]


def difference_row(j):
    """F_j as a Laurent polynomial in X, represented by a dictionary."""
    row = {}

    def put(n, v):
        row[n] = add(row.get(n, ZERO), v)

    for i in range(11):
        u, m = h(i)
        v, n = h(2*j-i)
        put(m+n, mul(add(L, ONE), mul(u, v)))
    u, m = h(2*j)
    put(9-m, scalar(2, mul(sub(lam(2), ONE), mul(u, lam(m-5)))))
    u, m = h(j)
    put(2*m, mul(sub(ONE, L), mul(u, u)))
    e = [6, -4, -1, 4, 0, -2][j]
    put(2*e, scalar(2, mul(sub(ONE, L), lam(-e))))
    return row


def polynomial(i, j, shift, degree):
    r, s = difference_row(i), difference_row(j)
    c = [ZERO]*(degree+1)
    for k in set(r) | set(s):
        v = sub(r.get(k, ZERO), s.get(k, ZERO))
        if v != ZERO:
            check(0 <= k+shift <= degree, "degree bounds")
            c[k+shift] = v
    check(c[-1] != ZERO and c[0] != ZERO, "exact degrees")
    # Divide by X^2-theta X+lambda using its monic leading coefficient.
    a = c.copy()
    while len(a) > 2:
        t = a.pop()
        a[-1] = add(a[-1], mul(t, THETA))
        a[-2] = sub(a[-2], mul(t, L))
    check(a == [ZERO, ZERO], "quadratic divisibility")
    return c


def reduction(c):
    return [(a+6*b+36*d) % 13 for a, b, d in c]


def gcd13(a, b):
    a, b = a.copy(), b.copy()
    while b:
        while len(a) >= len(b):
            shift = len(a)-len(b)
            t = a[-1]*pow(b[-1], -1, 13)
            for i, x in enumerate(b):
                a[shift+i] = (a[shift+i]-t*x) % 13
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    return [x*pow(a[-1], -1, 13) % 13 for x in a]


def chi(j):
    return 0 if j % 11 == 0 else (1 if pow(j, 5, 11) == 1 else -1)


def check_traces():
    """Recover both corrected rows from E and the third translates from W."""
    def E(j):
        # Sign, zeta exponent, lambda exponent, X exponent
        if not j % 11:
            return 1, 0, 0, 0
        return -1, 3*j**3+8*j**2+9*j, (chi(j)-1)//2, -chi(j)

    for sign in (1, -1):
        mlist = (sign, sign, -2*sign)
        for j in range(11):
            k = -j if any((j+m) % 11 == 0 for m in mlist) else j
            s, z, r, d = 1, -8*sign, 0, 0
            for m in mlist:
                for eps in (1, -1):
                    a, b, c, u = E(eps*m-k)
                    s *= a
                    z += eps*b
                    r += eps*c
                    d += eps*u
            if sign < 0:  # invert the substitution X -> lambda/X
                r, d = r+d, -d
            check(z % 11 == 0 and h(j) == (scalar(s, lam(r)), d), "corrected row")
    for j in range(11):
        shifts = [m+k for m in (1, 1, -2) for k in (j, -j)]
        z = sum(-5*k**3-k for k in shifts)
        ex = sum(chi(k) for k in shifts)
        check((z-16) % 11 == 0 and ex == [6, -4, -1, 4, 0, -2][min(j, 11-j)],
              "extra pair")
    check(all(chi(-m-n) == 1 for m in (1, 1, -2) for n in (1, 1, -2)),
          "determinant labels")
    print("PASS both corrected trace rows and all 11 paired terms.")


def check_generator():
    # Coordinates a+bw in the quadratic algebra, w^2 = (1+theta^2)w-theta.
    p = [(ONE, ZERO)]
    for _ in range(6):
        a, b = p[-1]
        p.append((scalar(-1, mul(THETA, b)), add(a, mul((1, 0, 1), b))))

    def evaluate(coeffs):
        v = (ZERO, ZERO)
        for c, (a, b) in zip(coeffs, p):
            v = (add(v[0], scalar(c, a)), add(v[1], scalar(c, b)))
        return v

    check(evaluate([1, 0, -1, 1]) == (THETA, ZERO), "recover theta")
    check(evaluate([1, -1, -1, 2, 0, -1, 1]) == (ZERO, ZERO), "sextic")
    print("PASS integral generator, theta = w^3-w^2+1.")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def check_signs():
    """Unimodular triangles, clearing denominators before comparison."""
    delta = (5, -2, 1)
    A, B, U, W = (-1, -2, 1), (0, -1, -2), (0, 0, -1), (-1, 0, 0)

    def beta(rows, signed=False):
        a, b, c = rows
        det = dot(a, cross(b, c))
        check(abs(det) == 1, "unimodular")
        v = [scalar(det, col) for col in [cross(b, c), cross(c, a), cross(a, b)]]
        squares = ZERO
        for u in v:
            squares = add(squares, mul(u, u))
        denominator = scalar(48*11**3, mul(v[0], mul(v[1], v[2])))
        numerator = ZERO
        for h in range(1, 11):
            if signed or chi(h) == 1:
                d = ZERO
                for u, row in zip(v, rows):
                    d = add(d, scalar(2*(h*dot(row, delta) % 11)-11, u))
                term = mul(d, sub(mul(d, d), scalar(121, squares)))
                numerator = add(numerator, scalar(-det*chi(h), term))
        check(denominator != ZERO, "constant term denominator")
        return numerator, denominator

    def compare(first, second, n, d):
        a, b = first
        c, f = second
        check(scalar(d, sub(mul(a, f), mul(c, b))) == mul(n, mul(b, f)),
              "triangle difference")

    C = (722, -49, 107)
    compare(beta((A, B, U), True), beta((B, U, W), True), C, 1452)
    for p, sign, a, b, n, d, turns in (
            (13, -1, (-3, -1, 0), (-3, -3, -1), (1480, 343, -749), 18876, -9),
            (17, 1, (-2, 1, 0), (-2, -2, 1), (-1799, 196, -428), 12342, -3)):
        compare(beta((a, U, W)), beta((a, b, W)), n, d)
        check(sub(scalar(d*(sign-p), C), scalar(2*p*1452, n)) ==
              scalar(turns*1452*d, ONE), "smoothing signs")
    print("PASS six triangle sums and smoothing signs at 13 and 17.")


def main():
    check_signs()
    check_traces()
    check_generator()
    check(mul(L, LINV) == ONE and mul(L, add(L, scalar(3, ONE))) == mul(THETA, THETA),
          "cubic identities")
    check((6**3+6-1) % 13 == 0 and reduction([L]) == [2], "reduction")
    a = reduction(polynomial(3, 1, 8, 16))
    b = reduction(polynomial(5, 2, 6, 15))
    check(a == [12, 0, 0, 9, 11, 2, 1, 0, 1, 0, 10, 0, 3, 0, 8, 2, 3], "first difference")
    check(b == [4, 0, 5, 2, 2, 0, 1, 0, 1, 3, 7, 5, 5, 0, 0, 12], "second difference")
    check(gcd13(a, b) == [2, 7, 1], "residual gcd")
    print("PASS exact quadratic divisibility, degrees 16 and 15, gcd X^2+7X+2 modulo 13.")


if __name__ == "__main__":
    main()
