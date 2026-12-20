"""Finite checks for split_reductions.tex. Run with Python 3.10+."""
from fractions import Fraction as Q
from math import comb, isqrt, lcm, prod


WEIGHTS = {1: -260, 3: -795, 4: 363, 6: 208}


def check(test, name):
    if not test:
        raise ArithmeticError(name)


def data(p, t):
    check(all(p % u for u in range(2, isqrt(p) + 1)), "prime")
    check((t**3 + t - 1) % p == 0, "root")
    c = (4 + 3*t*t)*pow(5, -1, p) % p
    v = pow(1 - t**5, -1, p)
    W0 = t**5*(v*t**4*pow(c-t, -1, p))**2 % p
    check(W0 != 0 and (2-t-t*t) % p != 0, "units")
    row = [(Q(2), v)]
    for j, k in WEIGHTS.items():
        y = pow(1 + t**j, -1, p)
        row.extend([(Q(k, 11), (1-y) % p), (Q(-k, 11), y)])
    check(len({z for _, z in row} | {0}) == 10, "support")
    return c, v, W0, row


def coefficients(p, t, count):
    c, _, _, row = data(p, t)
    q = pow(t, -1, p)

    def Y(x):
        return (x-c)*pow(t-c, -1, p) % p

    maps = [(q, Y(q*c)), (q**3 % p, Y(q**3*(c-t)))]
    m, w, reciprocal = [], [1], [1]
    for n in range(count):
        z = sum(h.numerator*pow(h.denominator, -1, p)*pow(Y(x), n, p)
                for h, x in row)
        for k, moment in enumerate(m):
            z += comb(n, k)*moment*sum(pow(a, k, p)*pow(b, n-k, p)
                                      for a, b in maps)
        m.append(z*pow(1-pow(q, n, p)-pow(q, 3*n, p), -1, p) % p)
        if n:
            for sign, f in [(-1, w), (1, reciprocal)]:
                f.append(sign*sum(m[j]*f[n-j] for j in range(1, n+1))*pow(n, -1, p) % p)
    return [w, reciprocal]


def determinant(a, p):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in a[1:]], p)
               for j, x in enumerate(a[0])) % p


def check_split():
    p = 2017
    roots = [176, 267, 1574]
    orders = [next(j for j in range(1, p) if pow(t, j, p) == 1) for t in roots]
    check(orders == [63, 288, 672], "orders")
    check(all(pow(x, n, p) != 1 for x in roots for y, n in zip(roots, orders) if y != x),
          "avoidance")
    rows = [r for t in roots for r in coefficients(p, t, 6)]
    check(determinant(rows, p) == 586, "determinant")
    check(sum((x+x*x)*pow(x+x*x-2, -1, p) for x in roots) % p == -5*pow(11, -1, p) % p,
          "normalized trace")
    print("PASS p=2017, orders", orders, "six-row determinant", determinant(rows, p))


def solve(a):
    for i in range(len(a)):
        j = next(j for j in range(i, len(a)) if a[j][i])
        a[i], a[j] = a[j], a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for k, row in enumerate(a):
            if k != i and row[i]:
                a[k] = [x-row[i]*y for x, y in zip(row, a[i])]
    return [row[-1] for row in a]


def weights(p, t):
    check([x for x in range(p) if (x**3+x-1) % p == 0] == [t], "one root")
    c, v, W0, P = data(p, t)
    q = pow(t, -1, p)
    C = [Q(0)]*p
    for b in range(1, 6):
        C[t**b*v % p] -= 2
    for j, k in WEIGHTS.items():
        y = pow(1+t**j, -1, p)
        for b in range(1, j+1):
            for sign in (-1, 1):
                C[sign*t**b*y % p] += Q(k, 11)
    check(sum(C) == 0 and C[0] == 0, "primitive mass")
    mat = [[Q(0)]*p + [x] for x in C]
    for x in range(p):
        for k, e in [(x, 1), (x-1, -1), (q*x-1, 1), (q*(x-1), -1),
                     (q*q*x-q, 1), (q*q*(x-1), -1)]:
            mat[k % p][x] += e
    mat[0] = [Q(1)]*p + [Q(-2)]
    mu = solve(mat)
    check(sum(mu) == -2 and mu[t] == 0, "normalization")
    for x in range(p):
        check(mu[x] - mu[t*x % p] - mu[(t+t**3*x) % p] == dict((z, h) for h, z in P).get(x, 0),
              "original recurrence")
    n = lcm(*(m.denominator for m in mu))
    check(n % 11 == 0 and n % p != 0, "degree")
    branch = pow(W0, n, p)*prod(pow((x-t)*pow(c-t, -1, p), int(n*mu[x]), p)
                                for x in range(p) if x != t) % p
    check(branch == pow(q, int(n*mu[0]), p), "specialization of branch")
    print("PASS p=%d, degree %d, zero mass %s, branch power %d" % (p, n, mu[0], branch))


class Cubic:
    """Triples in F_p[x]/(x^3 - a*x^2 - b*x - c)."""

    def __init__(self, p, a, b, c):
        self.p = p
        self.a, self.b, self.c = a, b, c
        check(all((x**3-a*x*x-b*x-c) % p for x in range(p)), "irreducible cubic")

    def add(self, x, y):
        return tuple((u+v) % self.p for u, v in zip(x, y))

    def scale(self, k, x):
        return tuple(k*u % self.p for u in x)

    def mul(self, x, y):
        a, b, c = self.a, self.b, self.c
        i, j, k = x
        l, m, n = y
        d4 = k*n
        d3 = j*n + k*m + a*d4
        return ((i*l+c*d3) % self.p, (i*m+j*l+c*d4+b*d3) % self.p,
                (i*n+j*m+k*l+b*d4+a*d3) % self.p)

    def power(self, x, k):
        if k < 0:
            check(x != ZERO, "nonzero denominator")
            k %= self.p**3 - 1
        y = ONE
        while k:
            if k % 2:
                y = self.mul(y, x)
            x = self.mul(x, x)
            k //= 2
        return y


ZERO, ONE, GEN = (0, 0, 0), (1, 0, 0), (0, 1, 0)


def independence():
    """Evaluate the group-ring matrix at an additive character of F_(19^3)."""
    F = Cubic(19, 0, -1, 1)
    K = Cubic(11, 8, -9, 1)
    check(K.power(GEN, 19) == ONE, "order nineteen")
    add, scale, mul, power = F.add, F.scale, F.mul, F.power
    roots = [power(GEN, 19**i) for i in range(3)]

    def character(z):
        # Trace of GEN*z, using Tr(1)=3, Tr(GEN)=0, Tr(GEN^2)=-2.
        a, _, c = mul(GEN, z)
        return K.power(GEN, (3*a-2*c) % 19)

    def parameters(t):
        q = power(t, -1)
        c = scale(pow(5, -1, 19), add(scale(4, ONE), scale(3, mul(t, t))))
        u = power(add(t, scale(-1, c)), -1)

        def Y(x):
            return mul(u, add(x, scale(-1, c)))

        b = Y(mul(q, c))
        d = Y(mul(power(q, 3), add(c, scale(-1, t))))
        source = []  # The 22[v] term vanishes in characteristic eleven.
        for j, k in WEIGHTS.items():
            y = power(add(ONE, power(t, j)), -1)
            source.extend([(k, Y(add(ONE, scale(-1, y)))), (-k, Y(y))])
        return q, b, d, source

    params = [parameters(t) for t in roots]
    points = sorted(((x, y) for x in range(-6, 7) for y in range(-6, 7)
                     if abs(x-y) <= 6), key=lambda t: (sum(t), t[1]))
    idx = {s: 2*j for j, s in enumerate(points)}
    last = 2*len(points)
    pivots = {}

    def eliminate(row):
        while row:
            j = min(row)
            a = row.pop(j)
            if a == ZERO:
                continue
            if j not in pivots:
                inv = K.power(a, -1)
                pivots[j] = {k: K.mul(v, inv) for k, v in row.items() if v != ZERO}
                return
            for k, v in pivots[j].items():
                row[k] = K.add(row.get(k, ZERO), K.scale(-1, K.mul(v, a)))

    count = 0
    for x, y in points:
        l = mul(power(params[0][0], x), power(params[1][0], y))
        for i, (dx, dy) in enumerate(((1, 0), (0, 1), (-1, -1))):
            if (x+3*dx, y+3*dy) not in idx:
                continue
            count += 1
            _, b, d, source = params[i]
            row = {last+i: ZERO}
            for k, t in source:
                row[last+i] = K.add(row[last+i], K.scale(-k, character(mul(l, t))))
            for r, v in ((0, ONE), (1, K.scale(-1, character(mul(l, b)))),
                         (3, K.scale(-1, character(mul(l, d))))):
                j = idx[x+r*dx, y+r*dy]
                if i == 2:
                    row[j] = row[j+1] = K.scale(-1, v)
                else:
                    row[j+i] = v
            eliminate(row)
    check(count == 264 and last+3 == len(pivots) == 257, "independent characters")
    print("PASS 264 by 257 character matrix has rank 257 over F_(11^3)")


def parallel():
    from itertools import combinations
    p, zeta = 90641, 6373
    roots = [25765, 67169, 88348]
    check(all(p % j for j in range(2, isqrt(p)+1)), "auxiliary prime")
    check(all((t**3+t-1) % p == 0 for t in roots), "split")
    check(pow(zeta, 11, p) == 1 and zeta != 1, "eleventh root")
    weights = [pow(2-x-x*x, -2, p) for x in roots]
    z = [pow(zeta, j, p) for j in range(11)]
    t = 16*pow(11, -1, p) % p

    def forms(j, d, sign):
        u, v, w = [z[i*sign] for i in j]
        a = t*pow(1+z[sign], -1, p) % p
        b = t*pow(1+z[d*sign], -1, p) % p
        inv = pow(u-v, -1, p)
        return [((b-v*a)*inv % p, (v-w)*inv % p),
                ((u*a-b)*inv % p, (w-u)*inv % p)]

    count = 0
    for j in combinations(range(11), 3):
        for d in range(1, 11):
            X, Y = forms(j, d, 1), forms(j, d, -1)
            # X_i = r+s*x, Y_i = u+v*y. Eliminate xy = weights[2].
            (a, b, c), (f, g, h) = [(r*v, s*u, weights[i]-r*u-s*v*weights[2])
                                    for i, ((r, s), (u, v)) in enumerate(zip(X, Y))]
            det = a*g-f*b
            check(((c*g-h*b)*(a*h-f*c)-weights[2]*det**2) % p, ("pairs", j, d))
            count += 1
    check(count == 1650, "parallel configurations")
    print("PASS 1650 parallel-pair exclusions modulo 90641")


if __name__ == "__main__":
    check_split()
    independence()
    parallel()
    for p, t in [(29, 3), (43, 5), (53, 17)]:
        weights(p, t)
