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


def rank(a, p):
    """Row reduction over the auxiliary residue field."""
    row = 0
    for i in range(len(a[0])):
        for j in range(row, len(a)):
            if a[j][i] % p:
                break
        else:
            continue
        a[j], a[row] = a[row], a[j]
        b = a[row] = [(x*pow(a[row][i], -1, p)) % p for x in a[row]]
        for k, v in enumerate(a):
            if k != row and v[i]:
                a[k] = [(x - v[i]*y) % p for x, y in zip(v, b)]
        row += 1
        if row == len(a):
            break
    return row


def branch_certificate():
    from itertools import combinations, permutations
    p, zeta = 90641, 6373
    roots = [25765, 67169, 88348]
    check(all(p % j for j in range(2, isqrt(p)+1)), "auxiliary prime")
    check(all((t**3+t-1) % p == 0 for t in roots), "split")
    check(pow(zeta, 11, p) == 1 and zeta != 1, "eleventh root")
    weights = [pow(2-t-t*t, -2, p) for t in roots]
    def mons(n):
        return [(i,j,n-i-j) for i in range(n+1) for j in range(n+1-i)]
    q, d = mons(2), mons(4)
    def mul(f, g):
        return tuple(a+b for a,b in zip(f,g))
    v = mons(1)
    def quadratic(X, Y, w2):
        f = {m:0 for m in q}
        for i,x in enumerate(X):
            for j,y in enumerate(Y):
                f[mul(v[i], v[j])] += x*y
        f[(0,0,2)] -= w2
        return [[next((f[m] % p for m in q if mul(m,k)==n),0) for n in d]
                for k in q]
    count = 0
    for a,b in permutations(range(2,6),2):
        for js in combinations(range(1,11),3):
            pts = (0,)+js
            if pts != min(tuple(sorted((x-j)%11 for x in pts)) for j in pts):
                continue
            rows = [[pow(zeta, j*u, p) for u in (1,-1,a,-a,b,-b)] +
                    [16*pow(11,-1,p) % p] for j in pts]
            check(rank(rows, p) == 4 and [r[:4] for r in rows] ==
                  [[int(i==j) for j in range(4)] for i in range(4)], "pivots")
            # Basis order for mons(1) is (Z,Y,X).
            X = [[r[6],-r[5],-r[4]] for r in rows]+[[0,0,1],[0,1,0]]
            forms = [v for i in range(3) for v in quadratic(X[2*i],X[2*i+1],weights[i])]
            check(rank(forms, p) == 15, ("quartics", a,b,pts))
            count += 1
    check(count == 360, "cases")
    print("PASS", count, "four-zero exclusions modulo", p)


if __name__ == "__main__":
    check_split()
    branch_certificate()
    for p, t in [(29, 3), (43, 5), (53, 17)]:
        weights(p, t)
