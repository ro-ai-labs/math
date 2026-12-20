"""Certify a full anti-unit basis by short-vector enumeration.

Run with Python 3 and python-flint. The arithmetic input is the degree-18
polynomial, relative power basis and Galois action proved in the text.
"""
from fractions import Fraction
from itertools import product

from flint import arb, ctx, fmpz_poly


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def embeddings():
    polynomial = fmpz_poly([1, 0, -5, -3, 11, 13, -9, -20, 7, 29,
                            7, -20, -9, 13, 11, -3, -5, 0, 1])
    rows = []
    for z, m in polynomial.complex_roots():
        check(m == 1, "simple root")
        t = z+1/z
        # The trace cubic gives beta^2=d*beta+e. Use beta^3=beta+1.
        check(abs(t+2) > 0, "trace denominator")
        d = (t*t-3)/(t+2)
        e = (-t**3+5*t+3)/(t+2)
        check(abs(d*d+e-1)>0, "recover beta")
        beta = (1-d*e)/(d*d+e-1)
        check((beta**3-beta-1).contains(0), "power basis")
        rows.append([z**i*beta**j for i in range(6) for j in range(3)])
    check(len(rows) == 18, "all embeddings")
    return rows


def log_bound(rows):
    # Take the three roots of one of the cubic factors over K(u).
    six = [v for v in rows if v[1].imag < -arb(1)/2]
    check(len(six) == 6, "places above the complex embedding")
    beta = six[0][1]
    u = (beta**2+(beta**4-4).sqrt())/2
    A, B = beta+(1-beta**2)*u, -(1-beta**2)*u
    logs = []
    for v in six:
        z = v[3]
        if (z**3-A*z*z-u*B*z+u).contains(0):
            logs.append(abs(z).log())
    check(len(logs) == 3, "one cyclic orbit")
    check(any(all(a < sign*l < b for l, (a, b) in zip(sorted(logs, key=lambda x: float(sign*x)),
               [(arb(-164)/1000,arb(-163)/1000), (arb(-74)/1000,arb(-73)/1000),
                (arb(602)/1000,arb(603)/1000)])) for sign in (-1, 1)), "log intervals")
    check(any(2*abs(t)>sum(map(abs, logs)) for t in logs), "log basis")
    for signs in product([-1, 1], repeat=3):
        length = 6+4*sum(sum(signs[i]*logs[(i+j)%3] for i in range(3)).cosh()
                         for j in range(3))
        check(length < arb(211)/10, "log cube")
    print("PASS log cube, all eight squared lengths below 21.1")


def minorant(rows, scale):
    g = [[0]*18 for _ in range(18)]
    for i in range(18):
        for j in range(i+1):
            c = scale*sum((v[i]*v[j].conjugate()).real for v in rows)
            a = round(float(c))
            check(abs(c-a) < 1, "Gram enclosure")
            g[i][j] = g[j][i] = a-18*(i == j)
    return g


def enumerate_ball(g, bound):
    # Exact LDL^t factorization with unit lower triangular L.
    n = len(g)
    d = [0]*n
    l = [[Fraction(0)]*n for _ in range(n)]
    for j in range(n):
        d[j] = g[j][j]-sum(l[j][k]**2*d[k] for k in range(j))
        check(d[j] > 0, "positive definite")
        l[j][j] = Fraction(1)
        for i in range(j+1, n):
            l[i][j] = (g[i][j]-sum(l[i][k]*l[j][k]*d[k] for k in range(j)))/Fraction(d[j])
    a = [0]*n

    def visit(i, budget):
        if i < 0:
            yield tuple(a)
            return
        c = -sum(l[j][i]*a[j] for j in range(i+1, n) if a[j])
        for x, step in ((c//1, -1), (c//1+1, 1)):
            while d[i]*(x-c)**2 <= budget:
                a[i] = x
                yield from visit(i-1, budget-d[i]*(x-c)**2)
                x += step

    yield from visit(n-1, bound)


def main():
    ctx.prec = 220
    rows = embeddings()
    log_bound(rows)
    scale = 2**20
    g = minorant(rows, scale)
    count, possible = 0, set()
    # The involution fixes beta and takes z to its inverse.
    v = rows[0]
    w = [v[3]**(-i)*v[1]**j for i in range(6) for j in range(3)]
    for a in enumerate_ball(g, Fraction(211, 10)*scale):
        count += 1
        value = sum(m*x for m, x in zip(a, v))
        involute = sum(m*x for m, x in zip(a, w))
        if (value*involute-1).contains(0):
            possible.add(a)
    check(count == 27 and possible == {(s,)+(0,)*17 for s in (-1, 1)}, "short vectors")
    print("PASS 27 short vectors including zero, only +/-1 survive y*c(y)=1")


if __name__ == "__main__":
    main()
