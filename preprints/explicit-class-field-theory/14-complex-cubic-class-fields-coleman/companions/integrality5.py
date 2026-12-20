"""A Gram test for integrality of the period-five mixed tables.

Run python3 -BO integrality5.py with python-flint 0.9.0. The input
candidates are assumed to transform by translations, to have modulus
one above the real place and to be integral after multiplying by 6480.
"""
from functools import lru_cache
from itertools import product

from flint import acb, arb, ctx, nmod_poly

from units5 import analytic, embedding
from verify_cyclic_trace import require

N, H = 16531, 6480
G = tuple(product(range(2), range(12), range(270)))


def index(i, j, k):
    return ((i % 2)*12+j % 12)*270+k % 270


def residue(j, k):
    u = pow(32, j, 61)
    return u+61*((pow(6, k, 271)-u)*pow(61, -1, 271) % 271)


def dft(x, inverse=False):
    a = list(x)
    for n, step in ((270, 1), (12, 270), (2, 3240)):
        for i in range(0, H, step*n):
            for j in range(i, i+step):
                s = slice(j, j+n*step, step)
                a[s] = acb.dft(a[s], inverse=inverse)
    return a


@lru_cache(None)
def trace_data(prec, degree):
    # Recover the traces at exponents 0,1,2 directly from those at -r,1-r,2-r.
    b, real = embedding()
    r = 60+33*degree
    scale = H**degree
    entries = [(scale*b**i, arb(0, (H*scale*real**i).upper()))
               for i in range(-r, 3-r)]
    coeffs = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for _ in range(r):
        coeffs.append(tuple(u+v for u, v in zip(coeffs[-3], coeffs[-2])))
    return entries, coeffs[-3:]


def reconstruct(z, degree):
    entries, weights = trace_data(ctx.prec, degree)
    trace = [(2*(z*b).real+error).unique_fmpz() for b, error in entries]
    require(None not in trace, "trace enclosure")
    u, v, w = [sum(a*b for a, b in zip(row, trace)) for row in weights]
    t = 5*u-6*v+4*w, -6*u-2*v+9*w, 4*u+9*v-6*w
    d = 23*H**degree
    require(all(x % d == 0 for x in t), ("integrality", degree, t))
    return tuple(int(x//d) for x in t)


def moment(u, fv, degree):
    # C(a)=sum_g u(g) v(g+a), with fv the Fourier transform of v.
    fu = dft(u[index(-i, -j, -k)] for i, j, k in G)
    values = dft([a*b for a, b in zip(fu, fv)], inverse=True)
    return [reconstruct(z, degree) for z in values]


def product_cyclic(u, v, mod):
    n = len(u)
    return [sum(x*v[(i-j) % n] for j, x in enumerate(u)) % mod for i in range(n)]


def norm_gcd(C, p, sign):
    # Evaluate the order-two variable at sign. Reduce cells in
    # F_p[X,Y]/(X^12-1,Y^270-1) by norms successively in beta and X.
    mod = nmod_poly([-1]+[0]*269+[1], p)
    a, b, c = [[nmod_poly([C[index(0, j, k)][l]+sign*C[index(1, j, k)][l]
                           for k in range(270)], p)
                for j in range(12)] for l in range(3)]

    def mul(u, v):
        return product_cyclic(u, v, mod)

    def add(u, v):
        return [s+t for s, t in zip(u, v)]

    # det multiplication by a + b*beta + c*beta^2.
    t = add(a, c)
    lhs = add(add(mul(a, mul(t, t)), mul(b, mul(b, b))), mul(c, mul(c, c)))
    rhs = mul(b, add(add(mul(a, b), [3*x for x in mul(a, c)]), mul(c, c)))
    w = [s-t for s, t in zip(lhs, rhs)]
    for _ in range(2):
        v, u = w[::2], w[1::2]
        x, y = mul(v, v), mul(u, u)
        w = [s-t for s, t in zip(x, y[-1:]+y[:-1])]
    a, b, c = w
    return (a**3+b**3+c**3-3*a*b*c).gcd(mod)


def tables(z):
    eps = arb(0, arb("1e-150").upper())
    pad = acb(eps, eps)
    return [[z[d*residue(j, k) % N]**(1-2*i)+pad for i, j, k in G]
            for d in (1, 61, 271)]


def verify(z):
    values = tables(z)
    x = values[0]
    probes = [[a*x[index(i, j, k+r)] for a, (i, j, k) in zip(x, G)]
              for r in (1, 2)]
    squares = [[v*v for v in y] for y in probes]
    gram = []
    for y in probes:
        fy = dft(y)
        gram.append(moment(y, fy, 4))
        for v in squares:
            moment(v, fy, 6)
        for v in values:
            moment(v, fy, 3)
    c, d = gram
    require(c[0] == (26215, -1321, -13960) and d[0] == (-5893, 3040, 1062),
            "Gram samples")
    print("PASS 12 integral correlations of length 6480")
    for p in (2, 3):
        for s in (1, -1):
            require(norm_gcd(c, p, s).degree() == 0, ("Gram unit", p, s))
    print("PASS first Gram invertible at 2 and 3")
    for s, expected in ((1, [14, 10, 10, 2, 2, 0]), (-1, [24, 17, 12, 8, 2, 0])):
        g = norm_gcd(c, 5, s)
        degrees = [g.degree()]
        for t in range(5):
            e = [tuple(a+t*b for a, b in zip(u, v)) for u, v in zip(d, c)]
            g = g.gcd(norm_gcd(e, 5, s))
            degrees.append(g.degree())
        require(degrees == expected, ("Gram generation", s))
        print("PASS successive gcd degrees at 5", s, degrees)


if __name__ == "__main__":
    with ctx.workprec(768):
        verify(analytic())
