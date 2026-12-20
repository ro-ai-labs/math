"""Short Fourier product certificate for elliptic gamma units at period five.

Run python3 -BO resolvents5.py with python-flint 0.9.0.
"""
from functools import lru_cache
from itertools import product
from math import gcd, lcm

from flint import acb, arb, ctx, fmpz_poly

from units5 import analytic, embedding, recognize
from phase45 import orbit
from verify_cyclic_trace import require

N, A = 16531, 11355
D = (2, 12, 270)
H, L = 6480, 540
G = tuple(product(*(range(d) for d in D)))
GEN = (G[3240], G[270], G[1])
ZERO = G[0]
DIV = (1, 61, 271)


def scale(t, u):
    return (t*u[0] % 2, t*u[1] % 12, t*u[2] % 270)


def add(u, v):
    return ((u[0]+v[0]) % 2, (u[1]+v[1]) % 12, (u[2]+v[2]) % 270)


def order(u):
    return lcm(*(m//gcd(m, v) for m, v in zip(D, u)))


def residue(g):
    _, j, k = g
    x = pow(32, j, 61)
    y = pow(6, k, 271)
    return x+61*((y-x)*pow(61, -1, 271) % 271)


def dft(values, inverse=False):
    a = list(values)
    for n, step in [(270, 1), (12, 270), (2, 3240)]:
        for i in range(0, H, step*n):
            for j in range(i, i+step):
                s = slice(j, j+n*step, step)
                a[s] = acb.dft(a[s], inverse=inverse)
    return dict(zip(G, a))


def characters(z):
    require(len({residue(g) for g in G}) == 3240 and
            {r*pow(A, i, N) % N for r in {residue(g) for g in G} for i in range(5)}
            == {r for r in range(N) if gcd(r, N) == 1}, "CRT")
    return {d: dft(z[d*residue(g) % N]**(1-2*g[0]) for g in G) for d in DIV}


@lru_cache(None)
def phi(d):
    return fmpz_poly.cyclotomic(d)


@lru_cache(None)
def units(d):
    return tuple(i for i in range(d) if gcd(i, d) == 1)


def labels():
    used = set()
    for u in G:
        if u not in used:
            used.update(scale(t, u) for t in units(order(u)))
            yield u


@lru_cache(None)
def expansion(d):
    # Sparse reduction of the Fourier interpolation polynomial.
    f = phi(d)
    top = f.degree()
    return top, [(top-i, int(f[i])) for i in range(top) if f[i]]


def interpolate(d, values, n):
    """Certify one full orbit of weight n. Return a Z[beta,omega_d] integer."""
    y = [acb(0)]*d
    for t, z in zip(units(d), values, strict=True):
        y[t] = z
    # Inverse interpolation at exp(+2 pi i t/d) uses a forward DFT.
    c = acb.dft(y)
    m, terms = expansion(d)
    for j in range(d-1, m-1, -1):
        for k, a in terms:
            c[j-k] -= a*c[j]
    beta, real = embedding()
    tol = arb(2)**-620
    bound = 2**(14*n)
    shift = 36*n+20
    rows = []
    for z in c[:m]:
        z = z/d
        x, y, w = recognize(z, shift)
        require(abs(x+beta*(y+beta*w)-z) < tol, ("complex", d, n, z))
        require(abs(x+real*(y+real*w)) < bound, ("real", d, n))
        rows.append((x, y, w))
    return tuple(fmpz_poly(list(col)) for col in zip(*rows))


STEPS = (5, 3, 3, 3, 2, 2)


def products(f, u, d, j, r):
    return interpolate(d, (f[scale(j*t, u)]**r*f[scale(-j*r*t, u)] for t in units(d)), r+1)


def table(F):
    f = F[1]
    require(all(4 < abs(z) < 530 for z in f.values()), "primitive support")
    data = {}
    for k in DIV:
        allowed = {u for u in G if abs(F[k][u]) > 1}
        require(all(abs(F[k][u]) < 8192 if u in allowed else abs(F[k][u]) < arb(2)**-660
                    for u in G), "separated support")
        require(all(scale(r, u) in allowed for r in STEPS for u in allowed), "support closure")
        require(len(allowed) == {1: H, 61: 108, 271: 24}[k], "support size")
        stab = [g for g in G if g[0] == 0 and k*residue(g) % N in orbit(5, k)]
        for g in stab:
            require(all((g[1]*u[1]*45+g[2]*u[2]*2) % L == 0 for u in allowed),
                    "stabilizer")
        for u in labels():
            d = order(u)
            require(all((u in allowed) == (scale(t, u) in allowed) for t in units(d)), "support")
            if u not in allowed:
                continue
            g = F[k]
            if k != 1:
                interpolate(d, (g[scale(t, u)]*f[scale(-t, u)] for t in units(d)), 2)
            q, s = [], []
            j = 1
            q.append(products(g, u, d, j, 1))
            for r in STEPS:
                s.append(products(g, u, d, j, r))
                j *= r
                q.append(products(g, u, d, j, 1))
                if j % d == 0:
                    break
            c = interpolate(1, [g[ZERO]], 1)
            data[k, u] = d, q, s, c
    return data


def triples(f):
    for axis in GEN:
        j = 1
        for r in STEPS:
            v = scale(j, axis)
            if v == ZERO:
                break  # The remaining triples are pair products times F_0.
            used = set()
            image = {scale(j, x) for x in G}
            for u in sorted(image):
                if u in used:
                    continue
                d = lcm(order(u), order(v))
                used.update(scale(t, u) for t in units(d) if scale(t, v) == v)
                w = scale(-1, add(u, v))
                interpolate(d, (f[scale(t, u)]*f[scale(t, v)]*f[scale(t, w)]
                                for t in units(d)), 3)
            require(image == used, "triple coverage")
            j *= r
        print("PASS triples for generator", axis, flush=True)


def mul(a, b, mod):
    x, y, z = a
    u, v, w = b
    c = y*w+z*v
    e = z*w
    return ((x*u+c) % mod, (x*v+y*u+c+e) % mod, (x*w+y*v+z*u+e) % mod)


def power(a, n, mod):
    if n == 1:
        return a
    b = power(a, n//2, mod)
    b = mul(b, b, mod)
    return mul(a, b, mod) if n % 2 else b


def inverse(a, mod):
    from flint import fmpq_poly
    x, y, z = a
    adj = ((x+z)**2-y*(y+z), z*z-x*y, y*y-z*(x+z))
    det = mul(adj, a, mod)
    require(det[1] == 0 and det[2] == 0, "adjugate")
    g, v, _ = fmpq_poly(det[0]).xgcd(fmpq_poly(mod))
    require(g == 1, "inverse")
    num = tuple(t*v.numer() % mod for t in adj)
    return num, int(v.denom())


def divexact(a, b):
    out = tuple(t//b for t in a)
    require(all(x*b == y for x, y in zip(out, a)), "integral coefficient")
    return out


def advance(p, q, s, r, mod):
    if p == q:
        return s
    v, b = inverse(q, mod)
    x = mul(p, v, mod)
    g = gcd(b, *(int(t.content()) for t in x))
    x = divexact(x, g)
    return divexact(mul(power(x, r, mod), s, mod), (b//g)**r)


def integrality(data):
    for (k, u), (d, q, s, c) in data.items():
        mod = phi(d)
        p = q[0]
        for j, r in enumerate(STEPS[:len(s)]):
            p = advance(p, q[j], s[j], r, mod)
        v, b = inverse(c, mod)
        divexact(mul(p, v, mod), b)
    print("PASS integral powers", len(data))


def signs(data):
    _, b = embedding()
    for v in GEN:
        d, q, _, _ = data[1, v]
        a = (2*acb(arb(1)/d)).exp_pi_i()
        c = [sum(x*a**j for j, x in enumerate(p)) for p in q[0]]
        require((-1)**v[0]*(c[0]+b*(c[1]+b*c[2])).real > 0, "real sign")
    print("PASS conjugation signs")


def verify(z):
    F = characters(z)
    data = table(F)
    signs(data)
    integrality(data)
    triples(F[1])


if __name__ == "__main__":
    with ctx.workprec(768):
        verify(analytic())
