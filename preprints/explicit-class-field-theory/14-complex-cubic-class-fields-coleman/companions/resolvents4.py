"""An abelian reconstruction certificate for the fourth elliptic gamma period.

Run python3 -BO resolvents4.py with python-flint 0.9.0. All candidate
integers are reconstructed in memory and verified independently of rounding.
"""
from functools import lru_cache
from itertools import product
from math import gcd

from flint import acb, acb_mat, acb_poly, arb, ctx, fmpz_poly

from phase45 import orbit
from units4 import analytic, embedding, recognize
from verify_cyclic_trace import e, require

D = (2, 6, 36)
G = list(product(*(range(d) for d in D)))
GEN = [G[216], G[36], G[1]]
U = [t for t in range(36) if gcd(t, 36) == 1]
REPS = (1, 5, 7, 35, 37, 185, 259)
PHI = fmpz_poly([1]+[0]*5+[-1]+[0]*5+[1])


def scale(k, c):
    return tuple(x*k % d for x, d in zip(c, D))


def add(c, b):
    return tuple((x+y) % d for x, y, d in zip(c, b, D))


def residue(g):
    _, j, k = g
    return (1036+925*pow(3, j, 7)+630*pow(2, k, 37)) % 1295


def dft(a, inverse=False):
    a = list(a)
    for n, step in [(36, 1), (6, 36), (2, 216)]:
        for i in range(0, 432, step*n):
            for j in range(i, i+step):
                s = slice(j, j+n*step, step)
                a[s] = acb.dft(a[s], inverse=inverse)
    return dict(zip(G, a))


def characters(z, k=1):
    return dft(z[residue(g)*k % 1295]**(1-2*g[0]) for g in G)


# Integers of K(omega) in the basis 1, beta, beta^2 over Z[omega].
def mul(a, b):
    u, v, w = a
    x, y, z = b
    c = v*z+w*y
    h = w*z
    return ((u*x+c) % PHI, (u*y+v*x+c+h) % PHI, (u*z+w*x+v*y+h) % PHI)


def power36(a):
    t = mul(a, a)
    t = mul(t, t)
    s = t
    for _ in range(3):
        s = mul(s, s)
    return mul(s, t)


@lru_cache(None)
def variable(t):
    return fmpz_poly([0, 1])**t % PHI


def move(x, t):
    if t == 1:
        return x
    return tuple(a(variable(t)) % PHI for a in x)


@lru_cache(None)
def transform(prec):
    w = [e(arb(i)/36) for i in range(36)]
    return acb_mat([[w[i*t % 36] for i in range(12)] for t in U]).inv()


def propose(values, shift):
    cells = (transform(ctx.prec)*acb_mat([[v] for v in values])).entries()
    coeff = [recognize(v, shift) for v in cells]
    return tuple(fmpz_poly(list(row)) for row in zip(*coeff))


@lru_cache(None)
def wtable(prec):
    return [e(arb(i)/36) for i in range(36)]


def at(x, t=1, real=False):
    w = wtable(ctx.prec)[t]
    b = embedding()[int(real)]
    a, d, f = x
    return acb_poly(a)(w)+b*(acb_poly(d)(w)+b*acb_poly(f)(w))


def powers(raw):
    # The 36th powers must be equivariant for omega -> omega^t.
    out = {}
    for c in G:
        if c in out:
            continue
        x = propose([raw[scale(t, c)]**36 for t in U], 870)
        for t in U:
            u, v = scale(t, c), move(x, t)
            if u in out:
                require(v == out[u], "power stabilizer")
            out[u] = v
    return out


def root(z, v):
    if not any(z):
        require(abs(v) < arb("1e-110"), "zero character")
        return acb(0)
    # Rotate away from the principal branch cut before extraction.
    a = at(z)
    require(abs(a) > 0, "power nonzero")
    shift = int(a.real < 0)
    w = wtable(ctx.prec)
    start = ((-a if shift else a).root(36)
             * (e(arb(1)/72) if shift else 1))
    candidates = [b*start for b in w]
    x, = [q for q in candidates if abs(q-v) < arb("1e-110")]
    require(abs(x) > arb("1e-8"), "separation")
    return x


def extract(raw, data):
    return {k: {c: root(data[k][c], raw[k][c]) for c in G} for k in REPS}


def verify_products(data, exact):
    z = exact[1]
    require(all(abs(x) > 1 for x in z.values()), "primitive resolvents")
    for d in data.values():
        for x in d.values():
            require(abs(at(x, real=True)) < 512**36, "real-place bound")
    for c in G:
        neg = scale(-1, c)
        for k in REPS:
            if not any(data[k][c]):
                continue
            values = [exact[k][scale(t, c)]*z[scale(-t, c)] for t in U]
            x = propose(values, 80)
            require(power36(x) == mul(data[k][c], data[1][neg]), ("pair", k, c))
            for t, val in zip(U, values):
                require(abs(at(x, t)-val)*10 < abs(val), "pair phase")
            if k == 1 and c in GEN:
                require((-1)**c[0]*at(x, real=True).real > 0, "infinite sign")
        for v in GEN:
            u = scale(-1, add(c, v))
            values = [z[scale(t, c)]*z[scale(t, v)]*z[scale(t, u)] for t in U]
            x = propose(values, 90)
            require(power36(x) == mul(mul(data[1][c], data[1][v]), data[1][u]),
                    ("triple", c, v))
            for t, val in zip(U, values):
                require(abs(at(x, t)-val)*10 < abs(val), "triple phase")
    print("PASS equivariant products for 432 characters and the signs at infinity")


def all_tables(exact, reference):
    # The first part identifies labels modulo lambda. The second part
    # verifies repeated labels and inversion by bounds at all translates.
    out = {}
    seen = set()
    for k in REPS:
        a = dft(exact[k].values(), inverse=True)
        for g in G:
            ag = add(g, GEN[0])
            require(abs(a[g]*a[ag]-1) < arb("1e-95"), "inverse")
            label = min(orbit(4, k*residue(g) % 1295))
            translated = reference[label]**(1-2*g[0])
            require(abs(a[g]-translated) < arb("1e-105"), "agreement")
            if g[0] == 0:
                if label in seen:
                    require(abs(a[g]-out[k][label]) < arb("1e-100"), "repetition")
                seen.add(label)
                out.setdefault(k, {})[label] = a[g]
    require(len(seen) == 325, "orbit coverage")
    return out


def frobenius_test(data):
    # Cyclotomic splitting primes with independent translations.
    rows = [
        (109, 26, 2, (46, 16, 21), (1, 2, 20)),
        (181, 30, 17, (139, 49, 52), (1, 1, 14)),
        (613, 396, 39, (143, 116, 222), (0, 0, 29)),
    ]
    seen = {G[0]}
    for p, b, w, expected, g in rows:
        require(all(p % j for j in range(2, 26)) and (b**3-b-1) % p == 0,
                ("prime", p))
        require(pow(w, 36, p) == 1 and len({pow(w, i, p) for i in range(36)}) == 36,
                ("root", p))
        for v, a, i, d in zip(GEN, expected, g, D):
            value = sum(b**j*int(f(w)) for j, f in enumerate(data[1][v])) % p
            require(value == a and pow(a, (p-1)//36, p) == pow(w, i*(36//d), p),
                    ("Frobenius", p, v, value))
        seen = {add(x, scale(k, g)) for x in seen for k in range(36)}
    require(len(seen) == 432, "full image")
    print("PASS Frobenius over K(omega) realizes all 432 translations")

def check_polynomial(values, size):
    # We already have inverse pairs. Compute the first half of the
    # coefficients and use reciprocity for the rest.
    n = 2*len(values)
    f = acb_poly.from_roots(list(values)+[1/x for x in values])
    require(n == size and f.degree() == n, "degree")
    b, r = embedding()
    for j in range(1, n//2+1):
        a = f[n-j]
        u, v, w = recognize(a, 1100)
        require(abs(u+b*(v+w*b)-a) < arb(2)**-3200, ("precision", n, j))
        require(abs(u+r*(v+w*r)) <= 2**433, "real coefficients")
    print("PASS monic reciprocal polynomial of degree", n)


def verify_integrality(raw, data, reference):
    with ctx.workprec(6000):
        exact = extract(raw, data)
        out = all_tables(exact, reference)
        for k, size in zip(REPS, (432, 108, 72, 18, 12, 6, 2)):
            check_polynomial(out[k].values(), size)


def verify(z):
    require(len({residue(g) for g in G}) == 216 and
            all(residue(g) % 5 == 1 and gcd(residue(g), 1295) == 1 and
                residue(g) % 7 == pow(3, g[1], 7) and
                residue(g) % 37 == pow(2, g[2], 37) for g in G), "CRT")
    raw = {k: characters(z, k) for k in REPS}
    data = {k: powers(raw[k]) for k in REPS}
    exact = extract(raw, data)
    for k in REPS:
        stab = [g for g in G if not g[0] and k*residue(g) % 1295 in orbit(4, k)]
        for c in G:
            if any(data[k][c]):
                require(all((6*c[1]*g[1]+c[2]*g[2]) % 36 == 0 for g in stab), "support")
    verify_products(data, exact)
    frobenius_test(data)
    all_tables(exact, z)
    verify_integrality(raw, data, z)


if __name__ == "__main__":
    with ctx.workprec(640):
        verify(analytic())
