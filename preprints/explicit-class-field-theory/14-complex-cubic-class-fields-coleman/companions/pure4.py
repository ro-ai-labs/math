"""Pure units of the fourth elliptic gamma period, using python-flint 0.9.0.

Run python3 -BO pure4.py. The ray action on the mixed units is external.
All integers proposed by rounding are checked without relying on rounding.
"""
from itertools import combinations
from math import gcd, prod

from flint import acb, acb_poly, arb, ctx

from orbit45 import powers
from units4 import analytic, embedding, recognize
from verify_cyclic_trace import e, require

N, B, C = 1295, 642, 303
# d_m z_m modulo d_m L in the basis given by 1
SHIFTS = {35: 26, 259: 255, 1295: 393}


def classes(m):
    h = next(i for i in range(1, 37) if pow(B, i, m) == 1)
    ids, reps = {}, []
    for k in range(1, m):
        if k not in ids and gcd(k, m) == 1:
            reps.append(k)
            for i in range(h):
                ids[k*B**i % m] = k
    require(h == (12 if m == 35 else 36) and gcd(m, h) == 1, "unit order")
    require(all(sum(B**(i*j) for i in range(h)) % m == 0 for j in (1, 2, 3)),
            "orbit moments")
    return h, ids, reps


def periods():
    beta, _ = embedding()
    lam = beta**2+beta-3
    T = (lam-1)/19
    return lam, T, T/lam


def gamma_ratios(m, t, s, ids):
    """Enclose Gamma(t+j/m;t,s)/Gamma(t;t,s). Sum by Fourier modes."""
    p, q = e(t), e(s)
    u, v = abs(p), abs(q)
    require(0 < u < 1 and 0 < v < 1, "periods")
    count, degree = m*960, 12
    error = sum(z**(count+1)/((count+1)*(1-z)*(1-u)*(1-v))
                for z in (u, u*v, v**(degree+1)))
    require(error < arb("1e-16"), "tail")
    pad = acb(arb(0, error.upper()), arb(0, error.upper()))
    # Subtract the first twelve geometric terms of q^n/(1-q^n).
    a = [acb(0)]*m
    step = 4096
    block = list(zip(*(powers(z, step+1) for z in (p, q, q**(degree+1)))))[1:]
    for j in range(0, count, step):
        p0, q0, r0 = p**j, q**j, q**(j*(degree+1))
        for i, (p1, q1, r1) in enumerate(block[:count-j], 1):
            n = j+i
            x, y = p1*p0, q1*q0
            d = x/(n*(1-x)*(1-y))
            a[n % m] += d
            a[-n % m] -= y*d+r1*r0/(n*(1-y))
    freq = acb.dft(a)

    def series(j):
        return freq[-j]+sum((1-e(s*i-arb(j)/m)).log()
                            for i in range(1, degree+1))+pad

    log0 = series(0)
    return {k: (series(k)-log0).exp() for k in ids}


def initial(m):
    lam, T, S = periods()
    h, ids, reps = classes(m)
    t = (T-(992*pow(19, -1, m) % m))/m
    s = (S-(992*pow(19*993, -1, m) % m))/m
    values = gamma_ratios(m, t, s, ids)
    phi = {k: prod(values[SHIFTS[m]*k*993**j % m] for j in range(4)) for k in ids}
    roots = [e(arb(j)/m) for j in range(m)]
    X = {}
    for k in reps:
        w = prod(phi[k*B**j % m] for j in range(h))/phi[k]**h
        j, = [i for i in range(m) if w.overlaps(roots[h*i % m])]
        X[k] = lam**2*phi[k]*roots[j]
    return X


def mixed(Z, m):
    _, _, reps = classes(m)
    return {k: prod(Z[sign*(N//m)*k*pow(B, -i, m) % N]**sign
                    for i in range(9) for sign in (1, -1)) for k in reps}


def pure_approx(Z):
    """High precision analytic values with the same global labels as Z."""
    X = {k: acb(1) for k in range(1, N)}
    for m in SHIFTS:
        _, ids, reps = classes(m)
        H = mixed(Z, m)
        with ctx.workprec(160):
            start = initial(m)
        f = next(i for i in range(1, 5) if ids[C**i % m] == 1)
        D = 19**f-1
        Y = {}
        for k in reps:
            w = prod(H[ids[k*C**i % m]]**(-19**(f-i-1)) for i in range(f))
            a = w.log()/D
            j = int(round(float((start[k].arg()-a.imag)*D/(2*arb.pi()))))
            y = a.exp()*e(arb(j)/D)
            require(abs(y/start[k]-1) < arb("1e-6") and y.rel_accuracy_bits() > 545,
                    ("high precision branch", m, k))
            Y[k] = y
        for k in reps:
            require(abs(Y[k]*Y[ids[-k % m]]-1) < arb("1e-6"), "inversion")
        for k in ids:
            X[(N//m)*k] = Y[ids[k]]
    return X


def evaluate(z, b):
    a, d, f = z
    return a+d*b+f*b**2


def mul(x, y):
    """Exact product in Z[beta], beta^3=beta+1."""
    a, b, c = x
    d, e0, f = y
    u, v = b*f+c*e0, c*f
    return a*d+u, a*e0+b*d+u+v, a*f+b*e0+c*d+v


def mulmod(x, y, P):
    out = [(0, 0, 0)]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i+j] = tuple(c+d for c, d in zip(out[i+j], mul(a, b)))
    while len(out) >= len(P):
        z = out.pop()
        for i, t in enumerate(P[:-1], 1-len(P)):
            out[i] = tuple(a-b for a, b in zip(out[i], mul(z, t)))
    return out


def exact(P, Q):
    """Horner evaluation of homogenized P at (Q,P') modulo P."""
    R = [tuple(i*t for t in a) for i, a in enumerate(P[1:], 1)]
    F = A = [P[-1]]
    for p in P[-2::-1]:
        A = mulmod(A, R, P)
        F = mulmod(F, Q, P)
        for i, a in enumerate(A):
            F[i] = tuple(b+c for b, c in zip(F[i], mul(p, a)))
    require(all(t == (0, 0, 0) for t in F), "homogeneous relation")


def unit_circle(P, real):
    """At the real embedding write P(X)=X^n L(X+1/X) and isolate by signs."""
    n = len(P)//2
    w = [acb_poly([2]), acb_poly([0, 1])]
    for j in range(2, n+1):
        w.append(w[1]*w[-1]-w[-2])
    L = acb_poly([evaluate(P[n], real)])
    L += sum(w[i]*evaluate(P[n+i], real) for i in range(1, n+1))
    roots = L.roots(tol=arb("1e-45"), maxprec=ctx.prec*2)
    a = sorted(z.real.mid() for z in roots)
    pts = [arb(-2)]+[(x+y)/2 for x, y in zip(a, a[1:])]+[arb(2)]
    require(len(pts) == n+1 and all(t < u and L(t).real*L(u).real < 0
                                   for t, u in zip(pts, pts[1:])), "real roots")


def candidates(m, X):
    _, ids, reps = classes(m)
    beta, real = embedding()
    P = [recognize(z) for z in prod(acb_poly([-X[k], 1]) for k in reps)]
    print(m, "reciprocal coefficients", P[:len(P)//2+1])
    require(len(P) == len(reps)+1 and P[-1] == (1, 0, 0) and P == P[::-1],
            "reciprocal polynomial")
    if m == 35:
        require(P[1] == (-1, 2, 0), "quadratic trace")
    unit_circle(P, real)
    L = acb_poly([evaluate(y, beta) for y in P])
    roots = L.roots(tol=arb(2)**(48-ctx.prec), maxprec=ctx.prec*3)
    Y = {}
    for k in reps:
        Y[k], = [z for z in roots if abs(X[k]/z-1) < arb("1e-6")]
    require(all(abs(Y[i]-Y[j]) > arb("1e-5") for i, j in combinations(reps, 2)),
            "distinct roots")
    perm = {k: ids[C*k % m] for k in reps}
    A = sum(Y[perm[k]]*prod(acb_poly([-z, 1]) for j, z in Y.items() if j != k)
            for k in reps)
    Q = [recognize(z, 95) for z in A]
    exact(P, Q)
    T = acb_poly([evaluate(y, beta) for y in Q])
    for k, y in Y.items():
        z = T(y)/L.derivative()(y)
        require([j for j in reps if Y[j].overlaps(z)] == [perm[k]], "c permutation")
    return Y


def verify_mixed(m, Y, H):
    _, ids, reps = classes(m)
    V = {k: Y[ids[C*k % m]]/Y[k]**19 for k in reps}
    for k in reps:
        require([j for j in reps if H[j].overlaps(V[k])] == [k], ("matching", k))
    P = prod(acb_poly([-v, 1]) for v in V.values())
    Q = prod(acb_poly([-z, 1]) for z in H.values())
    require(len(P) == len(Q) == len(reps)+1 and
            all(abs(u-v) < arb("1e-5") for u, v in zip(P, Q)), "norm comparison")
    print("PASS", m, "c permutation and norm comparison")


def short35(Y):
    beta, _ = embedding()
    lam, T, S = periods()
    v = 1+19*S
    t, s = (T-4*S)/v, S/v
    z = (26+3*t+32*s)/35
    x, y, z, w = e(t), e(s), e(z), e(t+s-z)
    count = 32000
    require(all(0 < abs(u) < 1 for u in (x, y, z, w)), "short strip")
    den = (1-abs(x))*(1-abs(y))
    err = sum(r**(count+1)/((count+1)*(1-r)*den) for r in (abs(z), abs(w)))
    require(err < arb("1e-40"), "short tail")
    vals = zip(*(powers(a, count+1) for a in (x, y, z, w)))
    next(vals)
    val = sum((u-v)/(i*(1-a)*(1-b))
              for i, (a, b, u, v) in enumerate(vals, 1) if i % 19)
    V = (19*(val+acb(arb(0, err.upper()), arb(0, err.upper())))).exp()
    roots = acb_poly([1, -beta, 1]).roots(tol=arb("1e-100"))
    W, = [a for a in roots if abs(a) > 1]
    require([k for k in Y if (W**3).overlaps(Y[k])] == [1], "short cube")
    require(abs(V/W**20-1) < arb("1e-5"), "short phase")
    print("PASS 35 single-period branch")


def main():
    ctx.prec = 640
    Z = analytic()
    X = pure_approx(Z)
    for m in SHIFTS:
        _, _, reps = classes(m)
        Y = candidates(m, {k: X[(N//m)*k] for k in reps})
        verify_mixed(m, Y, mixed(Z, m))
        if m == 35:
            short35(Y)


if __name__ == "__main__":
    main()
