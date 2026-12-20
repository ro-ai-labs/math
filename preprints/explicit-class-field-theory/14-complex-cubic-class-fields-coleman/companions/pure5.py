"""Period-five pure gamma products via normal bases. Requires python-flint 0.9.0.

Run python3 -BO pure5.py. The ray fields, integrality, real-place bounds and
Artin action of the mixed table are inputs from the companion manuscript.
"""
from math import gcd, lcm, prod

from flint import acb, arb, ctx, fmpq_poly, fmpz_poly, fmpz_mat

from orbit45 import powers
from pure4 import periods
from units5 import analytic, embedding
from verify_cyclic_trace import e, require

N, B, A, C = 16531, 6584, 11355, 5177
SHIFTS = {61: 46, 271: 109, 16531: 7558}


def classes(m):
    h = next(i for i in range(1, 46) if pow(B, i, m) == 1)
    ids, reps = {}, []
    for k in range(1, m):
        if k not in ids and gcd(k, m) == 1:
            reps.append(k)
            for i in range(h):
                ids[k*B**i % m] = k
    require(h == (15 if m == 61 else 45) and gcd(m, h) == 1, "unit order")
    require(all(sum(B**(i*j) for i in range(h)) % m == 0 for j in (1, 2, 3)),
            "orbit moments")
    return h, ids, reps


def gamma_ratios(m, t, s, ids):
    p, q = e(t), e(s)
    u, v = abs(p), abs(q)
    require(0 < u < 1 and 0 < v < 1, "periods")
    count, degree = m*640, 3
    L = 13*degree
    error = sum(z**(count+1)/((count+1)*(1-z)*(1-u)*(1-v))
                for z in (u**degree, v**L))*4
    require(error < arb("1e-32"), str(error))
    pad = acb(arb(0, error.upper()), arb(0, error.upper()))
    a = [acb(0)]*m
    step = 4096
    block = list(zip(*(powers(z, step+1) for z in (p, q, p**degree, q**L))))[1:]
    # Sum the complement of the 3 by 39 rectangle by Fourier modes.
    for j in range(0, count, step):
        p0, q0, r0, s0 = p**j, q**j, p**(j*degree), q**(j*L)
        for i, (p1, q1, r1, s1) in enumerate(block[:count-j], 1):
            n = j+i
            x, y = p1*p0, q1*q0
            r, s1n = r0*r1, s0*s1
            d = (r+s1n-r*s1n)/(n*(1-x)*(1-y))
            a[n % m] += x*d
            a[-n % m] -= y*d
    freq = acb.dft(a)
    centres = [x*y for x in powers(p, degree) for y in powers(q, L)]

    def series(j):
        z = e(arb(j)/m)
        inv = q/z
        arg = p*z
        return ((freq[-j]+pad).exp()*prod(1-h*inv for h in centres)
                /prod(1-h*arg for h in centres))

    V0 = series(0)
    return {k: series(k)/V0 for k in ids}


def initial(m):
    lam, T, S = periods()
    h, ids, reps = classes(m)
    t = (T-(7558 % m))/m
    s = (S-(13521 % m))/m
    values = gamma_ratios(m, t, s, ids)
    phi = {k: prod(values[SHIFTS[m]*k*A**j % m] for j in range(5)) for k in ids}
    roots = [e(arb(j)/m) for j in range(m)]
    X = {}
    for k in reps:
        w = prod(phi[k*B**j % m] for j in range(h))/phi[k]**h
        j, = [i for i in range(m) if w.overlaps(roots[h*i % m])]
        X[k] = lam.sqrt()**5*phi[k]*roots[j]
    return X


def labels(m):
    _, ids, reps = classes(m)
    n, a, b = {61:(4, 2, 1), 271:(6, 6, 1), N:(180, 2, 243)}[m]
    h = len(reps)//n
    require(ids[pow(a, n, m)] == ids[pow(b, h, m)] == 1, "generator orders")
    lab = [ids[b**j*a**i%m] for j in range(h) for i in range(n)]
    require(sorted(lab) == reps, "ray group")
    return n, lab


def table(Z, m, lab):
    H, W = [], []
    for k in lab:
        factors = [Z[sign*(N//m)*k*pow(B, -i, m) % N]**sign
                   for i in range(9) for sign in (1, -1)]
        H.append(prod(factors))
        W.append(sum(factors))
    return H, W


def normalized(H, m, lab):
    with ctx.workprec(192):
        start = initial(m)
    ids = classes(m)[1]
    sigma = [lab.index(ids[k*C%m]) for k in lab]
    f = next(i for i in range(1, 21) if ids[C**i%m] == 1)
    D = 19**f-1
    V = []
    for j, k in enumerate(lab):
        t = j
        w = acb(1)
        for i in range(f):
            w = w**19/H[t]
            t = sigma[t]
        require(t == j, "order")
        a = w.log()/D
        u = ((start[k].arg()-a.imag)*D/(2*arb.pi())+arb(1)/2).floor().unique_fmpz()
        require(u is not None, 'selected root')
        v = a.exp()*e(arb(u)/D)
        require(abs(v/start[k]-1) < arb("1e-27") and v.rel_accuracy_bits() > 460,
                ("high precision branch", m, k, v.rel_accuracy_bits(), v/start[k]-1))
        V.append(v)
    for i, k in enumerate(lab):
        j = lab.index(ids[-k % m])
        require(abs(V[i]*V[j]-1) < arb("1e-30"), "five-period inversion")
    e0 = 3 if m == 61 else 1
    R = V
    if e0 == 3:
        R = [x.root(3)*e(arb(1)/3) for x in V[:2]]
        R += [1/x for x in R]
        require(all(abs(r**3/x-1) < arb("1e-30") for r, x in zip(R, V)), "cube")
    for j, k in enumerate(lab):
        i = lab.index(ids[-k%m])
        require(abs(R[i]*R[j]-1) < arb("1e-30"), "inversion")
    return R, sigma[0], e0


def shift(i, j, n):
    return (i//n ^ j//n)*n+(i+j)%n


def neg(i, n):
    return (i//n)*n+(-i)%n


def dft(x, n, inverse=False):
    a = acb.dft(x[:n], inverse=inverse)
    if n == len(x):
        return a
    b = acb.dft(x[n:], inverse=inverse)
    d = 2 if inverse else 1
    return [(u+s*v)/d for s in (1, -1) for u, v in zip(a, b)]


def corr(x, y, n):
    # Return sum_g x_g y_{g+i} for each i.
    a, b = dft(x, n), dft(y, n)
    return dft([a[neg(i, n)]*b[i] for i in range(len(x))], n, True)


def trace_real_data():
    b, r = embedding()
    return [(b**i, arb(0, (360*18**3*r**i).upper())) for i in range(-75, -72)]


def known(z, scales):
    # Unique for known integral entries. For C_j and P these values are
    # only proposals until the exact matrix identities have passed.
    tr = [(2*(z*u).real+error).unique_fmpz() for u, error in scales]
    require(None not in tr, "unique trace")
    for _ in range(75):
        tr.append(tr[-3]+tr[-2])
    u, v, w = tr[-3:]
    coords = 5*u-6*v+4*w, -6*u-2*v+9*w, 4*u+9*v-6*w
    require(all(x%23 == 0 for x in coords), "trace pairing")
    return tuple(int(x//23) for x in coords)


def mul(a, b, phi=None):
    u, v, w = a
    x, y, z = b
    c = v*z+w*y
    h = w*z
    t = u*x+c, u*y+v*x+c+h, u*z+w*x+v*y+h
    if phi is not None:
        return tuple(q % phi for q in t)
    return t


def components(vec, n, sign):
    m = len(vec)
    return tuple(fmpz_poly([v[k]+(sign*vec[i+n][k] if m > n else 0)
                            for i, v in enumerate(vec[:n])]) for k in range(3))


def inverse(x, phi):
    # Inverse via adjugate on the cubic factor and xgcd on the cyclic factor.
    a, b, c = x
    # Multiplication matrix [a, c, b; b, a+c, b+c; c, b, a+c].
    y = ((a+c)**2-b*(b+c), c*(b+c)-b*(a+c), b*b-c*(a+c))
    u, v, w = mul(x, y, phi)
    require(not v and not w, "adjugate")
    g, p, _ = fmpq_poly(u).xgcd(fmpq_poly(phi))
    require(g == 1, "basis")
    out = tuple((p.numer()*q)%phi for q in y)
    den = p.denom()
    require(mul(x, out, phi) == (den, 0, 0), "inverse")
    return den, out


def inverse_apply(inv, signs, vec, n, phi):
    vals = [mul(z, components(vec, n, s), phi) for (_, z), s in zip(inv, signs)]
    den = lcm(*(int(d) for d, z in inv))
    rows = [tuple(p*(den//d) for p in v) for v, (d, z) in zip(vals, inv)]
    if len(rows) > 1:
        a, b = rows
        rows = [tuple(x+s*y for x, y in zip(a, b)) for s in signs]
        den *= 2
    return den, [tuple(x[i] for x in v) for v in rows for i in range(n)]


def verify_products(W, H, Y, c, e0, n):
    d = len(W)
    group = range(d)
    signs = (1, -1) if n < d else (1,)
    scales = trace_real_data()
    S = [known(x, scales) for x in corr(W, W, n)]
    phi = fmpz_poly([0, 1])**n-1
    inv = [inverse(components(S, n, s), phi) for s in signs]
    power_count = 19*e0
    Cj = [[known(z, scales) for z in corr([y**i for y in Y], W, n)] for i in range(1, power_count+1)]
    pp = [[None]*d for i in group]
    hh = [[None]*d for i in group]
    # P = Tr(Y W_i W_j) is proposed. Verify against the known trace
    # tensors by checking a convolution for each displacement j-i.
    for delta in group:
        if delta > neg(delta, n):
            continue
        x = [w*W[shift(i, delta, n)] for i, w in enumerate(W)]
        T = [known(z, scales) for z in corr(W, x, n)]
        P = [known(z, scales) for z in corr(Y, x, n)]
        D = [known(z, scales) for z in corr(H, x, n)]
        for s in signs:
            def part(v):
                return components(v, n, s)
            require(mul(part(T), part(Cj[0]), phi) == mul(part(P), part(S), phi),
                    ("multiplication by Y", delta, s))
        for i in group:
            j = shift(i, delta, n)
            pp[i][j] = pp[j][i] = P[i]
            hh[i][j] = hh[j][i] = D[i]

    denom = []
    num = []
    for row in Cj:
        den, r = inverse_apply(inv, signs, row, n, phi)
        denom.append(den)
        num.append(r)

    # Test the powers by multiplying in trace coordinates. The final
    # multiplication by H recovers the conjugate indexed by c.
    def verify_action(matrix, rows, denoms, tgt):
        left = tuple(fmpz_mat([[v[k] for v in row] for row in rows]) for k in range(3))
        right = tuple(fmpz_mat([[v[k] for v in row] for row in matrix]) for k in range(3))
        for k, r in enumerate(mul(left, right)):
            require(r == fmpz_mat([[a*v[k] for v in row] for a, row in zip(denoms, tgt)]),
                    ("action", k))
    verify_action(pp, num[:-1], denom[:-1], Cj[1:])
    lam = (-3, 1, 1)
    target = [Cj[e0-1][shift(i, neg(c, n), n)] for i in group]
    for _ in range(e0):
        target = [mul(x, lam) for x in target]
    verify_action(hh, num[-1:], denom[-1:], [target])

    # Reconstruct the coefficients at extra precision before applying
    # the normal basis embedding.
    with ctx.extraprec(denom[0].bit_length()+32):
        beta = embedding()[0]
        a = [(u+v*beta+w*beta*beta)/denom[0] for u, v, w in num[0]]
    value = corr(a, W, n)
    for i in group:
        require(abs(value[i]/Y[i]-1) < arb("1e-40"), ("recognition", i))


def short61(R, labels):
    lam, T, S = periods()
    v = 4+19*S
    t, s = (1+T+4*S)/v, (1+5*S)/v
    for i, k in enumerate(labels[:2]):
        z = ((-1434*k % 61)+(-655*k % 61)*t+(6145*k % 61)*s)/61
        x, y, z, w = e(t), e(s), e(z), e(t+s-z)
        count = 60000
        require(all(0 < abs(u) < 1 for u in (x, y, z, w)), "short strip")
        den = (1-abs(x))*(1-abs(y))
        err = sum(r**(count+1)/((count+1)*(1-r)*den) for r in (abs(z), abs(w)))
        require(err < arb("1e-40"), "short tail")
        vals = zip(*(powers(a, count+1) for a in (x, y, z, w)))
        next(vals)
        val = sum((u-v)/(i*(1-a)*(1-b))
                  for i, (a, b, u, v) in enumerate(vals, 1) if i % 19)
        V = (19*(val+acb(arb(0, err.upper()), arb(0, err.upper())))).exp()
        require(abs(V*R[i+1]/R[i]**19-1) < arb("1e-5"), "short phase")
    print("PASS 61 single-period branch")


def verify(Z):
    tables = {}
    beta, _ = embedding()
    for m in SHIFTS:
        n, lab = labels(m)
        H, W = table(Z, m, lab)
        R, c, e0 = normalized(H, m, lab)
        Y = [x/beta.sqrt() for x in R]
        verify_products(W, H, Y, c, e0, n)
        print("PASS", m, "normal basis, power relation and branch")
        tables[m] = lab, R, e0
        if m == 61:
            short61(R, lab)
    return tables


if __name__ == "__main__":
    with ctx.workprec(768):
        verify(analytic())
