"""Arithmetic checks for cubic_moments.tex. Requires python-flint 0.9.0."""

from math import comb
from flint import acb, arb, ctx, fmpq_poly


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


weights = {1: -260, 3: -795, 4: 363, 6: 208}


def roots():
    # The real polynomial is strictly increasing with derivative at least one.
    a = arb(2)/3
    for _ in range(10):
        a -= (a**3+a-1)/(3*a*a+1)
    r = a + arb(0, abs(a**3+a-1))
    check(r.lower()**3+r.lower() < 1 < r.upper()**3+r.upper(), "real root")
    return r, acb(-r/2, (1+3*r*r/4).sqrt())


def inputs(x):
    v = 1/(1-x**5)
    row = [(2, v)]
    for i, k in weights.items():
        y = 1/(1+x**i)
        row.extend([(arb(k)/11, 1-y), (-arb(k)/11, y)])
    return v, row


def geometry(r, t):
    c = (4+3*t*t)/5
    R = arb(7)/5
    check(abs(t-c) > arb("1.685"), "distance to source")
    _, row = inputs(t)
    pts = [acb(0), acb(1)]+[z for _, z in row]
    q = 1/t
    disks = [(acb(0), R)]
    for j in range(5):
        check(all(abs(z) < arb('1.28') and abs(z-c) < arb('1.27') for z in pts),
              ("short words", j))
        pts = [w for z in pts for w in (q*z, q**3*(z-t))]
        disks = [w for z, h in disks for w in
                 ((q*z, abs(q)*h), (q**3*(z-t), abs(q)**3*h))]
    check(all(abs(z)+h < arb('1.37') and abs(z-c)+h < arb("1.38") for z, h in disks),
          "all length-five images")
    check(abs(q)**3+abs(q)**9 < arb("0.75"), "third derivative")
    vr, row = inputs(r)
    A = lambda z: r+r**3*z
    B = lambda z: r+r**2*z
    left, right = arb("0.710"), arb("1.28")
    cr = (4+3*r*r)/5
    check(all(left < z < right for z in [A(z) for _, z in row]
              +[A(left), A(right), B(left), B(right)]), "real interval")
    check(0 < r**2+r**3 < arb("0.8") and cr-r > arb("0.39"), "real contraction")
    check(max(cr-left, right-cr) < arb("0.94")*(cr-r), "real Taylor ratio")
    check(arb("0.68232780382") < r < arb("0.68232780383"), "real interval for root")
    check(arb("1.16154139999") < t.imag < arb("1.16154140001"), "imaginary interval")
    check(arb("1.276") < r/(1-r*r) < arb("1.277"), "Cantor endpoint")
    center = acb(arb("0.1735"), arb("-0.1385"))
    z = 1-q**3+q**3*center
    check((q*center).real < 0 and z.real < arb("0.70") and z.imag < arb("-0.36"),
          "strip centers")
    check(abs(q)*arb("1.135") < arb("0.94") and abs(q**3)*arb("1.135") < arb("0.641"),
          "strip radii")
    corner = acb(arb("1.275"), arb(0, "0.001"))
    check((c+(t-c)*(corner-cr)/(r-cr)).imag < arb("-1.28"), "affine strip")
    inside = []
    for b in (-1, 0, 1):
        for d in (-1, 0, 1):
            m = -(b*r+d*r*r).floor()
            check(m.is_exact(), "unique integer")
            size = abs(m+b*t+d*t*t)
            if size < R:
                inside.append((b, d))
            else:
                check(size > R, "window boundary")
    check(inside == [(0, 0), (1, 0)], "window zeros")
    print("PASS 32 complex disks, short words and the real interval.")


def exp_terms(z, N):
    out = [arb(1)]
    for n in range(1, N+1):
        out.append(out[-1]*z/n)
    return out


def series(x, N, real):
    v, row = inputs(x)
    c = (4+3*x**2)/5
    u = x-c
    if real:
        # g -> g-g(A)+g(B) with right side -P(g(A)).
        row = [(-w, x+x**3*z) for w, z in row]
        maps = [(x**3, x, 1), (x**2, x, -1)]
    else:
        maps = [(1/x, x*0, 1), (1/x**3, -1/x**2, 1)]

    source = [0]*(N+1)
    for w, z in row:
        for i, t in enumerate(exp_terms((z-c)/u, N)):
            source[i] += w*t
    shifts = [exp_terms((a*c+b-c)/u, N) for a, b, _ in maps]
    parts = [[], []]
    scale = [arb(1), arb(1)]
    factorial = arb(1)
    total = x*0
    for n in range(N+1):
        diagonal = arb(1)
        value = source[n]
        for j, (a, _, sign) in enumerate(maps):
            diagonal -= sign*scale[j]
            value += sign*sum(z*shifts[j][n-i] for i, z in enumerate(parts[j]))
        m = value/diagonal
        for j, (a, _, _) in enumerate(maps):
            parts[j].append(scale[j]*m)
            scale[j] *= a
        if n:
            total -= m*factorial
            factorial *= n
        else:
            check(abs(m+2) < arb("1e-80"), "mass")
    # Bounds for the logarithmic tails in Section 2.
    if real:
        tail = 20000*arb("0.94")**(N+1)/arb("0.06")
    else:
        ratio = arb("0.82")*((arb(N+3)/(N+2))**2)
        tail = 200000*(N+2)**2*arb("0.82")**(N+1)/(1-ratio)
    total += arb(0, tail) if real else acb(arb(0, tail), arb(0, tail))
    value = x**5*(v*x**4/(c-x))**2*total.exp()
    return value


def check_limits():
    ctx.prec = 1536
    r, x = roots()
    geometry(r, x)
    W = series(x, 800, False)
    real = series(r, 900, True)
    print("Cubic-field recurrence, complex:", W.str(58))
    print("Real discrepancy:", abs(real-1).str(6))
    print("Polynomial discrepancy:", abs(W*W-(x+x*x)*W+1).str(6))
    check(abs(real-1) < arb("3e-19"), "real normalization")
    check(abs(W*W-(x+x*x)*W+1) < arb("5e-57"), "numerical comparison")
    check(abs(W) < 1, "root selection")
    w0 = (x+x*x+(x*x+2*x*x*x+x**4-4).sqrt())/2
    if abs(w0) > 1:
        w0 = 1/w0
    check(abs(w0) < 1 and abs(w0+1/w0-x-x*x) < arb("1e-80"), "quadratic")
    box = acb(arb("-0.57","0.01"), arb("-0.495","0.015"))
    check(box.contains(W) and box.contains(w0), "coarse root box")
    check(((box+box)*(1-1/(box*box))/(2-x-x*x)).imag < 0, "trace test")
    # Independent Lambert sum for W. Both nomes have modulus below 2/3.
    tau = (2+x)/11
    sigma = (4-x*x)/11
    Q, S = [(2*acb(0, arb.pi())*t).exp() for t in (tau, sigma)]
    h = arb(2)/3
    check(max(abs(Q), abs(S)) < h, "nomes")
    t, u = Q, S
    L = acb(0)
    for n in range(1, 401):
        chi = (0, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1)[n % 11]
        L += chi*(t+u)/(n*(1-t)*(1-u))
        t *= Q
        u *= S
    tail = 2*h**401/(401*(1-h)**3)
    ref = (acb(0, arb(11).sqrt())*(L+acb(arb(0, tail), arb(0, tail)))).exp()
    check(W.overlaps(ref) and abs(W-ref) < arb("3e-57"), "independent Lambert sum")


def bound_disk(t):
    q = 1/t
    c = acb(arb("0.1735"), arb("-0.1385"))
    D = arb("1.57")
    R = arb("1.134")
    u, w = arb("0.827"), arb("0.564")
    check(abs(q) < u and abs(q**3) < w and abs(1-q**3)+w*D < D, "invariant disk")
    todo = [(acb(0), acb(1), arb(1), 0)]
    nodes = leaves = depth = 0
    while todo:
        a, s, m, d = todo.pop()
        nodes += 1
        check(d <= 12, "depth")
        if abs(a-c)+D*m < R:
            leaves += 1
            depth = max(d, depth)
        else:
            todo.extend(((a, s*q, m*u, d+1), (a+s*(1-q**3), s*q**3, m*w, d+1)))
    check((nodes, leaves, depth) == (115, 58, 12), "cover")
    print("PASS 115-node disk cover of depth 12.")

    coefs = [acb(i, j)/1000 for i, j in [(72, -139), (65, -416), (-376, -91),
                                        (-701, -34), (-525, 876), (1000, 0)]]
    cap = arb("1.025")**5
    todo = [(acb(0), acb(1), arb(1), 0)]
    nodes = leaves = depth = 0
    while todo:
        a, s, m, d = todo.pop()
        nodes += 1
        check(d <= 12, "polynomial cover depth")
        h = [sum(coefs[k]*comb(k, j)*a**(k-j)*s**j for k in range(j, 6))
             for j in range(6)]
        if abs(a-c)+D*m < R and sum(abs(z)*D**j for j, z in enumerate(h)) < cap:
            leaves += 1
            depth = max(d, depth)
        else:
            for i in range(6):
                bern = sum(h[j]*comb(i, j)/comb(5, j) for j in range(i+1))
                check(abs(bern) < cap, "segment Bernstein bound")
            todo.extend(((a, s*q, m*u, d+1), (a+s*(1-q**3), s*q**3, m*w, d+1)))
    check((nodes, leaves, depth) == (231, 116, 12), "polynomial cover")
    print("PASS polynomial cover:", nodes, leaves, depth)


def exact():
    X = fmpq_poly([0, 1])
    F = X**3+X-1

    def inv(t):
        g, u, _ = t.xgcd(F)
        check(g.degree() == 0, "nonzero field element")
        return (u/g[0]) % F

    b = (218-52*X+48*X*X)/341
    D = 5+4*X+2*X*X
    v = inv(1-X**5)
    check(sum(weights[i]*i for i in weights) == 55, "real correction")
    check((sum(k*(1-2*inv(1+X**i)) for i, k in weights.items())-11*b*D) % F == 0,
          "complex correction")
    q = inv(X)
    a = 1-q**3 % F
    check((v-1-X**5*v) % F == 0 and a == -(q*q % F), "affine identities")
    # Standard moments for a single source [v], and first derivatives in the twist.
    N = 40
    old = []
    deriv = []
    for n in range(N+1):
        diagonal = (1-q**n-q**(3*n)) % F
        invd = inv(diagonal)
        row = [(comb(n, j)*a**(n-j)*q**(3*j)) % F for j in range(n)]
        t = sum((h*y % F for h, y in zip(row, old)), fmpq_poly())
        val = ((v**n+t)*invd) % F
        dt = sum((h*y % F for h, y in zip(row, deriv)), fmpq_poly())
        der = ((3*t+dt+(q**n+3*q**(3*n))*val)*invd) % F
        old.append(val)
        deriv.append(der)
    for n in range(1, N+1):
        # C_k = M(x^k-(x-1)^k)+(q^k+q^(2k))M((x-theta)^k-(x-1)^k).
        def diff(values, h):
            return sum(comb(n, j)*((-h)**(n-j)-(-1)**(n-j))*values[j]
                       for j in range(n)) % F
        A = (q**n+q**(2*n)) % F
        C = (diff(old, X*0)+A*diff(old, X)) % F
        Cp = (diff(deriv, X*0)+A*diff(deriv, X)
              +(q**n+2*q**(2*n))*diff(old, X)) % F
        check((C+sum((X**i*v)**n for i in range(1, 6))) % F == 0, "winding")
        check(((1-q**n)*Cp-q**n*C) % F == 0, "first twist")
    # Integrality of the binomial moments at the chosen degree-one primes.
    basis = X**0
    binomial = []
    for n in range(N+1):
        binomial.append(sum(basis[j]*old[j] for j in range(n+1)))
        basis = basis*(X-n)/(n+1)
    def integral(y, p, a):
        den = int(y.denom())
        mod = 1
        while den % p == 0:
            den //= p
            mod *= p
        while (a**3+a-1) % mod:
            a = (a-(a**3+a-1)*pow(3*a*a+1, -1, mod)) % mod
        return int(y.numer()(a)) % mod == 0

    for p, r in [(3, 2), (13, 6), (17, 6), (23, 19), (29, 3), (37, 12)]:
        check((r**3+r-1) % p == 0 and pow(-31, (p-1)//2, p) == p-1, "type (1,2)")
        check(all(integral(y, p, r) for y in binomial), ("integrality", p))
    # A split prime where the same assertion fails.
    examples = [(i, r) for i, t in enumerate(old) for r in [4, 9, 54]
                if not integral(t, 67, r)]
    check(examples[0] == (7, 4), "split counterexample")
    print("PASS first nonintegral power moment over 67 at index 7, root 4.")
    print("PASS exact moments and derivatives through 40, six degree-one primes.")


if __name__ == "__main__":
    exact()
    check_limits()
    bound_disk(roots()[1])
