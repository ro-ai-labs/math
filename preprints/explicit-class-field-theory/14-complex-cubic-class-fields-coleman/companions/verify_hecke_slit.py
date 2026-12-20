"""Finite ball tests for Hecke values at the cubic slit.

Run python3 -B verify_hecke_slit.py with python-flint 0.9.0.
No ideal or spectral limit is approximated by the tests.
"""
from flint import acb, arb, ctx

ctx.prec = 160
pi = arb.pi()
i = acb(0, 1)
tolerance = arb(1) / 10**20


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def check(left, right, label):
    require(abs(left - right) < tolerance, (label, left, right))


def integral(fn, start, end):
    return acb.integral(fn, start, end, rel_tol=2**-105, abs_tol=2**-105)


def cubic_data():
    # r^3+r-1 has derivative at least one, so residual bounds root error.
    x = arb(2) / 3
    for _ in range(7):
        x -= (x**3+x-1)/(3*x*x+1)
    r = x + arb(0, abs(x**3+x-1))
    require(r.lower()**3+r.lower() < 1 < r.upper()**3+r.upper(), "root bracket")
    theta = acb(-r/2, (1/r-r*r/4).sqrt())
    rho = theta/r
    c = (theta-r)/(theta-theta.conjugate())
    d = (2+theta)/(2+r)
    return r, theta, rho, c, d


r, theta, rho, c, d = cubic_data()
psi, ell, a = theta.arg(), abs(rho).log(), c.arg()
w = -c.conjugate()


def defects():
    # v=|theta| exp(x). For |x|>=70 the absolute logarithm of
    # |(v+theta)/(v-theta)| is <=3 exp(-|x|).
    def fn(x, analytic):
        v = abs(theta)*x.exp()
        u = v*v+abs(theta)**2
        return ((u+2*v*theta.real)/(u-2*v*theta.real)).log(analytic=analytic)
    ellipse = integral(fn, -70, 70).real + arb(0, 12*arb(-70).exp())
    check(ellipse, pi**2-2*pi*psi, "ellipse defect")
    norm = 2*(pi**2/2+ellipse)/3
    check((norm-ellipse)/(2*pi), psi/3, "change of phase")
    print("PASS ellipse integral and norm correction.")


def sawtooth_test(m, t):
    # Integrate both translated Fourier multipliers separately. In the
    # central interval use v directly. At the two ends put |v|=pi/2-exp(-x).
    def integrand(v, cos_v, analytic):
        return (-i*(m*v+t*cos_v.log(analytic=analytic))).exp()

    def tail(sign, width):
        def fn(x, analytic):
            y = (-x).exp()
            v = sign*(pi/2-y)
            return y*integrand(v, y.sin(), analytic)
        return integral(fn, -width.log(), 70)

    middle = integral(lambda v, an: integrand(v, v.cos(), an), a-psi, a)
    left = tail(-1, pi/2+a-psi)
    right = tail(1, pi/2-a)
    # The integrand has modulus one on the real axis. The first moment
    # cancels from the difference because omega(rho)=1.
    err = arb(0, 2*arb(-70).exp())
    total = left+middle+right+acb(err, err)
    # beta=v+arg(u). On each piece h(beta)/(2*pi)=v+const.
    # The jump for u=rho*w is at a-psi, the one for u=w is at a.
    before = (w.arg()-pi/2)*total-pi*right
    after = ((rho*w).arg()+pi/2)*total+pi*left
    # Include the omitted end intervals once more in the step corrections.
    return total, (after-before)+acb(pi*err, pi*err)


def frequency(m, k):
    t = (2*pi*k-m*psi)/ell

    def omega(z):
        return (i*(m*z.arg()+t*abs(z).log())).exp()

    check(omega(rho), 1, "unit action")
    complete, step = sawtooth_test(m, t)
    beta = (pi*(i*t*arb(2).log()).exp()*(1-i*t).gamma()
            / ((1+(m-i*t)/2).gamma()*(1+(-m-i*t)/2).gamma()))
    check(complete, beta, ("complete beta", m, k))

    # Parametrize the actual straight segment, independent of the polar
    # beta integral. For z=1+x(rho-1), d arg z=Im(rho) dx/|z|^2.
    def line(x, analytic):
        z = 1+x*(rho-1)
        radius2 = z*(1+x*(rho.conjugate()-1))
        return rho.imag*z**m*((i*t-m-2)*radius2.log(analytic=analytic)/2).exp()

    arc = integral(line, 0, 1)
    W = omega(d).conjugate()*step/(2*ell*complete)
    I = omega(2*c.conjugate())*arc
    check(W, omega(d).conjugate()*(psi-pi*I/beta)/(2*ell),
          ("translated Fourier coefficient", m, k))
    if m == k == 0:
        check(W, 0, "zero mean")
        return

    # Integrate the branch over its wedge in log-polar coordinates.
    # Its linear sawtooth has Fourier coefficient -i/m at bar omega if k=0.
    def wedge(phi, analytic):
        f = -(2*abs(c)*(phi-a).cos()).log(analytic=analytic)
        return ((i*m*phi).exp()*((i*t*ell*phi/psi).exp()-(i*t*f).exp())
                / (i*t*ell))

    Vbar = integral(wedge, 0, psi) - (i/m if k == 0 else 0)
    check(Vbar, -arc/(i*t*ell), ("branch coefficient", m, k))

    # The full completed functional equation, before simplifying gamma factors.
    j, e = abs(m), (m+1) % 2
    gamma = (2+theta)*(1+3*theta**2)/((2+r)*(1+3*r**2))
    root = i*(-i)**(e+j)*omega(gamma)
    real = ((arb(1)/2+i*t)*pi.log()).exp()*((e-i*t)/2).gamma()
    real /= ((1+e+i*t)/2).gamma()
    complex_part = ((1-i*t)*(2*pi).log()).exp()*((j+i*t)/2).gamma()
    complex_part /= (1+(j-i*t)/2).gamma()
    factor = root*real*complex_part/arb(341).sqrt()
    check(factor, 4*pi*omega(d/(2*c.conjugate()))*beta/(i*t*arb(341).sqrt()),
          ("functional equation", m, k))
    adjusted = W-psi*omega(d).conjugate()/(2*ell)
    check(adjusted*factor*arb(341).sqrt()/(2*pi**2), Vbar,
          ("point mass and dual multiplier", m, k))


def chi(n):
    return {0: 0, 1: 1, 10: -1}[pow(n, 5, 11)]


def theta_signs():
    """Poisson identity at its fixed scales. The sum uses all three coordinates."""
    g0, g1 = (2+r)*(1+3*r*r), (2+theta)*(1+3*theta**2)
    Y, Z = 1/g0.sqrt(), 1/abs(g1).sqrt()
    # a,b,c are traces with factors (1+x^2), x, 1 divided by f'(x).
    for h in (lambda x: 1+x*x, lambda x: x, lambda x: 1):
        dual = sum(abs(h(x)/(1+3*x*x))**2*abs((2+x)*(1+3*x*x))
                   for x in (r, theta, theta))
        require(dual < 4, "theta ellipsoid")
    # H=max(|a|,|b|,|c|)<=2 sqrt(S), S=v^2+2|z|^2.
    # Beyond H=12 each term is <=S^2 exp(-pi S)<=exp(-2 S).
    # A shell has <=26 H^2 terms and successive bounds more than halve.
    tail = 52*13**2*(-arb(13)**2/2).exp()
    require(tail < arb(1)/10**31, "theta tail")
    sums = [acb(0) for _ in range(4)]
    for b0 in range(-12, 13):
        for c0 in range(-12, 13):
            real, comp = b0*r+c0*r*r, b0*theta+c0*theta**2
            for a0 in range(-12, 13):
                sign = chi(a0-2*b0+4*c0)
                if sign:
                    v, z = (real+a0)*Y, (comp+a0)*Z
                    weight = sign*(-pi*(v*v+2*abs(z)**2)).exp()
                    for m, poly in enumerate((v, z, v*z*z, z**3)):
                        sums[m] += weight*poly
    error = arb(0, tail)
    for m, total in enumerate(sums):
        total += acb(error, error)
        require(abs(total) > tolerance, ("zero theta", m))
        root = i*(-i)**(m+(m+1) % 2)*(g1/abs(g1))**m
        check(total, root*total.conjugate(), ("theta sign", m))
    print("PASS four fixed-scale theta sums with Gaussian tails.")


def norm(n, l, h):
    # Multiplication by n+(2+theta)(h-theta*l)=x+y*theta+z*theta^2.
    x, y, z = n+2*h, h-2*l, -l
    return (x*((x-z)**2-y*(z-y))-z*(y*(x-z)-z*(z-y))
            + y*(y*y-z*(x-z)))


def twists(Q):
    size, period = Q//3, 11*Q
    level = {9: 2, 27: 3}[Q]
    logs = {s*pow(2, j, Q) % Q: j for j in range(size) for s in (-1, 1)}
    require(len(logs) == 2*size, "unit labels")
    # Count Fourier exponents before evaluating at roots of unity. An
    # exponent pair (a,b) contributes exp(2*pi*i*(a-k*33*b)/period).
    probes = [(1, 0, 0), (2, 1, -1), (-1, 1, 1), (3, 0, 0), (11, 0, 0)]
    hist = [[0]*(period*size) for _ in probes]
    counts = [[0]*size for _ in range(Q)]
    for n in range(period):
        sign = chi(n)
        if not sign and n >= Q:
            continue
        for l in range(Q):
            for h in range(Q):
                label = logs.get(norm(n, l, h) % Q)
                if label is None:
                    continue
                if n < Q:
                    counts[n][label] += 1
                if sign:
                    for table, (u, v, w0) in zip(hist, probes):
                        # Trace(alpha*beta/(Q*pi0*f')) times 11Q.
                        phase = (n*u+11*(2*l*v-h*v-l*w0)) % period
                        table[phase*size+label] += sign

    roots = [(acb(2*j)/period).exp_pi_i() for j in range(period)]
    cot = [0]+[(arb(n)/period).cot_pi() for n in range(1, period)]
    for k in range(size):
        if k % 3 == 0:
            continue

        def lam(n):
            return roots[(33*k*logs[n % Q]) % period] if n % 3 else acb(0)

        gauss = sum(lam(x)*roots[11*x] for x in range(Q))
        G = (-1)**level*lam(341)*gauss**3
        check(G*G.conjugate()/Q**3, 1, "twisted conductor cancellation")
        for table, beta in zip(hist, probes):
            actual = sum(c0*roots[(j//size-33*k*(j % size)) % period]
                         for j, c0 in enumerate(table) if c0)
            target = i*arb(11).sqrt()*chi(beta[0])*G.conjugate()*lam(norm(*beta))
            check(actual, target, ("finite transform", Q, k, beta))
        averages = [sum(count*roots[-33*k*j % period]
                        for j, count in enumerate(row))/Q**2 for row in counts]
        H = G*pi*sum(chi(n)*averages[n % Q]*cot[n] for n in range(1, period))
        H /= 2*period
        step = sum(lam((11*w0)**3)*(1+sum(chi(h) for h in range(1, 11)
                                            if h*Q+11*w0 > 11*Q))
                   for w0 in range(Q))
        check(H, pi*step/arb(11).sqrt(), ("periodic correction", Q, k))
        require(abs(step) < tolerance if Q == 9 else abs(step) > 1, "step support")
    print(f"PASS Q={Q}, {2*size//3} characters, {len(probes)} dual probes and corrections.")


def even_values():
    """Solve the two wall equations directly as formal series with ball coefficients."""
    from math import factorial
    from flint import acb_series, arb_series, fmpq_series, fmpq
    bound = 8
    saved = ctx.cap
    ctx.cap = 2*bound + 2
    x = acb_series([0, 1])

    def wall(u):
        # The derivative in phi of Im(e^(-iu)(1-exp(-x exp(i phi))))/x
        # at (0,u) equals 1. Solve each coefficient without using reversion.
        phi = acb_series([u])
        for j in range(1, 2*bound+1):
            w = ((-i*u).exp()*(1-(-x*(i*phi).exp()).exp()))[j+1]
            phi[j] = -w.imag
        return arb_series([phi[j].real for j in range(2*bound+1)])

    beta = (11/(1+3*theta**2)).arg()
    b1 = pi/2-beta
    a1 = b1-psi
    lower, upper, low2, up2 = (wall(u) for u in (a1, b1, a1+pi, b1+pi))
    mean = ((upper-lower+up2-low2)/4 + arb_series([0, 1]) *
            (lower.cos()-upper.cos()-low2.cos()+up2.cos())/(2*pi))
    check(mean[0], psi/2, "joint zero")
    p = fmpq_series([fmpq(1, n+1) for n in range(ctx.cap)])
    for k in range(1, bound+1):
        h = (1/p)**k

        def G(u):
            return -sum(arb(d*h[k+d]*h[k-d])*(2*d*u).sin()
                        for d in range(1, k+1))/k**2

        scale = (-4)**k*factorial(k)**2
        value = 2*scale*mean[2*k]
        check(value, scale*(G(b1)-G(a1)), ("negative even value", k))
        if k == 1:
            check(value, 2*(2*beta+psi).cos()*psi.sin()/3, "base at -2")
            check(value, (18+3*r-r*r)/(6*arb(31).sqrt()), "sextic generator")
            require(arb("0.58615") < value < arb("0.58616"), "positive at -2")
            print("Base spectral value at -2 from the angular formula:", value.str(16))
    ctx.cap = saved
    print(f"PASS {bound} negative even formulas via the two angular walls.")


def fields():
    """Compute the full step sum and distinguish its conjugates modulo signs."""
    predicted = {
        9: ((0, 1, -1), (1, 0, -1)),
        5: ((-1, 1, 0), (-1, 1, 1)),
        15: ((-2, 0, 1), (0, 1, -2)),
        1: ((0, -2, 0), (1, 0, -1)),
        3: ((0, 1, -1), (0, 0, 1)),
    }
    for k in range(3, 8):
        Q = 3**k
        R, d, s = Q//3, Q//9, Q//27
        indices = {sign*pow(2, j, Q) % Q: j % d
                   for sign in (-1, 1) for j in range(R)}
        require(len(indices) == 2*R, "primitive residues")
        full = [0]*d
        for w in range(Q):
            if w % 3:
                full[indices[11*w % Q]] += 1+sum(
                    chi(h) for h in range(1, 11) if h*Q+11*w > 11*Q)
        triples = tuple(tuple(full[(sign*(1+t*s)) % d] for t in range(3))
                        for sign in (1, -1))
        require(triples == tuple(tuple(2*v for v in row)
                                 for row in predicted[R % 22]), ("two triples", Q))

        def canonical(j):
            # Conjugate using the inverse of j. Reduce by 1+X^s+X^(2s).
            z = tuple(full[(j*t) % d] - full[(j*(2*s+t % s)) % d]
                      for t in range(2*s))
            return min(z, tuple(-x for x in z))

        require(len({canonical(j) for j in range(1, d) if j % 3}) == 2*s,
                ("full orbit after squaring", Q))
    print("PASS five conductor classes and full step-sum orbits through 2187.")


def main():
    fields()
    defects()
    even_values()
    theta_signs()
    modes = [(0, 0), (0, 1), (1, 0), (-1, 0), (2, 1), (-3, -1), (4, 1), (7, 2), (10, 3)]
    for mode in modes:
        frequency(*mode)
    print(f"PASS {len(modes)} frequencies, translated Fourier and branch coefficients.")
    for Q in (9, 27):
        twists(Q)
    print("Finite checks only. The spectral limit and phase identification are not tested.")


if __name__ == "__main__":
    main()
