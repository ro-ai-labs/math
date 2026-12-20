"""Rigorous checks for the integer series and the cubic isolated zero."""
from flint import acb, arb, ctx


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def root():
    # r^3+r-1 has derivative at least one on the real axis
    r = arb(2)/3
    for _ in range(6):
        r -= (r**3+r-1)/(3*r**2+1)
    r += arb(0, abs(r**3+r-1))
    require(r.lower()**3+r.lower() < 1 < r.upper()**3+r.upper(), "root bracket")
    return acb(-r/2, (1/r-r**2/4).sqrt())


def pad(x, err):
    return x + acb(arb(0, err), arb(0, err))


def theta(u):
    r = arb(97)/100
    require(abs(u) < r, "theta radius")
    # m^2+mn+3n^2 >= (m^2+n^2)/2, union bound the two tails
    M = 96
    err = 4*r**(arb((M+1)**2)/2)/(1-r**(M+1))*(
        1+(2*arb.pi()/(-r.log())).sqrt())
    require(err < arb('1e-57'), "theta remainder")
    count = {}
    for m in range(-M, M+1):
        for n in range(-M, M+1):
            t = m*m+m*n+3*n*n
            count[t] = count.get(t, 0)+1
    return pad(sum(a*u**d for d, a in count.items()), err)


def series(u, v, zeta):
    # Return P_j, u dP_j/du, v dP_j/dv by the Fourier expansion
    r = arb(97)/100
    require(abs(u) < r and abs(v) < r, "series radius")
    N = 4608
    err = 12*r**(N+1)/(1-r)**4
    require(err < arb("1e-52"), "log and jet remainder")
    b = [sum(zeta[h*k%11]-zeta[-h*k%11] for h in (2,3,4))
         for k in range(11)]
    sums = [[acb(0)]*11 for _ in range(3)]
    for d in range(1, N+1):
        x, y = u**d, v**d
        c = 1/((1-x)*(1-y))
        for row, t in zip(sums, (c*(x+y)/d, c*x*(1+y)/(1-x), c*y*(1+x)/(1-y))):
            row[d%11] += t
    raw = [[pad(sum(b[j*k%11]*val for k, val in enumerate(row)), err)
            for j in range(11)] for row in sums]
    vals = [v.exp() for v in raw[0]]
    out = []
    for row in ([1]*11, raw[1], raw[2]):
        out.append([sum(zeta[-j*k%11]*vals[j]*row[j] for j in range(11))/11
                    for k in range(11)])
    return vals, out


def check_jacobian(x, y, zeta):
    _, (_, du, dv) = series(x, y, zeta)
    a, b = (du[9]-du[0])/x, (dv[9]-dv[0])/y
    c, d = (du[9]-du[1])/x, (dv[9]-dv[1])/y
    det = a*d-b*c
    print("Ordinary Jacobian determinant interval:", det.str(10))
    require(abs(det) > 80 and abs(det.real+arb("80.034")) < arb("0.001")
            and abs(det.imag+arb("23.880")) < arb("0.001"), "box injectivity")


def fixed_table():
    def chi(j):
        return 1 if j % 11 in (1, 3, 4, 5, 9) else -1

    def phase(j):
        return 3*j**3+8*j**2+9*j

    for j, power in [(0, -3), (3, -2), (4, 0), (5, 1)]:
        for k in (j, -j):
            exponents = [(b-k, -b-k) for b in (1, 1, -2)]
            require(all(x % 11 and y % 11 for x, y in exponents), "fixed labels")
            require(sum(phase(x)-phase(y) for x, y in exponents) % 11 == 8,
                    "fixed phase")
            require(sum(chi(y)-chi(x) for x, y in exponents) == 2*power,
                    "fixed power")


def separated_test(T, S, lam):
    # Compare the direct shifted product against the separated theta formula.
    # Divide by the common constant prod Theta_T(b) Theta_S(b) / 2.
    def phi(x, t=T, d=0):
        return x.modular_theta(t, d)[0]

    def ell(x):
        return phi(x, T-S, 1)/phi(x, T-S)

    def g(x, t):
        return phi(2*x, t)/phi(x, t)

    a = acb(1)/11

    def h(x, t=T):
        return phi(x+a, t)**2*phi(x-2*a, t)

    def shifted(x):
        return h(x)*h(-x, S)/(h(acb(0))*h(acb(0), S)*g(x, T)*g(x, S))

    def k(r, w):
        A = acb(-8*r)/11
        eta = A*T-acb(r)/11
        return ((2*A*w).exp_pi_i()*phi(acb(0), T, 1)*phi(w+eta)
                / (phi(w)*phi(eta)))

    def d(r):
        def cos(j):
            return (arb(j*r)/11).cos_pi()

        return (lam-1)/11*(cos(10)-1+(1+lam)*(cos(6)-cos(8)))

    for z in [acb(13, 5)/101, acb(-7, 2)/97]:
        def ell_j(j):
            return (ell(z+j*a)+ell(z-j*a))/2

        K = ell_j(5)-ell_j(0)+(1+lam)*(ell_j(3)-ell_j(4))
        direct = 2*K*(shifted(z)-shifted(-z))
        sep = acb(0)
        for b in [acb(1)/2, T/2, (1+T)/2]:
            c = h(b)*phi(b)/(h(acb(0))*phi(2*b, T, 1))
            for r in range(1, 11):
                sep += d(r)*c*k(-r, z-b)*k(r, lam*z-b)
        require(abs(direct)>arb("1e-8") and abs(sep/direct-1)<arb("1e-50"),
                "separated theta signs")


def main():
    ctx.prec = 256
    th = root()
    lam = th**5
    T = (lam-1)/11
    S = T/lam
    fixed_table()
    separated_test(T, S, lam)
    q, p = (2*T).exp_pi_i(), (2*S).exp_pi_i()
    zeta = [(acb(2*j)/11).exp_pi_i() for j in range(11)]
    vals, (P, _, _) = series(q, p, zeta)
    V = zeta[8]/vals[1]
    require(V.real < -1 and V.imag > arb("0.86") and lam.real < -2,
            "root signs")
    fq, fp = theta(q), theta(p)
    require(abs(fq) > 2 and abs(fp-lam*fq) < arb("1e-50"), "binary theta")
    L = (11*P[8]-6)*fq-5*fp
    # Finite precision checks only. They do not prove these conjectured zeros.
    require(abs(L) < arb("1e-50"), "conjectured defect")
    require(abs(P[7]-P[9]-((2+th)/11).sqrt()) < arb("1e-50"), "sign")
    print("Integer-series residual enclosed in", L.str(9))
    rad = arb("1e-10")
    x0 = acb("-0.36728257404", "-0.72190315746")
    y0 = acb("0.68317560223", "0.68762670265")
    require(abs(q-x0) < rad and abs(p-y0) < rad, "rational box")
    check_jacobian(pad(x0, rad), pad(y0, rad), zeta)
    print("PASS rational box, fixed labels, theta signs and separated formula.")


if __name__ == "__main__":
    main()
