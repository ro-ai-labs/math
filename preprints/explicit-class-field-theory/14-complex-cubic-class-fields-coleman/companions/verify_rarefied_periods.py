"""Certified displaced contour, computed without gamma labels or a candidate phase."""
from flint import acb, arb, ctx


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def theta():
    r = arb(2)/3
    for _ in range(6):
        r -= (r**3+r-1)/(3*r*r+1)
    r += arb(0, abs(r**3+r-1))
    require(r.lower()**3+r.lower() < 1 < r.upper()**3+r.upper(), "cubic root")
    return acb(-r/2, (1/r-r*r/4).sqrt())


def exact_labels():
    # Columns are exponent of zeta, exponent of Y, and exponent of -sqrt(lambda).
    def phase(j):
        return 3*j**3+8*j**2+9*j

    def symbol(j):
        return 0 if j % 11 == 0 else (1 if j % 11 in (1, 3, 4, 5, 9) else -1)

    for j in range(-5, 6):
        sig = (j > 0) - (j < 0)
        num = [i-j for i in (1, 1, -2)]
        den = [-i-j for i in (1, 1, -2)]
        expected = [(8, -6, 0), (8, 4, 2*sig), (8, 1, -sig),
                    (8, -4, 0), (8, 0, 0), (8, 2, 0)][abs(j)]
        actual = ((sum(map(phase, num))-sum(map(phase, den))) % 11,
                  sum(map(symbol, den))-sum(map(symbol, num)),
                  sum(j % 11 != 0 for j in den)-sum(j % 11 != 0 for j in num))
        require(actual == expected, "fixed label " + str(j))


def pad(x, err):
    return x + acb(arb(0, err), arb(0, err))


def contour(T, S):
    # q=e(T), p=e(S), D=e(delta), eps=1/400, b=exp(2*pi*eps)
    q, p, D = [(2*t).exp_pi_i() for t in (T, S, T-S)]
    zeta = [(2*acb(i)/11).exp_pi_i() for i in range(11)]
    A = [2*(zeta[i]-zeta[-i])+zeta[-2*i % 11]-zeta[2*i % 11]
         for i in range(11)]
    pi = arb.pi()
    eps, width = arb(1)/400, arb(1)/1000
    b = (2*pi*eps).exp()
    bmax = (2*pi*(eps+width)).exp()
    bmin = (2*pi*(eps-width)).exp()
    rho, big = arb("0.985"), arb("0.992")
    den, dden = arb("0.005"), arb("0.16")
    require((1-abs(q))*(1-abs(p)) > den and 1-abs(D) > dden, "denominators")
    require(max(abs(p)*b, abs(q)*b, 1/b, abs(D)*b) < rho, "main radii")
    require(max(abs(p)*bmax, abs(q)*bmax, 1/bmin, abs(D)*bmax) < big, "strip radii")
    # log H(z): sum A_n (p^n e(nz)+q^n e(-nz))/[n(1-q^n)(1-p^n)]
    size, N = 16384, 7500
    sup = arb(0)
    hp, hm = [acb(0)]*size, [acb(0)]*size
    for n in range(1, N+1):
        qn, pn = q**n, p**n
        t = A[n % 11]/(n*(1-qn)*(1-pn))
        sup += abs(t)*(abs(pn)+abs(qn))*bmax**n
        hp[n], hp[-n] = t*pn*b**n, t*qn/b**n
        hm[n], hm[-n] = t*qn*b**n, t*pn/b**n
    logtail = lambda r: 12*r**(N+1)/(den*(N+1)*(1-r))
    sup += logtail(big)
    require(sup < 20, "strip log H majorant")
    bound = 2*sup.exp()  # for H(z)-H(-z)
    kernel_bound = 2*big/((1-big)*dden)
    ratio = (-2*pi*width*size).exp()
    trap_err = 2*bound*kernel_bound*ratio/(1-ratio)
    # DFT evaluates at z=-k/size-i*eps. Pad before exponentiating.
    err = logtail(rho)
    f = [pad(x, err).exp()-pad(y, err).exp()
         for x, y in zip(acb.dft(hp), acb.dft(hm))]
    coeffs = acb.dft(f, inverse=True)
    # Nontrivial projection of theta_1'(z-l/11)/[2*pi*i theta_1(z-l/11)]
    # removes the frequencies divisible by eleven.
    weights = [acb(0)]*11
    for n in range(1, N+1):
        if n % 11:
            dn = D**n
            weights[n % 11] += coeffs[n]/(b**n*(1-dn))
            weights[-n % 11] -= coeffs[-n]*dn*b**n/(1-dn)
    kernel_err = bound*2*rho**(N+1)/((1-rho)*dden)
    require(kernel_err+trap_err < arb("1e-31"), "quadrature error")
    return [pad(sum(zeta[(i*j-8) % 11]*v for j, v in enumerate(weights)),
                kernel_err+trap_err) for i in range(11)]


def main():
    ctx.prec = 224
    exact_labels()
    lam = theta()**5
    T = (lam-1)/11
    A = contour(T, T/lam)
    one = A[4]+(A[1]-lam**2*A[-1])/(lam**2-1)
    left = (A[1]-A[-1])/(lam-1/lam)
    right = (A[2]-A[-2])/(lam.sqrt()-1/lam.sqrt())
    print("Displaced integral:", one.str(30))
    print("Fourth-power residual:", (left-right**4).str(10))
    require(one.contains(1) and abs(one-1) < arb("1e-30"), "constant evaluation")
    require((left-right**4).contains(0) and abs(left-right**4) < arb("1e-29"),
            "fourth-power identity")
    for j in (3, 4, 5):
        require((A[j]-A[-j]).contains(0), "symmetric pair")


if __name__ == "__main__":
    main()
