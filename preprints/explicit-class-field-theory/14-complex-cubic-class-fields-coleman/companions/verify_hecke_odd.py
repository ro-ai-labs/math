"""Rigorous first heat coefficient for discriminant -31 (python-flint 0.9.0)."""
from flint import acb, arb, ctx

ctx.prec = 128
pi = arb.pi()
i = acb(0, 1)
bound = 220


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def cubic_root():
    r = arb(2)/3
    for _ in range(6):
        r -= (r**3+r-1)/(3*r**2+1)
    r += arb(0, abs(r**3+r-1))
    require(r.lower()**3+r.lower() < 1 < r.upper()**3+r.upper(), "root bracket")
    return acb(-r/2, (1/r-r*r/4).sqrt()), r


def coefficients():
    d = [arb(0) for _ in range(bound+1)]
    for n in range(1, bound+1):
        chi = {0: 0, 1: 1, 10: -1}[pow(n, 5, 11)]
        for k in range(n, bound+1, n):
            d[k] += arb(chi)/n
    return d[:0:-1]


def line(w, alpha, delta, sign, d):
    require(pi*w.imag > arb(1)/5, "contour decay")

    def fn(t, analytic):
        x = sign*t+i*(1+t)/2
        g = ((1+i*x).log(analytic=analytic)-(1-i*x).log(analytic=analytic))/(2*i)
        deriv = (3*(alpha-g).sin()-(g-delta)*(alpha-g).cos())/(2*(1+x*x))
        q = (2*(w.real+w.imag*x)).exp_pi_i()
        s = acb(0)
        for coeff in d:
            s = (s+coeff)*q
        return s*deriv*(1+i*sign/2)

    return acb.integral(fn, 0, bound, rel_tol=2**-54, abs_tol=2**-54).real


def main():
    theta, r = cubic_root()
    psi = theta.arg()
    a = ((theta-r)/(theta-theta.conjugate())).arg()
    tau, sigma = (2+theta)/11, (4-theta**2)/11
    d = coefficients()
    value = -((a-psi).sin()-a.sin()-psi*a.cos()/2)*pi/arb(11).sqrt()
    for w, angle, shift in [(tau, a-pi, psi), (sigma, a-psi, arb(0))]:
        for sign in (-1, 1):
            value -= line(w, angle, shift, sign, d)
    # Two axes, two rays per axis. Each omitted piece on one axis
    # after multiplication by |d_k| <= k costs <=320 exp(-k*(1+T)/5).
    q = (-arb(1)/5).exp()
    error = 640*q**(bound+1)*(1/(1-q)+bound)
    require(error < arb(1)/10**13, "omitted rays and indices")
    value += arb(0, error)
    heat = -2*arb(11).sqrt()*value/(pi*pi.sqrt())
    residue = -heat/pi.sqrt()
    require(770843650 < heat*10**9 < 770843652, ("linear heat term", heat))
    require(-434901960 < residue*10**9 < -434901957, ("pole residue", residue))
    print("PASS base heat coefficient", heat, "and residue at -1", residue)


if __name__ == "__main__":
    main()
