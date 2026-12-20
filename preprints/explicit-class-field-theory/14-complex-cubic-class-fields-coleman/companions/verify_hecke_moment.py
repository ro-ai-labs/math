"""Rigorous odd-residue moments at the base and conductor nine (python-flint 0.9)."""
from flint import acb, arb, ctx

ctx.prec = 192
pi = arb.pi()
root11 = arb(11).sqrt()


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


def chi(n):
    return {0: 0, 1: 1, 10: -1}[pow(n, 5, 11)]


def norm(a, b):
    return a**3+a*b**2+b**3


def character(q):
    if q == 1:
        return [acb(1)]
    require(q == 9, "known conductor")
    values = [acb(0)]*9
    for i in range(3):
        values[2**i] = values[-2**i] = acb(arb(2*i)/3).exp_pi_i()
    return values


def thicken(value, error):
    return value+acb(arb(0, error), arb(0, error))


def real_axis(r, lam):
    """Trapezoid on log t. Expand the Legendre factor by the Gauss sum."""
    q = len(lam)
    m = 11*q
    step = arb(1)/25
    roots = [acb(arb(2*j)/11).exp_pi_i() for j in range(11)]
    bins = [[lam[norm(a, b) % q] for b in range(q)] for a in range(q)]

    def lifts(pows, j):
        den = 1/(1-roots[j*q % 11]*pows[q])
        out = [den*roots[j*a % 11]*pows[a] for a in range(q)]
        out[0] -= arb(1)/2
        return out

    ans = acb(0)
    for k in range(-50*25, 5*25+1):
        t = (k*step).exp()
        tx, ty = (-t).exp(), (-r*t).exp()
        xs = [tx**a for a in range(q+1)]
        ys = [ty**a for a in range(q+1)]
        for j in range(1, 6):
            aa, bb = lifts(xs, j), lifts(ys, -2*j)
            # Pair j with -j before applying the possibly complex twist.
            ans += chi(j)*sum(w*(x*y).imag for x, row in zip(aa, bins)
                              for y, w in zip(bb, row))
    error = (600*m**2/((pi/step).exp()-1)
             + 225*m**3*(-arb(50)).exp() + 32*(-arb(5).exp()/2).exp())
    require(error < arb(1)/10**12, ("integral remainder", error))
    return thicken(2*step*ans/root11, error)


def rectangle_term(theta, lam):
    """Half the transform of the real parts of D^> minus D^<."""
    q = len(lam)
    limit = 100*q
    roots = [acb(arb(2*j)/q).exp_pi_i() for j in range(q)]
    ans = acb(0)
    for sign, z in ((1, (2+theta)/11), (-1, (4-theta**2)/11)):
        require(2*pi*z.imag > arb(2)/5, "axis decay")
        weights = [[lam[(norm(2*d+11*w, d) if sign == 1 else
                         -norm(d, -5*d-11*w)) % q]
                    for w in range(q)] for d in range(1, q+1)]
        for n in range(1, limit+1):
            if not chi(n):
                continue
            x = (2*n*z/q).exp_pi_i()
            y = x/(1-x**q)
            phases = [roots[n*w % q] for w in range(q)]
            for row in weights:
                ans += (sign*chi(n)*sum(v*(y*phase).imag
                                        for v, phase in zip(row, phases))/n)
                y *= x
    b = (-arb(2)/(5*q)).exp()
    tail = root11*q*b**(limit+1)/((limit+1)*(1-b)*(1-b**(limit+1)))
    require(tail < arb(1)/10**15, ("axis remainder", tail))
    return thicken(ans*root11/2, tail)


def main():
    theta, r = cubic_root()
    for q in (1, 9):
        lam = character(q)
        a = real_axis(r, lam)
        b = rectangle_term(theta, lam)
        moment = a+b
        if q == 1:
            require(60579133 < moment.real*10**8 < 60579134, ("base", moment))
        else:
            require(abs(moment*10**8-acb(-73533699, 74370009)) < 1,
                    ("conductor nine", moment))
        print("PASS Q", q, "moment/pi", moment)


if __name__ == "__main__":
    main()
