"""Finite certificates for the base Lambert series. Requires python-flint.

Run python3 -B verify_lambert_reduction.py. All algebraic corrections are
computed over Q. The analytic check uses only defining products and sums.
"""

from fractions import Fraction as F
from math import prod
from flint import acb, arb, ctx


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


# Coefficients in Q[t]/(t^3+t-1), in ascending order.
ONE, T, T2 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
DELTA = (5, -2, 1)
QR = (1, 3, 4, 5, 9)
U, V = (0, 0, -1), (-1, 0, 0)
A, B = (-1, -2, 1), (0, -1, -2)
EDGES = {
    13: ((-3, -1, 0), (-3, -3, -1), (3, 1, 3), -1, (-2, 1, 5)),
    17: ((-2, 1, 0), (-2, -2, 1), (2, -1, 2), 1, (-1, 6, 5)),
}


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def plus(*terms):
    return tuple(map(sum, zip(*terms)))


def scale(s, a):
    return tuple(s*x for x in a)


def minus(a, b):
    return plus(a, scale(-1, b))


def mul(a, b):
    c = [0]*5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for j in (4, 3):
        c[j-3] += c[j]
        c[j-2] -= c[j]
    return tuple(c[:3])


def inverse(a):
    rows = tuple(zip(a, mul(a, T), mul(a, T2)))
    cof = cross(rows[1], rows[2])
    b = scale(F(1, dot(cof, rows[0])), cof)
    check(mul(a, b) == ONE, "cubic inverse")
    return b


def coordinates(rows):
    x, y, z = rows
    det = dot(x, cross(y, z))
    check(abs(det) == 1, "unimodular")
    return det, [scale(det, w) for w in (cross(y,z), cross(z,x), cross(x,y))]


def triangle(*rows):
    """Expand the Laurent series through the constant term.

    Each t/(1-exp(v*t)) contributes -1/v + t/2 - v*t^2/12.
    No cubic term occurs. Compute the cubic coefficient after clearing t^-3.
    """
    det, cols = coordinates(rows)
    total = (0,0,0)
    for h in QR:
        r = [F(h*dot(row, DELTA) % 11, 11) for row in rows]
        x = tuple(sum(r[i]*cols[i][j] for i in range(3)) for j in range(3))
        series = [ONE, x, scale(F(1, 2), mul(x,x)), scale(F(1,6), mul(x,mul(x,x)))]
        for v in cols:
            factor = [scale(-1, inverse(v)), scale(F(1,2), ONE), scale(F(-1,12), v)]
            series = [plus(*(mul(factor[i],series[k-i]) for i in range(min(k,2)+1)))
                      for k in range(4)]
        total = plus(total, scale(det, series[3]))
    return total


def exact():
    check(cross(A,B) == DELTA and mul(DELTA,(2,1,0)) == scale(11,ONE), "period")
    check(coordinates((A,B,T2))[1] == [(-1,0,0),(2,-1,0),DELTA], "edge basis")
    check(all(dot(X,DELTA) == 0 for X in (A,B)), "both walls")
    tau, sig = scale(F(1,11),(2,1,0)), scale(F(1,11),(4,0,-1))
    check(mul(minus(scale(11,tau),scale(2,ONE)),sig) ==
          minus(scale(5,tau),ONE), "modular relation")
    check(sorted(9*h % 11 for h in QR) == list(QR), "unit action")
    check(all((x-y) % 11 == 0 for x,y in zip(mul(T,DELTA),scale(9,DELTA))), "shifts")

    def pull(row, a):
        return tuple(dot(row,mul(a,v)) for v in (ONE,T,T2))

    constant = minus(triangle(A,B,U), triangle(B,U,V))
    check(constant == (F(104,363),F(-13,363),F(13,726)), "boundary correction")
    corr = scale(-2,constant)
    for p,(a,b,g,chi,digits) in EDGES.items():
        check(pull(U,g) == a and pull(V,g) == b, "transport rows")
        check(mul(g,cross(a,b)) == scale(p,T), "scaled period")
        check(dot(g,(1,-2,4)) % 11 == (2 if p == 13 else 1), "transport residue")
        check(sorted(dot(g,(1,-2,4))*h % 11 for h in QR) ==
              sorted(chi*h % 11 for h in QR), "quadratic sign")
        check(all((x-y)%11 == 0 for x,y in zip((dot(a,DELTA),dot(b,DELTA),5),
                                                  digits)), "digits")
        check(dot(ONE,cross(a,b)) == 1, "last coordinate")
        for u,v in ((a,b),(U,V),(A,B)):
            check(pull(u,inverse(T)) == v, "row action")
        c = minus(triangle(a,U,V),triangle(a,b,V))
        expected = (scale(F(1,18876),(1480,343,-749)) if p == 13 else
                    scale(F(1,12342),(-1799,196,-428)))
        check(c == expected, "smoothing correction")
        corr = plus(corr,scale(117 if p==13 else -136,c))
    check(corr == (F(938,33),F(5,132),F(5,132)), "combined correction")
    check(minus(corr,scale(F(5,12),minus(tau,sig))) == scale(F(57,2),ONE), "sign")
    for a,b,c,d in ((5,-1,11,-2),(5,-11,1,-2)):
        s = sum(F(j,c)*(F(-d*j % c,c)-F(1,2)) for j in range(1,c))
        check(a*d-b*c == 1 and F(a+d,12*c)+s == F(1,4), "eta multiplier")
    print("PASS exact edge data, six triangle residues, eta multipliers and sign.")


def exp2pi(z):
    return (2*acb(z)).exp_pi_i()


def gamma(z, tau, sig, n):
    check(z.imag > 0 and (tau+sig-z).imag > 0, "strip")
    q, r = exp2pi(tau), exp2pi(sig)
    check(4*abs(q) < 3 and 4*abs(r) < 3, "product decay")
    a, b = exp2pi(z), exp2pi(tau+sig-z)
    out = acb(1)
    for _ in range(n):
        x, y = a, b
        for _ in range(n):
            out *= (1-y)/(1-x)
            x, y = x*r, y*r
        a, b = a*q, b*q
    return out


def direct(t, p, n):
    if p == 13:
        g = 1-3*t+6*t*t
        tau, sig = (t-3*t*t)/g, -t*t/g
    else:
        g = 1+2*t+6*t*t
        tau, sig = (-t-2*t*t)/g, t*t/g
    out = acb(1)
    for h in QR:
        x,y,z = [j*h % 11 for j in EDGES[p][-1]]
        arg = ((11-x)*tau+y*sig+z)/11
        out *= gamma(arg,tau,sig,n)**p / gamma(p*arg,p*tau,p*sig,n)
    return out


def analytic():
    ctx.prec = 400
    lo, hi = 0, 1 << 380
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3+(mid << 760) < 1 << 1140:
            lo = mid
        else:
            hi = mid
    r = arb(lo,1)/(1 << 380)
    t = acb(-r/2,(1+3*r*r/4).sqrt())
    d = (-2-t).sqrt()
    u = (t+t*t-d)/2
    check(abs(u)>1 and u.imag>0, "base unit")
    q, s = exp2pi((2+t)/11), exp2pi((4-t*t)/11)
    check(3*abs(q) < 2 and 3*abs(s)<2, "series decay")
    count, b = 400, F(2,3)
    tail = 2*b**(count+1)/((count+1)*(1-b)**3)
    check(10**70*tail < 1, "Lambert tail")
    lambert = acb(0)
    for n in range(1,count+1):
        chi = 0 if n % 11 == 0 else (1 if n % 11 in QR else -1)
        x, y = q**n, s**n
        lambert += chi*(x+y)/(n*(1-x)*(1-y))
    exponent = acb(0,-arb(11).sqrt()) * lambert
    check(2 < exponent.imag < 3 and 4*exponent.real > 1 and
          3*exponent.real < 1, "principal branch")
    check(abs(exponent-u.log())*10**65 < 1, "finite candidate comparison")

    n, b = 200, F(3,4)
    check(2*b**n < 1, "log series")
    tail = 5*(9*14+8*18)*8*b**n/(1-b)**2
    check(tail*10**19 < 1, "gamma tail")
    B = direct(t,13,n)**9 / direct(t,17,n)**8
    check(abs(-B/ exponent.exp()-1)*10**18 < 1, "two finite approximations")
    print("PASS 400 Lambert terms and 200 by 200 direct product boxes.")
    print("Lambert exponent:", exponent.str(40))
    return t, exponent


def cusp(cubic_root_value, direct_value):
    """Compare Taylor coefficients and an independently truncated divisor sum."""
    from math import comb, factorial
    ctx.prec = 2048
    zeta = exp2pi(arb(1)/11)
    I = acb(0, 1)
    A = 121/(4*arb.pi()**2)
    root = arb(11).sqrt()
    nmax, order = 512, 16

    def chi(n):
        return 0 if n % 11 == 0 else (1 if n % 11 in QR else -1)

    sums = [acb(0) for _ in range(order+1)]
    for a in range(1,11):
        u = zeta**(-5*a)
        coeff = [1/(u-1)]
        sums[0] += chi(a)*coeff[0]
        for k in range(1,order+1):
            coeff.append(-u*coeff[0]*sum(coeff[k-i]/factorial(i)
                                        for i in range(1,k+1)))
            B = sum(comb(k,i)*arb.bernoulli(i)*(arb(a)/11)**(k-i)
                    for i in range(k+1))
            sums[k] += chi(a)*B*coeff[k]
    check(abs(sums[0]-I*root)*10**75 < 1, "log coefficient")
    divisor = [arb(0) for _ in range(nmax+1)]
    for b in range(1,nmax+1):
        for d in range(b,nmax+1,b):
            divisor[d] += arb(chi(b))/b
    check(all(s > 0 for s in divisor[1:]), "nonzero residues")
    for k in range(2,order+1):
        x = I*root*11**(k-1)*sums[k]/k
        normalized = x*arb.pi()/(root*(-A)**k*factorial(k-1))
        approx = sum(divisor[d]*(zeta**(9*d)+(-1)**k*zeta**(-9*d))/d**k
                     for d in range(1,nmax+1))
        # Two tails bounded by integrating (1+log x)/x^k from nmax.
        tail = 2*(1+arb(nmax).log()+arb(1)/(k-1))/((k-1)*nmax**(k-1))
        check(abs(normalized-approx) < tail, f"divisor sum k={k}")
    print("PASS logarithmic term and cusp coefficients 2 through 16.")


    # Reconstruct the function at the actual cubic point from the
    # lower-ray Laplace integral, the constant and the mixed term.
    # Newton gives only the centre. The interval is certified by real bisection bounds.
    h = acb(-0.34,1.16)
    for _ in range(12):
        h = (h-(h**3+h-1)/(3*h*h+1)).mid()
    r = -2*h.real
    e = arb(2)**-1900
    check((r-e)**3+r-e < 1 and (r+e)**3+r+e > 1, 'high precision root')
    r += arb(0,e)
    h = acb(-r/2,(1+3*r*r/4).sqrt())
    check(h.overlaps(cubic_root_value), 'same embedding')
    t = 2*arb.pi()*I/(11*h)
    scale = A*t
    check(t.real > 0 and -t.imag > abs(t)/4 and abs(scale) < 2,
          "lower ray angle")
    C = -arb(11).log()
    coeffs = []
    for j in range(1,11):
        C += chi(j)*(arb(j)/11).lgamma()
        x = chi(-j)+F(sum(b*chi(5*b-j) for b in range(1,11)), 11)
        coeffs.append(x)
        C += int(x)*(1-zeta**j).log()
    check(coeffs == [-1,1,1,-1,-1,0,0,2,0,0], "constant coefficients")
    check(abs(2*C.imag-arb.pi())*10**80 < 1, "constant phase")
    laplace = sum(I*root*11**(k-1)*sums[k]*t**k/k
                  for k in range(1,order+1))
    for n in range(1,nmax+1):
        for d in (n,-n):
            w = d/scale
            part = 1/w-w.exp()*w.expint(1)
            part -= sum((-1/w)**k*factorial(k-1) for k in range(2,order+1))
            laplace += root/arb.pi()*zeta**(9*d)*divisor[n]*part
    tail = (8*root/arb.pi()*factorial(order)*abs(scale)**(order+1)
            * (1+arb(nmax).log()+arb(1)/order)/(order*nmax**order))
    check(tail*10**27 < 2, "Laplace tail")
    q, r = exp2pi((2+h)/11), exp2pi((4-h*h)/11)
    mixed = sum(chi(n)*(q*r)**n/(n*(1-q**n)*(1-r**n)) for n in range(1,401))
    check(abs(q) < arb(2)/3 and abs(r) < arb(2)/3, "mixed decay")
    check(2*root*9*(arb(4)/9)**401/(401*(1-arb(4)/9))*10**100 < 1,
          "mixed tail")
    reconstructed = C-t.log()+laplace-2*I*root*mixed
    print("C0:", C.str(30), "Laplace tail:", tail.str(6))
    print("Reconstruction minus direct:", (reconstructed-direct_value).str(10))
    check(abs(reconstructed-direct_value)*10**28 < 1, "reconstruction")


if __name__ == "__main__":
    exact()
    cusp(*analytic())
    print("PASS reconstruction. No equality with the algebraic unit inferred.")
