"""Elliptic products on a single curve for the cubic gamma phases.

Run python3 -B verify_elliptic_return.py with python-flint 0.9.0.
"""
from flint import acb, arb, ctx
from itertools import product

weights = ((1,1),(5,1),(9,1),(7,-1),(8,-1))


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def cubic_root():
    r = arb(2)/3
    for _ in range(6):
        r -= (r**3+r-1)/(3*r**2+1)
    r += arb(0, abs(r**3+r-1))
    require(r.lower()**3+r.lower() < 1 < r.upper()**3+r.upper(), "root bracket")
    return acb(-r/2, (1/r-r*r/4).sqrt())


def steps(n):
    a,b,c = 1,0,0
    for _ in range(5*n):
        a,b,c = a+b,c,a
    require((a-1-2*b+4*c)%11 == 0, "return identity")
    return b, -c


def product_value(tau, p, k, l, y=acb(0), y2=acb(0)):
    # One common elliptic function, with a Jacobi theta factorization.
    def step(z, y):
        z -= round(float(z.imag/tau.imag))*tau
        z -= round(float(z.real))
        f = acb(1)
        for h, sign in weights:
            for j in range(h):
                a = (h*z+j*p+y).modular_theta(tau)[0]
                b = (h*z+(j+1)*p-y).modular_theta(tau)[0]
                f *= (a*b)**sign
        return f

    factors = []
    for j in range(k):
        factors.append(step(acb(2)/11+j*p, y2))
    for j in range(l,0):
        factors.append(1/step(acb(1)/11+j*p, y))
    while len(factors) > 1:
        z = factors.pop() if len(factors)%2 else None
        factors = [x*y for x,y in zip(factors[::2],factors[1::2])]
        if z is not None:
            factors.append(z)
    return factors[0]



def bins(R):
    def norm(b,c,d):
        a,u,v = -b+2*c+5*d,-c-2*d,d
        return (a**3-2*a*a*v+a*v*v+a*u*u-3*a*u*v+u**3+u*v*v+v**3) % R

    used = bytearray(R**3)
    for b,c,d in product(range(R), repeat=3):
        e = -1 if b == 0 else 1
        i,j,k = [x*e % R for x in (11*d-2*b+5*c,-b,2*d+c)]
        require((norm(i,j,k)+e*norm(b,c,d))%R == 0, "norm")
        used[(i*R+j)*R+k] = 1
    require(all(used), "permutation")


def expo(z):
    return (2*z).exp_pi_i()


def coefficient(q,p):
    rho = arb(2)/3
    require(abs(q) < rho and abs(p) < rho, "decay")
    value = sum(d**4*(q**d+p**d)/(1-q**d)/(1-p**d) for d in range(1,301))
    err = 18*301**4*rho**301/(1-rho*(arb(302)/301)**4)
    c = 210*(acb(0,2*arb.pi()/11))**5*(value+acb(arb(0,err),arb(0,err)))
    require(504 < abs(c) < 505, "leading term")
    require(50430147 < c.real*10**5 < 50430148 and
            -2354824 < c.imag*10**5 < -2354823, "component bounds")
    print("C", c)

def gamma_ratio(tau, p, y, z):
    # Direct strip expansion of the five paired gamma logarithms.
    q, r = expo(tau), expo(p)
    rho = arb(9)/10
    total = acb(0)
    for h,sign in weights:
        a,b = y+h*z, y-h*z
        u,v,w,t = expo(a),expo(b),expo(tau+p-b),expo(tau+p-a)
        require(max(abs(x) for x in (u,v,w,t)) < rho, "strip decay")
        total += sign*sum((u**d-v**d+w**d-t**d)/(d*(1-q**d)*(1-r**d))
                          for d in range(1,1101))
    err = 180*rho**1101/(1101*(1-rho))
    return (total+acb(arb(0,err),arb(0,err))).exp()


def sharp_orders(tau, p):
    # The nearest pole in the odd Taylor coefficients is isolated
    # already at degree five. All other normalized ratios are < 1.
    J, c = 32, arb(72)/1000
    delta = abs(2*p-1)
    require(delta < arb(153)/1000 and min(tau.imag, p.imag) > c and
            max(abs(tau.real), abs(p.real)) < arb(1)/2, "pole geometry")
    small = arb(0)
    for m in range(1, J+1):
        for a in range(m+1):
            b = m-a
            z = a*tau+b*p
            for j in range(-J, J+1):
                if (a, b, j) != (0, 2, -1):
                    small += (int(a>0)+int(b>0))*(delta/abs(z+j))**5
    horizontal = 8*delta**5*J*(J+1)/J**4
    vertical = delta**5*(4/(3*c**5*J**3)+4/(3*c**4*J**2))
    require(small < arb(74)/100 and small+horizontal+vertical < 1, "odd coefficients")
    print("PASS normalized fifth-power remainder below", small+horizontal+vertical)

    # Construct (-1)^v A_0^(2v+1) over the integral Laurent ring.
    lifts = {e*h: e*s for h,s in weights for e in (-1, 1)}
    coeffs = {0: 1}
    for w in range(1, 12):
        out = {}
        for j,x in coeffs.items():
            for h,y in lifts.items():
                out[j+h] = out.get(j+h, 0) + x*y
        coeffs = out
        if w % 2 == 0:
            continue
        v = (w-1)//2
        for t in range(11):
            residue = sum(x for j,x in coeffs.items() if j % 11 == t)
            require(residue == (-11)**v*sum(x for j,x in lifts.items() if j % 11 == t),
                    "residue exponent")
        for d in range(1, 5*w+1, 2):
            moment = sum(x*j**d for j,x in coeffs.items())
            require((moment == 0) == (d < 5*w), "first nonzero moment")
    print("PASS exact Laurent exponents and orders for v = 0 through 5.")


def root_test(theta, tau, p, start):
    # Evaluate the powered return at n = 7 directly by its strip series.
    eps = theta**(-35)
    require(90*3*32*abs(eps) < 11 < 90*5*32*abs(eps), "V = 1")
    q, r, x = expo(tau), expo(p), expo(eps/11)
    # A_0(x^d) must be recomputed at each frequency d.
    total = acb(0)
    rho = arb(3)/4
    require(max(abs(q), abs(r))*max(abs(x), 1/abs(x))**27 < rho, "powered decay")
    for d in range(1, 401):
        a = sum(s*(x**(d*h)-x**(-d*h)) for h,s in weights)
        total -= a**3*(q**d+r**d)/(d*(1-q**d)*(1-r**d))
    tail = 18000*rho**401/(401*(1-rho))
    powered = (total+acb(arb(0,tail),arb(0,tail))).exp()/start**11
    first = gamma_ratio(tau, p, tau, eps/11)/start
    # The principal root of the ratio implements the sector rule.
    lifted = first*((powered/first**11).log()/11).exp()
    require(abs((lifted/first).arg()) < arb.pi()/11 and
            abs(lifted*start-1) < arb(10)**-30, "eleventh root")
    print("PASS sector choice at n = 7. Relative error below", abs(lifted*start-1))


def main():
    ctx.prec = 256
    require(all(sum(s*h**d for h,s in weights) == v
                for d,v in ((1,0),(3,0),(5,12600))), "power sums")
    require({s*h%11 for h,s in weights} == {1,3,4,5,9}, "squares")
    for R in (9,27,81):
        bins(R)
    print("PASS power sums and permutations at 9, 27 and 81.")
    t = cubic_root()
    tau,p = (2+t)/11, (4-t*t)/11
    coefficient(expo(tau),expo(p))
    z = acb(1)/11
    start = gamma_ratio(tau,p,tau,z)
    sharp_orders(tau, p)
    root_test(t, tau, p, start)
    for n in range(1,5):
        c = product_value(tau,p,*steps(n))
        eps = t**(-5*n)
        expected = gamma_ratio(tau,p,tau,z*eps)/start
        require(abs(c/expected-1) < arb(1)/10**38, ("base", n))
        print("PASS base", n, "trace error", abs(c+1/c-t-t*t))
    y = (6*tau+2*p+1)/9
    for n in (1,2):
        c = product_value(tau,p,*steps(n),y,-t*y)
        test = gamma_ratio(tau,p,y,z*t**(-5*n))/gamma_ratio(tau,p,y,z)
        require(abs(c/test-1) < arb(1)/10**38, ("shifted", n))
    print("PASS both shifted comparisons.")


if __name__ == "__main__":
    main()
