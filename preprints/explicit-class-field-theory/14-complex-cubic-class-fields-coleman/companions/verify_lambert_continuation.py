"""Finite checks for the cubic angular continuation.

Run python3 -B verify_lambert_continuation.py with python-flint and the
companion modules verify_lambert_ideals.py and verify_wall_units.py.
"""
from collections import Counter
from flint import acb, arb, ctx
from verify_lambert_ideals import (
    backward, character, coordinates, forward, generators, ideal_counts, norm,
    require, root,
)
from verify_wall_units import logarithms


def chi3(n):
    return (0, 1, -1)[n % 3]


def chi33(n):
    return character(n)*chi3(n)


def residue():
    def P(n,l,h):
        return norm(n+2*h,h-2*l,-l)
    tab = [[sum(chi3(P(a,b-a,c)) for c in range(3)) for b in range(3)]
           for a in range(3)]
    require(tab == [[0,0,0],[2,2,-1],[-2,1,-2]], "cubic trace table")
    for v in (-6,-13):
        require(sum((2*j-33)*(2*k-33)*chi33(j+v*k)
                    for j in range(1,33) for k in range(1,33)) == 8712,
                ("quadratic cotangent sum",v))
    # Independent ball evaluation before reduction of the triple sum.
    cot = [None]+[(arb(a)/33).cot_pi() for a in range(1,33)]
    raw = sum(character(a)*cot[a]*cot[b]*sum(
        chi3(P(a,-(b+2*a)//11,c)) for c in range(33))
        for a in range(33) if a%11 for b in range(-2*a%11,33,11))
    value = 11*arb.pi()**2*raw/(3*arb(31).sqrt()*33**3)
    predicted = -8*arb.pi()**2/(9*arb(1023).sqrt())
    require(abs(value-predicted) < arb(10)**-65,"odd residue")
    print("PASS odd residue table and both finite double sums.",predicted.str(16))
    return predicted


def gaussian_test(expected):
    r = root()
    t = acb(-r/2,(1+3*r*r/4).sqrt())
    tau, sigma = (2+t)/11, (4-t*t)/11
    root31 = arb(31).sqrt()
    length, J, X = 20, 120, 800
    rows = sorted(generators(r,length))
    counts = Counter(N for N,_ in rows)
    require(ideal_counts(length**3) == [counts[n] for n in range(length**3+1)],
            "Euler factors")
    y0,y1 = 11/((2+r)*(3*r*r+1)),11/((2+t)*(3*t*t+1))
    require(y0*r>1 and y0<2 and abs(y1)>1 and abs(y1)*abs(t)<2,"balance")
    for w,w0 in ((tau,(2+r)/11),(sigma,(4-r*r)/11)):
        a,b = abs(w-w0), 2*w.imag
        require(8*(a-2*b*(r/abs(t))**8)>1 and 8*(b-2*a*(r/abs(t))**8)>1,
                "orbit tails")
    tail = 128*r**(J+1)/(1-r)
    err = arb(0,tail)
    # The unnormalized orbit bound applies to every ideal.
    require(15/(tau.imag*sigma.imag)+128*r**8/(1-r)<400*root31,
            "uniform bound for W/N")
    def kernel(x):
        n,l,h = coordinates(x)
        return 1/(n*(l+n*tau)*(h+n*sigma))
    base, odd = arb(0), arb(0)
    for N,v in rows:
        eta = character(coordinates(v)[0])
        if not eta:
            continue
        a,b = v,v
        orbit = kernel(v)
        for _ in range(J):
            a,b = forward(a),backward(b)
            orbit += kernel(a)+kernel(b)
        require(abs(orbit.imag+root31/(2*N))<tail,"telescoping component")
        value = -eta*(orbit.real+err)/root31
        gauss = (-(arb(N)/X)**2).exp()
        base += value*gauss
        odd += chi3(N)*value*(gauss-gauss**4)
    # At most n^2 ideals of norm n, and ratio of consecutive terms in
    # n^2 exp(-n^2/X^2) is decreasing. Bound beyond length^3 inclusively.
    n = length**3
    ratio = (arb(n+1)/n)**2*(-arb(2*n+1)/X**2).exp()
    omitted = 400*n**2*(-(arb(n)/X)**2).exp()/(1-ratio)
    require(0<ratio<1 and omitted<arb(10)**-29, "Gaussian ideal tail")
    base += arb(0, omitted)
    odd = (odd+arb(0, omitted))/arb(2).log()
    target = (2*arb.pi()**2/arb(341).sqrt()
              *(2*t.arg()/3-logarithms(t,1)[0].imag))
    require(29 < 10**6*(base-target) < 30, "smoothed base comparison")
    require(57 < 10**4*(odd-expected) < 58, "smoothed odd comparison")
    print("PASS Gaussian comparisons at 800. Base error:",(base-target).str(10))
    print("Odd difference quotient:",odd.str(12),"  error:",(odd-expected).str(10))
    print("These comparisons do not infer continuation from numeric samples.")


if __name__ == "__main__":
    ctx.prec = 320
    gaussian_test(residue())
