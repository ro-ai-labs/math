"""Finite checks for the ideal expansion of the cubic Lambert series.

Run python3 -B verify_lambert_ideals.py with python-flint.
All exact arithmetic or ball comparisons. No precomputed field or ray data.
"""
from collections import Counter
from flint import acb, arb, ctx


def require(cond, label):
    if not cond:
        raise ArithmeticError(label)


def norm(a, b, c):
    # Determinant of multiplication by a + b*theta + c*theta^2.
    return (a*((a-c)**2+b*b-b*c) - c*(b*(a-c)-c*(c-b))
            + b*(b*b-c*(a-c)))


def coordinates(v):
    a, b, c = v
    return a-2*b+4*c, -c, b-2*c


def forward(v):
    a, b, c = v
    return c, a-c, b


def backward(v):
    a, b, c = v
    return a+b, c, a


def character(n):
    k = pow(n, 5, 11)
    return -1 if k == 10 else k


def root():
    l, h = 0, 1 << 206
    while h-l > 1:
        m = (l+h)//2
        if m**3 + (m << 412) < 1 << 618:
            l = m
        else:
            h = m
    return arb(l, 1) / (1 << 206)


def generators(r, length):
    """All positive generators with 1 <= |alpha_1|/alpha_0 < |theta|/r."""
    maximum = length**3
    # From c=Tr(alpha/f'), b=Tr(theta alpha/f'), a-c=Tr(theta^2 alpha/f'),
    # the bounds below imply |c|,|b| < (6/5)*length, |a| < (5/2)*length.
    lim = 6*length//5
    rr = r*r
    for b in range(-lim, lim+1):
        for c in range(-lim, lim+1):
            shift = r*b+rr*c
            for a in range(-(5*length//2), 5*length//2+1):
                N = norm(a, b, c)
                if N < 1 or N > maximum:
                    continue
                x = (a+shift)**3
                if b or c:
                    require(x > N or x < N, "upper endpoint")
                    if x > N:
                        continue
                if not a and not c:  # excluded lower endpoint
                    continue
                require(x < (1-r)*N or x > (1-r)*N, "lower endpoint")
                if x > (1-r)*N:
                    yield N, (a, b, c)


def ideal_counts(limit):
    """Independent ordinary ideal counts by Euler factors of the cubic."""
    counts = [0]*(limit+1)
    counts[1] = 1
    sieve = bytearray(limit+1)
    for p in range(2,limit+1):
        if sieve[p]:
            continue
        for n in range(p*p, limit+1, p):
            sieve[n] = 1
        roots = sum((x*x*x+x-1) % p == 0 for x in range(p))
        if p == 31:
            require(roots == 2, "ramified factor")
            degrees = (1, 1)
        else:
            degrees = {0: (3,), 1: (1, 2), 3: (1, 1, 1)}[roots]
        for f in degrees:
            q = p**f
            for n in range(1,limit//q+1):
                counts[q*n] += counts[n]
    return counts


def main():
    ctx.prec = 256
    r = root()
    t = acb(-r/2, (1+3*r*r/4).sqrt())
    z = abs(t)
    tau, sigma = (2+t)/11, (4-t*t)/11
    root31, root11 = arb(31).sqrt(), arb(11).sqrt()
    require(100*r > 68 and 100*r < 69 and 100*z < 122 and 5*z > 6, "sizes")
    require(100 < 43*(3*r*r+1) and 100 < 28*abs(3*t*t+1), "codifferent")
    for k in (0,1,2):
        bound = 43*r**k + 28*2*z**(k+1)
        require(bound < (120 if k < 2 else 130), "coordinate bounds")
    y0, y1 = 11/((2+r)*(3*r*r+1)), 11/((2+t)*(3*t*t+1))
    require(y0*r > 1 and y0 < 2 and abs(y1) > 1 and abs(y1)*z < 2, "balance")
    for w,w0 in ((tau,(2+r)/11), (sigma,(4-r*r)/11)):
        a,b = abs(w-w0), 2*w.imag
        require(8*(a-2*b*(r/z)**8)>1 and 8*(b-2*a*(r/z)**8)>1,
                "orbit tails")
    require(abs((1/tau+1/(2*(1-2*sigma)))-arb(11)/2) < arb(2)**-180,
            "sharp family leading term")
    for m in range(1,100):
        v = (1+2*m,m,0)
        require(norm(*v) == 1+6*m+13*m*m+11*m**3 and
                coordinates(v) == (1,0,m) and
                coordinates(forward(v)) == (-2,-m,1), "sharp family")

    length, J = 20, 120
    rows = sorted(generators(r, length))
    require(len(rows) == 3453, "reported ideal count")
    counts = Counter(N for N,_ in rows)
    require(ideal_counts(length**3) == [counts[n] for n in range(length**3+1)],
            "ideal counts agree with all Euler factors")
    # For |j|>J, both forms have modulus > |theta|^|j|/8. Hence the
    # two tails of every K-orbit combined are bounded as follows.
    tail = 128*r**(J+1)/(1-r)
    require(tail*len(rows) < arb(10)**-12, "aggregate orbit truncation")
    print("PASS Euler factors and balanced generators:", len(rows), "ideals")

    def kernel(v, chi):
        n, l, h = coordinates(v)
        require(character(n) == chi, "character on unit orbit")
        return 1/(n*(l+n*tau)*(h+n*sigma))

    total, L = acb(0), arb(0)
    q, p = (2*tau).exp_pi_i(), (2*sigma).exp_pi_i()
    D = -acb(0,root11)*sum(character(n)*(q**n+p**n)/(n*(1-q**n)*(1-p**n))
                            for n in range(1,301))
    require(3*abs(q) < 2 and 3*abs(p) < 2 and
            2*root11*(arb(2)/3)**301*27/301 < arb(10)**-48, "Lambert tail")
    seen = []
    for N,v in rows:
        chi = character(coordinates(v)[0])
        if chi:
            u, w = v, v
            orbit = kernel(v,chi)
            for _ in range(J):
                u, w = forward(u), backward(w)
                orbit += kernel(u,chi)+kernel(w,chi)
            require(abs(orbit.imag+root31/(2*N)) < tail, "orbit telescope")
            total += chi*orbit
            L += arb(chi)/N
        if N in (1000,length**3):
            counts[N] -= 1
            if counts[N]:
                continue
            value = acb(0,1)*(2*t.arg()/3+root11*total/(2*arb.pi()**2))
            require(abs(value.real-root11*root31*L/(4*arb.pi()**2)) < arb(10)**-12,
                    "class number component")
            seen.append(N)
            error = arb(0, tail*len(rows)+arb(10)**-48)
            residual = value-D+acb(error, error)
            require(abs(residual.real) < arb(2)/1000, "finite real comparison")
            low,high = ((113,114) if N == 1000 else (-45,-44))
            require(low < 1000*residual.imag < high, "finite phase comparison")
            print("Norm bound",N,"   D_X =",value.str(12),"  D_X-D =",(value-D).str(10))
    require(seen == [1000, 8000], "both cutoffs")
    print("PASS finite norm sums and orbit checks. No closed evaluation inferred.")


if __name__ == "__main__":
    main()
