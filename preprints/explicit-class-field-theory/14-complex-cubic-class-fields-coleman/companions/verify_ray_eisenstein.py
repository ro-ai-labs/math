"""Independent rational-field checks of the ray Eisenstein correspondences.

Run with python3 -IBO verify_ray_eisenstein.py. No external dependencies.
The cusp, translation, stabilization and finite forward identities are
exact over Q(i). The two-height period check uses floating point with
explicit analytic tail bounds and a separate allowance for roundoff.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import atan, factorial, gcd, pi, sqrt

S = 2
ZERO = (Q(0), Q(0))


def require(test, *info):
    if not test:
        raise ArithmeticError(info)


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(x, a):
    return x*a[0], x*a[1]


def phase(k, a):
    # i^k a. None denotes the zero character value at a ramified prime.
    if k is None:
        return ZERO
    x, y = a
    return ((x, y), (-y, x), (-x, -y), (y, -x))[k % 4]


def scalar(k):
    return 0 if k is None else (1, 1j, -1, -1j)[k % 4]


# Each non-None entry is a discrete exponent in {0,1,2,3} indexing i^k.
# Include a non-real mode so inverse and forward actions are distinguished.
MODES = {
    "one": (0,),
    "odd4": (None, 0, None, 2),
    "even5": (None, 0, 2, 2, 0),
    "odd5": (None, 0, 1, 3, 2),
    "even8": (None, 0, None, 2, None, 2, None, 0),
    "odd8": (None, 0, None, 0, None, 2, None, 2),
    "even12": tuple({1: 0, 5: 2, 7: 2, 11: 0}.get(a) for a in range(12)),
}


def validate(mode):
    f = len(mode)
    for x in range(f):
        require((mode[x] is not None) == (gcd(x,f) == 1), "support", f)
        for y in range(f):
            require(scalar(mode[x*y%f]) == scalar(mode[x])*scalar(mode[y]),
                    "character", f, x, y)
    for d in range(1,f):
        if f%d == 0:
            require(any(a%d == 1%d and mode[a] not in (0,None)
                        for a in range(f)), "primitive", f, d)


def parity(mode):
    return mode[-1]//2


def coeff(mode, b, x):
    # The coefficient of the archimedean kernel at the rational slope x.
    # x=None is the infinity term. b>0 is a rational generator.
    f = len(mode)
    if x is None:
        return phase(-parity(mode),(b**(2*S),Q(0)))
    r = b*x
    m = r.denominator
    if m%f:
        return ZERO
    return phase(mode[r.numerator%f], (Q(1,m**(2*S)),Q(0)))


def cusp_signs(mode):
    f = len(mode)
    j = parity(mode)
    count = 0
    for b in (Q(1), Q(2,3), Q(7,4)):
        for c in range(-2*f-3,2*f+4):
            for a in range(-9,10):
                if gcd(a,c) != 1:
                    continue
                # (a/b,c) and its negative must give the same coefficient.
                # At c z = a/b + i c y the angular factor is sign(c)^j.
                if c:
                    x = Q(a,c)/b
                    if c%f:
                        raw = ZERO
                    else:
                        raw = phase(mode[a%f],(Q(1,abs(c)**(2*S)),Q(0)))
                        if c < 0 and j:
                            raw = scale(-1,raw)
                else:
                    x = None
                    raw = phase(mode[a%f],(b**(2*S), Q(0)))
                    raw = phase(-j if a > 0 else j,raw)
                require(raw == coeff(mode,b,x), "signed cusp", f,b,a,c)
                count += 1
    return count


def stable(mode, b, x, p):
    A = Q(1,p**(2*S))
    return plus(coeff(mode,b,x), scale(-A,coeff(mode,p*b,x)))


def trace_power(fn, mode, b, x, p, k):
    # Directly enumerate the p^k branches of the iterated correspondence.
    n = p**k
    small = b/n
    if x is None:
        return scale(n,fn(mode,small,None))
    a, c = ZERO
    for t in range(n):
        u, v = fn(mode, small, x+t/b)
        a += u
        c += v
    return a,c


def check_correspondences(mode):
    f = len(mode)
    count = 0
    for p in (2,3,5,7,11):
        A = Q(1,p**(2*S))
        w = mode[p%f]
        z = None if w is None else -w
        for b in (Q(1), Q(3,2), Q(5,7)):
            for m in {1,2,3,4,5,6,8,9,10,12,16,24,f,p*f, p*p*f}:
                for r in (-3,-1,0,1,2,7,None):
                    if r is not None and gcd(r,m) != 1:
                        continue
                    if r is None and m != 1:
                        continue
                    x = None if r is None else Q(r,m)/b
                    base = coeff(mode,b,x)
                    ub = coeff(mode,p*b,x)
                    F = stable(mode,b,x,p)
                    d = trace_power(coeff,mode,b,x,p,1)
                    df = trace_power(lambda h,c,u: stable(h,c,u,p),mode,b,x,p,1)
                    require(d == plus(scale(p*A,base),phase(z,F)), "D",f,p,b,x)
                    require(df == phase(z,F), "D F",f,p,b,x)
                    if x is None:
                        require(F == ZERO, "stable infinity")
                    elif m%p:
                        require(ub == phase(w,base), "forward U",f,p,b,x)
                        require(plus(d,scale(-(p-1)*A,base)) == phase(z,base),
                                "inverse",f,p,b,x)
                    else:
                        require(plus(d,scale(-(p-1)*A,base)) == scale(A,base),
                                "ramified denominator",f,p,b,x)
                    count += 1
    return count


def check_forward(mode):
    # After removing 1-A U, G_N = sum_{j=1}^{N-1} A^{j-1} D^{N-j} F.
    # Compute D^k by actual translation for N=3! at 2,3 and by its tested
    # eigenvalue for N=4!. The quartic mode detects the pre-limit rotation.
    f = len(mode)
    count = 0
    b = Q(3,7)
    for p in (2,3,5,7):
        w = mode[p%f]
        A = Q(1,p**(2*S))
        for m in {1,f,p*f,2*f,3*f,5*f,7*f}:
            x = Q(-1,m)/b
            F = stable(mode,b,x,p)
            for N in (factorial(3),factorial(4)):
                total = ZERO
                for j in range(1,N):
                    k = N-j
                    term = phase(None if w is None else -k*w,F)
                    if N == 6 and p in (2,3):
                        exact = trace_power(lambda h,c,u: stable(h,c,u,p),mode,b,x,p,k)
                        require(exact == term, "iterated D",f,p,m,k)
                    total = plus(total,scale(A**(j-1),term))
                expected = ZERO
                if m%p and w is not None:
                    base = coeff(mode,b,x)
                    expected = plus(phase((1-N)*w,base),scale(-A**(N-1),base))
                require(total == expected,"forward finite sum",f,p,m,N,total,expected)
                if N == 24:
                    target = phase(w,coeff(mode,b,x)) if m%p else ZERO
                    error = plus(total,scale(-1,target))
                    require(abs(error[0])+abs(error[1]) <= A**(N-1),
                            "forward limit",f,p,m,N)
                count += 1
    return count


def kernel(mode, a, c, z):
    # Real symmetric-space factor at b=1.
    v = c*z-a
    return (z.imag/abs(v)**2)**S * (1j*abs(v)/v)**parity(mode)


def antiderivative(j, t):
    # Integrate (1+t^2)^(-2) ((1+i t)/sqrt(1+t^2))^j.
    v = 1+t*t
    if not j:
        return t/(2*v) + atan(t)/2
    u = t/sqrt(v)
    return u-u**3/3-(1j/3)*v**(-1.5)


@lru_cache(maxsize=None)
def phi(k):
    return sum(gcd(a,k)==1 for a in range(k))


def period_test(mode, r, m):
    # Average the weight-j slash of E by gamma=(r u; m v) over [0,f].
    # Each primitive pair has transformed coordinates h,k with
    # a=r*h+u*k, c=m*h+v*k. The unipotent stabilizer translates h by f*k.
    f = len(mode)
    j = parity(mode)
    v = pow(r,-1,m)
    u = (r*v-1)//m
    require(r*v-u*m == 1, "cusp matrix")
    M, L = 128, 2048
    heights = (1,2)
    modes = [0j,0j]
    main = scalar(mode[r%f])*(-1j)**j if m%f == 0 else 0
    for k in range(M+1):
        mass = 0
        for h in (range(f*k) if k else (1,)):
            if gcd(h,k) != 1:
                continue
            a, c = r*h+u*k, m*h+v*k
            if c%f:
                continue
            chi = scalar(mode[a%f])
            require(gcd(a,c) == 1 and chi != 0,"primitive coordinates")
            if k < 8:
                w = 0.34+1.23j
                z = (r*w+u)/(m*w+v)
                lhs = kernel(mode,a,c,z)*(abs(m*w+v)/(m*w+v))**j
                rhs = kernel(mode,h,k,w)
                require(abs(lhs-rhs) < 2e-10*abs(rhs),"slash",f,r,m,h,k)
            mass += chi
            for i,y in enumerate(heights):
                if not k:
                    modes[i] += chi*kernel(mode,h,k,1j*y)
                else:
                    # Telescoped integrals for h+n*f*k, -L <= n <= L.
                    lo = (-L*f-h/k)/y
                    hi = ((L+1)*f-h/k)/y
                    integ = antiderivative(j,hi)-antiderivative(j,lo)
                    modes[i] += chi*integ*y**(1-S)/(f*k**(2*S))
        if k:
            pred = 0
            if gcd(m,f)==1:
                pred = scalar(mode[-k*pow(m,-1,f)%f])*phi(k)
            require(mass == pred,"secondary residue",f,r,m,k)
    # Independently supplied secondary coefficient by the totient series.
    beta = 4/3 if j else pi/2
    second = 0j
    if gcd(m,f)==1:
        second = beta/f*sum(scalar(mode[-k*pow(m,-1,f)%f])*phi(k)/k**(2*S)
                            for k in range(1,M+1))
    # |kernel| = (1+t^2)^(-2), hence the omitted translated tails are
    # <= 2/3 (y/(L f))^3 per residue, with <= k*f residues for each k.
    # For k>M the full integrals cancel exactly after the two-height subtraction.
    # Multiply through by y^(S-1). The allowance for roundoff is empirical.
    bounds = []
    for y,val in zip(heights,modes):
        translate = (2/3)*(y/(L*f))**3*(1+1/2)
        bounds.append(translate+5e-12)
        require(abs(val*y**(S-1)-main*y**(2*S-1)-second) < translate+5e-12,
                "period",f,r,m,y)
    y1,y2 = heights
    lead = (modes[1]*y2**(S-1)-modes[0]*y1**(S-1))/(y2**(2*S-1)-y1**(2*S-1))
    error = sum(bounds)/(y2**(2*S-1)-y1**(2*S-1))
    require(abs(lead-main) < error and error<1e-9, "two-height",f,r,m)
    a0, a1 = coeff(mode, Q(1), Q(r,m))
    restored = 1j**j * lead / m**(2*S)
    require(abs(restored - complex(a0,a1)) < error / m**(2*S),
            "normalized cusp period", f,r,m)
    return 1


def main():
    signs = branches = forward = periods = 0
    for mode in MODES.values():
        validate(mode)
        signs += cusp_signs(mode)
        branches += check_correspondences(mode)
        forward += check_forward(mode)
    for name in ("odd4","even5","odd5","even8"):
        mode = MODES[name]
        for r,m in ((1,1),(-1,len(mode)),(3,2),(2,5),(3,7)):
            periods += period_test(mode,r,m)
    print("Signed cusps:", signs, "| D and D F:", branches,
          "| forward sums:", forward, "| two-height periods:", periods)


if __name__ == "__main__":
    main()
