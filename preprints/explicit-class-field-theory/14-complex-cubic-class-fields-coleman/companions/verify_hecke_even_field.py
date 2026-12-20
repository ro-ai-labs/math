"""Finite field and rigorous interval tests for the all-k negative even values.

Python 3 with python-flint 0.9.0. No stored Hecke or elliptic gamma values.
The modular calculation compares two conjugates simultaneously up to
k = 1399. The complex interval bounds certify the inequalities used in
the contour argument for k >= 1400. No asymptotic fitting is used.
"""

from fractions import Fraction
from itertools import permutations
from math import factorial, isqrt

from flint import fq_default_ctx, fq_default_poly_ctx
from flint import acb, arb, ctx, fmpz, nmod, nmod_poly

BOUND = 1400


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def parameters(r, s, t):
    """The two phase arguments and their images by one order-three element."""
    x = (s-r)/(t-r)
    y = (t-s)/(r-s)
    return (x, x*t/s, y, y*r/t)


def denominator_samples(limit=30):
    """Build z/(1-exp(-z)) directly over Q. Compare all local classes."""
    one = Fraction(1)
    f = [(-1)**j*one/factorial(j+1) for j in range(2*limit+1)]
    inv = [one]
    for j in range(1, len(f)):
        inv.append(-sum(f[a]*inv[j-a] for a in range(1, j+1)))

    def powers(a):
        rows = [[one]+[0]*(len(a)-1)]
        for _ in range(limit):
            rows.append([sum(a[h]*rows[-1][j-h] for h in range(j+1))
                         for j in range(len(a))])
        return rows
    P, Q = powers(f), powers(inv)
    S, C = [[1]+[0]*limit], [[1]+[0]*limit]
    for k in range(1, limit+1):
        S.append([0]+[S[-1][j-1]+j*S[-1][j] for j in range(1, limit+1)])
        C.append([0]+[C[-1][j-1]+(k-1)*C[-1][j] for j in range(1, limit+1)])

    for k in range(1, limit+1):
        F = [0]+[factorial(k)**2*P[d][k-d]*Q[d][k+d]/d for d in range(1, k+1)]
        require(2*sum(j*t for j,t in enumerate(F)) ==
                Fraction(factorial(k)**2, factorial(2*k+1)), ("derivative", k))
        for p in range(2, 2*k+2):
            if any(p % s == 0 for s in range(2, isqrt(p)+1)):
                continue
            digit_sum, temp = 0, k
            while temp:
                temp, digit = divmod(temp, p)
                digit_sum += digit
            if p > 2 and 2*digit_sum <= p-1:
                for d in range(1, k+1):
                    a = F[d]
                    if 2*digit_sum == p-1 and d % (p-1) == digit_sum:
                        a *= p*d
                    require(a.denominator % p, ("digit sum", k, p, d))
            T = [None, None]+[
                Fraction(-1, 4) if n == p == 2 else
                Fraction(p-1, n*p) if not n % 2 and not n % (p-1) else 0
                for n in range(2, 2*k+1)]
            for d in range(1, k+1):
                local_part = (-1)**(d+1)*S[k][d]*sum(
                    C[d][j]*T[k+j] for j in range(1, d+1))
                require((F[d]-local_part).denominator % p != 0, ("local", k, p, d))
    print("PASS derivative, digit bounds and local denominator classes through k =", limit)


def splitting_checks(bound=1000):
    """Test the diagonal reduction for every ordering of the three roots."""
    counts = [0]*4
    for p in range(3, bound+1, 2):
        if not fmpz(p).is_prime():
            continue
        ctx = fq_default_ctx(p, 6, 'z')
        t = fq_default_poly_ctx(ctx).gen()
        roots = (t**3+t-1).roots()
        if p == 31:
            r = next(v for v, m in roots if m == 2)
            s = next(v for v, m in roots if m == 1)
            require(s == -2*r and (r/s)**15 == -1, "ramified diagonal")
            continue
        require(len(roots) == 3, ("splitting field", p))
        linear = sum(1 for v, _ in roots if v**p == v)
        counts[linear] += 1
        for a, b, c in permutations([v for v, _ in roots]):
            x, y = parameters(a, b, c)[:2]
            for k in ((p-1)//2, (p-1)*p//2):
                zero = (x**k-x**(-k) == y**k-y**(-k))
                require(zero == (linear == 3), ("splitting", p, k))
    require(counts[2] == 0 and min(counts[i] for i in (0, 1, 3)) > 0, counts)
    print("PASS odd primes through", bound, "with counts by number of simple roots",
          counts, "and ramified 31.")


def general_cubic_checks():
    """Exhaust good trace-zero polynomial pairs at small odd primes."""
    pairs = 0
    for p in (3, 5, 7, 11, 13, 17, 19):
        t = fq_default_poly_ctx(fq_default_ctx(p, 6, 'z')).gen()
        for c in range(1, p):
            for d in range(1, p):
                if (4*c**3+27*d*d) % p == 0:
                    continue
                roots = [r for r, _ in (t**3+c*t+d).roots()]
                require(len(roots) == 3, (p, c, d))
                split = all(r**p == r for r in roots)
                for a, b, e in permutations(roots):
                    if not split and a**p == a:
                        continue
                    x, y = parameters(a, b, e)[:2]
                    k = (p-1)//2
                    require((x**k-x**(-k) == y**k-y**(-k)) == split,
                            ("cubic", p, c, d))
                pairs += 1
    print("PASS", pairs, "good trace-zero cubics over odd prime fields through 19.")


def small_indices():
    p = 100000231
    roots = (93426722, 86706568, 19867172)
    require(fmpz(p).is_prime() and p > 2*BOUND+1, "prime")
    require(len(set(roots)) == 3 and all((x**3+x-1) % p == 0 for x in roots),
            "three distinct roots")
    args = parameters(*(nmod(x, p) for x in roots))
    # Form x/(-log(1-v+v*exp(-x))) from the derivative of the logarithm.
    length = 2*BOUND+1
    coeff = [1]
    for j in range(1, length):
        coeff.append(-coeff[-1]*pow(j, -1, p) % p)
    e = nmod_poly(coeff, p)
    generators = []
    for v in args:
        num = e*int(v)
        den = num+(1-int(v))
        deriv = num.mul_low(den.inverse_series_trunc(length), length)
        quot = deriv.integral().right_shift(1)
        generators.append(quot.inverse_series_trunc(length))
    powers = [nmod_poly([1], p) for _ in args]
    for k in range(1, BOUND):
        powers = [g.mul_low(a, length) for g, a in zip(generators, powers)]
        b, a, B, A = (x[2*k] for x in powers)
        require(b-a != B-A, ("conjugate equality mod p", k))
    print("PASS conjugates differ modulo", p, "for all 1 <= k <", BOUND)


def cover(lo, hi, test):
    """Subdivide a real interval until every closed subinterval is certified."""
    pending = [(arb(lo), arb(hi), 0)]
    count = 0
    while pending:
        a, b, depth = pending.pop()
        mid = (a+b)/2
        if test(mid+arb(0, (b-a)/2)):
            count += 1
        else:
            require(depth < 26, ("uncertified interval", a, b))
            pending.extend([(a, mid, depth+1), (mid, b, depth+1)])
    return count


def w(z, v):
    return -(1+((-z).exp()-1)/v).log()


def local(z, v):
    """The product y*w(y) and the first three derivatives of its log."""
    Y = w(z, v)
    q = (-z).exp()/(v-1+(-z).exp())
    dq = q*(q-1)
    g1 = 1/z+q/Y
    g2 = -1/z**2+dq/Y-(q/Y)**2
    g3 = 2/z**3+dq*(2*q-1)/Y-3*q*dq/Y**2+2*(q/Y)**3
    return z*Y, g1, g2, g3


def large_indices():
    ctx.prec = 160
    r = arb("0.68232780382801932736948 +/- 1e-22")
    for x, sign in ((r.lower(), -1), (r.upper(), 1)):
        require(sign*(x**3+x-1) > 0, "root bracket")
    s = acb(-r/2, (1+3*r*r/4).sqrt())
    args = parameters(r, s, s.conjugate())
    v0 = args[2]
    center = acb("1.41045116936073858106", "-4.11089670424518041182")
    radius = arb("1e-10")
    saddle = center+acb(arb(0, radius), arb(0, radius))
    _, g1, g2, _ = local(center, v0)
    require(abs(g1) < arb("1e-15") and abs(g2) > arb("0.17"), "simple saddle")
    prod, _, g2, _ = local(saddle, v0)
    require(abs(saddle) < arb("4.4") and abs(saddle.imag) > 4 and
            abs(prod).log() < arb("1.3514") and g2.real > arb("0.12")
            and abs(g2) < arb("0.18"), "saddle constants")

    def derivatives(x):
        prod, _, _, g3 = local(saddle+x, v0)
        return prod.real > 0 and abs(g3) < arb("0.18")
    count = cover("-0.5", "0.5", derivatives)
    print("PASS Rouché disk and third derivative on", count, "intervals.")

    # For each v use both signs on the horizontal lines. None means
    # the height of the actual saddle inside the enclosing rectangle.
    heights = [(("-4.47", "4.47"), ("-4.47", "4.47")),
               (("-3.2", "3.2"), ("-3.2", "3.2")),
               ((None, "3.7"), ("-3.2", "3.2")),
               (("-3.2", "3.2"), ("-4", "4"))]
    threshold = arb("1.358").exp()
    count = 0
    for t, pair in zip(args, heights):
        for v, lines in zip((t, 1/t), pair):
            require(abs(v) > arb("0.6") and abs(v) < arb("1.6") and
                    abs(v-1) > arb("0.6") and abs((1-1/v).log()) > arb("0.8")
                    and abs((1-1/v).imag) > arb("0.2"), "tail bounds")
            for height in lines:
                A = arb(height) if height is not None else saddle.imag
                require(abs(A) > arb.pi() and abs(A) < 2*arb.pi() and
                        (A*v.imag > 0 or abs(A) < arb.pi()+abs(v.arg())),
                        ("cut clearance", v, A))

                def away(x):
                    y = acb(x, A) if height is not None else saddle+x
                    return abs(y*w(y, v)) > threshold
                if height is None:
                    count += cover(-10, "-0.5", away)+cover("0.5", 10, away)
                else:
                    count += cover(-8, 8, away)
    require(100*arb(BOUND).sqrt()*(-arb("0.0066")*BOUND).exp() < 1,
            "dominance at threshold")
    print("PASS all 16 contours,", count, "intervals away from the saddle.")


if __name__ == "__main__":
    denominator_samples()
    splitting_checks()
    general_cubic_checks()
    large_indices()
    small_indices()
