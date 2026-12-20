"""Height and saturation checks for the two twists in Paper 07.

Run with python3 -IBO verify_twist_saturation.py. All comparisons use
integers. The abscissa in this file is the paper's x divided by four.
"""

from math import gcd, isqrt, prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def polynomials(model):
    a, b, c = model
    check(b % 8 == c % 16 == 0, "integral model")
    b2, b4, b6 = a, b//8, c//16
    check((b2*b6 - b4*b4) % 4 == 0, "integral b8")
    b8 = (b2*b6 - b4*b4)//4
    return (1, 0, -b4, -2*b6, -b8), (0, 4, b2, 2*b4, b6)


def evaluate(f, n, d):
    a, b, c, r, s = f
    return (((a*n + b*d)*n + c*d*d)*n + r*d**3)*n + s*d**4


def real_bound(f, g):
    """Certify max(|F|,|G|) >= 1/100 on both projective charts."""
    def bounds(poly, t, h):
        # Interval Horner on [t/h,(t+1)/h]. The common denominator
        # of the two interval endpoints at each stage is u.
        lo = hi = poly[0]
        u = 1
        for c in poly[1:]:
            u *= h
            prods = (lo*t, hi*t, lo*(t+1), hi*(t+1))
            lo = c*u + min(prods)
            hi = c*u + max(prods)
        return 100*lo >= u or 100*hi <= -u

    def verify(f, g, t, h):
        if bounds(f, t, h) or bounds(g, t, h):
            return 1
        check(h <= 2**30, "interval resolution")
        return verify(f, g, 2*t, 2*h) + verify(f, g, 2*t+1, 2*h)

    return sum(verify(f[::r], g[::r], t, 1)
               for r in (-1, 1) for t in (-1, 0))


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i * k * determinant([r[:i] + r[i+1:] for r in rows[1:]])
               for i, k in enumerate(rows[0]) if k)


def gcd_bound(f, g, bad, resultant):
    # Resultant of F(x,1), G(x,1). The point [1:0] has F=1.
    rows = [(0,)*i + f + (0,)*(2-i) for i in range(3)]
    rows += [(0,)*i + g[1:] + (0,)*(3-i) for i in range(4)]
    check(abs(determinant(rows)) == resultant, "resultant")
    D = 1
    for p, e in bad:
        while resultant % p == 0:
            resultant //= p
        lifts = [0]
        for j in range(e+1):
            m = p**j
            lifts = [n for u in lifts for n in range(u, p*m, m)
                     if evaluate(f, n, 1) % (p*m) == 0
                     and evaluate(g, n, 1) % (p*m) == 0]
        check(not lifts, ("common root", p, e+1))
        D *= p**e
    check(resultant == 1, "unchecked primes")
    return D


def iterate(f, g, n, d, k):
    for _ in range(k):
        n, d = evaluate(f, n, d), evaluate(g, n, d)
        v = gcd(n, d)
        n //= v
        d //= v
    return max(abs(n), abs(d))


def possible(g, H):
    """Enumerate primitive n/m² in the box with square cubic value."""
    primes = (3, 5, 7, 11, 13)
    M = prod(primes)
    _, a, b, c, e = g

    def val(n, d):
        return ((a*n + b*d)*n + c*d*d)*n + e*d**3

    good = {}
    for p in primes:
        squares = {i*i % p for i in range(p)}
        for m in range(p):
            good[p, m] = {n for n in range(p) if (m or n)
                          and val(n, m*m) % p in squares}
    for m in range(1, isqrt(H)+1):
        d = m*m
        good_n = [0]
        step = 1
        for p in primes:
            allowed = good[p, m % p]
            good_n = [u for n in good_n for u in range(n, p*step, step)
                      if u % p in allowed]
            step *= p
        for i in good_n:
            for n in range(-H + ((i+H) % M), H+1, M):
                if gcd(n, m) > 1:
                    continue
                z = val(n, d)
                if z >= 0 and isqrt(z)**2 == z:
                    yield n, d


def saturation(model, bad, resultant, H, upper, expected):
    f, g = polynomials(model)
    leaves = real_bound(f, g)
    M = 100*gcd_bound(f, g, bad, resultant)
    check(8*H**3 >= 125*M, "search height")
    U = max(sum(map(abs, f)), sum(map(abs, g)))
    k = 5
    # h(P) < (s/2) log(5/2).
    for x, s in upper:
        h = iterate(f, g, x, 4, k)
        a = 3*s*4**k//2
        check(h**3*U*2**a < 5**a, ("upper", x, s))
    check(upper[0][1]*upper[1][1] <= 24, "height product")
    total = 0
    small = []
    a = 3*4**k
    for n, d in possible(g, H):
        total += 1
        h = iterate(f, g, n, d, k)
        if h**3*2**a <= M*5**a:
            small.append((n, d))
    check((leaves, total, small) == expected, "enumeration")
    print(f"H <= {H}, intervals={leaves}, abscissas={total}, exceptions={small}")


if __name__ == "__main__":
    saturation((-23, 38088, 4477456), [(2, 6), (7, 3), (23, 4)],
               2**12 * 7**6 * 23**12, 22000,
               [(-60, 8), (0, 3)], (18, 14, [(-23, 1)]))
    saturation((188, -353440, 131232272), [(11, 5), (47, 4)],
               11**10 * 47**12, 110000,
               [(376, 4), (188, 4)], (13, 10, []))
    print("PASS")
