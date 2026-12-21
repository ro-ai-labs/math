"""Reproduce the interval table in modular_twist_constants.tex.

Run with python-flint 0.9.0. All analytic operations use Arb or Acb.
No data downloads. Sample hashes use the increasing signed integers in
granville/results.py, joined by commas in decimal ASCII with no spaces.
Source: https://github.com/isogeny-primes/quadratic-torsion/tree/00f07b36f8978ae0b510004bd79f360e9924a642/granville
"""

from hashlib import sha256
from math import gcd, isqrt

from flint import acb, arb, ctx, dirichlet_char, fmpz, fmpz_poly, nmod_poly

POLY = {13: [1, -4, 6, -2, 1, -2, 1], 16: [0, -1, 2, 0, 2, 1],
        18: [1, 4, 10, 10, 5, 2, 1]}
ORDER = {13: 3, 16: 2, 18: 3}
SAMPLE = {13: "4f06dba7c3443dfe01a45db86eb00417d5c3c4a303e3b52d298e5d67184ad152",
          16: "25b030c3ded6144f56d8f4e9485e2ffabcf81ade746b5b3c5f31221ce2331b69",
          18: "ab5882485494d2fb273321ad27c5812c85b08f5a06526046dd3777c16102ef87"}
OLD_AREA = {13: "3.9325551449299807", 16: "6.132666484981952", 18: "3.517982630376745"}
CUTOFF = 100_000
# Centres in the manuscript, with absolute tolerance 0.00001.
# Area, corrected, earlier (projective), earlier (affine), 5000-prime replay.
CENTRES = {
    13: ("3.932851", "0.504141", "1.658140", "1.658140", "1.647807"),
    16: ("12.839228", "15.502208", "45.006155", "26.112766", "12.232264"),
    18: ("3.518285", "0.458594", "1.507603", "1.507603", "1.498203"),
}


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def form(level, a, b):
    return sum(c*a**i*b**(6-i) for i, c in enumerate(POLY[level]))


def check_inputs(level):
    """Verify the symmetries and all finite places needing special treatment."""
    x = fmpz_poly([0, 1])
    f = fmpz_poly(POLY[level])
    image = {13: x-1, 16: -1, 18: -x-1}[level]
    require(form(level, image, x) == f, "projective symmetry")
    disc = {13: 2**12 * 13**2, 16: -(2**11), 18: 2**15 * 3**4}[level]
    require(f.resultant(f.derivative()) == disc, "resultant")
    if level == 16:
        require(f == x*(x*x+1)*(x*x+2*x-1), "quintic")
        require([sum(f(a) % m == 0 for a in range(m)) for m in (4, 16)] == [3, 1],
                "dyadic affine roots")
        return
    require(len(f.factor()[1]) == 1, "irreducibility")
    D, c = (1, 1) if level == 13 else (2, -1)
    require((x**3-c*x**2-2*x+c)**2 + D*(2*x**2-2*c*x)**2 == f, "norm")
    a, b = 2*x-c, -2-2*c*x
    disc3 = a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    pi = 2*x+(3 if level == 13 else 1)
    require((disc3-pi**2) % (x*x+D) == 0, "relative discriminant")
    p = 17 if level == 13 else 11
    degrees = sorted(g.degree() for g, _ in nmod_poly(POLY[level], p).factor()[1])
    require(degrees == [1, 1, 1, 3], "Frobenius cycle type")
    for p in (2, 13 if level == 13 else 3):
        require(all(f(a) % (p*p) for a in range(p*p)), "bad prime square")


def check_sample(level):
    """Construct witnesses independently and compare with the three plotted lists."""
    found, small = set(), set()

    def add(a, b):
        t = form(level, a, b)
        if not t:
            return
        n = 1 if t > 0 else -1
        for p, k in fmpz(abs(t)).factor():
            if k % 2:
                n *= int(p)
        if abs(n) < 10_000:
            m = isqrt(t//n)
            require(gcd(a, b) == 1 and n*m*m == t, "twist witness")
            found.add(n)
            if m <= 10:
                small.add(n)

    for b in range(1, 113):
        for a in range(-112, 113):
            if gcd(a, b) == 1:
                add(a, b)
    if level == 16:
        add(-242, 29)
        add(-882, 1681)
    require(1 in found, "untwisted point")
    plotted = found if level == 16 else found - {1}
    encoded = ",".join(map(str, sorted(plotted))).encode("ascii")
    require(sha256(encoded).hexdigest() == SAMPLE[level], "published sample")
    return len(plotted), len(found), len(small)


def area(level):
    """Remove all real singularities before applying certified quadrature."""
    def integrate(g, a, b):
        def integrand(t, analytic):
            return g(t).pow(-acb(1)/3, analytic=analytic)
        z = acb.integral(integrand, a, b, rel_tol=arb("1e-30"), abs_tol=arb("1e-30"))
        require(z.imag.contains(0) and z.real.rad() < arb("1e-24"), "area integral")
        return z.real

    if level != 16:
        return (integrate(lambda x: form(level, x, 1), -1, 1)
                + integrate(lambda x: form(level, 1, x), -1, 1))
    r = arb(2).sqrt()-1
    result = arb(0)
    for a, h in ((0, arb(-1)), (0, r/2), (r, -r/2), (r, 1-r)):
        def regular(t, a=a, h=h):
            x = a + h * t**3
            return (1+x*x) * (1-2*x-x*x if a == 0 else x*(x+r+2))
        result += 3*abs(h).root(3)**2 * integrate(regular, 0, 1)
    return 2*result


def cubic_l(level, s):
    """Ray character over Q(sqrt(-D)), evaluated by a split theta integral."""
    D, q, r, w = (1, 13, 5, 4) if level == 13 else (2, 9, 4, 2)
    require((D+r*r) % q == 0, "quadratic residue data")
    require({pow(2, k, q) for k in range(12 if q == 13 else 6)}
            == {j for j in range(q) if gcd(j, q) == 1}, "primitive generator")
    local = (1+r, 3-2*r) if D == 1 else (r, 1+r)
    cubes = {pow(j, 3, q) for j in range(q)}
    require(all(gcd(j, q) == 1 and j % q not in cubes for j in local),
            "inert primes over 2 and the conjugate of the conductor prime")
    chi = [acb(0) for _ in range(q)]
    for k in range(12 if q == 13 else 6):
        chi[pow(2, k, q)] = (acb(2*(k % 3))/3).exp_pi_i()
    gauss = sum(z*(acb(2*j)/q).exp_pi_i() for j, z in enumerate(chi))
    phase = gauss/arb(q).sqrt()
    require(abs(phase).contains(1), "Gauss sum")
    limit = 150
    c = arb(D*q).sqrt()
    t = arb.pi()/c
    left = [acb(0)]*(limit+1)
    right = [acb(0)]*(limit+1)
    radius = isqrt(limit*q)
    for a in range(-radius, radius+1):
        for b in range(-radius, radius+1):
            n = a*a + D*b*b
            if 0 < n <= limit:
                left[n] += chi[(a+r*b) % q]
            m = D*a*a + b*b
            if 0 < m <= limit*q and (b-r*a) % q == 0:
                require(m % q == 0, "dual index")
                right[m//q] += chi[a % q].conjugate()
    total = acb(0)
    for n in range(1, limit+1):
        z = n*t
        total += left[n]*z.gamma_upper(s)/z**s
        total += phase*right[n]*z.gamma_upper(1-s)/z**(1-s)
    u = (-t).exp()
    error = 9*(1+q)*u**(limit+1)*((limit+1)-limit*u)/(1-u)**2
    require(t*limit > 3 and error < arb("1e-40"), "theta tail")
    ball = arb(0, error)
    return (total+acb(ball, ball))*t**s/(w*s.gamma())


def root_zeta(level, s):
    """Zeta function of the etale algebra of projective roots."""
    if level == 16:
        return (s.zeta()**4 * dirichlet_char(4, 3).l(s).real
                * dirichlet_char(8, 5).l(s).real)
    quadratic = dirichlet_char(4, 3) if level == 13 else dirichlet_char(8, 3)
    return s.zeta()*quadratic.l(s).real * abs(cubic_l(level, s))**2


def primes(n):
    sieve = bytearray([1])*(n+1)
    for p in range(2, n+1):
        if sieve[p]:
            yield p
            for j in range(p*p, n+1, p):
                sieve[j] = 0


def products(level):
    """Projective, earlier projective, earlier affine and published truncation."""
    cubic = arb(1)/3
    z1, z2, z3 = (4*cubic, arb(2), 7*cubic)
    # Remove the leading Euler factors, including all ramified primes.
    tail = root_zeta(level, z1)/(root_zeta(level, z2)*root_zeta(level, z3))
    linear = z1.zeta()/(z2.zeta()*z3.zeta())
    primitive = 1/z2.zeta()
    new = old = affine = replay = arb(1)
    squarefree = arb(1)
    small = [arb(1)]*11
    for index, p in enumerate(primes(CUTOFF), 1):
        x = arb(p).root(3)**(-4)
        y = arb(1)/(p*p)
        z = x/p
        if level == 16 and p == 2:
            degrees = [1]*4
        elif p == 2:
            degrees = [3]
        elif (level, p) in ((13, 13), (18, 3)):
            degrees = [1, 3]
        else:
            degrees = [g.degree() for g, _ in nmod_poly(POLY[level], p).factor()[1]]
            if level == 16:
                degrees.append(1)
            require(sum(degrees) == 6, "good reduction")
        for f in degrees:
            tail *= (1-x**f)/((1-y**f)*(1-z**f))
        linear *= (1-x)/((1-y)*(1-z))
        primitive /= 1-y
        one = (1-arb(1)/p)*(x-y)/(1-x)
        if level == 16 and p == 2:
            plus = 2*one + (x-y)
            affine_plus = one + (x-y)
            truncated = one*(1-x**5) + (x-y)
        elif p == 2 or (level, p) in ((13, 13), (18, 3)):
            plus = affine_plus = truncated = arb(0)
        else:
            plus = degrees.count(1)*one
            affine_plus = truncated = plus-one if level == 16 else plus
        # nu_p(e) is the difference of the following two tail measures.
        bad = p == 2 or (level, p) in ((13, 13), (18, 3))
        count = (2 if level == 16 else 0) if bad else degrees.count(1)

        def measure(e, p=p, count=count):
            if e == 0:
                return 1-arb(1)/(p*p)
            roots = 4 if p == 2 and level == 16 and e == 1 else count
            return roots * (1-arb(1)/p)/p**(2*e)

        unit = measure(0)-measure(1)
        squarefree *= unit
        power, e = p, 1
        while power <= 10:
            for m in range(power, 11, power):
                if (m//power) % p:
                    small[m] *= (measure(e)-measure(e+1))/unit
            power, e = power*p, e+1
        new *= 1-y+plus
        old *= 1+plus
        affine *= 1+affine_plus
        if index <= 5000:
            replay *= 1+truncated
            if index == 5000:
                require(p == 48611, "published cutoff")
    eps = 36/arb(CUTOFF).root(3)**5
    inflation = arb(0, eps).exp()
    require(CUTOFF >= 48611 and eps < arb("2e-7"), "Euler tail")
    corrected = new*tail*primitive*inflation
    # Independent coarse check, using only the ordinary zeta Euler product.
    # Every p > CUTOFF has 1-y <= J_p <= (1-x)^(-6).
    zetatail = z1.zeta()
    for p in primes(CUTOFF):
        zetatail *= 1-arb(p).root(3)**(-4)
    require(new*primitive < corrected < new*zetatail**6, "direct prime tail")
    squarefree *= arb(1).union(1-arb(7)/CUTOFF)
    fraction = squarefree * sum(arb(m).root(3)**2*small[m] for m in range(1, 11))/corrected
    return (corrected, old*tail*inflation,
            affine*tail/(linear if level == 16 else 1)*inflation, replay, fraction)


def verify():
    with ctx.workprec(192):
        for level in POLY:
            check_inputs(level)
            plotted, verified, bounded = check_sample(level)
            vol = area(level)
            new, old, affine, replay, fraction = products(level)
            corrected = vol*new/(2*ORDER[level])
            values = (vol, corrected, vol*old/ORDER[level], vol*affine/ORDER[level],
                      arb(OLD_AREA[level])*replay/ORDER[level])
            for x, centre in zip(values, CENTRES[level]):
                require(abs(x-arb(centre)) < arb("0.00001"), (level, x, centre))
            require((plotted, verified, bounded) == {13: (14, 15, 10), 16: (55, 55, 29),
                                                      18: (9, 10, 9)}[level], "counts")
            pct = {13: "77.46", 16: "19.88", 18: "75.41"}[level]
            require(abs(100*fraction-arb(pct)) < arb("0.02"), "bounded mass")
            prediction = corrected*arb(10000).root(3)
            centre = {13: "10.86", 16: "333.99", 18: "9.88"}[level]
            require(abs(prediction-arb(centre)) < arb("0.01"), "leading term")
            print("Level", level, "area", vol.str(18))
            print("  corrected", corrected.str(12), "projective", values[2].str(12))
            print("  affine", values[3].str(12), "published truncation", values[4].str(12))
            print("  plotted", plotted, "witnessed", verified, "leading term at 10000", prediction.str(12))
            print("  at m<=10", bounded, "coefficient share, percent", (100*fraction).str(12))


if __name__ == "__main__":
    verify()
