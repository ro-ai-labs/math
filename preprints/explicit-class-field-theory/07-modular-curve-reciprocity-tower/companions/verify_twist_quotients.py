"""Certified refined BSD quotients for the two twists. Requires python-flint."""
from math import gcd

from flint import acb_poly, arb, ctx

from two_rank_analytic import certify
from verify_twist_saturation import polynomials, evaluate


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def height(model, bad, n, d, k=50):
    f, g = polynomials(model)
    H = max(abs(n), abs(d))
    check(gcd(n, d) == 1, "primitive input")
    total = arb(H).log()
    x, y = arb(n)/H, arb(d)/H
    for i in range(1, k+1):
        a, b = evaluate(f, x, y), evaluate(g, x, y)
        scale = max(abs(a), abs(b))
        check(scale > 0 and (abs(a) > abs(b) or abs(b) > abs(a)), "max")
        total += scale.log()/4**i
        x, y = a/scale, b/scale
    M = 100
    for p, e in bad:
        M *= p**e
        # A local rescaling by any p-adic unit leaves the next minimum
        # valuation unchanged. Each step costs at most e digits.
        modulus = p**(e*k+1)
        x, y = n, d
        for i in range(1, k+1):
            a, b = evaluate(f, x, y) % modulus, evaluate(g, x, y) % modulus
            div = gcd(gcd(a, b), modulus)
            check(div <= p**e < modulus, "finite valuation")
            total -= arb(div).log()/4**i
            x, y = a//div, b//div
            modulus //= div
    U = max(sum(map(abs, f)), sum(map(abs, g)))
    err = arb(max(M, U)).log()/(3*4**k)
    return total + arb(0, err.upper())


def omega(model):
    a, b, c = model
    roots = acb_poly([c//16, b//4, a, 4]).roots(tol=arb("1e-100"))
    e, = [z.real for z in roots if z.imag.contains(0)]
    z, = [z for z in roots if z.imag > 0]
    R = abs(e-z)
    return arb.pi()/(R.sqrt()*arb(1).agm(((1+(e-z.real)/R)/2).sqrt()))


def local_data(model, level, prime):
    a1, a2, a3, a4, a6 = ((1, -6, 1, 2380, 69960) if level == 14 else
                           (0, 47, 1, -22090, 2050504))
    b2, b4, b6 = a1*a1+4*a2, a1*a3+2*a4, a3*a3+4*a6
    check((b2, 8*b4, 16*b6) == model, "minimal model")
    b8 = (b2*b6-b4*b4)//4
    disc = -b2*b2*b8-8*b4**3-27*b6**2+9*b2*b4*b6
    mult = {2: 6, 7: 3} if level == 14 else {11: 5}
    local = 1
    for p, exponent in mult.items():
        check((b2*b2-24*b4) % p != 0, "multiplicative")
        total = 1 + sum((y*y+a1*x*y+a3*y-x**3-a2*x*x-a4*x-a6) % p == 0
                        for x in range(p) for y in range(p))
        check(total == p+2, "nonsplit node")
        local *= 2 - exponent % 2
        check(disc % p**exponent == 0, "multiplicative discriminant")
        disc //= p**exponent
    check(disc == -prime**6, "additive discriminant")
    a, b, c = model
    check(a % prime == b % prime**2 == c % prime**3 == 0, "twist scaling")
    a, b, c = a//prime, b//prime**2, c//prime**3
    roots = [x for x in range(prime) if (x**3+a*x*x+b*x+c) % prime == 0]
    check(len(roots) == 3, "split I0*")
    return local*(1+len(roots))


def compare(model, bad, pts, level, prime, lower, torsion, tamagawa):
    check(local_data(model, level, prime) == tamagawa, "Tamagawa product")
    (x, y), (a, b) = (((-60, 1376), (0, 2116)) if level == 14 else
                      ((376, 8836), (188, 8836)))
    check(pts[:2] == [(x//4, 1), (a//4, 1)], "basis")
    n, d = pts[2]
    check((a-x)**2*(4*n+d*(model[0]+x+a)) == d*(b-y)**2, "point sum")
    with ctx.workprec(320):
        second = certify(level, prime, lower)
    with ctx.workprec(1536):
        u, v, w = [height(model, bad, n, d) for n, d in pts]
        reg = u*v - ((w-u-v)/2)**2
        period = omega(model)
        quotient = second*torsion**2/(2*period*reg*tamagawa)
        check(reg > 0 and period > 0, "positive")
        check(quotient.contains(1) and abs(quotient-1)*10**22 < 1, "BSD enclosure")
        print("regulator", reg.str(28), "period", period.str(28))
        print("quotient", quotient.str(28))


if __name__ == "__main__":
    compare((-23, 38088, 4477456), [(2, 6), (7, 3), (23, 4)],
            [(-15, 1), (0, 1), (529, 9)], 14, 23, 6169271768586, 2, 8)
    compare((188, -353440, 131232272), [(11, 5), (47, 4)],
            [(94, 1), (47, 1), (-188, 1)], 11, 47, 5797629005086, 1, 4)
