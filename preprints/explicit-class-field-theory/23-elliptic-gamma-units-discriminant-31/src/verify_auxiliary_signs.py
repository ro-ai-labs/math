"""Evaluate the sign in Section 10, including both primes above 31.

Use python3 -BO verify_auxiliary_signs.py with python-flint. First
compute all signs in the cubic field, then check the corresponding
five-factor products directly in complex balls.
"""

from fractions import Fraction
from math import gcd

from flint import acb, arb, ctx

from verify_sqpoly import (ONE, ZERO, THETA, add, sub, mul, scalar,
                           chi, cross, dot, check)
from verify_square_loc import e, theta, pad, lambert_half

BASIS = (ONE, THETA, (0, 0, 1))
DELTA = (5, -2, 1)
A, B = (-1, -2, 1), (0, -1, -2)
U, W = (0, 0, -1), (-1, 0, 0)
CASES = (
    (13, 6, (3, 1, 3)), (17, 6, (2, -1, 2)), (23, 19, (1, 2, -1)),
    (29, 3, (5, 2, 2)), (31, 17, (1, 3, 1)), (31, 28, (0, 3, 1)),
    (37, 12, (1, 3, 0)), (43, 5, (3, 3, 1)), (47, 12, (3, 0, -1)),
    (47, 13, (-1, 3, 2)), (47, 22, (3, 2, 0)),
)


def det(u, v, w):
    return dot(u, cross(v, w))


def adj(cols):
    return tuple(cross(cols[i-2], cols[i-1]) for i in range(3))


def primitive(v, sign):
    return tuple(sign*x//gcd(*v) for x in v)


def pull(a, b):
    return tuple(dot(a, mul(b, u)) for u in BASIS)


def div(x, y):
    """Solve y*z=x in the power basis."""
    cols = tuple(mul(u, y) for u in BASIS)
    return tuple(Fraction(dot(v, x), det(*cols)) for v in adj(cols))


def beta(rows):
    sign = 1 if det(*rows) > 0 else -1
    rays = tuple(primitive(v, sign) for v in adj(rows))
    check(all(dot(v, row) > 0 for v, row in zip(rays, rows)), "oriented rays")
    index = abs(det(*rays))
    inv = tuple(scalar(sign, u) for u in adj(rays))
    # Enumerate V^{-1} Z^3 / Z^3 with common denominator index.
    points = {ZERO}
    todo = [ZERO]
    while todo:
        t = todo.pop()
        for v in zip(*inv):
            u = tuple(x % index for x in add(t, v))
            if u not in points:
                points.add(u)
                todo.append(u)
    check(len(points) == index, "box index")
    sq = ZERO
    for v in rays:
        sq = add(sq, mul(v, v))
    den = 11*index
    numerator = ZERO
    for h in range(1, 11):
        for t in points:
            d = ZERO
            for j, v in enumerate(rays):
                r = (11*t[j]+h*dot(inv[j], DELTA)) % den
                d = add(d, scalar(2*r-den, v))
            term = mul(d, sub(mul(d, d), scalar(den**2, sq)))
            numerator = add(numerator, scalar(-sign*chi(h), term))
    return div(numerator, scalar(48*den**3, mul(rays[0], mul(rays[1], rays[2]))))

def correction(r, s):
    return sub(beta((A, B, r)), beta((B, r, s)))


def log_gamma(z, t, s):
    a, b, q, p = e(z), e(t+s-z), e(t), e(s)
    r = max(abs(x).upper() for x in (a, b, q, p))
    check(r < 1, "convergence")
    n = 64
    while 2*r**(n+1) >= arb("1e-32")*(n+1)*(1-r)**3:
        n *= 2
    tail = 2*r**(n+1)/((n+1)*(1-r)**3)
    v = acb(0)
    for k in range(1, n+1):
        v += (a**k-b**k)/(k*(1-p**k)*(1-q**k))
    return pad(v, tail)


def direct(th, p, root, residue):
    inv = pow(root, -1, p)
    t, s = (th-root)/p, (inv-1/th)/p
    total = acb(0)
    for h in (1, 3, 4, 5, 9):
        j = residue*h
        x, y = -j % 11, -5*j % 11
        z = (j*(-2+root+5*inv)*pow(p, -1, 11)) % 11
        arg = ((11-x)*t+y*s+z)/11
        total += p*log_gamma(arg, t, s)-log_gamma(p*arg, p*t, p*s)
    return total.exp()


def main():
    ctx.prec = 192
    th = theta()
    value = lambert_half(th)**2
    c = correction(U, W)
    check(scalar(1452, c) == (722, -49, 107), "reference triangle")
    eligible = {(p, r) for p in range(5, 48)
                if p != 11 and all(p % j for j in range(2, p))
                for r in range(p) if (r**3+r-1) % p == 0}
    check(eligible == {(p, r) for p, r, _ in CASES}, "coverage through 47")
    for p, r, b in CASES:
        check(det(*(mul(b, u) for u in BASIS)) == p, "positive generator")
        check((r**3+r-1) % p == dot(b, (1, r, r*r)) % p == 0, "root")
        residue = dot(b, (1, -2, 4)) % 11
        c_b = correction(pull(U, b), pull(W, b))
        n = sub(scalar(chi(residue), c), scalar(p, c_b))
        check(n[1:] == (0, 0) and n[0].denominator == 1, "integer winding")
        sign = -1 if n[0].numerator % 2 else 1
        power = (chi(residue)-p)//2
        if p == 31:
            check((n[0], power) == {17: (-19, -16), 28: (18, -15)}[r], "table")
        q = direct(th, p, r, residue)/(sign*value**power)
        check(q.contains(1) and abs(q-1) < arb("1e-23"), "independent product")
        print(f"p={p}, root={r}, n={n[0]}, sign={sign}, power={power}, PASS", flush=True)


if __name__ == "__main__":
    main()
