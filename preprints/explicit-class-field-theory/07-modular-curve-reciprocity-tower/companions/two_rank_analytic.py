#!/usr/bin/env python3
"""Verify two quadratic twists of analytic rank two. Requires python-flint.

The Manin sums prove exact central vanishing. Arb only proves nonvanishing
of the second derivatives, with a separate check on the central intervals.
"""

from collections import Counter
from math import factorial, gcd

from flint import arb, arb_poly, ctx


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def chi(a, d):
    """The Legendre symbol (a/d), for d = 23 or 47."""
    return (pow(a, (d - 1) // 2, d) + 1) % d - 1


def odd_row(c, h, level):
    """Canonical odd symbol [c:h], using [c:h] = [h:c] = -[c:-h]."""
    def key(k):
        return min(tuple(sorted((u*c % level, u*k % level)))
                   for u in range(1, level) if gcd(u, level) == 1)

    pos, neg = key(h), key(-h)
    return min(pos, neg), int(pos < neg) - int(neg < pos)


def triangle(c, h, level):
    result = Counter()
    for i, j in ((c, h), (h, -c-h), (-c-h, c)):
        key, sign = odd_row(i, j, level)
        result[key] += sign
    return Counter({k: v for k, v in result.items() if v})


def manin_sum(level, d):
    """Expand paths from infinity to a/d minus those to -a/d."""
    result = Counter()
    for a in range(1, (d+1)//2):
        numerator, denominator = a, d
        prev, cur, orient = 1, 0, 1
        while denominator:
            k, residue = divmod(numerator, denominator)
            prev, cur = cur, k*cur + prev
            key, sign = odd_row(prev, orient*cur, level)
            result[key] += chi(a, d)*sign
            numerator, denominator = denominator, residue
            orient *= -1
        require(cur == d, "continued fraction endpoint")
    return Counter({k: v for k, v in result.items() if v})


def exact(level, d):
    require(chi(-level, d) == 1, "wrong sign or ramified level")
    rows = {(1, 1): -3, (1, 2): -1, (1, 6): 3} if level == 14 else {
        (1, 1): -6, (1, 2): -5}
    require(manin_sum(level, d) == Counter(rows), "Manin sum")
    require(triangle(0, 1, level) == Counter({(1, 1): -1}), "first triangle")
    require(triangle(1, 1, level) == Counter({(1, 1): 1, (1, 2): -2}),
            "second triangle")
    if level == 14:
        require(triangle(1, 6, 14) == Counter({(1, 6): 1}), "last triangle")
    return rows


def eta_coeffs(level, m):
    """Exact q-series by Euler's pentagonal number theorem."""
    coeff = [0, 1] + [0]*(m-1)
    for t in ((1, 2, 7, 14) if level == 14 else (1, 1, 11, 11)):
        result = coeff.copy()
        k = 1
        while t*k*(3*k-1)//2 < m:
            for j in (3*k-1, 3*k+1):
                shift = t*k*j//2
                sign = (-1)**k
                for n in range(1, m-shift+1):
                    result[n+shift] += sign*coeff[n]
            k += 1
        coeff = result
    return coeff


def certify(level, d, lower):
    """Check the 10^(-12) enclosure by rigorous series and tail estimates."""
    rows = exact(level, d)
    m, deg = 1200, 420
    alpha = 2*arb.pi()/arb(level*d*d).sqrt()
    require(alpha > 0 and alpha*m < 88, "power series range")
    poly = arb_poly([0] + [arb((-1)**k)/(factorial(k)*k*k)
                           for k in range(1, deg+1)])
    next_denom = factorial(deg+1)*(deg+1)**2
    gamma, zeta2 = arb.const_euler(), arb.pi()**2/6
    central, second = arb(0), arb(0)
    r = (-alpha).exp()
    for n, a in enumerate(eta_coeffs(level, m)):
        b = a*chi(n, d)
        if b:
            x = n*alpha
            central += arb(2*b)/n * r**n
            j = ((gamma+x.log())**2 + zeta2)/2 + poly(x)
            err = x**(deg+1)/next_denom
            second += arb(4*b)/n * (j + arb(0, err.upper()))
    tail = 4*r**(m+1)/(1-r)
    tail2 = 2*tail/((m+1)*alpha)**2
    require((central + arb(0, tail.upper())).contains(0), "central cross-check")
    require(tail2 < arb(1)/10**22, "second derivative tail")
    second += arb(0, tail2.upper())
    require(lower < second*10**12 < lower+1, "second derivative interval")
    print(f"N={level} D={-d} odd Manin sum {rows} = 0, "
          f"10^12 L''(1) in ({lower}, {lower+1})")
    return second


if __name__ == "__main__":
    with ctx.workprec(320):
        certify(14, 23, 6169271768586)
        certify(11, 47, 5797629005086)
