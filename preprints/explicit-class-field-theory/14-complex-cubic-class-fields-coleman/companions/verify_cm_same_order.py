#!/usr/bin/env python3
"""Small-discriminant certificate for the equal-order rational product theorem.

Run python3 -BO verify_cm_same_order.py with python-flint 0.9.0.
The test over all nonreal pairs includes every possible order-three pair.
"""

from math import gcd, isqrt

from flint import acb, arb, ctx


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def reduced_forms(d):
    """Primitive reduced forms of discriminant -d."""
    for a in range(1, isqrt(d // 3) + 1):
        for b in range(1-a, a+1):
            c, rem = divmod(d+b*b, 4*a)
            if rem or c < a or (a == c and b < 0) or gcd(a, b, c) != 1:
                continue
            yield a, b, c


def log_modulus(d, a, b, c):
    z = (acb(-b, arb(d).sqrt()) / (2*a)).modular_j()
    require(abs(z) > 0, ("nonzero", d, a, b, c))
    return abs(z).log()


def main():
    ctx.prec = 256
    orders = pairs = 0
    for d in range(3, 4096):
        if d % 4 not in (0, 3):
            continue
        forms = list(reduced_forms(d))
        h = len(forms)
        require(h > 0 and forms[0][0] == 1, ("principal form", d))
        require(d >= 23 or h <= 2, ("small order", d, h))
        if h < 6 or h % 3:
            continue
        orders += 1
        logs = [log_modulus(d, *form) for form in forms]
        target = 3*sum(logs)/h
        for (a, b, c), f in zip(forms, logs):
            if 0 < b < a < c:
                pairs += 1
                gap = logs[0] + 2*f - target
                require(abs(gap) > 2, ("order three", d, h, a, b, c, gap))
    require((orders, pairs) == (771, 6573), ("coverage", orders, pairs))
    print("PASS", orders, "orders and", pairs, "conjugate pairs, all gaps > 2 in absolute value")


if __name__ == "__main__":
    main()
