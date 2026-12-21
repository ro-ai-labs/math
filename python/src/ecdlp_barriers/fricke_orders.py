"""Paper 07. Fricke signs and a coefficient-independent test for ranks <= 2.

The level-p and level-2p sign counts use primitive classes, including
the nonmaximal order of discriminant -4p. The Mellin estimate applies
to every weight-two newform of trivial character and level 11 to 526.
"""

from math import gcd

from flint import arb, ctx

from .fricke_rank import reduced_forms
from .modular_twists import _j


def _class_number(d):
    return sum(gcd(a, b, c) == 1 for a, b, c in reduced_forms(d))


def negative_sign_counts(p, gp, g2p):
    """Count primitive root number -1 forms of trivial character at p and 2p."""
    fixed_p = _class_number(p) + _class_number(4*p)
    fixed_2p = _class_number(8*p)
    first, a = divmod(2*gp + 2 - fixed_p, 4)
    second, b = divmod(2*g2p + 2 - fixed_2p, 4)
    if a or b or first < 0 or second < gp:
        raise ArithmeticError(f"Bad Fricke dimensions at {p}")
    return first, second - gp


def _dyadic_boxes(level):
    if level % 2 == 0:
        choices = (0,) if level % 4 == 0 else (-1, 1)
        return [[arb(a**j) for j in range(5)] for a in choices]
    boxes = []
    # Midpoint (2i+1)/16 and radius 1/16. The union contains [-3,3].
    for i in range(-24, 24):
        a = arb(2*i+1, 1)/16
        coeffs = [arb(1), a]
        for j in range(2, 5):
            coeffs.append(a*coeffs[j-1] - 2*coeffs[j-2])
        boxes.append(coeffs)
    return boxes


def derivative_bounds(level):
    """Return rigorous lower bounds for the odd and even derivative tests."""
    if not 11 <= level <= 526:
        raise ValueError("Expected 11 <= level <= 526")
    with ctx.workprec(256):
        alpha = 2*arb.pi()/arb(level).sqrt()
        r = (-alpha).exp()
        boxes = _dyadic_boxes(level)
        odd_bounds = {m: sum(m % j == 0 for j in range(1, m+1))*arb(m).sqrt()
                      for m in range(1, 25, 2)}

        def lower(kernel, power):
            values = [arb(0)] + [kernel(alpha*n)/n for n in range(1, 25)]
            bounds = []
            for coeffs in boxes:
                total = arb(0)
                for m, limit in odd_bounds.items():
                    block = sum(a*values[m << j] for j, a in enumerate(coeffs) if m << j <= 24)
                    total += block if m == 1 else -limit*abs(block)
                bounds.append(total.lower())
            tail = 2*r**25 / ((1-r)*(25*alpha)**power)
            return (min(bounds) - tail).lower()

        # The first and second derivatives have different Mellin factors.
        return 2*lower(lambda x: x.expint(1), 1), 4*lower(_j, 2)


def certify_derivatives():
    odd, even = [], []
    for level in range(11, 527):
        first, second = derivative_bounds(level)
        if not (1000*first > 94 and 1000*second > 62):
            raise ArithmeticError(f"Insufficient derivative bound at {level}")
        odd.append((first, level))
        even.append((second, level))
    return min(odd), min(even)


if __name__ == "__main__":
    print(certify_derivatives())
