"""Uniform simple-zero test for the two cubic characters at level 326.

Group by odd part before applying Deligne's bound. All estimates are ball
inequalities. No newform coefficients or numerical root numbers are inputs.
"""

from flint import acb, arb, ctx


def central_bounds():
    """Lower bound Re(A+B), upper bound |A-B| for both local signs."""
    with ctx.workprec(192):
        p = 163
        alpha = 2 * arb.pi() / arb(2*p).sqrt()
        r = (-alpha).exp()
        # Either cubic character gives the same real parts and norms.
        omega = acb(-1, arb(3).sqrt()) / 2
        log_table = {pow(2, 54*j, p): j for j in range(3)}
        if len(log_table) != 3:
            raise ArithmeticError("2 must generate the cubic quotient")

        def chi(n):
            return omega ** log_table[pow(n, 54, p)]

        # For n >= 25 use |a_n/n| <= 2 and E_1(x) <= exp(-x)/x.
        tail = 2 * r**25 / (1-r) * (1 + 1/(25*alpha))
        result = []
        for sign in (1, -1):
            lower, upper = -tail, tail
            for m in range(1, 25, 2):
                plus, minus = acb(0), acb(0)
                n = m
                factor = chi(m).conjugate()
                while n < 25:
                    a, b = r**n, (n*alpha).expint(1)
                    plus += factor * (a + b)
                    minus += factor * (a - b)
                    factor *= sign * chi(2).conjugate() / 2
                    n *= 2
                bound = sum(m % j == 0 for j in range(1, m+1)) / arb(m).sqrt()
                lower += plus.real if m == 1 else -bound * abs(plus.real)
                upper += bound * abs(minus)
            lo, hi = (71599, 47563) if sign == 1 else (92793, 51684)
            if not (100000*lower > lo and 100000*upper < hi and 25*(lower - upper) > 6):
                raise ArithmeticError("Simple-zero certificate failed")
            result.append((sign, lower, upper))
        return result


if __name__ == "__main__":
    for sign, lower, upper in central_bounds():
        print(sign, lower, upper)
