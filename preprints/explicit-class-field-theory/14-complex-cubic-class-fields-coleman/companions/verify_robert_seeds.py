"""Direct Arb checks of the Robert norms at 4 and 3 in tame_elliptic.tex.

The input pairs label the ray classes of the imaginary quadratic resolvent.
All rounding errors and the infinite-product tail are included.
Run with python3 -BO verify_robert_seeds.py (python-flint 0.9.0).
"""

from flint import acb, arb, ctx


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def real_unit():
    # The cubic is strictly increasing on the real axis.
    d = 2**224
    lo, hi = 0, d
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 + mid*d*d < d**3:
            lo = mid
        else:
            hi = mid
    return arb(lo, 1) / d


def log_siegel(z, a, b, m):
    """log |g_(a/m,b/m)(z)| with a rigorous logarithmic tail."""
    r, s = arb(a % m) / m, arb(b % m) / m
    q = (2*z).exp_pi_i()
    w = (2*(r*z + s)).exp_pi_i()
    require(abs(q) < arb(1)/32, "nome")
    # r <= 2/3 for all twelve product evaluations.
    require(a % m * 3 <= 2*m, "reduced coordinate")
    value = -arb.pi()*z.imag*(r*r - r + arb(1)/6) + abs(1-w).log()
    term = q
    for _ in range(48):
        value += abs((1-term*w)*(1-term/w)).log()
        term *= q
    # For j >= 49 the two arguments have absolute value <= 32^(-(j-1)).
    # |log|1-x|| <= 2|x|. Four geometric tails sum to < 2^-237.
    return value + arb(0, arb(2)**-237)


def ray_log(m, j, sign):
    # Representatives of principal classes modulo signs. For j=1 multiply
    # by the ideal A of norm 5, with A^-1 = [1, (omega+1)/5].
    pairs = [(0, 1), (2, 1)] if m == 4 else [(0, 1), (1, 0), (1, 1), (1, 2)]
    omega = acb(1, arb(31).sqrt()) / 2
    z = (omega + 1)/5 if j else omega
    values = []
    for a, b in pairs:
        norm = (5 if j else 1) * (8*a*a + a*b + b*b)
        if m == 3 and (norm - sign) % 3:
            continue
        if j:
            a, b = 5*a, b-a
        values.append(log_siegel(z, a, b, m))
    require(len(values) == 2, "ray orbit")
    return sum(values)


def certify(value, expected, label):
    require(value.contains(expected) and abs(value - expected) < arb(2)**-180, label)
    print(label, value)


def main():
    ctx.prec = 256
    t = real_unit()
    dyadic = 2*(ray_log(4, 1, 0) - 5*ray_log(4, 0, 0))
    certify(dyadic / t.log(), -11, "dyadic log ratio")
    relative = (ray_log(3, 0, 1) - ray_log(3, 0, -1)
                - ray_log(3, 1, 1) + ray_log(3, 1, -1))
    root = acb(-t/2, (1 + 3*t*t/4).sqrt())
    zeta = acb(-1, arb(3).sqrt()) / 2
    w = root**2 - root*zeta**2
    require(abs(w) > 1, "embedding")
    certify(abs(relative) / abs(w).log(), 2, "absolute triadic log ratio")
    print("PASS Robert seeds at 4 and 3")


if __name__ == "__main__":
    main()
