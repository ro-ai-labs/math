"""Exact checks for the Paper 08 diversity companion, Sections 5, 9 and 10.

Verify the numerical bounds after the geometric and determinant estimates.
The induction checks use the worst base degree and an upper bound on the
successive ratio for all larger degrees. No floating point or assertions.
"""

from fractions import Fraction as Q


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


PAIRS = Q(101, 50), Q(11, 5), Q(9, 5)
INTEGERS = Q(501, 500), Q(213, 200), Q(19, 20)


def check_uniform():
    """Check all base cases and ratio bounds for the infinite ranges."""
    require(2 + Q(1, 100) < PAIRS[0], "pair second height")
    require((4 + Q(1, 200)) / 2 < PAIRS[0], "pair first height at d=6")
    require(1 + Q(1, 1000) < INTEGERS[0], "integer joint height")
    require(1 - 1 / Q(1001, 1000) == Q(1, 1001), "mean bound")
    # a_j <= sum(1/k!) <= 5/2 + (1/6)/(1-1/4) for all j >= 1.
    a = Q(11, 4)
    require(Q(5, 2) + Q(1, 6) / (1 - Q(1, 4)) < a, "exponential bound")
    for constants, d0, target in (
        (PAIRS, 6, Q(29, 15)),
        (INTEGERS, 5, Q(249, 250)),
    ):
        c, first, rest = constants
        # The finite-projection threshold decreases for h >= 3.
        for h in (1, 2, 3):
            cap = first if h <= 2 else rest
            require((Q(h + 1, h) * c) ** h < max(2, 2 ** (h - 1)) * cap**h,
                    ("finite projection", constants, h))
        require(first >= rest and c > rest, "threshold ordering")
        require(2 * first + (d0 - 2) * rest <= d0 * target, "sum at base degree")
        require(rest < target, "sum slope")

    # Integer case, h=1 and positive fibre. The ratio (d+1)/(2d) decreases.
    c, first, _ = INTEGERS
    require(c * 5 / 2**3 < first and Q(6, 10) < 1, "integer curve")

    # t=(d-offset)/denominator, e>=power. (c/rest)^h <= (c/rest)^d.
    for constants, base, offset, denominator, power in (
        (PAIRS, 6, 2, 4, 2),
        (INTEGERS, 8, 1, 2, 2),
        (INTEGERS, 5, 1, 3, 3),
    ):
        c, _, rest = constants
        r = c / rest
        t = Q(base - offset, denominator)
        require(a**2 * r**base * t < power ** (base - 2), ("base", base, power))
        ratio = r * (1 + Q(1, base - offset)) / power
        require(ratio < 1, ("ratio", base, power))


def filtered_bound(d, h):
    """Check the 100 nested spaces and the integral estimate independently."""
    u = Q(1, h)
    v = 1 - u
    step = u / 200
    ranks = [(1 - 2*j*step/u) * (1 - j*step/v)**(h - 1) for j in range(101)]
    require(ranks[0] == 1 and ranks[-1] == 0, "rank endpoints")
    require(all(a >= b for a, b in zip(ranks, ranks[1:])), "nested ranks")
    # Integrate the Bernoulli lower bound, then deduct one mesh width.
    lower = u / 4 - (h - 1)*u**2 / (24*v) - step
    require(lower == u * (Q(5, 24) - Q(1, 200)), "integral lower bound")
    require(step * sum(ranks[1:]) >= lower, ("right sum", d, h))
    t = Q(d - 1, 2)
    require(2*t + 1 == d and v > u/2, "residual weights")
    w = INTEGERS[0] * (u*t + v - d*lower)
    degree = h*u*v**(h - 1) * 2**(d - 2)
    cap = {5: Q(946, 1000), 6: Q(898, 1000), 7: Q(863, 1000)}[d]
    require(0 < (Q(h+1, h)*w)**h < degree * cap**h, ("filtered", d, h))
    require(cap < INTEGERS[2], "filtered slack")


def small_degrees():
    """Integrate each mixed-degree polynomial by expanding its two powers."""
    from math import comb

    # degree, dimension, lower mixed degrees, first weight, integral
    rows = (
        (3, 1, (1, 1), Q(2, 3), Q(1, 6)),
        (3, 1, (0, 2), Q(2, 3), Q(1, 6)),
        (3, 2, (2, 1, 0), Q(1, 3), Q(1, 9)),
        (3, 2, (0, 2, 1), Q(1, 2), Q(1, 10)),
        (3, 3, (0, 2, 1, 0), Q(1, 2), Q(1, 12)),
        (4, 1, (1, 1), Q(1, 2), Q(5, 32)),
        (4, 2, (2, 1, 0), Q(1, 4), Q(3, 32)),
        (4, 2, (0, 4, 0), Q(1, 2), Q(5, 48)),
        (4, 3, (0, 4, 4, 1), Q(1, 2), Q(2, 25)),
        (4, 4, (0, 4, 4, 1, 0), Q(1, 3), Q(5, 87)),
    )
    caps = {
        3: (1005, 965, 965),
        4: (1255, 922, 903, 903),
    }
    for d, h, mixed, u, integral in rows:
        v = 1-u
        require(len(mixed) == h + 1 and v >= u/2, "small degree setup")
        degree = sum(comb(h, j)*b*u**j*v**(h-j) for j, b in enumerate(mixed))
        # Expand D_B(u-2s,v-s) and integrate from 0 to u/2.
        area = sum(
            comb(h, j)*b * comb(j, a)*u**(j-a)*(-2)**a
            * comb(h-j, k)*v**(h-j-k)*(-1)**k
            * (u/2)**(a+k+1)/(a+k+1)
            for j, b in enumerate(mixed)
            for a in range(j+1) for k in range(h-j+1)
        )
        require(area == degree*integral, ("integral", d, h, mixed, area/degree))
        cap = Q(caps[d][h-1], 1000)
        w = INTEGERS[0]*(Q(d-1, 2)*u + v - d*(integral-u/2000))
        require(0 < (Q(h+1, h)*w)**h < degree * cap**h, ("small degree", d, h, mixed))

    # Unfiltered quartic cases, e=2.
    c = INTEGERS[0]
    require(c < Q(caps[4][0], 1000), "quartic curve fibre")
    require((Q(4, 3)*c)**3 < 4*Q(caps[4][2], 1000)**3, "quartic finite")
    for d, limits in caps.items():
        require(list(limits) == sorted(limits, reverse=True), "monotone caps")
        require(Q(sum(limits), 1000) <= d*Q(249, 250), "small-degree sum")
    # d=4, e=3 and t=1, with u=2/3 for h=1 and 1/h otherwise.
    for h in range(1, 5):
        cap = c if h == 1 else Q(9, 10)
        u = Q(2, 3) if h == 1 else Q(1, h)
        finite = max(2, 3**(h-1))
        fibre = h*u*(1-u)**(h-1)*9
        require((Q(h+1, h)*c)**h <= min(finite, fibre)*cap**h, ("quartic cube", h))
    require(c + 3*Q(9, 10) < 4*Q(249, 250), "quartic cube sum")


def check_direct(d, power, integers):
    """Replay the original mixed-degree inequalities without the ratio test."""
    c, first, rest = INTEGERS if integers else PAIRS
    t = Q(d-1, min(power, 3)) if integers else Q(d-2, 4)
    for h in range(1, d + 1):
        cap = first if h < 3 else rest
        if integers and d <= 7 and power == 2 and h >= 2:
            filtered_bound(d, h)
            continue
        u = Q(2, 3) if integers and h == 1 else 1 / (1 + (h-1)*t)
        v = 1 - u
        if integers:
            require(v >= u / power, "monotone weight")
        degree = h*u*v**(h-1) * power**(d-2)
        w = c*(t*u + v)
        require((Q(h+1, h)*w)**h < degree * cap**h, ("direct", d, power, h))


def typical_and_large_degree_bounds():
    """Power budgets in Theorem 16 and the uniform inequalities of Proposition 19."""
    xi = Q(1, 10000)
    eps = xi/4
    require(2*xi/3 - eps > Q(1, 100000), "small square extraction")
    require(3*(2*xi/3) == 2*xi, "cost of a repeated prime")
    # Odd orders divisible by e cannot be credited a visible factor.
    require(3 > 2*(3//2) + int(3 % 3 != 0), "odd multiple counterexample")
    for e in range(2, 31):
        for j in range(101):
            require(j <= 3*(j//2) + int(j % e != 0), ("local bound", e, j))
    for s, base in ((1, Q(249, 250)), (2, Q(29, 15))):
        require(base + 4*xi + eps < s - Q(1, 100000), "mixed powers")
        require(4*xi + 2*(s+xi+Q(1, 200))/3 < s-Q(1, 100000), "single power")
        require(5*(s-xi) > 5*s - 1, "mixed degree")
    require(1 + (1+2*xi)*Q(4, 5) < Q(181, 100), "binary quintic")
    require(Q(2, 3) + 4*xi < Q(68, 100), "small integer degree")
    # The high-degree estimates reduce to a linear term divided by 2^d.
    for d, factor in ((8, 16), (16, 128)):
        require(factor*d < 2**d and Q(d+1, 2*d) < 1, "induction base and ratio")
    require(Q(11, 4)**2 * 2 < 16, "squarefree threshold")
    require(Q(11, 4)**2 * 16 < 128, "variable exponent threshold")


def directed_rounding(d, orders, r):
    """Run the one-sided approximation with exact rational data.

    The test vectors model multiplicities, with no assumption that a given
    polynomial produces that pattern. Stop at the first qualifying q.
    """
    require(d >= (2**17*r)**(4*2**r) and len(orders) <= r, "degree condition")
    x = sorted((Q(j, d) for j in orders), reverse=True)
    require(all(0 < z <= 2 for z in x), "coordinates")
    bound = 1
    kept = 0
    for z in x:
        if z <= Q(1, 256*r*bound):
            break
        bound *= -(-256 // z)
        kept += 1
    require(bound**4 <= d, "stopping bound")
    for q in range(1, bound + 1):
        if all(min(q*z % 1, (-q*z) % 1) <= z/256 for z in x[:kept]):
            break
    else:
        raise ArithmeticError("pigeonhole bound")
    e = d // (q + Q(1, 128))
    require(e*e >= d and e <= d, "rounded exponent")
    require(Q(1, 128) <= Q(d, e)-q <= Q(3, 256), "positive shift")
    for i, z in enumerate(x):
        remainder = (z*d % e)/e
        require(0 <= remainder <= (z/64 if i < kept else Q(1, 128*r)),
                ("directed error", i))
    return kept, q


def test_rounding():
    for r in (2, 3, 4):
        d = (2**17*r)**(4*2**r)
        require(d >= (128*(r+1))**2, "small prime budget")
        # Empty list, all omitted, mixed, and all kept, including a case
        # where rounding to the nearest integer would have the wrong sign.
        for orders, expected in (([], 0), ([1]*r, 0), ([d//3, 1], 1),
                                 ([d//3, d//5], 2), ([d-1], 1)):
            kept, _ = directed_rounding(d, orders, r)
            require(kept == expected, "retained coordinate count")
        require(directed_rounding(d, [d//3, d//5], r)[1] == 15, "common denominator")
    require((2**17*4)**(4*2**4) == 2**1216, "explicit degree bound")


if __name__ == "__main__":
    typical_and_large_degree_bounds()
    test_rounding()
    print("Ramification budgets and directed rounding examples passed.")
    check_uniform()
    small_degrees()
    print("Cubic and quartic thresholds passed, including ten exact integrals.")
    print("Uniform exponents passed for pairs (29/15) and integers (249/250).")
    for degree in range(5, 101):
        for exponent in (2, 3):
            check_direct(degree, exponent, integers=True)
        if degree >= 6:
            check_direct(degree, 2, integers=False)
    print("All 15 filtered bounds in degrees 5 to 7 and mixed-degree checks through degree 100 passed.")
