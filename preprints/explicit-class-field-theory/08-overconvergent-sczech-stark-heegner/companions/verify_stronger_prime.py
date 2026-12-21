"""Exact threshold checks for the Paper 08 companion's 'A tenth of the interval'.

Run with python3 -BO. The script checks rational arithmetic conditional on
the geometric lower bounds and the determinant argument in the manuscript.
"""

from fractions import Fraction as Q
from math import comb

Y = Q(10, 9)
TARGET = Q(249, 250)
SMALL = {
    # Dimension increases from left to right. Units of 1/1000.
    3: ((1000, 993, 993), 2986),
    4: ((1004, 1004, 949, 949), 3906),
    5: ((1041, 1041, 973, 973, 917), 4945),
    6: ((1066, 1066, 960, 960, 960, 960), 5972),
    7: ((1083, 1083, 934, 934, 934, 934, 934), 6836),
    8: ((1095, 1095, 934, 934, 934, 934, 934, 934), 7794),
}
HIGHER = Q(963, 1000)
FIRST = Q(1179, 1000)
REST = Q(936, 1000)


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def a(j):
    return Q(j+1, j)**j


def filtered(d, e, h, mixed, u, cap):
    """Expand D_B(e t, v-u/e+t) and integrate for 0 <= t <= u/e."""
    v = 1-u
    end = u/e
    label = d, e, h, mixed, u
    require(0 <= end <= v and len(mixed) == h+1, ("weights", label))
    degree = sum(comb(h, j)*b*u**j*v**(h-j) for j, b in enumerate(mixed))
    require(degree > 0, ("degree", label))
    area = sum(
        comb(h, j)*b*e**j*comb(h-j, i)*(v-end)**(h-j-i)
        * end**(i+j+1)/(i+j+1)
        for j, b in enumerate(mixed) for i in range(h-j+1)
    )
    integral = area/degree
    require(0 <= integral <= end, ("integral", label))
    cost = Q(h+1, h)*((d-Y)*u/e + Y*v - d*integral)
    require(0 < cost**h <= degree*cap**h and cost > 0, ("threshold", label))
    return integral


def small_squares():
    rows = 0
    special = {(3, 3): Q(7, 13), (4, 3): Q(1, 2), (4, 4): Q(3, 8)}
    for d, (row, total) in SMALL.items():
        require(len(row) == d and tuple(sorted(row, reverse=True)) == row, ("order", d))
        require(sum(row) == total and Q(total, 1000) <= d*TARGET, ("sum", d))
        for h, numerator in enumerate(row, start=1):
            cap = Q(numerator, 1000)
            if h < d:
                # The second factor P^{d-1} cannot have image dimension d.
                b0 = max(2 if d >= 5 else 1, 2**(h-1))
                u = Q(1, 3) if h == 1 else Q(1, d) if h == 2 else Q(0)
                if (d, h) == (3, 1):
                    u = Q(2, 3)
                if (d, h) == (4, 1):
                    # The remaining b0=b1=1 case uses the separate divisor proof.
                    b0 = 2
                    filtered(d, 2, h, (1, 2), Q(2, 3), cap)
                    rows += 1
                filtered(d, 2, h, (b0, 1)+(0,)*(h-1), u, cap)
                rows += 1

            mixed = [0]*(h+1)
            mixed[1] = 2**(d-2)
            if (d <= 4 and h >= d-1) or d == h == 5:
                for j in range(1, min(h, d-1)+1):
                    mixed[j] = comb(d-2, j-1)*2**(d-1-j)
            u = special.get((d, h), Q(2, 3) if h == 1 else Q(1, h))
            filtered(d, 2, h, mixed, u, cap)
            rows += 1
    require(rows == 61, "number of table cases")
    return rows


def uniform_bounds():
    """Verify base cases and decreasing ratios in each unbounded range."""
    require(3*Q(3, 4)-Y == Q(41, 36) > 1, "ideal norm")
    require(1-1/Y == Q(1, 10), "Markov bound")
    require(Y < 2, "quadratic inputs")
    require(0 < REST < TARGET < FIRST and 2*FIRST+7*REST < 9*TARGET, "square sum")
    require(0 < HIGHER < TARGET < Y and Y+4*HIGHER < 5*TARGET, "higher sum")

    # Finite projections. The cost (1+1/h)Y/e^(1-1/h) decreases in h and e.
    for h, e, cap in ((2, 3, HIGHER), (2, 2, FIRST), (3, 2, REST)):
        require((Q(h+1, h)*Y)**h <= cap**h * e**(h-1), ("finite", e, h))
    require(Y <= FIRST, "square finite curves")

    # At u=e/(e+1), the h=1 integral is exactly 1/(2(e+1)).
    # Costs d/(e+b) and d/e^(d-1) are largest at the base exponent e=3.
    for d, b in ((3, 1), (4, 2)):
        area = filtered(d, 3, 1, (b, 1), Q(3, 4), HIGHER)
        require(area == Q(1, 8) and Q(d, 3+b) <= HIGHER, ("finite curves", d))
    require(Q(3, 3**2) < HIGHER and Q(4, 3*3) < 1, "curve fibres, e>=3")
    require(Q(9, 2**7) < FIRST and Q(10, 2*9) < 1, "curve fibres, large d")

    # d=3, e>=3, h>=2. For e>=4 the unfiltered bound decreases with e.
    for h in (2, 3):
        filtered(3, 3, h, (0, 3)+(0,)*(h-1), Q(1, 2), Q(87, 100))
        degree = Q(4*h, 2**h)
        w = (3-Y)/8 + Y/2
        require((Q(h+1, h)*w)**h < Q(93, 100)**h * degree, ("cubic", h))

    # d=4, e>=3, h>=2. The unfiltered fibre bound uses a_h * a_(h-1).
    t = (4-Y)/(3*Y)
    require(t >= Q(1, 3), "monotone weights in quartic")
    for h in (2, 3, 4):
        require(a(h)*a(h-1) <= a(4)*a(3), ("quartic ratio", h))
    require(a(4)*a(3)*(Y/HIGHER)**4*t < 3**2, "quartic base")

    # a_j <= sum(1/k!) <= 5/2 + (1/6)/(1-1/4) for all j >= 1.
    upper = Q(11, 4)
    require(Q(5, 2) + Q(1, 6)/(1-Q(1, 4)) < upper, "exponential bound")
    for d, e, cap in ((5, 3, HIGHER), (9, 2, REST)):
        t = (d-Y)/(e*Y)
        require(t >= Q(1, e) and Y > cap, ("weights", d, e))
        require(upper**2*(Y/cap)**d*t < e**(d-2), ("base", d, e))
        ratio = (Y/cap)*(d+1-Y)/(e*(d-Y))
        require(ratio < 1, ("successive ratio", d, e))


if __name__ == "__main__":
    uniform_bounds()
    print("Induction bounds and the proportion 1/10 passed.")
    print("Exact square thresholds passed for", small_squares(), "cases in degrees 3 to 8.")
