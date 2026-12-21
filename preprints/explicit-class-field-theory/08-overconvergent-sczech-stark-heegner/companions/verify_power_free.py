"""Integer certificates for the balanced degree criterion in power_free_values.tex.

Run with python3 -IBO verify_power_free.py. No external packages or floating
point are used. The multidegree inequalities are inputs from the manuscript.
"""

from functools import lru_cache
from math import comb

SCALE = 10**10
# k, last binary degree, last univariate degree (None means no claim).
TABLE = (
    (2, 5, None), (3, 10, None), (4, 16, 6), (5, 22, 9),
    (6, 28, 12), (7, 34, 16), (8, 41, 19), (9, 48, 22),
    (10, 55, 25), (11, 62, 28), (12, 69, 32), (13, 76, 35),
    (14, 83, 38), (15, 90, 42), (16, 97, 45), (17, 105, 48),
    (18, 112, 52), (19, 119, 55), (20, 127, 59),
)


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


@lru_cache(maxsize=None)
def coefficients(h):
    """The finite-first and unrefined ruled sums agree after rescaling."""
    finite = sum(comb(h, i) * comb(h - 1, i - 1) for i in range(1, h + 1))
    ruled = sum(comb(h, i) * comb(h - 1, i) for i in range(h))
    ambient = sum(comb(h, i) * comb(h - 2, i - 1) for i in range(1, h))
    require(finite == ruled == comb(2 * h - 1, h), ("proper", h))
    require(ambient == comb(2 * h - 2, h - 1), ("ambient", h))
    return finite, ambient


@lru_cache(maxsize=None)
def ruled_sum(d, h):
    # j reciprocal hyperplanes on a section of the first image.
    return h + sum(comb(h, j + 1) * max(comb(h - 1, j), d - 1 - j)
                   for j in range(1, h))


def degree(d, k, h):
    if h == 1:
        return 2 * k
    finite, ambient = coefficients(h)
    if h == d:
        return k**(d - 1) * ambient
    return k**(h - 1) * min(k * finite, ruled_sum(d, h))


@lru_cache(maxsize=None)
def enclose(D, h, r):
    """Find the smallest integer a with (a / SCALE)^h >= delta_h^h."""
    rhs = ((h + r - 1) * SCALE)**h
    lhs = D * h**h
    lo, hi = 0, 2 * SCALE
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if lhs * mid**h >= rhs:
            hi = mid
        else:
            lo = mid
    require(lhs * lo**h < rhs <= lhs * hi**h, ("root bracket", D, h, r))
    return hi


def upper(d, k, r):
    """Enclose the sum of suffix maxima with error less than d/SCALE."""
    require(d >= 5 and k >= 2 and r in (1, 2), ("domain", d, k, r))
    total = peak = 0
    for h in range(d, 0, -1):
        peak = max(peak, enclose(degree(d, k, h), h, r))
        total += peak
    return total


def decimal(n):
    return f"{n // SCALE}.{n % SCALE:010d}"


def uniform_test():
    """Check all small degrees of the explicit logarithmic threshold."""
    for r in (1, 2):
        worst = (0, 0)
        for d in range(5, 512):
            # log d >= floor(log_2 d) log 2 + 2(t+t^3/3), t=(d-2^m)/(d+2^m).
            m = d.bit_length() - 1
            q = 1 << m
            low = 693 * m + (2000 * (d - q)) // (d + q)
            low += (2000 * (d - q)**3) // (3 * (d + q)**3)
            numerator = 4_000_000 * (d + 6) + 5 * low * low
            den = 16_000_000 * r
            k = (numerator + den - 1) // den
            peak = total = 0
            for h in range(d, 0, -1):
                if h <= 32:
                    u = 4 * k * enclose(degree(d, k, h), h, r)
                else:
                    # 4k delta_h <= exp((log(4k sqrt(h)) + r-1
                    #                        + [h=d] log 2) / h).
                    v = (4 * k)**2 * h * (4 if h == d else 1)
                    a = 7 * (v - 1).bit_length() + 20 * (r - 1)
                    b = 20 * h
                    require(2 * a <= b, ("exponential", d, k, h))
                    # log 2 < 7/10, exp(x) <= 1 + x + 2x^2/3 for 0 <= x <= 1/2.
                    numer = SCALE * (3 * b * b + 3 * a * b + 2 * a * a)
                    u = (numer + 3 * b * b - 1) // (3 * b * b)
                peak = max(peak, u)
                total += peak
            require(total < 4 * k * r * SCALE, ("uniform", r, d, k, total))
            worst = max(worst, ((total + 4 * k - 1) // (4 * k), d))
        print(f"Uniform r={r}, degrees 5..511: sum <= {decimal(worst[0])}, "
              f"largest bound at d={worst[1]}")


def main():
    uniform_test()
    count = 0
    for k, binary, univariate in TABLE:
        for r, last in [(2, binary), (1, univariate)]:
            if last is None:
                continue
            worst = 0
            # No monotonicity assumption in d.
            for d in range(5, last + 1):
                value = upper(d, k, r)
                require(value < r * SCALE, ("target", d, k, r, value))
                worst = max(worst, value)
                count += 1
            nxt = last + 1
            require(upper(nxt, k, r) - nxt >= r * SCALE,
                    ("next degree not separated", nxt, k, r))
            print(f"k={k:2}  r={r}  5 <= d <= {last:3}  sum <= {decimal(worst)}")
    print(f"Checked {count} cases and the next degree for every listed range.")
    print("Binary d=50, k=12:", decimal(upper(50, 12, 2)))


if __name__ == "__main__":
    main()
