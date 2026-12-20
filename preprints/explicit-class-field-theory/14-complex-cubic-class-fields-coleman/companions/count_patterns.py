"""Count disjoint balanced multisets and their signed dilation orbits.

Only Python's standard library is needed. Example commands
    python3 count_patterns.py --prime 19 --mass 6 --period 6 7 8
    python3 count_patterns.py --prime 23 --mass 8 --fixed
    python3 count_patterns.py --obstruction

The two counts are valid for any odd prime p and any nonnegative mass.
The interpretation as affine orbits needs p not dividing the positive
mass. Period profiles concern the cubic beta^3=beta+1 and p=19 only.
No matrix ranks are inferred.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from math import comb, gcd, isqrt


def exact(a, b):
    q, remainder = divmod(a, b)
    if remainder:
        raise ArithmeticError(f"nonintegral quotient {a}/{b}")
    return q


def divisors(n):
    low = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return low + [n // d for d in reversed(low) if d * d != n]


def phi(n):
    result, d = n, 2
    while d * d <= n:
        if n % d == 0:
            result -= result // d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result -= result // n
    return result


def multisets(n, j):
    return comb(n + j - 1, j)


def legendre(a, p):
    s = pow(a, (p - 1) // 2, p)
    return -1 if s == p - 1 else s


def complete(p, maximum, spectrum):
    """Pairs (a,b) encoding (a+b*G)/2 for a quadratic Gauss sum G."""
    sign = legendre(-1, p)
    powers = [(0, 0)]
    for i in range(1, maximum + 1):
        m, c = p * int(i % p == 0), legendre(i, p)
        powers.append({"squares": (2*m, 2*c), "Q": (m-1, c),
                       "Q0": (m+1, c)}[spectrum])
    values = [(2, 0)]
    for j in range(1, maximum + 1):
        a = b = 0
        for i in range(1, j + 1):
            u, v = powers[i]
            x, y = values[j-i]
            a += u*x + sign*p*v*y
            b += u*y + v*x
        values.append((exact(a, 2*j), exact(b, 2*j)))
    return values


def exclude(n, k, step, counts):
    """Coefficient of z^k after multiplication by (1-z^step)^n."""
    return sum((-1)**i * comb(n, i) * counts[k-step*i]
               for i in range(min(n, k // step) + 1))


def centered_counts(p, maximum):
    """Identity fixed counts, with a separate endpoint correction for p|r."""
    common, zero, result = [], [], []
    for j, (a, b) in enumerate(complete(p, maximum, "squares")):
        m, delta = multisets(p, j), int(j % p == 0)
        t = p*(p-1)*(a*a + p*b*b)
        common.append(exact(4*(m*m+(p-1)*delta)+t, 4*p*p))
        zero.append(exact(4*(m+(p-1)*delta)**2 + (1+(p-1)*delta)*t, 4*p**3))
        middle = sum((-1)**i * comb(p, i) * common[j-i]
                     for i in range(1, min(p-1, j)+1))
        result.append(zero[j] - (zero[j-p] if j >= p else 0) + exact(middle, p))
    return result


def fixed_counts(p, maximum, h):
    """Counts for one multiplier of order h dividing p-1."""
    if h == 1:
        return centered_counts(p, maximum)
    n = (p-1)//h
    positive = n % 2 == 0
    stride = h if positive else h//2
    top = maximum//stride
    if positive:
        # The zero label is one more bin. A unit here consumes h copies.
        step, bins = 1, n+1
        if h == 2:
            raw = [exact(4*multisets(bins, j)**2 + (p-1)*(a*a+p*b*b), 4*p)
                   for j, (a, b) in enumerate(complete(p, top, "Q0"))]
        else:
            raw = [multisets(bins, j)**2 for j in range(top+1)]
    else:
        # Two opposite choices per nonzero orbit. Forbid using both.
        step, bins = 2, n
        if h == 2:
            raw = [exact(multisets(p-1, j) +
                         (p-1)*(int(j % p == 0)-int((j-1) % p == 0)), p)
                   for j in range(top+1)]
        elif h == 4:
            raw = [exact(2*multisets(2*n, j)+(p-1)*a, 2*p)
                   for j, (a, _) in enumerate(complete(p, top, "Q"))]
        else:
            raw = [multisets(2*n, j) for j in range(top+1)]
    values = [0] * (maximum+1)
    for k in range(top+1):
        values[stride*k] = exclude(bins, k, step, raw)
    return values


@dataclass
class PatternCounts:
    centered: list
    signed: list
    fixed: dict


def count_patterns(p, maximum):
    """Arrays indexed by mass, including a single empty table at mass zero."""
    if p < 3 or p % 2 == 0 or any(p % d == 0 for d in range(3, isqrt(p)+1, 2)):
        raise ValueError("p must be an odd prime")
    if maximum < 0:
        raise ValueError("maximum must be nonnegative")
    fixed = {h: fixed_counts(p, maximum, h) for h in divisors(p-1)}
    weights = {h: phi(h) for h in fixed}
    signed = [exact(sum(weights[h]*tab[r] for h, tab in fixed.items()), p-1)
              for r in range(maximum+1)]
    if min(signed) < 0 or any(min(tab) < 0 for tab in fixed.values()):
        raise ArithmeticError("negative count")
    return PatternCounts(fixed[1], signed, fixed)


def period_profile(n):
    """H-block counts by size for exact lambda-period n at p=19, 19 not dividing n."""
    if n < 1 or n % 19 == 0:
        raise ValueError("period must be positive and prime to 19")
    forward, backward = [3, 0, 2], [3, -1, 1]
    for i in range(3, 9*n+1):
        forward.append(forward[i-2] + forward[i-3])
        backward.append(backward[i-3] - backward[i-1])

    def minus(t):
        return abs(forward[t] - backward[t])

    def plus(t):
        return abs(2 + forward[t] + backward[t])

    primitive, reflected, blocks = {}, {}, {}
    for t in divisors(9*n):
        fixed = exact(minus(t), minus(gcd(t, 9)))
        primitive[t] = fixed - 1 - sum(v for d, v in primitive.items() if t % d == 0)
        if t % 2:
            reflected[t] = 7 if t == 7 else 0  # beta has order 7 on nonzero O_K/2.
        else:
            reflected[t] = plus(t//2) - 1 - sum(
                v for d, v in reflected.items()
                if t % d == 0 and (d % 2 or (t//d) % 2))
        if not 0 <= reflected[t] <= primitive[t]:
            raise ArithmeticError("inconsistent reflected count")
        if t // gcd(t, 9) != n:
            continue
        for length, labels in ((t, reflected[t]), (2*t, primitive[t]-reflected[t])):
            if labels:
                size = exact(length, n)
                blocks[size] = blocks.get(size, 0) + exact(labels, length)
    return dict(sorted(blocks.items()))


def completion_window(blocks):
    """Necessary range for m when the two multiplier argument is used."""
    d = sum(blocks.values())
    e = sum(count for size, count in blocks.items() if size % 2 == 0)
    return d + e - min(d//3, e//2), d + e


def support_bound(p, top):
    """Count even unequal masses by choosing disjoint nonempty supports."""
    return sum(comb(p, i)*comb(p-i, j)*comb(top, i)*comb(top, j)
               for i in range(1, p) for j in range(1, p-i+1))


def check_uniform_budget():
    """Check finite inequalities for the fixed cubic and a uniform filter cutoff."""
    p = 19
    counts = count_patterns(p, p-1)
    print("period filter_rows minimum_rows blocks")
    for n in range(10, p+2):
        if n % p == 0:
            continue
        rows = sum(counts.centered[1:n-1])
        blocks = period_profile(n)
        lower, _ = completion_window(blocks)
        d = sum(blocks.values())
        print(n, rows, lower, d)
        if rows >= (lower if n == 10 else d):
            raise ArithmeticError("finite obstruction failed")
    n = p+2
    ceiling = support_bound(p, p)
    if 2*p*(p-1)*n*ceiling >= 12**n:
        raise ArithmeticError("base inequality failed")
    print("support bound at n =", n, "is", ceiling, "< 12^n/(684 n)")


def check_interpolation_budget():
    """Test both sides of the mass split in the affine interpolation criterion."""
    p = 19
    counts = count_patterns(p, p-1)
    for n in range(11, p+3):
        if n == p:
            continue
        d = sum(period_profile(n).values())
        if n <= 12:
            upper = max(sum(counts.signed[:n+1]), sum(counts.centered[1:n-1]))
        elif n < p:
            upper = 1+sum(counts.centered[1:n])
        else:
            upper = 1+support_bound(p, n-1)
        if upper >= d:
            raise ArithmeticError(("interpolation bound", n, upper, d))
    n = p+3
    if 2*p*(p-1)*n*(1+support_bound(p, n-1)) >= 12**n:
        raise ArithmeticError("interpolation induction base")
    print("PASS interpolation obstruction through the induction base at", n)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, default=19)
    parser.add_argument("--mass", type=int, default=6)
    parser.add_argument("--fixed", action="store_true", help="show fixed counts by order")
    parser.add_argument("--period", type=int, nargs="+", default=[])
    parser.add_argument("--obstruction", action="store_true",
                        help="also check the p=19 uniform filter budget")
    options = parser.parse_args()
    p, top = options.prime, options.mass
    if (options.period or options.obstruction) and p != 19:
        parser.error("--period and --obstruction use the period-six paper's fixed cubic with p=19")
    result = count_patterns(p, top)
    print("mass centered signed cumulative_nonempty_centered cumulative_signed_with_constant")
    a, b = 0, 0
    for r, (u, v) in enumerate(zip(result.centered, result.signed)):
        a += u if r else 0
        b += v
        print(r, u, v, a, b)
    if top >= p:
        print("Signed centered counts need not count affine orbits at positive multiples of p.")
    if options.fixed:
        print("order sign counts_by_mass")
        for h, tab in result.fixed.items():
            print(h, "+" if (p-1)//h % 2 == 0 else "-", *tab)
    for n in options.period:
        blocks = period_profile(n)
        print(f"period {n}   blocks by size {blocks}   d={sum(blocks.values())}"
              f"   necessary m interval {completion_window(blocks)}")
    if options.obstruction:
        check_uniform_budget()
        check_interpolation_budget()


if __name__ == "__main__":
    main()
