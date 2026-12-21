"""Exact finite calculations for binary forms through degree nine.

No floating-point interpolation. The point count, local geometry, projection
degrees and the analytic tail argument are mathematical inputs.
"""

from math import comb, isqrt

GRID = 40
PREC = 10**6


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def close(seed):
    """Least integral lower tuple obtained by iterating adjacent inequalities."""
    v = list(seed)
    left = next(i for i, t in enumerate(v) if t)
    right = len(v) - 1 - next(i for i, t in enumerate(reversed(v)) if t)
    for i in range(left, right + 1):
        v[i] = max(v[i], 1)
    while True:
        before = v.copy()
        for i in range(left + 1, right):
            v[i] = max(v[i], 1 + isqrt(v[i-1]*v[i+1] - 1))
        if v == before:
            return tuple(v)


def top(d):
    return tuple([0] + [comb(d-2, j-1)*2**(d-1-j) for j in range(1, d)] + [0])


def lower_tuple(h, *constraints):
    seed = [0]*(h+1)
    for j, lower in constraints:
        seed[j] = max(seed[j], lower)
    return close(seed)


def septic(h, *, minimal=False):
    """All lower tuples, ordered by increasing first hyperplane exponent."""
    if h == 7:
        return [top(7)]
    if h == 1:
        return [(3, 1), (2, 2), (0, 32)]
    base = 2 if minimal else 3
    k = max(base, 2**(h-1))
    output = []

    def case(*constraints):
        output.append(lower_tuple(h, *constraints))

    case((0, k), (h, 2))
    case((0, k), (h, 1), (h-1, 10))
    for degree, mixed in [(1, 8), (6, 4)]:
        case((0, k), (h-1, degree), (h-2, mixed))
    if h < 6:
        case((1, 32), (h-1, 1))
    else:
        case((1, 32), (2, 80), (5, 1))
        case((1, 64), (5, 1))
    return output


def octic(h):
    """Bounds for transitive octic groups containing a seven-cycle."""
    if h == 8:
        return [top(8)]
    if h == 1:
        return [(3, 1), (2, 3), (0, 64)]

    finite = [(1, 12), (6 if h <= 5 else 7, 1)]
    if h <= 3:
        finite.append((3, 8))
    ruled = [(3, 36), (7, 12 if h == 2 else 28)]

    base = (0, 2**(h-1))
    output = [lower_tuple(h, start, (h, e), (h-1, r))
              for start in (base, (1, 64)) for e, r in finite]
    output.extend(lower_tuple(h, base, (h-1, e), (h-2, r)) for e, r in ruled)
    output.append(tuple(comb(6, i)*2**i for i in reversed(range(h))) + (0,))
    return output


def general_octic(h):
    """Transitive octics after removing the two finite families of covers."""
    if h == 8:
        return [top(8)]
    if h == 1:
        return [(4, 1), (2, 3), (0, 64)]

    base = (0, 2**(h-1))
    if h == 2:
        output = [(12, 1, 0)]
        finite = [(1, 8, 0), (2, 6, 0), (4, 1, 0)]
    else:
        ruled = [(1, 12, 20)] if h <= 4 else [(1, 12, 60), (2, 24, 20)]
        output = [lower_tuple(h, base, (h-1, f), (h-2, g), (h-3, k))
                  for f, g, k in ruled]
        if h == 3:
            finite = [(1, 8, 0), (2, 7, 0), (2, 6, 8), (4, 1, 0)]
        else:
            finite = [(1, 12, 0), (2, 9 if h == 4 else 11, 0), (7, 1, 0),
                      (2, 2*(h-1), 2*(h-1)*(h-2))]
    output.extend(lower_tuple(h, start, (h, e), (h-1, f), (h-2, g))
                  for start in (base, (1, 64)) for e, f, g in finite)
    return output


def nonic(h):
    """Bounds after removing the simply branched sextic covers."""
    if h == 9:
        return [top(9)]
    if h == 8:
        return [top(9)[:-1], top(9)[1:]]
    if h == 1:
        return [(5, 1), (2, 4), (0, 128)]
    s = h-1
    proj = top(h+1)
    if h == 2:
        output = [(14, 1, 0)]
    else:
        output = []
        for linear in (True, False):
            c = 8-h if linear else 1
            row = [0]*(h+1)
            row[s] = 1 if linear else 2
            row[s-1] = 14 if linear else (20 if h < 5 else 26)
            for j in range(2, s+1):
                row[s-j] = 2**j * max(8-j, comb(s, j)+c*comb(s-1, j-1))
            if linear and h == 3:
                row[0] = 52
            output.append(close(row))
    output.append(tuple((1 << (8-h))*x for x in proj[:-1]))
    both = [(i, proj[i]+proj[i+1]) for i in range(h+1)]
    for e, f in [(1, 10), (2, 8), (4, 1)]:
        extra = 12 if h == 3 and e == 2 else 0
        output.append(lower_tuple(h, *both, (h, e), (s, f), (1, extra)))
    if h == 3:
        output.append(lower_tuple(h, *both, (h, 3), (s, 8)))
    return output


def weighted_degree(row, j, grid):
    """Numerator over grid^h of the intersection number."""
    h = len(row) - 1
    return sum(comb(h, i)*b*j**i*(grid-j)**(h-i) for i, b in enumerate(row))


def sextic():
    delta = (0, 1000, 1061, 840, 750, 720, 720)
    for h in range(1, 6):
        require((h*delta[h])**h * max(2, 2**(h-1)) >= (1000*(h+1))**h,
                "sextic generically finite projection")
    # For h = 4,5 only a linear second image gives the extra bound on b2.
    cases = [((0, 16) + (0,)*(h-1), 1, 2) for h in range(1, 4)]
    cases += [((0, 32, 0, 0, 0), 1, 2),
              ((0, 16, 32, 0, 0), 1, 2),
              ((0, 32, 0, 0, 0, 0), 1, 5),
              ((0, 16, 32, 0, 0, 0), 2, 5),
              (top(6), 1, 2)]
    for row, j, grid in cases:
        h = len(row) - 1
        require((h*delta[h])**h * weighted_degree(row, j, grid)
                >= (1000*grid*(h+1))**h, "sextic mixed degree")
    total = sum(max(delta[h:]) for h in range(1, 7))
    require(total == 5152, "sextic cumulative exponent")
    print("Sextic exponent", total, "/ 1000")


def multiplier(h, degree):
    # The least integer k >= PREC*(1+1/h)/D^(1/h), D=degree/GRID^h.
    target = (PREC*(h+1)*GRID)**h
    lo, hi = 0, PREC*2*GRID
    while lo + 1 < hi:
        mid = (lo + hi)//2
        if degree*(h*mid)**h >= target:
            hi = mid
        else:
            lo = mid
    require(degree*(h*(hi-1))**h < target <= degree*(h*hi)**h, "rounding")
    return hi


def _certificate(d, mesh, row_fn):
    data = []
    for h in range(d, 0, -1):
        current = []
        for row in row_fn(h):
            options = []
            for j in range(GRID + 1):
                degree = weighted_degree(row, j, GRID)
                if degree:
                    options.append((j, GRID-j, multiplier(h, degree)))
            require(options, "missing weights")
            current.append(options)
        data.append(current)
    den = mesh*GRID*PREC
    worst = (0, 0, [])
    start = mesh*1999//1000
    for i in range(start, d*mesh//2):
        a, b = i+1, d*mesh-2*i
        costs = []
        last = 0
        for rows in data:
            delta = max(min((a*j + b*k)*u for j, k, u in opts) for opts in rows)
            last = max(last, delta)
            costs.append(last)
        worst = max(worst, (sum(costs), i, costs))
    value, i, costs = worst
    print("Degree", d, "largest numerator", value, "over", den, "at", i, "/", mesh)
    print("Cumulative costs in descending dimension", costs)
    return value, den


def certificate(mesh=1000, minimal=False):
    return _certificate(7, mesh, lambda h: septic(h, minimal=minimal))


def octic_certificate(mesh=1000):
    return _certificate(8, mesh, octic)


if __name__ == "__main__":
    sextic()
    value, den = certificate()
    require(value == 558897104814 and 100*value < 1398*den, "septic exponent")
    # Independently test the margin without the improved b0 for surfaces.
    value, den = certificate(10000, minimal=True)
    require(value == 5597809249968 and 1000*value < 13995*den, "coarser degrees")
    value, den = octic_certificate()
    require(value == 638697297952 and 100*value < 1598*den, "seven-cycle exponent")
    print("All irreducible octics")
    value, den = _certificate(8, 1000, general_octic)
    require(value == 637647598092 and 100*value < 1595*den, "general octic exponent")
    require(sum(len(nonic(h)) for h in range(1, 10)) == 42, "nonic tuple count")
    value, den = _certificate(9, 1000, nonic)
    require(value == 718277826344 and 100*value < 1796*den, "nonic exponent")
