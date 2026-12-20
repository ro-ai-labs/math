"""Exact periodic and signed-dilation orbit counts for the cubic of discriminant -23.

Run python3 -IBO formula_orbit.py [period ...]. Counts need neither an ideal
factorization nor a cyclic quotient. The cyclic chart used by orbit45.orbits
is available only when the quotient has one nontrivial Smith invariant.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod

I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
X = ((0, 0, 1), (1, 0, 1), (0, 1, 0))  # beta^3 = beta+1
UNIT_POWER = 9  # lambda = beta^(-UNIT_POWER)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def mv(a, v):
    return tuple(dot(row, v) for row in a)


def mm(a, b):
    return tuple(tuple(dot(row, col) for col in zip(*b)) for row in a)


def add(a, b, k=1):
    return tuple(tuple(x+k*y for x, y in zip(r, s)) for r, s in zip(a, b))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z-c*y, c*x-a*z, a*y-b*x


def det(a):
    return dot(a[0], cross(a[1], a[2]))


def adj(a):
    x, y, z = a
    return tuple(zip(cross(y, z), cross(z, x), cross(x, y)))


def power(a, n):
    if n < 0:
        require(det(a) == 1, "negative power needs determinant one")
        a, n = adj(a), -n
    v = I
    while n:
        if n & 1:
            v = mm(v, a)
        n //= 2
        if n:
            a = mm(a, a)
    return v


def change_basis(a, c):
    z, d = mm(adj(c), mm(a, c)), det(c)
    require(d and all(t % d == 0 for row in z for t in row), "integral basis change")
    return tuple(tuple(t//d for t in row) for row in z)


# Columns Q, QT, QS in the power basis, with T=(lambda-1)/Q, S=T/lambda.
lam0 = power(X, -UNIT_POWER)
Q = abs(det(add(lam0, I, -1)))
C = tuple(zip(tuple(Q*x for x in I[0]),
              mv(add(lam0, I, -1), I[0]), mv(add(I, adj(lam0), -1), I[0])))
BETA, L = change_basis(X, C), change_basis(lam0, C)
G = tuple(tuple(-x for x in row) for row in BETA)
RESIDUE = BETA[0][0] % Q
require(det(C) == Q and power(BETA, -UNIT_POWER) == L, "period basis")
require(all(BETA[i][0] % Q == 0 for i in (1, 2)), "action on the line of 1")
require(Q-1 == 2*UNIT_POWER and pow(RESIDUE, UNIT_POWER, Q) == 1
        and len({pow(-RESIDUE, k, Q) for k in range(Q-1)}) == Q-1, "signed labels")


@lru_cache(None)
def period_matrix(n):
    """I + L + ... + L^(n-1), by doubling."""
    if n < 1:
        raise ValueError("the period must be positive")
    if n == 1:
        return I
    h = n//2
    z = mm(period_matrix(h), add(I, power(L, h)))
    return add(mm(L, z), I) if n % 2 else z


def index(*matrices):
    """Order of the common kernel on (Q/Z)^3, from maximal minors."""
    rows = tuple(row for mat in matrices for row in mat if any(row))
    g = 0
    for triple in combinations(rows, 3):
        g = gcd(g, det(triple))
        if g == 1:
            break
    require(g > 0, "finite simultaneous kernel")
    return g


def smith(n):
    """Invariant factors of the additive quotient, via determinantal divisors."""
    a = period_matrix(n)
    d1 = gcd(*(x for row in a for x in row))
    d2 = gcd(*(x for row in adj(a) for x in row))
    return d1, d2//d1, abs(det(a))//d2


def divisors(n):
    return sorted({q for i in range(1, isqrt(n)+1) if n % i == 0 for q in (i, n//i)})


def exact_div(x, d):
    q, r = divmod(x, d)
    require(not r and q >= 0, ("nonnegative integer expected", x, d))
    return q


@lru_cache(None)
def counts(n):
    """Return pairs (lambda-period, row count), then ((period, size), block count)."""
    a = period_matrix(n)
    ds, es = divisors(n), divisors(Q-1)
    gs = {e: power(G, e) for e in es}
    cycles, blocks = {}, {}
    for d in ds:
        first = add(power(L, d), I, -1)
        fixed = index(a, first)
        require(fixed == abs(det(period_matrix(d)))*gcd(n//d, Q), "fixed-point identity")
        short = sum(h*c for h, c in cycles.items() if d % h == 0)
        cycles[d] = exact_div(fixed-1-short, d)
        for e in es:
            # Each eligible cycle of length h dividing d contributes h*(d/h) pairs.
            lhs, shift = 0, I
            for _ in range(d):
                lhs += index(a, first, add(gs[e], shift, -1))-1
                shift = mm(shift, L)
            fixed_rows = exact_div(lhs, d)
            # Divisor inversion on the two periods, in increasing order.
            prior = sum(b*c for (h, b), c in blocks.items() if d % h == e % b == 0)
            count = exact_div(fixed_rows-prior, e)
            if count:
                blocks[d, e] = count
        require(sum(b*c for (h, b), c in blocks.items() if h == d) == cycles[d],
                ("cycles partitioned by blocks", d))
    require(1+sum(h*c for h, c in cycles.items()) == abs(det(a)), "point count")
    return tuple((d, c) for d, c in cycles.items() if c), tuple(blocks.items())


def period_counts(n):
    return dict(counts(n)[0])


def block_counts(n):
    return dict(counts(n)[1])


def cyclic_parameters(n):
    """Legacy order (norm, numerator of T/C_n, beta, lambda, nonzero cycles)."""
    a = period_matrix(n)
    N = det(a)
    w = mv(adj(a), I[1])
    require(N > 0 and mv(a, w) == (0, N, 0), "adjugate identity")
    if gcd(*w, N) != 1:
        raise ValueError(f"period {n} has noncyclic quotient {smith(n)}. Use block_counts.")
    # Find a linear form sending w to 1 modulo N, even if none of
    # its individual coordinates is a unit.
    div, coeff = N, []
    for t in w:
        g = gcd(div, t)
        b = pow(t//g, -1, div//g)
        coeff = [c*((g-b*t)//div) for c in coeff] + [b]
        div = g
    require(dot(coeff, w) % N == 1 % N, "cyclic generator")

    def multiplier(m):
        v = mv(m, w)
        b = dot(coeff, v) % N
        require(all((x-b*y) % N == 0 for x, y in zip(v, w)), "scalar action")
        return b

    beta, lam = multiplier(BETA), multiplier(L)
    require(pow(beta, -UNIT_POWER, N) == lam and pow(lam, n, N) == 1 % N, "periods")
    return N, w, beta, lam, sum(period_counts(n).values())


class _Parameters(dict):
    def __missing__(self, n):
        self[n] = cyclic_parameters(n)
        return self[n]


# Preserve the public keys, tuple layout and representative order.
PARAMS = _Parameters((n, cyclic_parameters(n)) for n in range(3, 7))


def orbits(n):
    """Analytic cyclic chart, enumerating least positive representatives as before."""
    if n % Q == 0:
        raise ValueError("the strip chart requires a period prime to the label prime")
    N, w, beta, lam, num = PARAMS[n]
    # The current open-strip evaluation does not cover points on walls.
    require(all(gcd(t, N) == 1 for t in w[1:]), "cyclic chart has strip walls")
    points = [tuple(k*a % N for a in w) for k in range(N)]
    ids, reps, old, lengths = {0: -1}, [], set(), []
    observed = Counter()
    for k in range(1, N):
        if k not in ids:
            row = len(reps)
            reps.append(k)
            orb = {k*pow(lam, i, N) % N for i in range(n)}
            lengths.append(len(orb))
            observed[len(orb)] += 1
            if len(orb) != n:
                old.add(row)
            for h in orb:
                ids[h] = row
    require(len(reps) == num and dict(observed) == period_counts(n), "cycle counts")
    shifts = {sign*pow(RESIDUE, j, Q) % Q: (sign, sign*pow(beta, -j, N))
              for sign in (-1, 1) for j in range(UNIT_POWER)}
    require(len(shifts) == Q-1, "quadratic labels")
    indices = []
    visited, groups = set(), Counter()
    for row, k in enumerate(reps):
        idx = [0]*Q
        for t, (sign, scale) in shifts.items():
            idx[t] = sign*(1+ids[k*scale % N])
        indices.append(idx)
        if row not in visited:
            group = {abs(x)-1 for x in idx[1:]}
            require(row in group and group.isdisjoint(visited), "block partition")
            visited.update(group)
            groups[lengths[row], len(group)] += 1
    require(dict(groups) == block_counts(n), "signed dilation counts")
    return points, ids, reps, indices, old


def wall_counts(n):
    """Count nonzero points on either strip wall, and affected cycles by period."""
    a = period_matrix(n)
    t, s = (I[1],), (I[2],)
    first, second, both = index(a, t), index(a, s), index(a, t, s)
    if n % Q:
        p, q, _ = smith(n)
        require(first == second == p*q and both == p, "strip wall sizes")
    # Inclusion-exclusion over the translates of the T wall. The S wall
    # is already one of them. Use this exponential test only for small n.
    touched = {}
    for d in divisors(n):
        fixed = add(power(L, d), I, -1)
        w, overlays = I, []
        for _ in range(d):
            overlays.append(w[1])
            w = mm(w, L)
        points = 0
        for mask in range(1, 1 << d):
            extra = tuple(row for j, row in enumerate(overlays) if (mask >> j) & 1)
            points += (-1)**(1+len(extra))*(index(a, fixed, extra)-1)
        points -= sum(h*c for h, c in touched.items() if d % h == 0)
        if points:
            touched[d] = exact_div(points, d)
            require(touched[d] <= period_counts(n)[d], "affected cycles")
    return first+second-both-1, touched


if __name__ == "__main__":
    import sys
    for n in map(int, sys.argv[1:] or (3, 4, 5, 6, 7, 8, 14, 19)):
        factors = smith(n)
        print("period", n, "order", prod(factors), "Smith", factors,
              "orbits", period_counts(n), "blocks", block_counts(n))
        if factors[1] == 1:
            print("  parameters", PARAMS[n])
        if n in range(3, 7):
            orbits(n)
            print("  cyclic enumeration agrees")
        if n <= 8:
            print("  wall points and affected cycles", wall_counts(n))
