"""Finite examples for Projective Eisenstein distributions at several primes.

Run with python3 -IBO verify_adelic_transfer.py. Uses only integer and rational
arithmetic. The cohomological descent and the Haar lemma require separate proofs.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd, prod


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def valuation(x, p):
    if not x:
        raise ValueError("use only nonzero coordinates")
    a, d = x.numerator, x.denominator
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    while d % p == 0:
        d //= p
        e -= 1
    return e


def normalize(vector, p):
    k = min(valuation(x, p) for x in vector if x)
    return k, tuple(Fraction(x) / Fraction(p) ** k for x in vector)


def diagonal(vector, p):
    n = len(vector)
    return (p ** (n - 1) * vector[0],) + tuple(Fraction(x, p) for x in vector[1:])


def chart(v, p, m):
    unit = next(a for a in v if a % p)
    inverse = pow(unit, -1, m)
    return tuple(x * inverse % m for x in v)


def check_shell(n, p, j):
    """Count primitive fibres, then test a representative change and a product."""
    m = p**j
    counts = Counter()

    def left(y):
        return diagonal((y[0], y[1] + y[0]) + y[2:], p)

    for v in product(range(m), repeat=n):
        if not any(x % p for x in v):
            continue
        x = chart(v, p, m)
        counts[x] += 1
        if counts[x] != 1:
            continue
        k, y = normalize(diagonal(x, p), p)
        l, z = normalize(left(y), p)
        direct = left(diagonal(tuple((1 + p) * a for a in x), p))
        r, w = normalize(direct, p)
        check(r == k + l and w == tuple((1 + p) * a for a in z), x, p, k, l)
    phi = (p - 1) * p ** (j - 1)
    check(len(counts) * phi == m**n - (m // p)**n, n, p, m)
    check(set(counts.values()) == {phi}, counts.most_common(2))
    for i in (-2, -1, 0, 1, 2):
        cells = Fraction(phi, m**n) * Fraction(p) ** (-n*i)
        divided = Fraction(p) ** (j - 1 - n*(i+j))
        check(cells == (p-1)*divided, p, j, i)
    return len(counts)


def check_joint(n, primes, depths):
    """Direct CRT enumeration in the integer box, grouped by local line tuples."""
    m = prod(p**j for p, j in zip(primes, depths))
    counts = Counter()
    for x in product(range(m), repeat=n):
        if gcd(m, *x) == 1:
            line = tuple(chart(x, p, p**j) for p, j in zip(primes, depths))
            counts[line] += 1
    phi = sum(gcd(a, m) == 1 for a in range(m))
    check(set(counts.values()) == {phi}, n, primes, depths)
    check(len(counts) == prod((p**n-1)//(p-1)*p**((j-1)*(n-1))
                              for p, j in zip(primes, depths)), len(counts))
    if max(depths) > 1:
        reduced = Counter()
        for line, count in counts.items():
            parent = tuple(tuple(a % p for a in x) for x, p in zip(line, primes))
            reduced[parent] += count
        check(set(reduced.values()) == {prod(p-1 for p in primes) *
                                        (m//prod(primes))**n}, m)
    return len(counts)


def twist_test(n, conductor, base, order, primes):
    # Character values are exponents of i. The base generates the unit group.
    chi = {pow(base, j, conductor): (4*j//order) % 4 for j in range(conductor-1)}
    check(len(chi) == conductor - 1 and chi[conductor-1] == (2*n) % 4, chi)
    m = prod(primes)
    for p in primes:
        v = (p, 1) + (p,)*(n-2)
        gv = diagonal(v, p)
        k, w = normalize(gv, p)
        check(k == -1 and valuation(w[0], p) == n + 1 and
              all(valuation(a, p) == 1 for a in w[2:]), p, w)
        for q in primes:
            if q != p:
                check(normalize(gv, q)[0] == 0, q)
        # Compare the period at the refined cylinder with conjugation by g.
        exponent = (chi[m*p**n % conductor] - chi[m % conductor]) % 4
        possible = [a for a in range(4)
                    if ((n-1)*chi[p % conductor] - a*k) % 4 == exponent]
        check(possible == [chi[p % conductor]], p, possible)
        def phi(b):
            return sum(gcd(a, b) == 1 for a in range(b))
        check(p**(n*(n-2))*phi(m*p**n) == p**(n*(n-1))*phi(m), n, m, p)


def bernoulli_period(n, q):
    bernoulli = [Fraction(1)]
    for k in range(1, n+1):
        bernoulli.append(-sum(comb(k+1, j)*bernoulli[j]
                              for j in range(k)) / (k+1))
    total = 0
    for a in range(1, q):
        x = Fraction(a, q)
        b = sum(comb(n, j)*bernoulli[j]*x**(n-j) for j in range(n+1))
        total += b if pow(a, (q-1)//2, q) == 1 else -b
    return q**(n-1)*total/n


def check_poles():
    check(bernoulli_period(3, 11) == 6, "level 11")
    s = bernoulli_period(3, 3)
    check(s == Fraction(2, 9), s)
    check([(s*(p-1)).denominator for p in (2, 7, 19)] == [9, 3, 1], s)
    cases = 0
    for q in (3, 5, 7, 11, 13):
        for n in range(3, 16):
            if (n - (q-1)//2) % 2:
                continue
            value = bernoulli_period(n, q)
            d = 1 + valuation(n, q) if (n+(q-1)//2) % (q-1) == 0 else 0
            check(value and value.denominator == q**d, n, q, value)
            for primes in ((2,), (7,), (19,), (2, 7), (7, 19), (11, 13, 31)):
                if q in primes:
                    continue
                phi = prod(p-1 for p in primes)
                check((value*phi).denominator == q**max(0, d-valuation(phi, q)),
                      n, q, primes)
                cases += 1
    return cases


def dyadic_residues(n, q):
    """Check R_+ and its parity correction on every vector modulo q."""
    order = q//4
    check(order in (1, 2, 4) and (q > 4 or n % 2), n, q)
    # Represent Gaussian integers by pairs, character values by exponents of i.
    units = ((1, 0), (0, 1), (-1, 0), (0, -1))
    chi = {(s * pow(5, j, q)) % q: (4*j//order + (n*2 if s < 0 else 0)) % 4
           for s in (1, -1) for j in range(order)}
    check(len(chi) == q//2, chi)
    half = {}
    for v in product(range(q), repeat=n):
        if v[0] % 4 == 1:
            half[v] = units[chi[v[0]]]
        elif q == 4 and v[0] == 2 and all(a % 2 == 0 for a in v):
            half[v] = (-2**(n-1), 0)
    check(tuple(map(sum, zip(*half.values()))) == (0, 0), n, q, "degree")
    for v in product(range(q), repeat=n):
        neg = tuple(-a % q for a in v)
        x, y = half.get(v, (0, 0)), half.get(neg, (0, 0))
        paired = tuple(a + (-1)**n*b for a, b in zip(x, y))
        check(paired == (units[chi[v[0]]] if v[0] % 2 else (0, 0)), q, v)
    for a in chi:
        sign = 1 if a % 4 == 1 else -1
        # The determinant-one tame action is diag(a,1/a,1,...).
        scale = (a, pow(a, -1, q)) + (1,)*(n-2)
        u, v = units[chi[a]]
        for x, (s, t) in half.items():
            w = tuple(sign*k*z % q for k, z in zip(scale, x))
            expected = (sign**n*(u*s-v*t), sign**n*(u*t+v*s))
            check(half[w] == expected, n, q, x, a)
            if sign == 1:
                check(half[tuple(a*z % q for z in x)] == (u*s-v*t, u*t+v*s),
                      "positive scalar", a)
    return q**n


def span(rows, p, modulus):
    """Row reduction over Z/p^d. A nonunit pivot must divide its entire row."""
    rows = [row for row in rows if any(row)]
    while rows:
        exponent, i, j = min((valuation(x, p), i, j)
                             for i, row in enumerate(rows)
                             for j, x in enumerate(row) if x)
        pivot = rows.pop(i)
        power = p**exponent
        unit = pow(pivot[j] // power, -1, modulus)
        pivot = [(x * unit) % modulus for x in pivot]
        yield j, pivot
        rest = []
        for row in rows:
            factor = row[j] // power
            if factor:
                row = [(x - factor*y) % modulus for x, y in zip(row, pivot)]
            check(row[j] == 0, "pivot", p, modulus, j)
            if any(row):
                rest.append(row)
        rows = rest


def norm_depth(q, r, p, modulus):
    """Find the last I^j containing the norm by iterating actual differences."""
    group = list(product(range(q), repeat=r))
    index = {x: i for i, x in enumerate(group)}
    translations = [[index[x[:j] + ((x[j]+1) % q,) + x[j+1:]] for x in group]
                    for j in range(r)]
    size = len(group)
    basis = [[int(i == j) for j in range(size)] for i in range(size)]
    for depth in range(1, size+2):
        rows = [[(row[k]-x) % modulus for k, x in zip(shift, row)]
                for row in basis for shift in translations]
        basis = []
        target = [1]*size
        for j, pivot in span(rows, p, modulus):
            if target[j] % pivot[j]:
                return depth-1
            factor = target[j] // pivot[j]
            target = [(x-factor*y) % modulus for x, y in zip(target, pivot)]
            basis.append(pivot)
        if any(target):
            return depth-1
    raise ArithmeticError(("norm never left the span", q, r, p, modulus))


def check_norms():
    # The first row is a negative control. Its norm has nonzero augmentation.
    cases = ((3, 1, 3, 9, 0), (3, 2, 3, 9, 4), (3, 3, 3, 27, 6),
             (4, 2, 2, 2, 6), (5, 1, 5, 5, 4), (5, 2, 5, 25, 8),
             (7, 1, 7, 7, 6), (9, 1, 3, 3, 8))
    for q, r, p, modulus, depth in cases:
        actual = norm_depth(q, r, p, modulus)
        check(actual == depth, q, r, p, modulus, depth, actual)
    return len(cases)


def check_labels():
    """Enumerate top-row preimages and check their reduced character weights."""
    count = 0
    for p, f, generator in ((3, 2, 2), (3, 3, 2), (5, 2, 2)):
        q, m = p**f, p**(f-1)
        # Reduce a primitive character by sending its generator value to
        # generator^(-3) in F_p. Its wild part dies in the residue field.
        weights = {pow(generator, j, q): pow(generator, -3*j, p)
                   for j in range(m*(p-1))}
        check(len(weights) == m*(p-1), q)
        lifts = Counter()
        for v in product(range(p), repeat=3):
            if not v[0]:
                continue
            for a in product(range(m), repeat=3):
                w = tuple(x + p*y for x, y in zip(v, a))
                check(weights[w[0]] == pow(v[0], -3, p), w, q)
                lifts[w] += 1
        check(len(lifts) == len(weights)*q*q and set(lifts.values()) == {1}, q)
        count += len(lifts)
    return count


def check_scalars():
    """Rank three, conductor three. Keep the coefficients in Z/9 throughout."""
    for primes, order in (((2,), 9), ((7,), 3), ((19,), 1), ((7, 13), 1)):
        for depth in range(1, 5):
            coefficient = 2
            for p in primes:
                chi = 1 if p % 3 == 1 else -1
                check((chi*p**3-1) % 9 == 0, p)
                cells = (p*p+p+1)*p**(2*(depth-1))
                haar = (p-1)*p**(depth-1)*pow(p, -3*depth, 9) % 9
                check(cells*haar % 9 == (1-pow(p, -3, 9)) % 9, p, depth)
                if chi == 1:
                    check(cells*haar % 9 == 0, "partial mass", p, depth)
                coefficient *= haar
            check(9 // gcd(coefficient, 9) == order, primes, depth)


def check_sign_detection():
    """Read the constant coefficient of the rank-one cocycle in F_2((T))."""
    checks = 0
    for i, j in product(range(2), range(8)):
        for marked in (True, False):
            s = (1 if marked else (-1)**i)*5**j
            m = (s-1)//4 if marked else 0
            # [m]/([s]-1)-1/T = ([m]T-[s]+1)/(T([s]-1)).
            # Expand using positive powers modulo T^4, valid also for s < 0.
            def series(k):
                poly = 1
                for _ in range(k % 4):
                    poly ^= poly << 1
                return poly
            numerator = (series(m) << 1) ^ series(s) ^ 1
            denominator = (series(s) ^ 1) << 1
            check(denominator % 8 == 4 and numerator % 4 == 0, m, s)
            check((numerator >> 2) % 2 == (j % 2 if marked else i), m, s)
            checks += 1
    return checks


def check_comparison():
    """Enumerate the two constraints on periods over finite coefficient rings."""
    count = residues = 0
    for ell, p, bound in ((3, 7, 5), (5, 11, 3), (7, 29, 2), (11, 23, 2)):
        for t in range(1, bound+1):
            n = ell**t
            action = (ell+1)**n-1
            check(valuation(action, ell) == t+1, ell, n)
            check(all(pow(a, n, ell) == a for a in range(ell)), ell, n)
            for a in (1, 2, 3):
                m = p**a
                lines = (m**n-(m//p)**n)//((m//p)*(p-1))
                check(valuation(lines, ell) == t, p, a, n)
                for j in range(1, t+3):
                    modulus = ell**j
                    u, v = action % modulus, lines % modulus
                    space = [z for z in range(modulus)
                             if (z*u) % modulus == (z*v) % modulus == 0]
                    check(space == list(range(0, modulus, ell**max(0, j-t))),
                          ell, n, m, j)
                    if j == t+1:
                        # The Haar coefficient should generate this entire group.
                        scalar = (m//p)*(p-1)*pow(m, -n, modulus) % modulus
                        check({z*scalar % modulus for z in range(modulus)} ==
                              set(space), ell, n, m)
                    count += 1
                    residues += modulus
    # Without the equality hypothesis the scalar can be a proper multiple.
    p, n, modulus = 19, 9, 27
    lines = (p**n-1)//(p-1)
    check(modulus // gcd(modulus, p-1) == 3 and gcd(modulus, lines) == 9,
          "nonsaturated example")
    return count, residues


def main():
    check_scalars()
    comparison, residues = check_comparison()
    dyadic = sum(dyadic_residues(n, q) for n, q in
                 ((3, 4), (5, 4), (3, 8), (4, 8), (3, 16), (4, 16)))
    local = sum(check_shell(n, p, j) for n in (3, 4, 5)
                for p, j in ((2, 1), (2, 2), (3, 1), (3, 2)))
    joint = sum(check_joint(n, primes, depths) for n, primes, depths in (
        (3, (2, 3), (2, 2)), (4, (2, 3), (2, 1)), (5, (2, 3), (1, 1)),
        (3, (3, 5), (1, 1)), (3, (2, 3, 5), (1, 1, 1))))
    for row in ((3, 13, 2, 4, (2, 3, 5)), (3, 11, 2, 2, (2, 3, 5)),
                (4, 5, 2, 2, (2, 3)), (5, 7, 3, 2, (2, 3))):
        twist_test(*row)
    print(f"PASS {local} local and {joint} joint cylinders, "
          f"10 local weight tests, {dyadic} dyadic vectors, "
          f"{check_poles()} cusp denominator examples, 16 scalar tests, "
          f"{check_norms()} norm depths, {check_labels()} lifted labels, "
          f"{check_sign_detection()} dyadic cocycle checks, "
          f"{comparison} comparison tests over {residues} residues")


if __name__ == "__main__":
    main()
