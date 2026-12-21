#!/usr/bin/env python3
"""Finite checks for Paper 17, field_count.tex. Run python3 -B verify_field_count.py.

Requires python-flint. Checks finite counts, not the asymptotic error terms.
No paper data or other verifiers are imported.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt

from flint import fmpz_poly, fq_default_ctx


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def nonsquare(p):
    return next(d for d in range(2, p) if pow(d, (p-1)//2, p) == p-1)


def finite_counts(p, m):
    """Count relative trace/norm pairs in two ways for m = 2 or 3."""
    q = p*p
    extension = fq_default_ctx(p, 2*m)
    d = extension(nonsquare(p)).sqrt()
    base = [x + y*d for x, y in product(range(p), repeat=2)]
    require(len(set(base)) == q and all(a**q == a for a in base), "base field")
    # Each nonzero element is uniquely t times a monic polynomial in the
    # extension generator of degree <m, with t in the base field. Tabulate
    # the effect of scaling on trace and norm to avoid repeated powers.
    index = {x: i for i, x in enumerate(base)}
    times = [[index[x*y] for y in base] for x in base]
    minus = [[index[x-y] for y in base] for x in base]
    scale_norm = [[index[x*t**m] for t in base[1:]] for x in base]
    counts = Counter()
    z = extension.gen()
    for degree in range(m):
        for coeffs in product(base, repeat=degree):
            x = extension(1)
            for a in coeffs:
                x = x*z + a
            y = x**q
            trace, norm = x+y, x*y
            if m == 3:
                w = y**q
                trace += w
                norm *= w
            counts.update(zip(times[index[trace]][1:], scale_norm[index[norm]]))

    # In degrees 2 and 3 an irreducible polynomial is exactly one having
    # no base-field root. Tabulate the constants excluded by such a root.
    small = Counter((index[m*x], index[x**m]) for x in base[1:])
    expected = small.copy()
    # For a given root x and trace s, the constant term must equal
    # x(s-x) for quadratics and x(x(s-x)-a) for cubics.
    for s in range(q):
        roots = [times[x][minus[s][x]] for x in range(q)]
        for a in range(q if m == 3 else 1):
            if m == 2:
                excluded = set(roots)
            else:
                excluded = {times[x][minus[roots[x]][a]] for x in range(q)}
            for c in range(1, q):
                if c not in excluded:
                    expected[s, c if m == 2 else minus[0][c]] += m
    require(sum(counts.values()) == q**m-1, "extension census")
    require(counts == expected, f"p={p}, m={m}: trace/norm counts")

    # All p+1 lines, including both square classes. Check the explicit
    # triangle-inequality bound from the two Gauss sums in (finite-trace).
    lines = [extension(1)] + [a+d for a in range(p)]
    excess = 0
    exceptional = gcd(m, p+1)-1
    for lam in lines:
        constants = [index[lam*b] for b in range(1, p)]
        for s in base:
            total = sum(counts[index[s], c] for c in constants)
            error = abs(q*(p+1)*total - (q**m-1))
            if s.is_zero():
                bound = (q-1)*(1 + p**m*exceptional)
            else:
                bound = 1 + p**m*((p-exceptional)*p + exceptional)
            require(error <= bound, f"p={p}, m={m}: Gauss bound")
            excess = max(excess, error)
            if m == 2:
                # The zero constant never supplies an irreducible quadratic.
                sign = 1 if lam**((q-1)//2) == 1 else -1
                special = s.is_zero() or index[s*s] in constants
                twice = (p-1)*(1-sign) if special else p+sign
                require(total - sum(small[index[s], c] for c in constants) == twice,
                        f"p={p}: fixed-trace quadratic count")
    print(f"p={p}, m={m}: {q**m-1} elements, {q*(p+1)} trace/line pairs, "
          f"max deviation {Fraction(excess, q*(p+1))}")


def quartic_density(p, r, lam):
    """Enumerate a_1=x+y sqrt(D), b mod p^r, pruning stable residue classes."""
    q, D = p*p, nonsquare(p)
    l, k = lam
    require((l*l-D*k*k) % p, "unit line")
    square = pow(l*l-D*k*k, (p-1)//2, p) == 1
    # At level j a triple represents p^(3(r-j)) lifts. Continue precisely
    # when Delta = a_1^2 - 4 lambda b has not yet shown a nonzero digit.
    pending = [(0, 0, 0)]
    accepted = Counter()
    for j in range(1, r+1):
        step, weight = p**(j-1), p**(3*(r-j))
        children = []
        for x0, y0, b0 in pending:
            for i, t, u in product(range(p), repeat=3):
                x, y, b = x0+step*i, y0+step*t, b0+step*u
                if b % p == 0:
                    continue
                a = ((x*x+D*y*y-4*l*b)//step) % p
                c = ((2*x*y-4*k*b)//step) % p
                if a == c == 0:
                    children.append((x, y, b))
                elif j % 2 == 1 and pow(a*a-D*c*c, (p-1)//2, p) == p-1:
                    accepted[j-1] += weight
        pending = children
        require(len(pending) == (2*(p-1)*step if square else 0),
                f"p={p}: unresolved at level {j}")

    denominator = p**(3*r)
    unit = Fraction(p-1, p)
    first = unit*Fraction(q-1 if square else q+1, 2*q)
    require(Fraction(accepted[0], denominator) == first, "first digit")
    for v in range(2, r, 2):
        layer = unit*Fraction(q-1, q**(v+1)) if square else 0
        require(Fraction(accepted[v], denominator) == layer, "repeated root lift")
    # For unresolved classes the unit derivative makes Delta uniform in p^r R.
    # This geometric tail uses the lemma in the paper, not further enumeration.
    lower = Fraction(sum(accepted.values()), denominator)
    unknown = Fraction(len(pending), denominator)
    completed = lower + unknown*Fraction(1 if r % 2 else q, 2*(q+1))
    formula = unit*(Fraction(q*q+1, 2*q*(q+1)) if square else Fraction(q+1, 2*q))
    require(completed == formula, "quartic density")
    print(f"p={p}, r={r}, square={square}: accepted {lower}, "
          f"unresolved {unknown}, with tail {completed}")


def trace_quartic(x, y, b, phase, line):
    """Coefficients of R for the Gaussian quartic at P=3, a_1=x+iy.

    Match the five highest coefficients in f(Y) bar(f)(Y) = Y^4 R(Y+9/Y).
    """
    h, k = phase
    l, t = line
    A = 2*x
    B = x*x+y*y + 2*l*b - 36
    C = 18*(h*x+k*y) + 2*b*(l*x+t*y) - 27*A
    D = 162*h + 18*(h*(x*x-y*y)+2*k*x*y) + b*b*(l*l+t*t) - 486 - 18*B
    return A, B, C, D


def admissible_trace(A, B, C, D):
    """Check distinct roots in (-6,6), irreducibility and S4 over Q."""
    # Positive coefficients of both R(6+X) and R(-6-X) certify the bounds
    # once reality is known. The two constant terms are R(6), R(-6).
    if (24 <= abs(A) or 216+B <= abs(18*A) or
            864+12*B <= abs(108*A+C) or 1296+36*B+D <= abs(216*A+6*C)):
        return False
    # Sylvester's criterion on the 4x4 Hankel matrix of Newton sums.
    # Its quadratic form sums g(root)^2 over the roots, for deg(g)<4.
    # At a nonreal pair, interpolation with values +/-i and 0 elsewhere
    # contradicts positivity. The last leading minor is the discriminant.
    u = A*A-2*B
    v = -A*u+A*B-3*C
    w = -A*v-B*u+A*C-4*D
    if 4*u <= A*A or (4*u-A*A)*w <= 4*v*v+2*A*u*v+u**3:
        return False
    f = fmpz_poly([D, C, B, A, 1])
    disc = int(f.resultant(f.derivative()))
    if disc <= 0 or isqrt(disc)**2 == disc:
        return False
    resolvent = fmpz_poly([4*B*D-A*A*D-C*C, A*C-4*D, -B, 1])
    return f.factor()[1][0][0].degree() == 4 and resolvent.factor()[1][0][0].degree() == 3


def gaussian_fields():
    """Exhaust all oriented polynomials first, then test the eightfold fibres."""
    lines = {(1, 0): (1, 0), (-1, 0): (0, 1), (0, 1): (1, 1), (0, -1): (1, -1)}
    good = set()
    repeated = split = 0
    for phase, line in lines.items():
        l, t = line
        bound = isqrt(54**2 // (l*l+t*t))
        for x, y in product(range(-12, 13), repeat=2):
            if x*x+y*y > 144:
                continue
            for b in range(-bound, bound+1):
                if b % 3 == 0 or not admissible_trace(*trace_quartic(x, y, b, phase, line)):
                    continue
                a, c = x*x-y*y-4*l*b, 2*x*y-4*t*b
                norm = (a*a+c*c) % 3
                if norm == 0:
                    require(a % 9 or c % 9, "unresolved local class in Gaussian census")
                    repeated += 1
                elif norm == 1:
                    split += 1
                else:
                    good.add((*phase, x, y, l*b, t*b))

    orbits = set()
    for h, k, x, y, a, c in good:
        orbit = set()
        for _ in range(4):
            orbit.update([(h, k, x, y, a, c), (h, -k, x, -y, a, -c)])
            x, y, a, c = -y, x, -a, -c
        require(len(orbit) == 8 and orbit <= good, "orientation/rotation fibre")
        orbits.add(min(orbit))
    phases = {z: sum(t[:2] == z for t in good) for z in lines}
    require(phases == {(1, 0): 344, (-1, 0): 376, (0, 1): 312, (0, -1): 312},
            "phase counts")
    require((split, repeated, len(good), len(orbits)) == (560, 144, 1344, 168),
            "Gaussian census")
    print(f"Q(i), p=3, e=1: {len(good)} polynomials, {len(orbits)} fields, {phases}")


def main():
    gaussian_fields()
    for p in (3, 5, 7):
        for m in (2, 3):
            finite_counts(p, m)
        D = nonsquare(p)
        nonsquare_line = next((a, 1) for a in range(p)
                              if pow(a*a-D, (p-1)//2, p) == p-1)
        for lam in [(1, 0), nonsquare_line]:
            quartic_density(p, {3: 5, 5: 4, 7: 3}[p], lam)


if __name__ == "__main__":
    main()
