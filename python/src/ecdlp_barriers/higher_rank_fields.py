"""Finite arithmetic for the unit periods in Paper 06.

Coordinates are for L. Conjugate the element when forming an ideal of
F = conjugate(L), so the coefficient of the weight-one character of F
is the *unconjugated* relative norm times the finite character.
"""
from __future__ import annotations

from collections import Counter
from itertools import product
from math import prod

from flint import acb, acb_mat, acb_poly, arb, ctx, fmpz_mat
import numpy as np
from sympy import primerange

# tr(tau), c2, c1, a, b for t^3+c2*t^2+c1*t-1 and u=a+b*t.
FIELDS = (
    (-1, (0, 1), (-1, 1), (1, 0), (1, 0)),
    (-1, (0, 2), (-2, -1), (-1, 1), (1, 0)),
    (0, (0, -1), (1, -1), (-1, 0), (0, -1)),
    (0, (1, 3), (-4, 3), (-1, 2), (1, 0)),
)
ZERO, ONE = (0, 0), (1, 0)


def _add(x, y):
    return x[0]+y[0], x[1]+y[1]


def _neg(x):
    return -x[0], -x[1]


def _mul(x, y, tr):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c+tr*b*d


def _norm(x, tr):
    a, b = x
    return a*a + tr*a*b + b*b


def _principal(field, elt):
    """Return relative norm, absolute norm and row HNF of (elt)."""
    tr, c, d, _, _ = field
    mul = lambda x, y: _mul(x, y, tr)

    def advance(row):
        x, y, z = row
        return z, _add(x, _neg(mul(z, d))), _add(y, _neg(mul(z, c)))

    x, y, z = elt, advance(elt), advance(advance(elt))
    def minor(i, j):
        return _add(mul(y[i], z[j]), _neg(mul(y[j], z[i])))
    value = _add(_add(mul(x[0], minor(1, 2)), mul(x[1], minor(2, 0))), mul(x[2], minor(0, 1)))
    rows = []
    for row in (x, y, z):
        rows.append([a for t in row for a in t])
        rows.append([a for t in row for a in mul(t, (0, 1))])
    matrix = fmpz_mat(rows)
    n = _norm(value, tr)
    assert matrix.det() == n
    return value, n, tuple(matrix.hnf().entries())


def _factor_degrees(field, p, bound):
    """Absolute residue degrees, one per *distinct* prime within the cutoff."""
    tr, c, d, _, _ = field
    roots = [s for s in range(p) if (s*s-tr*s+1) % p == 0]
    if roots:
        for s in roots:
            a, b = [(u+s*v) % p for u, v in (c, d)]
            zeros = [r for r in range(p) if (((r+a)*r+b)*r-1) % p == 0]
            # One simple root leaves an irreducible quadratic.
            if not zeros:
                yield 3
            else:
                yield from [1]*len(zeros)
                if len(zeros) == 1 and (3*zeros[0]**2+2*a*zeros[0]+b) % p:
                    yield 2
    elif p*p <= bound:
        def mul(x, y):
            a, b = _mul(x, y, tr)
            return a % p, b % p
        zeros = []
        for r in product(range(p), repeat=2):
            if mul(r, _add(d, mul(r, _add(c, r)))) == ONE:
                zeros.append(r)
        if not zeros:
            yield 6
        else:
            yield from [2]*len(zeros)
            if len(zeros) == 1:
                r = zeros[0]
                derivative = _add(mul((3, 0), mul(r, r)), _add(mul((2, 0), mul(c, r)), d))
                if any(v % p for v in derivative):
                    yield 4


def _ideal_counts(field, bound):
    counts = [0]*(bound+1)
    counts[1] = 1
    for p in primerange(2, bound+1):
        for degree in _factor_degrees(field, int(p), bound):
            q = int(p)**degree
            for m in range(1, bound//q+1):
                counts[q*m] += counts[m]
    return counts


def _proposals(field, bound):
    """Fast search for short generators. Completeness is checked independently.

    No floating-point decision is trusted. The HNFs found must exhaust the
    exact ideal counts separately at every norm.
    """
    tr, c, d, a, b = field
    w = complex(tr, (4-tr*tr)**0.5)/2
    c, d, a, b = [v+w*h for v, h in (c, d, a, b)]
    r = np.roots([1, c, d, -1])
    logs = np.log(np.abs(np.stack([r, a+b*r], axis=1)))
    inverse = np.linalg.inv(logs[:2])
    vandermonde = np.linalg.inv(np.array([[1, z, z*z] for z in r]))
    shift = np.array([.49983, .50017])
    heights = np.exp(np.maximum(logs*(1-shift), -logs*shift).sum(axis=1))
    limits = np.abs(vandermonde) @ heights * bound**(1/6)

    def atoms(t):
        m = int(2*t)+2
        return np.array([a+b*w for a, b in product(range(-m, m+1), repeat=2)
                         if _norm((a, b), tr) <= t*t+.01])

    def pair(z):
        v = np.rint(z.imag/w.imag).astype(int)
        return np.rint(z.real-v*w.real).astype(int), v

    def sector(z):
        i, j = pair(z)
        return (i > (j if tr else 0)) & (j >= 0)

    X, Y, Z = map(atoms, limits)
    y, z = [v.ravel() for v in np.meshgrid(Y, Z)]
    p2 = (c*c-2*d)*z-c*y
    p1 = (-c*d-3)*y*z+(2*c+d*d)*z*z+d*y*y
    p0 = (-c*y+d*z)*y*z+y**3+z**3
    for x in X[sector(X) | (X == 0)]:
        norms = ((x+p2)*x+p1)*x+p0
        mask = (abs(norms)**2 < bound+.1) & (abs(norms) > .8)
        if x == 0:
            mask &= sector(y) | ((y == 0) & sector(z))
        idx = np.where(mask)[0]
        vals = np.array([abs(x+h*(y[idx]+h*z[idx])) for h in r])
        coords = inverse @ np.log(vals[:2]/abs(norms[idx])**(1/3)) + shift[:, None]
        for j in idx[np.all((coords >= -1e-6) & (coords <= 1+1e-6), axis=0)]:
            yield tuple(tuple(map(int, pair(t))) for t in (x, y[j], z[j]))


def _exhaust_ideals(field, bound):
    ideals = {}
    counts = _ideal_counts(field, bound)
    for elt in _proposals(field, bound):
        value, n, h = _principal(field, elt)
        if 1 <= n <= bound:
            ideals[h] = (elt, value, n)
    observed = Counter(n for _, _, n in ideals.values())
    if any(observed[k] != expected for k, expected in enumerate(counts)):
        raise AssertionError([(k, observed[k], c) for k, c in enumerate(counts) if c != observed[k]])
    return list(ideals.values())


def norm19_coefficients(bound=8000):
    """Dirichlet coefficients of χ on the conjugate of the second field."""
    coeffs = [[0, 0] for _ in range(bound+1)]
    for elt, (a, b), n in _exhaust_ideals(FIELDS[1], bound):
        residue = sum((x+11*y)*16**j for j, (x, y) in enumerate(elt)) % 19
        sign = pow(residue, 9, 19)
        assert sign in (0, 1, 18)
        if sign == 18:
            sign = -1
        coeffs[n][0] += sign*a
        coeffs[n][1] += sign*b
    return coeffs


def _unit_check(field, bounds, mink):
    """Enclose all units modulo <t,a+bt> in a finite box in the power basis."""
    tr, c2, c1, a, b = field
    with ctx.workprec(144):
        w = acb(tr, arb(4-tr*tr).sqrt())/2

        def embed(pair):
            return pair[0] + w*pair[1]

        c, d, x, y = map(embed, (c2, c1, a, b))
        roots = acb_poly([-1, d, c, 1]).roots(tol=arb(2)**-110)
        assert len(roots) == 3 and all(not z.overlaps(h)
                                       for j, z in enumerate(roots) for h in roots[:j])
        V = acb_mat([[1, z, z*z] for z in roots])
        W = V.inv()
        discriminant = V.det()**2
        B = (4/arb.pi())**3 * 720/6**6 * abs(discriminant)*arb(4-tr*tr)**(arb(3)/2)
        assert mink < B < mink+1
        logs = [[abs(z).log(), abs(x+y*z).log()] for z in roots]
        inverse = acb_mat(logs[:2]).inv()
        heights = [((abs(v)+abs(t))/2).exp() for v, t in logs]
        for j in range(3):
            assert sum(abs(W[j, k])*heights[k] for k in range(3))**2 < bounds[j]

        # A representative in the closed half parallelogram must pass
        # every test below. Keep ambiguous interval comparisons.
        def allowed(n):
            radius = int((2*n)**0.5)+2
            assert radius*radius > 2*n
            return [(i, j) for i, j in product(range(-radius, radius+1), repeat=2)
                    if _norm((i, j), tr) < n]

        representatives = []
        for v in product(*map(allowed, bounds)):
            if v == (ZERO, ZERO, ZERO):
                continue
            x0, x1, x2 = map(embed, v)
            vals = [abs(x0 + z*(x1 + z*x2)) for z in roots]
            if any(k > h for k, h in zip(vals, heights)) or not prod(vals).contains(1):
                continue
            coords = inverse * acb_mat([[p.log()] for p in vals[:2]])
            if not any(abs(coords[j, 0]) > arb(1)/2 for j in range(2)):
                representatives.append(v)
        assert len(representatives) == 4-2*tr
        assert all(_norm(v[0], tr) == 1 and v[1:] == (ZERO, ZERO) for v in representatives)
        return len(representatives)


def certify_fields():
    """Power discriminants, exceptional Eisenstein tests, class and unit data."""
    results = []
    for field, bounds, mink, exceptional in zip(
        FIELDS, [(5, 6, 4), (6, 9, 3), (4, 3, 3), (17, 23, 4)],
        [4, 9, 8, 36], [[((2, 0), (0, 1)), ((3, 1), ONE)], [((2, -1), ONE)],
                        [((2, 1), ONE)], []], strict=True,
    ):
        tr, c, d, a, b = field
        def mul(x, y):
            return _mul(x, y, tr)
        def scale(m, pair):
            return pair[0]*m, pair[1]*m
        # disc(X^3+cX^2+dX-1).
        cd = mul(c, d)
        terms = [mul(cd, cd), scale(4, mul(c, mul(c, c))), scale(-4, mul(d, mul(d, d))),
                 scale(-18, cd), (-27, 0)]
        disc = tuple(sum(col) for col in zip(*terms))
        residual = _norm(disc, tr)
        for prime, r in exceptional:
            def divisible(z):
                num = mul(z, (prime[0]+tr*prime[1], -prime[1]))
                return all(v % _norm(prime, tr) == 0 for v in num)
            # f(X+r) is Eisenstein at prime, including the prime (2) in the cyclic row.
            assert divisible(_add(c, scale(3, r)))
            assert divisible(_add(d, mul(r, _add(scale(2, c), scale(3, r)))))
            constant = _add(_neg(ONE), mul(r, _add(d, mul(r, _add(c, r)))))
            assert divisible(constant) and _norm(constant, tr) % _norm(prime, tr)**2
            assert residual % _norm(prime, tr)**2 == 0
            residual //= _norm(prime, tr)**2
        # For the last row 3 is inert, and its valuation in disc is one.
        if residual == 20961:
            assert tr == 0 and all(z % 3 == 0 for z in disc) and any(z % 9 for z in disc)
            residual //= 9
        assert all(residual % (p*p) for p in primerange(2, int(residual**0.5)+2))
        assert _principal(field, (a, b, ZERO))[0] == ONE
        units = _unit_check(field, bounds, mink)
        ideals = _exhaust_ideals(field, mink)
        results.append({"disc_L": list(disc), "norm_discriminant": _norm(disc, tr),
                        "minkowski_floor": mink, "principal_ideals_through_bound": len(ideals),
                        "coefficient_square_bounds": list(bounds), "units_in_box": units})
    return results


def _gauss_power(p):
    """Raise the Gauss sum in O[X]/(X^p-1) and reduce modulo Phi_p."""
    # theta^{-1} is the quadratic character, or 2 -> i for p=5.
    tr = 0 if p == 5 else -1
    if p == 5:
        values = [ZERO, ONE, (0, 1), (0, -1), (-1, 0)]
    else:
        values = [ZERO] + [(1 if pow(a, (p-1)//2, p) == 1 else -1, 0)
                           for a in range(1, p)]
    exponent = 4 if p == 5 else 2
    z = [ONE] + [ZERO]*(p-1)
    for _ in range(exponent):
        out = [ZERO]*p
        for i, a in enumerate(z):
            for j, b in enumerate(values):
                k = (i+j) % p
                out[k] = _add(out[k], _mul(a, b, tr))
        z = out
    assert len(set(z[1:])) == 1
    value = _add(z[0], _neg(z[1]))
    assert value == ((-15, 20) if p == 5 else (-p, 0))
    return list(value)


def certify_characters(fields):
    """Check level, unit index, finite type and Gauss power for each twist."""
    # field index, prime, v, r, exponents i,j,k in A=tau^i t^j, B=tau^k u
    rows = (
        (0, (3, 1), (1, -2, 1), 1, 0, 1, 1),
        (1, (2, -1), (1, -2, 1), 1, 0, 1, 2),
        (2, (2, 1), (1, 3, 1), 1, 0, 1, 0),
        (3, (2, 1), (1, 1, 1), 1, 0, 1, 0),
        (1, (3, -2), (1, 0, 16), 16, 2, 3, 1),
    )
    result = []
    for index, prime, v, r, i, j, k in rows:
        tr, c, d, a, b = FIELDS[index]
        p = _norm(prime, tr)
        roots = [s for s in range(p) if (s*s-tr*s+1) % p == 0
                 and (prime[0]+prime[1]*s) % p == 0]
        s, = roots

        def residue(pair):
            return (pair[0]+s*pair[1]) % p

        assert v[2] % p
        w = (v[2], v[0]-residue(d)*v[2], v[1]-residue(c)*v[2])
        assert all((y-r*x) % p == 0 for x, y in zip(v, w))
        u = (residue(a)+residue(b)*r) % p
        assert s**i * r**j % p == s**k * u % p == 1
        assert s**(3*i) % p == s**(3*k) % p == 1
        assert (4-2*tr)*j == p-1
        assert len({x*s**h*r**l % p for h in range(4-2*tr)
                    for x in (1, -1) for l in range(j)}) == p-1
        # Residues in F use tau -> conjugate(s) = tr-s. Compare theta
        # with the relative norm on generators -1, tau, tbar and ubar.
        if p == 5:
            theta = {1: ONE, 2: (0, -1), 3: (0, 1), 4: (-1, 0)}
        else:
            theta = {n: (1 if pow(n, (p-1)//2, p) == 1 else -1, 0) for n in range(1, p)}
        assert theta[p-1] == (-1, 0)
        assert theta[(tr-s) % p] == (_mul((0, 1), (-1, tr), tr))
        assert theta[r] == theta[u] == ONE
        result.append({"field": index+1, "prime_norm": p, "unit_index": p-1,
                       "absolute_conductor": (4-tr*tr)**3 * fields[index]["norm_discriminant"] * p,
                       "gauss_power": _gauss_power(p)})
    return result
