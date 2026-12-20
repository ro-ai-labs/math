"""Ray coordinates, inertia and Stark squares for the first six periods."""
from math import gcd, lcm, prod

import numpy as np
from flint import acb_poly, arb, ctx

from descend6 import product_coordinates
from formula_orbit import PARAMS, Q, RESIDUE, UNIT_POWER, divisors, require
from orient6 import recover


def primes(n):
    return [p for p in divisors(n) if len(divisors(p)) == 2]


def powers(a, m, bound):
    t = {pow(a, i, m) for i in range(bound)}
    require(pow(a, bound, m) == 1 % m, "period bound")
    return t


def inertia_lift(n, p):
    """Primitive root at p, one on the rest of the finite modulus."""
    g = next(a for a in range(2, p)
             if all(pow(a, (p-1)//q, p) != 1 for q in primes(p-1)))
    r = n//p
    return 1+r*((g-1)*pow(r, -1, p) % p)


def grids(period):
    N, _, B, A, _ = PARAMS[period]
    for m in divisors(N):
        if len(powers(A, m, period)) != period:
            continue
        if (-1) % m not in powers(B, m, period*UNIT_POWER):
            yield RayGrid(period, m, False)
        yield RayGrid(period, m, True)


class RayGrid:
    def __init__(self, period, m, mixed):
        N, _, B, A, _ = PARAMS[period]
        self.period, self.m, self.mixed, self.step = period, m, mixed, N//m
        self.n = n = m*Q if mixed else m
        factors = primes(n)
        require(prod(factors) == n and gcd(m, Q) == 1, "squarefree CRT")
        self.beta = {p: RESIDUE if p == Q else B % p for p in factors}
        require(all((b**3-b-1) % p == 0 for p, b in self.beta.items()), "cubic roots")
        unit = A if mixed else B
        subgroup = powers(unit, m, period*UNIT_POWER)
        gens = product_coordinates(m, unit, len(subgroup)) if m > 1 else []
        self.dims = ((2,) if mixed else ()) + tuple(d for a, d in gens)
        self.rows = []
        for t in np.ndindex(*self.dims):
            s = 1-2*t[0] if mixed else 1
            k = prod(pow(a, i, m) for i, (a, _) in zip(t[int(mixed):], gens)) % m
            self.rows.append((s, k))
        self.index = {(s, k*u % m): j for j, (s, k) in enumerate(self.rows)
                      for u in subgroup}
        h = len(self.rows)
        require(len(self.index) == h*len(subgroup)
                == (2 if mixed else 1)*prod(p-1 for p in primes(m)), "ray coverage")
        require(all(pow(a, d, m) in subgroup for a, d in gens), "ray periods")
        require(gcd(n, h) == 1, "residue characteristics")
        j = self.coords(self.position(-1))
        require(any(j) and all(2*i % d == 0 for i, d in zip(j, self.dims)), "sign")
        self.inertia = {}
        for p in factors:
            pos = self.position(inertia_lift(n, p))
            v = self.coords(pos)
            e = lcm(*(d//gcd(i, d) for i, d in zip(v, self.dims)))
            special = e % 2 == 0 and tuple(e//2*i % d for i, d in zip(v, self.dims)) == j
            self.inertia[p] = pos, e, special
        self.order_index = prod(p**(h//e-1) for p, (_, e, special) in self.inertia.items()
                                if special)

    def position(self, a):
        """Ray class of a finite residue with positive archimedean sign."""
        require(gcd(a, self.n) == 1, "unit label")
        if not self.mixed:
            return self.index[1, a % self.m]
        (s, i), = [(s, i) for s in (-1, 1) for i in range(UNIT_POWER)
                   if s*pow(RESIDUE, i, Q) % Q == a % Q]
        B = PARAMS[self.period][2]
        return self.index[s, s*a*pow(B, -i, self.m) % self.m]

    def coords(self, pos):
        return tuple(map(int, np.unravel_index(pos, self.dims)))

    def translate(self, W, a):
        shifts = tuple(-i for i in self.coords(self.position(a)))
        return np.roll(W, shifts, axis=tuple(range(len(shifts))))


def early(period):
    """Small algebraic orbits from the sextic and period-three companions."""
    from verify_period_three_roots import analytic, candidate, embedding, move, roots

    beta, _ = embedding()
    lam = beta**2+beta-3
    if period <= 2:
        grid, = grids(period)
        x, = [z for z in roots(acb_poly([lam, 1+2*beta-2*beta**2, 1])) if abs(z**2/lam) > 1]
        a = -x**2/lam
        if period == 1:
            yield grid, np.array([-1/a, -a], dtype=object)
        else:
            # All six orderings are cyclic shifts or reversal of the three-cycle.
            u, v = beta+(1-beta**2)*a, -(1-beta**2)*a
            triple = roots(acb_poly([a, -a*v, -u, 1]))
            yield grid, np.array([triple, [1/y for y in triple]], dtype=object)**2
        return

    t = beta-beta**2
    roots4 = roots(acb_poly([1, -t, 2+t, -t, 1]))
    w, = [z for z in roots4 if z.real > 0 and z.imag < 0]
    x, = [z for z in roots4 if z.real < 0 and z.imag < 0]
    N, _, B, _, _ = PARAMS[period]
    # The quartic Artin identification in the period-three companion.
    values = {1: w/x, 65: w*x, -1: x/w, -65: 1/(w*x)}
    pure = {k*b % N: z for k, z in values.items() for b in powers(B, N, period*UNIT_POWER)}
    require(len(pure) == N-1, "quartic classes")
    Z = candidate(beta, analytic(lam))
    for grid in grids(period):
        row = [(pure[k]*Z[move(1, k)]**2)**s if grid.mixed else pure[k]
               for s, k in grid.rows]
        yield grid, np.array(row, dtype=object).reshape(grid.dims)


def check_sign(grid, v):
    """Common residue of a period-four square root at a restrictive prime."""
    h = v.size
    for p, (_, e, special) in grid.inertia.items():
        if special and e < h:
            require(h//e < p and gcd(2*e, p) == 1, "residue count")
            a, b, c = recover(sum(v.flat), h)
            t = grid.beta[p]
            require(any((a+b*t+c*t*t-s*h) % p == 0 for s in (-1, 1)), "common sign")


def later(period, jobs):
    if period == 4:
        import units4
        import pure4
        Z = units4.analytic()
        X = pure4.pure_approx(Z)
    elif period == 5:
        import units5
        import pure5
        Z = units5.analytic()
        pure = pure5.verify(Z)
    else:
        import descend6
        import pure6_analytic
        Z = descend6.analytic()
        X = pure6_analytic.pure_approx(Z, jobs=jobs)

    for grid in grids(period):
        m, d = grid.m, grid.step
        if period == 5:
            keys, R, exponent = pure[m]
            ids, values = pure5.classes(m)[1], dict(zip(keys, R))
            row = [(values[ids[k]]**exponent*Z[d*k])**s if grid.mixed else values[ids[k]]
                   for s, k in grid.rows]
        elif period == 4 and not grid.mixed and len(grid.rows) == 2:
            # The length-four value is the cube of the single-period unit.
            beta, _ = units4.embedding()
            roots = acb_poly([1, -beta, 1]).roots(tol=arb(2)**-400)
            y, = [a for a in roots if abs(a) > 1]
            require((y**3).overlaps(X[d]), "single-period cube")
            row = [y, 1/y]
        else:
            row = [(X[d*k]*Z[d*k])**s if grid.mixed else X[d*k] for s, k in grid.rows]
        v = np.array(row, dtype=object).reshape(grid.dims)
        if period == 4:
            check_sign(grid, v)
        yield grid, v**2


def orbits(period, jobs):
    with ctx.workprec({5: 768, 6: 384}.get(period, 640)):
        tables = early(period) if period <= 3 else later(period, jobs)
        for grid, W in tables:
            require(W.shape == grid.dims, "ray coordinates")
            inv = grid.translate(W, -1)
            require(all((x*y).contains(1) for x, y in zip(W.flat, inv.flat)), "inversion")
            yield grid, W
