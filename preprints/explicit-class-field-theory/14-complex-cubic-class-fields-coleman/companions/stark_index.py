"""Integral character indices for the small Stark grids.

The full verifier uses these exact polynomial and lattice operations to
measure the effect of replacing Z[G] by its normalization.
"""
from math import isqrt, prod

from flint import fmpz_mat, fmpz_poly as Poly

from anchor6 import absolute_norm, evaluate
from descend6 import character_reps
from formula_orbit import require


def coordinates(x, P):
    return [int(c[i]) for c in x for i in range(P.degree())]


def index(rows):
    n = len(rows[0])
    H = fmpz_mat(rows).hnf().tolist()
    require(len(H) >= n and not any(map(any, H[n:])), "lattice dimension")
    return abs(int(fmpz_mat(H[:n]).det()))


def weight(grid, labels, d):
    return prod(p if labels[pos] else p**2 if special and d > 1 else 1
                for p, (pos, _, special) in grid.inertia.items())


def fourier_index(grid, rows):
    """Return normalization and index data for a possibly deficient lattice."""
    h, s = len(grid.rows), len(rows)
    order = [[] for _ in range(h)]
    joint = [[] for _ in range(h*s)]
    target, separate = 1, 1
    for d, labels in character_reps(grid.dims):
        P = Poly.cyclotomic(d)
        delta = weight(grid, labels, d)
        data = [evaluate(row, labels, P, d) for row in rows]
        target *= absolute_norm(data[0], P)*delta**P.degree()
        roots = [Poly([0]*j+[1]) % P for j in range(d)]

        def block(i):
            return [coordinates([(t*roots[i]) % P for t in x], P) for x in data]

        separate *= index([v for i in range(P.degree()) for v in block(i)])
        # A column acted on by g uses the SAME g on every component.
        for k, i in enumerate(map(int, labels)):
            order[k].extend(coordinates([roots[i]], P))
            for j, v in enumerate(block(i)):
                joint[s*k+j].extend(v)
    c, total, bound = index(order), index(joint), isqrt(target)
    require(bound and bound**2 == target and c and separate % bound == 0,
            "character indices")
    require(total % (c**3*bound) == 0, "integral index")
    return c, separate//bound, total//(c**3*bound)
