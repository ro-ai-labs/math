"""Descent of the pure period-six units and tests for normal bases.

Run python3 -BO verify_pure6.py or call verify_pure6(U, X) with the
tables from descend6.analytic() and pure6_analytic.pure_approx(U).
"""
from math import lcm, prod

import numpy as np
from flint import ctx

from descend6 import SHIFTS, analytic, candidate, dft, grid, verify
from phase6 import N, Q, B
from descend6 import product_coordinates
from pure6_analytic import classes, pure_approx, LEVELS
from verify_cyclic_trace import require

CHARTS = {m: product_coordinates(m, B, classes(m)[0]) for m in LEVELS}


def chart(m):
    _, ids, reps, _ = classes(m)
    chart = CHARTS[m]
    dims = tuple(d for a, d in chart)
    ks = [ids[prod(pow(a, i, m) for i, (a, d) in zip(idx, chart)) % m]
          for idx in np.ndindex(*dims)]
    require(set(ks) == set(reps) and len(ks) == len(reps), "primitive labels")
    require(all(ids[pow(a, d, m)] == 1 for a, d in chart), "generator orders")
    require(ks[len(ks)//2] == ids[m-1], "complex conjugation at the real place")
    return dims, [k*(N//m) for k in ks]


def separation(values):
    require(all(not abs(x).overlaps(abs(values.flat[0])) for x in values.flat[1:]),
            "the identity label has distinct modulus")


def pure_tables(U, X, m):
    dims, keys = chart(m)
    print("pure level", m, "generators", CHARTS[m], flush=True)

    def vals(k):
        def val(s, b):
            x = U[b*k % N]
            return x if s == 1 else 1/x
        return {t: val(*SHIFTS[t]) for t in range(1, Q)}

    def table(row):
        return np.array(list(row), dtype=object).reshape(dims)

    rows = [vals(k) for k in keys]
    anchors = [table(sum(row.values()) for row in rows)]
    for b in (1, 2, 3):
        anchors.append(table(sum(v*row[t*b % Q] for t, v in row.items()) for row in rows))
    x = table(X[k] for k in keys)
    require(all(0 < abs(v) < 11 for v in x.flat), "pure unit bound")
    require(all(abs(prod(row.values())) < 2**63 for row in rows), "norm bound")
    separation(x)
    return keys, anchors, x


def pure(U, X, m):
    _, anchors, x = pure_tables(U, X, m)
    dims = x.shape
    denoms = []
    for r in (1, 3, 5):
        corr = candidate([x**r]+anchors, real_factor=(Q-1)**2)
        denoms.append(verify(corr, dims))
    require(x.size*lcm(*denoms) < 2**22, "common integral multiplier")


def mixed(U, X, m):
    dims, rows = grid(m)
    values = np.array([(X[k]*U[k])**s for s, k in rows], dtype=object).reshape(dims)
    separation(values)
    require(all(abs(x) > 0 for x in dft(values).flat), "mixed normal basis")
    print("PASS", m, values.size, "mixed normal basis and absolute values", flush=True)


def verify_pure6(U, X):
    require(set(CHARTS) == set(LEVELS), "pure levels")
    for m in CHARTS:
        pure(U, X, m)
        mixed(U, X, m)


if __name__ == "__main__":
    with ctx.workprec(384):
        ctx.threads = 4
        U = analytic()
        verify_pure6(U, pure_approx(U))
