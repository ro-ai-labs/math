"""Verify the integral measure lift in Paper 08 by a finite fixed-point test.

The verifier uses the classical symbol and the candidate moments, independently
of the initial distribution and the divisions in the Farey boundary solver.
It decomposes paths backwards using modular inverses and uses the binomial
formula for the matrix action. Each Up term acts through a determinant-p
matrix whose lower row is divisible by p, gaining a digit on mass-zero rows.
"""
from __future__ import annotations

from math import comb, gcd
from typing import TYPE_CHECKING

from .modular_tower import mat_inv_2, mat_mul_2

if TYPE_CHECKING:
    from .overconvergent_sczech import OverconvergentSczechSymbol


def _edges(r1, r2):
    """Signed unimodular matrices representing the divisor {r2} - {r1}."""
    for sign, (a, c) in ((1, r2), (-1, r1)):
        if a == c == 0:
            raise ValueError("A cusp requires a nonzero pair")
        if c == 0:
            continue
        scale = gcd(a, c)
        a, c = a // scale, c // scale
        while c:
            if c < 0:
                a, c = -a, -c
            # The predecessor b/d satisfies ad-bc=1, with |d| <= c/2.
            d = pow(a, -1, c)
            if 2*d > c:
                d -= c
            b = (a*d - 1) // c
            yield sign, ((a, b), (c, d))
            a, c = b, d


def classical_symbol(oc: OverconvergentSczechSymbol, r1, r2) -> int:
    """Exact integer mass, including the prime-to-p part of an exponent."""
    return sum(sign * oc.u_fn(*edge[1]) for sign, edge in _edges(r1, r2))


def _ends(g):
    (a, b), (c, d) = g
    return (b, d), (a, c)


def _transform(mu, matrix, p, modulus):
    """Moments of b/a + det/a^2 * z/(1+cz/a) by two binomial expansions."""
    (a, b), (c, d) = matrix
    det = a*d - b*c
    if a % p == 0 or c % p or det not in (1, p):
        raise ArithmeticError("Invalid matrix in the moment recurrence")
    inv = pow(a, -1, modulus)
    m = len(mu)
    x = [pow(-c*inv, k, modulus) for k in range(m)]
    u = [pow(b*inv, k, modulus) for k in range(m)]
    v = [mu[0]]
    for l in range(1, m):
        raw = sum(comb(k-1, l-1)*x[k-l]*mu[k] for k in range(l, m))
        v.append(raw * pow(det*inv*inv, l, modulus) % modulus)
    return [sum(comb(j, l)*u[j-l]*v[l] for l in range(j+1)) % modulus
            for j in range(m)]


def certify_measure_lift(oc: OverconvergentSczechSymbol) -> dict[str, int]:
    """Check all Manin rows, with full filtration precision, after oc.lift()."""
    level, p, m = oc.M_lvl, oc.p, oc.M_filt
    if (level, p) not in ((14, 7), (11, 11)) or oc.a_p != 1:
        raise ValueError("Expected a split multiplicative symbol from Paper 08")
    if not oc.mus or oc.mod != p**m or m <= 0:
        raise ValueError("Run lift() first")
    expected = 24 if level == 14 else 12
    reps = {oc.key(*g[1]): g for g in oc.reps}
    if len(reps) != expected or len(oc.reps) != expected:
        raise ArithmeticError("Incomplete projective row representatives")
    moduli = [p**(m-j) for j in range(m)]
    rows = {}
    for key, g in reps.items():
        (a, b), (c, d) = g
        if a*d - b*c != 1:
            raise ArithmeticError("Invalid coset lift")
        phi = oc.u_fn(c, d)
        if (oc.u_fn(-c, d) != -phi or oc.u_fn(d, -c) != -phi
                or phi + oc.u_fn(d, d-c) + oc.u_fn(d-c, -c) != 0):
            raise ArithmeticError("Classical Manin or parity relation failed")
        if classical_symbol(oc, *_ends(mat_mul_2(oc.Wp, g))) != -phi:
            raise ArithmeticError("Wrong classical Atkin-Lehner sign")
        row = oc.eval_divisor(*_ends(g))[:m]
        if len(row) != m or (row[0] - phi) % moduli[0]:
            raise ArithmeticError("Incorrect zeroth moment")
        rows[key] = row

    def check(lhs, rhs):
        if len(lhs) < m or any((lhs[j]-rhs[j]) % n for j, n in enumerate(moduli)):
            raise ArithmeticError("Moment fixed-point certificate failed")

    def accumulate(acc, r1, r2, right):
        mass = 0
        for sign, edge in _edges(r1, r2):
            key = oc.key(*edge[1])
            # edge = gamma * representative, so apply gamma^{-1} first.
            inverse = mat_mul_2(reps[key], mat_inv_2(edge))
            if inverse[1][0] % level:
                raise ArithmeticError("Invalid edge reduction")
            act = mat_mul_2(inverse, right)
            term = _transform(rows[key], act, p, moduli[0])
            for j in range(m):
                acc[j] += sign * term[j]
            mass += sign * oc.u_fn(*key)
        return mass

    for key, g in reps.items():
        moments = [0]*m
        mass = 0
        for a in range(p):
            ga = ((1, a), (0, p))
            start, end = _ends(mat_mul_2(ga, g))
            mass += accumulate(moments, start, end, ga)
        if mass != oc.u_fn(*key):
            raise ArithmeticError("Classical Up eigenvalue is not one")
        check(rows[key], moments)

    # Also check every stored Farey row directly against the verified solution.
    edges = [((1, 0), (0, 1))] + [(pair[2], pair[3]) for pair in oc.pairs]
    for mu, (start, end) in zip(oc.mus, edges, strict=True):
        moments = [0]*m
        accumulate(moments, start, end, ((1, 0), (0, 1)))
        check(mu, moments)
    return {
        "p": p, "level": level, "filtration": m,
        "manin_rows": expected, "classical_Up_rows": expected, "Wp_minus_rows": expected,
        "Up_branches": expected*p, "fixed_point_coordinates": expected*m,
        "farey_coordinates": len(edges)*m,
    }
