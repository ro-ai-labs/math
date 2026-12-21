#!/usr/bin/env python3
"""Paper 20. Evaluate the finite list of candidates when 5 divides c.

For each split n*a = m*c - d, enumerate 5 <= N(n*d) <= 37. The
calculation gives a lower bound outside S5, independently of any
large-modulus cutoff for equality. The base term U comes from the
inverses of 1+i and 1-i. All candidate evaluations use the independent
full-matrix engine in verify_paper20.

Below length 1000 a separate comparison over pairs of norms certifies
that no larger product can improve the result. Unresolved moduli are
checked exhaustively using the rectangular domain and a second engine.
"""

from functools import cache
from math import gcd, isqrt

from src.certify_paper20 import (
    IDX8_TAB,
    REP8_I,
    REP8_R,
    build_cocycle_engine,
    k_plus_col_fast,
    tag_in_s5,
)
from verify_paper20 import (
    IndepGaussianEngine,
    _indep_centered_square_residues,
    _indep_divmod_down,
    _indep_egcd,
    _indep_phi,
    _indep_s5_tags,
    require,
    verify_zero_assert_and_float_ast,
)


def _norm(z):
    return z[0] * z[0] + z[1] * z[1]


def _mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


@cache
def _splits():
    """Index the allowed (m,d) by n and the residue of c modulo n.

    Common unit multiplication lets us take n in the first quadrant.
    Changing m by n*t changes a by c*t, so it leaves the class fixed.
    Exactly one t modulo 2+2i makes a primary, since c is primary.
    The independent evaluator performs this lift and checks gcd(a,c).
    """
    ans = []
    for x in range(1, 7):
        for y in range(7):
            n = x, y
            nn = _norm(n)
            if nn > 37:
                continue
            ds = [
                (u, v)
                for u in range(-6, 7)
                for v in range(-6, 7)
                if 5 <= nn * (u * u + v * v) <= 37
            ]
            by_residue = {}
            for m in _indep_centered_square_residues(*n):
                g, b, _ = _indep_egcd(m, n)
                if _norm(g) != 1:
                    continue
                inv = _mul(b, (g[0], -g[1]))
                for d in ds:
                    # For a prime above 5 dividing c, primitivity requires
                    # that it divide n and d together or neither of them.
                    if any(((x + e * y) % 5 == 0) != ((d[0] + e * d[1]) % 5 == 0) for e in (-2, 2)):
                        continue
                    _, residue = _indep_divmod_down(_mul(inv, d), n)
                    by_residue.setdefault(residue, []).append((m, d))
            if by_residue:
                ans.append((n, by_residue))
    return ans


def lower_bound(engine: IndepGaussianEngine, r: int, s: int) -> int:
    """Return max(U, all admissible split values) in units of |K_+|."""
    c = r, s
    require(
        r % 5 == s % 5 == 0 and _indep_phi(r, s) == (1, 0),
        f"Expected a primary multiple of five, got {c}",
    )
    best = (abs(s) + s % 4) // 4
    for n, rows in _splits():
        _, residue = _indep_divmod_down(c, n)
        for m, d in rows.get(residue, ()):
            u, v = _mul(m, c)
            k, rem = _indep_divmod_down((u - d[0], v - d[1]), n)
            require(rem == (0, 0), "Nonintegral split representative")
            value = engine.eval_k_plus_full_matrix(k, c)
            if value is not None and abs(value) > best and not _indep_s5_tags(k, c):
                best = abs(value)
    return best


def upper_table():
    """Minimum squared length potentially allowing |K| >= m+1 at p >= 38."""
    limit = 1000000
    bounds = [limit] * 501
    norms = sorted(
        {x * x + y * y for x in range(38) for y in range(x + 1) if 0 < x * x + y * y <= 1414}
    )
    # A(n) from Section 5, in thousandths. For n > 20 use ceil(750 sqrt(n)).
    error = {n: isqrt(562500 * n - 1) + 1 for n in norms}
    error.update(
        {
            1: 250,
            2: 750,
            4: 1500,
            5: 1200,
            8: 1000,
            9: 1750,
            10: 1750,
            13: 1693,
            16: 2000,
            17: 2177,
            18: 1750,
            20: 2500,
        }
    )
    for i in norms:
        for j in norms:
            if j > i:
                break
            p = i * j
            if (i + j) ** 2 >= 2 * limit or p < 38 or (i % 2 == 0 and j % 2 == 0):
                continue
            # Both (i+j)^2 <= 2N and 4ij*d^2 <= 10^6 N are necessary.
            minimum = ((i + j) ** 2 + 1) // 2
            a = error[i] + error[j]
            for m in range(501):
                d = max(0, 1000 * (m + 1) - a)
                n = max(minimum, (4 * p * d * d + 999999) // 1000000)
                if n >= limit:
                    break
                bounds[m] = min(bounds[m], n)
    return bounds


def exact_census(engine, r, s):
    """Check all classes by the rectangular lattice representatives."""
    g, n = gcd(r, s), r * r + s * s
    best = -1
    winner = None
    for x in range(n // g):
        for y in range(g):
            i = IDX8_TAB[(1 - x) % 4][-y % 4]
            u, v = REP8_R[i], REP8_I[i]
            value = k_plus_col_fast(engine, x + r * u - s * v, y + r * v + s * u, r, s)
            if value is not None and abs(value) > best and not tag_in_s5(x, y, r, s, n):
                best = abs(value)
                winner = (x, y)
    return best, winner


def real_slopes(engine):
    """Largest |L_4(P, conjugate(n*d))| at each small product.

    Primarity gives m = n+d modulo the level. Use every possible
    first column of an SL2 state with those residues.
    """
    coefficients = {}
    for (m, _, n, _), i in engine.state_idx.items():
        coefficients.setdefault((m, n), set()).add((engine.l1[i], engine.li[i]))

    def entries(n, d):
        u, v = _mul(n, d)
        m = _indep_phi(n[0] + d[0], n[1] + d[1])
        return {abs(a * u - b * v) for a, b in coefficients.get((m, _indep_phi(*n)), ())}

    small = [(x, y) for x in range(-6, 7) for y in range(-6, 7) if 0 < x * x + y * y <= 37]
    maxima = {}
    for n in small:
        for d in small:
            p = _norm(n) * _norm(d)
            if 5 <= p <= 37 and (p % 5 or p == 25):
                maxima[p] = max({maxima.get(p, 0)} | entries(n, d))
    require(
        maxima
        == {
            8: 0,
            9: 3,
            13: 5,
            16: 0,
            17: 8,
            18: 0,
            25: 8,
            26: 4,
            29: 7,
            32: 0,
            34: 8,
            36: 12,
            37: 12,
        },
        "Real slope table mismatch",
    )
    for d in ((1, 4), (2, 3), (0, 3), (-1, 6)):
        require(entries((1, 0), d) == {maxima[_norm(d)]}, f"Incorrect witness {d}")


def main():
    verify_zero_assert_and_float_ast()
    bounds = upper_table()
    matrix_engine = IndepGaussianEngine()
    euclidean_engine = build_cocycle_engine()
    real_slopes(matrix_engine)
    moduli = rectangles = classes = 0
    for r in range(-995, 1000, 10):
        for s in range(0, isqrt(999999 - r * r) + 1, 10):
            if (r - s - 1) % 4:
                continue
            moduli += 1
            v = lower_bound(matrix_engine, r, s)
            require(0 <= v < len(bounds), f"Invalid lower bound at {(r, s)}")
            # Product <= 4 gives a base class or a value <= 1.
            n = r * r + s * s
            if v >= 1 and n < bounds[v]:
                continue
            actual, k = exact_census(euclidean_engine, r, s)
            require(actual == v, f"At {(r, s)} got {actual} on {k}, expected {v}")
            rectangles += 1
            classes += n
    require((moduli, rectangles, classes) == (7898, 41, 185625), "Unexpected coverage")
    print(
        f"Both primes: {moduli:,} moduli, {moduli - rectangles:,} by norm comparison, "
        f"{classes:,} classes on {rectangles} remaining moduli. Every maximum agrees."
    )


if __name__ == "__main__":
    main()
