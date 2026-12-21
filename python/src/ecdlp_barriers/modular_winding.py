"""Exact winding ranks and good Hecke spectra for the prime levels of Paper 07.

The computation uses only the plus Manin relations over Q, the double coset
formula on the winding path and the Sturm bound. The finite-field samples
and elliptic-curve labels do not enter.
"""
from functools import lru_cache
import json
from math import gcd

from sympy import Matrix, Poly, eye, symbols

X = symbols("x")


def winding(level):
    """Return rank and characteristic polynomials for a squarefree level prime to 15."""
    if level <= 1 or gcd(level, 15) != 1:
        raise ValueError("Require a level greater than 1 prime to 15.")
    units = [u for u in range(level) if gcd(u, level) == 1]

    def canonical(c, d):
        return min(((c*u) % level, (d*u) % level) for u in units)

    rows = sorted({canonical(c, d) for c in range(level) for d in range(level)
                   if gcd(c, d, level) == 1})
    ncosets = len(rows)
    positions = {row: i for i, row in enumerate(rows)}
    standard = eye(ncosets)

    def index(c, d):
        return positions[canonical(c, d)]

    def basis(c, d):
        return standard.row(index(c, d))

    relations = []
    for c, d in rows:
        relations.extend([
            basis(c, d) + basis(d, -c),
            basis(c, d) + basis(d, -c-d) + basis(-c-d, c),
            basis(c, d) - basis(-c, d),
        ])
    # The kernel of the relation matrix is the dual of the plus quotient.
    dual = Matrix.hstack(*Matrix.vstack(*relations).nullspace())

    @lru_cache(maxsize=None)
    def segment(b, d):
        # Manin expansion of {b/d, infinity}. The consecutive convergents are
        # taken in reverse order, with a sign on one column to fix determinant.
        r, s = 1, 0
        sign = 1
        total = 0*dual.row(0)
        while d:
            q, rem = divmod(b, d)
            r, s = s, r+q*s
            total += dual.row(index(sign*r, s))
            b, d, sign = d, rem, -sign
        return total

    @lru_cache(maxsize=None)
    def winding_symbol(n):
        return sum((segment(b, d) for d in range(1, n+1)
                    if n % d == 0 and gcd(n//d, level) == 1 for b in range(d)),
                   0*dual.row(0))

    @lru_cache(maxsize=None)
    def filtered(n):
        # (T_3 - 4) T_n {0,infinity} is a closed cycle.
        v = winding_symbol(3*n)-4*winding_symbol(n)
        if n % 3 == 0:
            v += 3*winding_symbol(n//3)
        return v

    sturm_bound = ncosets//6
    U = Matrix.vstack(*(filtered(n) for n in range(1, sturm_bound+1)))
    row_indices = U.T.rref()[1]
    h = len(row_indices)
    out = {"level": level, "index": ncosets, "sturm_bound": sturm_bound, "winding_rank": h}
    W = U.extract(row_indices, range(dual.cols))
    pivots = W.rref()[1]
    inverse = W.extract(range(h), pivots).inv()
    for ell in (3, 5):
        if not h:
            out[f"T{ell}"] = Poly(1, X)
            continue
        images = []
        for j in row_indices:
            n = j+1
            v = filtered(ell*n)
            if n % ell == 0:
                v += ell*filtered(n//ell)
            images.append(v)
        G = Matrix.vstack(*images)
        H = G.extract(range(h), pivots)*inverse
        if H*W != G:
            raise AssertionError(f"Unstable winding space at level {level} and T{ell}")
        out[f"T{ell}"] = Poly(H.charpoly(X).as_expr(), X, domain="ZZ")
    return out


def certify_winding_ranks():
    """Compute the prime and twice-prime spectra and compare all spectra in Paper 07."""
    expected = {
        7: (0, 1, X+2, X),
        11: (1, 2, X+1, X-1),
        13: (0, 2, (X-1)*(X+3), (X+1)*(X+3)),
        29: (2, 5, (X+1)*(X**2-2*X-1), (X-1)*(X+1)**2),
        37: (1, 6, (X-1)*(X**2-3*X-1)*(X**2+X-1), X*(X**2-X-11)*(X**2+X-3)),
        59: (5, 13,
             (X-2)**2*(X+1)*(X**5+2*X**4-8*X**3-11*X**2+13*X-1),
             (X-2)*(X-1)*(X+2)*(X**5-2*X**4-14*X**3+23*X**2+19*X+1)),
    }
    result = {}
    for p, (h1, h2, expected3, expected5) in expected.items():
        low, high = winding(p), winding(2*p)
        if (low["winding_rank"], high["winding_rank"]) != (h1, h2):
            raise AssertionError(f"Wrong winding rank for p={p}")
        entry = {"sturm_bounds": [low["sturm_bound"], high["sturm_bound"]],
                 "winding_ranks": [h1, h2], "parabolic_rank": h2-h1}
        for op, predicted in (("T3", expected3), ("T5", expected5)):
            selected = high[op].exquo(low[op])
            if selected != Poly(predicted, X):
                raise AssertionError(f"Wrong {op} polynomial for p={p}")
            entry[op + "_coefficients_descending"] = [int(c) for c in selected.all_coeffs()]
        result[str(p)] = entry
    return result


if __name__ == "__main__":
    print(json.dumps(certify_winding_ranks(), indent=2))
