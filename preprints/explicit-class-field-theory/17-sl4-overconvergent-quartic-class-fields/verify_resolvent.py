#!/usr/bin/env python3
"""Verify the sextic unit indices in resolvent_index.tex.

Read the Gaussian quartics independently of verify_global_units.py. Compute
pair products by an exterior-square matrix, and test the two signed square
roots by exact factorization. For Gaussian norm one, cross-check via a
bounded integral cubic coefficient calculation with no polynomial factoring.
"""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from flint import fmpz_mat, fmpz_poly


DATA = Path(__file__).resolve().parent / "results" / "global_units.json"
X = fmpz_poly([0, 1])
EXPECTED = {
    # (real part of a, imaginary part of a, b) -> sign, r, s, t
    (-4, -2, 5): (-1, 1, -24, -36),
    (-4, -2, 10): (1, 2, -30, -72),
    (-4, -1, 8): (-1, 2, -21, -18),
    (-4, -1, 11): (-1, 1, -21, 18),
    (-4, -1, 16): (1, 2, -33, -72),
    (-2, -2, -7): (-1, 1, -30, -36),
    (-2, -1, 13): (1, 1, -33, -36),
}


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def product(v, w):
    a, b = v
    c, d = w
    return a*c - b*d, a*d + b*c


def exterior_polynomial(field):
    """Polynomial of 9^t z from the six pair products of roots of g."""
    w, a, b = (tuple(field[name]) for name in ("zeta", "a", "b"))
    require(w in ((1, 0), (-1, 0), (0, 1), (0, -1)), "Gaussian norm")
    require(b == product(w, (b[0], -b[1])), "Gaussian symmetry")
    g = [product((81, 0), w), product(w, (9*a[0], -9*a[1])), b, a, (1, 0)]
    re, im = (fmpz_poly([c[j] for c in g]) for j in (0, 1))
    trace = field["trace_polynomial_ascending"]
    require(re**2 + im**2 == sum(c*X**(4-j)*(X*X+9)**j for j, c in enumerate(trace)),
            "inconsistent trace polynomial")

    C = [[(int(j == k+1), 0) for k in range(3)] + [(-x, -y)]
         for j, (x, y) in enumerate(g[:4])]
    pairs = list(combinations(range(4), 2))
    real, imag = fmpz_mat(6, 6), fmpz_mat(6, 6)
    for r, (j, k) in enumerate(pairs):
        for s, (l, m) in enumerate(pairs):
            h, i = product(C[j][l], C[k][m])
            u, v = product(C[j][m], C[k][l])
            real[r, s], imag[r, s] = h-u, i-v

    # Apply the realification of the exterior square, then the scalar i
    # and/or squaring in the two nontrivial norm cases.
    def block(R, I):
        return fmpz_mat([u+v for u, v in zip(R.tolist(), (-I).tolist())]
                        + [u+v for u, v in zip(I.tolist(), R.tolist())])

    t = 2 if w[1] else 1
    Z = block(real, imag)
    if t == 2:
        Z = Z*Z
    if w != (1, 0):
        identity = fmpz_mat([[int(j == k) for k in range(6)] for j in range(6)])
        Z = block(fmpz_mat(6, 6), identity)*Z
    cp = Z.charpoly()
    factors = cp.factor()[1]
    require(len(factors) == 1, "unexpected rational orbit")
    F = factors[0][0]
    require(F.degree() == 6 and F*F == cp, "sextic characteristic polynomial")
    check_local(F, 9**t)
    return F, t


def check_local(F, q):
    """Check reciprocity and Newton polygon for q times a norm-one unit."""
    require(F[6] == 1 and F[0] == q**6 and F[5] % 3, "Newton endpoints")
    for j in range(1, 4):
        require(F[j] == q**(6-2*j)*F[6-j], "reciprocity")
    for j in range(1, 6):
        require(F[j] % q**(5-j) == 0, "Newton polygon bound")


def cubic_search(a, b, m):
    """All possible cubics for 3(y + 1/y), y^2 = sign*z in the sextic."""
    for sign in (-1, 1):
        for r in range(18):
            s, rem = divmod(r*r-54-sign*m, 2)
            if rem:
                continue
            c = 18*(a if sign == 1 else b)
            for t in sorted({c, -c}):
                if s*s - 2*r*t == 648 + 36*sign*m + 9*(a*a + b*b):
                    yield sign, r, s, t


def main():
    fields = json.loads(DATA.read_text())
    seen, roots, histogram = set(), {}, Counter()
    for row in fields:
        w = tuple(row["zeta"])
        key = (w, tuple(row["a"]), tuple(row["b"]))
        require(key not in seen, "duplicate Gaussian quartic")
        seen.add(key)
        F, t = exterior_polynomial(row)
        if w[1]:
            conjugate = dict(row)
            for name in ("zeta", "a", "b"):
                x, y = row[name]
                conjugate[name] = [x, -y]
            require(exterior_polynomial(conjugate) == (F(-X), t),
                    "inconsistent Gaussian orientation")
        signs = []
        for sign in (-1, 1):
            factors = F(sign*X**2).factor()[1]
            degrees = sorted((f.degree(), n) for f, n in factors)
            require(degrees in ([(12, 1)], [(6, 1), (6, 1)]), "square test degrees")
            if len(factors) == 2:
                for f, _ in factors:
                    check_local(f, 3**t)
                signs.append(sign)
        require(len(signs) <= 1, "both signs admit a square root")
        if w == (1, 0):
            a, b = row["a"]
            m = row["b"][0]
            G = [324*m-162*(a*a-b*b), 9*(a*a+b*b)-324, -m, 1]
            require(F == sum(c*X**(3-j)*(X**2+81)**j for j, c in enumerate(G)),
                    "trace cubic mismatch")
            solutions = list(cubic_search(a, b, m))
            require([sol[0] for sol in solutions] == signs, "cubic and sextic tests disagree")
            if solutions:
                roots[a, b, m] = solutions[0]
        else:
            require(not signs, "Gaussian norm obstruction failed")
        histogram[(1 if w == (1, 0) else 2*t, t if signs else 2*t)] += 1
    require(roots == EXPECTED, "exceptional cubic coefficients")
    require(histogram == {(1, 1): 7, (1, 2): 36, (2, 2): 47, (4, 4): 78},
            "resolvent index table")
    print(f"{len(fields)} sextics, {2*len(fields)} signed square tests")
    for (order, index), count in sorted(histogram.items()):
        print(f"ord(w)={order}, d/e={index}: {count}")
    for coeff, sol in sorted(roots.items()):
        print(coeff, "->", sol)


if __name__ == "__main__":
    main()
