"""Independent exact checks of the odd-rank period calculation in Paper 06.

Compute the columns of the resolvent by powers of R. No adjugate formula,
elliptic evaluations, floating-point arithmetic or saved data are used.
"""
from fractions import Fraction
from itertools import combinations, permutations
import json
from math import prod


def _step(row, diagonal):
    """Right multiply by diag(diagonal) plus the cyclic lower shift."""
    return tuple(x*a + row[(i+1) % len(row)] for i, (x, a) in enumerate(zip(row, diagonal)))


def _determinant(diagonal):
    """Coefficients of det(I - eR) from tr(R^j) by Newton's identities."""
    n = len(diagonal)
    rows = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    traces = []
    coeffs = [1]
    for j in range(1, n+1):
        rows = [_step(row, diagonal) for row in rows]
        traces.append(sum(rows[i][i] for i in range(n)))
        t = -sum(c*p for c, p in zip(coeffs, reversed(traces)))
        quotient, remainder = divmod(t, j)
        if remainder:
            raise AssertionError("Nonintegral determinant coefficient")
        coeffs.append(quotient)
    return coeffs


def _constant_term(m, diagonal, determinant):
    """CT 1/(det(I-eR) * product_j (m^t (I-eR)^(-1))_j)."""
    n = len(m)
    powers = [m]
    for _ in range(1, n):
        powers.append(_step(powers[-1], diagonal))
    starts = [next(i for i, x in enumerate(col) if x) for col in zip(*powers)]
    degree = sum(starts)
    while len(powers) <= degree + max(starts):
        powers.append(_step(powers[-1], diagonal))

    # First strip off each column's actual initial power, then truncate.
    den = determinant[:degree+1] + [0]*max(0, degree+1-len(determinant))
    for j, first in enumerate(starts):
        den = [sum(den[i]*powers[first+k-i][j] for i in range(k+1))
               for k in range(degree+1)]
    inv = [Fraction(1, den[0])]
    for k in range(1, degree+1):
        inv.append(-sum(den[i]*inv[k-i] for i in range(1, k+1))/den[0])
    return inv[degree]


def _verify_rank(shifts, other):
    # These real shifts are divisible by 2+i. R has diagonal -conj(s_j).
    n = len(shifts)
    axes = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    covectors = axes + other
    alternating = [Fraction() for _ in covectors]
    fixed_last = Fraction()
    count = 0
    for indices in permutations(range(n)):
        sign = (-1)**sum(i > j for i, j in combinations(indices, 2))
        diagonal = tuple(-shifts[i] for i in indices)
        determinant = _determinant(diagonal)
        for k, m in enumerate(covectors):
            signed = sign*_constant_term(m, diagonal, determinant)
            alternating[k] += signed
            if k < n and indices[-1] == n-1:
                fixed_last += signed
            count += 1

    vandermonde = prod(b-a for a, b in combinations(shifts, 2))
    average = sum(alternating[:n])/n
    if not vandermonde or alternating[:n] != [vandermonde]*n:
        raise AssertionError("Unexpected one-coordinate alternation")
    if average != fixed_last or any(alternating[n:]):
        raise AssertionError("Cyclic reduction or multi-coordinate cancellation failed")
    return {
        "shifts": list(shifts),
        "vandermonde": vandermonde,
        "axis_average": int(average),
        "fixed_last_axis_sum": int(fixed_last),
        "zero_alternation_covectors": [list(m) for m in other],
        "constant_terms_checked": count,
    }


def verify_alternation() -> dict:
    """Check all axes and sparse and full covectors in dimensions 3 and 5."""
    return {
        "3": _verify_rank((0, 5, -10), [
            (2, -3, 0), (1, 0, 2), (1, -2, 3),
        ]),
        "5": _verify_rank((0, 5, -10, 20, 15), [
            (2, -3, 0, 0, 0), (1, 0, 2, 0, 0),
            (1, 2, -3, 0, 0), (0, 1, 0, 2, -3), (1, -2, 3, -4, 5),
        ]),
    }


if __name__ == "__main__":
    print(json.dumps(verify_alternation(), sort_keys=True))
