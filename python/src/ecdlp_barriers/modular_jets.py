"""Paper 07. Exact expansion ranks for the prime-level cocycle span.

Use the width-p cusp with marked point tau/p. A row is the expansion
of a ratio of weight-one forms, with the largest allowed pole removed.
The degree of the pole divisor gives an injective truncation over Q.
"""

from flint import fmpz_mat, fmpz_poly
from sympy import isprime, primerange


def _inverse(poly, length):
    """Truncated reciprocal over Z for a polynomial with constant +/-1."""
    assert abs(poly[0]) == 1
    v = fmpz_poly([poly[0]])
    n = 1
    while n < length:
        n = min(2*n, length)
        v = v.mul_low(2 - poly.mul_low(v, n), n)
    assert poly.mul_low(v, length) == 1
    return v


def expansion_matrix(p):
    """Return integral jets of 2p Z_j/(Z_{i-1}+Z_{i+1}-2 Z_i)."""
    if p < 5 or not isprime(p):
        raise ValueError("Expected a prime level at least five")
    h = (p-1)//2
    degree = h*(h-1)//2
    length = degree+1
    # z_j = 2p Z_j/(2 pi i). The exponential variable is exp(2 pi i tau/p).
    z = []
    for j in range(1, h+1):
        a = [2*j-p] + [0]*(degree+h)
        for sign in (-1, 1):
            for r in range((sign*j) % p, len(a), p):
                for n in range(r, len(a), r):
                    a[n] -= 2*p*sign
        z.append(fmpz_poly(a))

    rows = []
    for i in range(2, h+1):
        den = z[i-2] + (z[i] if i < h else -z[-1]) - 2*z[i-1]
        assert all(den[k] == 0 for k in range(i-1)) and den[i-1] == -2*p
        # The second difference has zero constant and is divisible by 2p.
        shifted = den.right_shift(i-1)
        integral = fmpz_poly([a//(2*p) for a in shifted.coeffs()])
        assert integral * (2*p) == shifted
        inv = _inverse(integral, length)
        for numerator in z:
            jet = inv.mul_low(numerator, length).left_shift(h-i)
            rows.append([jet[k] for k in range(length)])
    return fmpz_mat(rows)


def certify_span_ranks(bound=59):
    """Full characteristic-zero ranks, including defects in the RR bound."""
    report = {}
    for p in primerange(5, bound+1):
        p = int(p)
        matrix = expansion_matrix(p)
        dim = (p*p-1)//12
        rank = matrix.rank()
        assert 0 < rank <= dim
        report[str(p)] = {"entries": matrix.nrows(), "jet_length": matrix.ncols(),
                          "dimension": dim, "rank": rank, "deficit": dim-rank}
    return report
