#!/usr/bin/env python3
"""Certify the cross-field conjugate-pair case of the rational triple theorem.

The upper bound 991027 is Bilu, Gun and Tron, Proposition 2.1.
NumPy counts forms with integers. Acb proposes quadratic factors, which
are certified by polynomial multiplication over the integers.
"""

from collections import Counter
from math import isqrt, prod

import numpy as np
from flint import acb, acb_poly, arb, ctx, fmpz, fmpz_poly

from verify_cm_elementary import census, discriminant
from verify_cm_products import independent, round_coeffs, represented
from verify_cm_sums import reduced_forms, require


def class_numbers(limit=991027):
    """Count reduced forms and remove common divisors by Mobius inversion."""
    h = np.zeros(limit+1, dtype=np.int32)
    for a in range(1, isqrt(limit//3)+1):
        for b in range(a+1):
            d = 4*a*a-b*b
            h[d::4*a] += 2 if 0 < b < a else 1
            if d <= limit and 0 < b < a:
                h[d] -= 1  # Only b positive on a = c.
    for p in range(2, isqrt(limit)+1):
        if all(p % q for q in range(2, isqrt(p)+1)):
            h[p*p::p*p] -= h[1:limit//(p*p)+1].copy()
    for degree, count, largest in ((1, 13, 163), (2, 29, 427), (3, 25, 907)):
        ds = np.flatnonzero(h == degree)
        require(len(ds) == count and ds[-1] == largest, ("class-number list", degree))
    require(np.nonzero((0 < h) & (h <= 23))[0][-1] == 90787, "small class numbers")
    return h


def norm_data(d, h):
    H = fmpz_poly.hilbert_class_poly(-d)
    require(H.degree() == h and H[h] == 1, ("class polynomial", d))
    factors = {int(p): int(v) for p, v in abs(H[0]).factor()}
    require(prod(p**v for p, v in factors.items()) == abs(H[0])
            and all(fmpz(p).is_prime() for p in factors), ("norm factorization", d))
    return factors, {p: next(i for i, t in enumerate(H) if t % p) for p in factors}


def relative_norm(d, a):
    """Get 2*Norm(j) up to conjugation and overall sign."""
    H = fmpz_poly.hilbert_class_poly(-d)
    h = H.degree()
    roots = {1: [], -1: []}
    for l, b, c in reduced_forms(-d):
        v = represented(d, (l, b, c))
        sign = int(fmpz(discriminant(a)).jacobi(v))
        roots[sign].append((acb(-b, arb(d).sqrt()) / (2*l)).modular_j())
    U, V = [acb_poly.from_roots(t) for t in roots.values()]
    require(U.degree() == V.degree() == h//2, ("halves", d, a))
    A = round_coeffs((U[i]+V[i]).real for i in range(h//2+1))
    B = round_coeffs((U[i]-V[i]).real / arb(a).sqrt() for i in range(h//2+1))
    require(A.degree() == h//2 and A[h//2] == 2 and B and B.degree() < h//2
            and A*A-a*B*B == 4*H and H.gcd(B) == 1, ("exact splitting", d, a))
    return int(A[0]), abs(int(B[0]))


FINAL = {
    (55, 60): (5, [11, 29]),
    (56, 88): (2, [17, 41]),
    (192, 32): (2, [17, 23]),
    (192, 36): (3, [11, 23]),
    (195, 40): (5, [29]),
    (275, 60): (5, [11, 29]),
    (280, 120): (2, [23, 41]),
    (507, 52): (13, [3, 23]),
}


def main():
    ctx.prec = 512
    h = class_numbers()
    small, labels = census()
    norms, counts = {}, {}
    elementary = set()
    for d in map(int, np.nonzero(np.isin(h, [2, 4, 8, 16, 32]))[0]):
        forms = list(reduced_forms(-d))
        require(len(forms) == h[d], ("class count", d))
        ambiguous = sum(b == 0 or a == b or a == c for a, b, c in forms)
        if ambiguous == len(forms):
            elementary.add(d)
        if 2*ambiguous >= len(forms):
            norms[d], counts[d] = norm_data(d, len(forms))
    require(len(norms) == 407 and small.keys() == elementary and len(elementary) == 88,
            "order census")
    stages = Counter()
    survivors = set()
    for d in norms:
        if h[d] == 2:
            continue
        for e in small:
            if h[d] not in (h[e], 2*h[e]) or isqrt(d*e)**2 == d*e:
                continue
            stages["input"] += 1
            if any(d % (discriminant(a)*discriminant(-d*a)) for a in labels[e]):
                continue
            stages["quadratic"] += 1
            # The proof first excludes opposite exponents on the upper pair.
            # Otherwise these two valuations might cancel.
            if any(p not in norms[e] and 2*k < h[d] for p, k in counts[d].items()):
                continue
            if any(p not in norms[d] and k < h[e] for p, k in counts[e].items()):
                continue
            survivors.add((d, e))
    require(survivors == FINAL.keys(), ("remaining pairs", survivors))
    print("Pairs", dict(stages), "remaining", len(survivors))
    for (d, e), (a, primes) in FINAL.items():
        relative = {(j, a): relative_norm(j, a) for j in (d, e)}
        independent(a, primes, [d, e], norms, relative)
    print("PASS mixed fields and class number bound for the index-two case")


if __name__ == "__main__":
    main()
