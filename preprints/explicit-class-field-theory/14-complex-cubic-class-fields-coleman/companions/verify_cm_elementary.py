#!/usr/bin/env python3
"""Finite certificate for the sharp additive bound and the exceptional field.

Run python3 -BO verify_cm_elementary.py with python-flint 0.9.0.
The proof of completeness uses Bilu, Gun and Tron, Proposition 2.11
and its proof. No table of class polynomials or genus characters is input.
"""

from math import gcd, isqrt

from flint import arb, ctx, fmpz_poly

from verify_cm_sums import reduced_forms, require


def elementary(d):
    """Class number if every primitive reduced class is its own inverse."""
    h = 0
    for a, b, c in reduced_forms(-d):
        if b and a != b and a != c:
            return 0
        h += 1
    return h


def primes(limit):
    return [p for p in range(2, limit+1)
            if all(p % q for q in range(2, isqrt(p)+1))]


def supported_fields(classes):
    """Exclude any large elementary fundamental discriminant supported here."""
    support = [p for p in primes(max(classes)) if any(d % p == 0 for d in classes)]
    require(len(support) == 18 and support[0] == 2 and max(support) == 89, support)
    require(all(sum(d % p == 0 for p in support if p >= 29) <= 1
                for d in classes), "two large primes")
    print("Prime support", support)
    tests = primes(107)
    odd = [1]
    for p in support[1:]:
        odd += [n*p for n in odd]
    count = 0
    for n in odd:
        for D in (n if n % 4 == 3 else 4*n, 8*n):
            if D <= 5460:
                continue
            require(any(4*p*p < D and
                        ((-D) % 8 == 1 if p == 2 else pow(-D, (p-1)//2, p) == 1)
                        for p in tests), ("no split witness", D))
            count += 1
    require(count == 261742, count)
    print("Supported fundamental discriminants above 5460 excluded", count)


def squarefree_part(n):
    return next(n//(i*i) for i in range(isqrt(n), 0, -1) if n % (i*i) == 0)


def discriminant(n):
    a = (1 if n > 0 else -1)*squarefree_part(abs(n))
    return a if a % 4 == 1 else 4*a


def quadratic_data(d, h):
    chars = {a for a in range(2, d+1) if d % a == 0 and squarefree_part(a) == a
             and d % (discriminant(a)*discriminant(-d*a)) == 0}
    require(len(chars) == h-1, ("characters", d, h, chars))
    return chars


def additive(classes, chars):
    require(chars[228] == {3, 19, 57} and
            all(not (chars[e] & {19, 57}) for e in classes if e <= 240 and e != 228),
            "isolation of 228")
    q = {d: (arb.pi()*arb(d).sqrt()).exp() for d in classes}
    for m in (1, 2):
        upper = {}
        for d, h in sorted(classes.items()):
            error = (h-1)*(q[d].sqrt()+2079)**m
            lower = ((q[d]-2079)**m - error)/h
            require(lower > 0, ("lower bound", d))
            require(all(q[e]+2079 < q[d]-2079 for e in upper), ("ordering", d))
            if d != 40 or m != 1:
                good = 0
                for a in chars[d]:
                    total = sum(v for e, v in upper.items() if a in chars[e]
                                and (d, e) != (240, 228))
                    if (25*total < 4*lower if m == 1 else 10*total < lower):
                        good += 1
                require(2*good >= h, ("dominance", d, m, good))
            upper[d] = ((q[d]+2079)**m + error)/h
    rows = [d for d in sorted(classes) if d <= 40 and 5 in chars[d]]
    require(rows == [15, 20, 35, 40], rows)
    b = []
    for d in rows:
        H = fmpz_poly.hilbert_class_poly(-d)
        r = isqrt(H.discriminant()//5)
        require(H.degree() == 2 and H.discriminant() == 5*r*r, ("quadratic", d))
        b.append(r)
    require(b == [85995, 565760, 52756480, 190356480], b)
    g = gcd(b[-1], sum(b[:-1]))
    ratio = (b[-1]//g, sum(b[:-1])//g)
    require(ratio == (12690432, 3560549), ratio)
    print("Sharp coefficient ratio", ratio)


def census():
    all_classes = {d: h for d in range(3, 7393) if d % 4 in (0, 3)
                   and (h := elementary(d))}
    classes = {d: h for d, h in all_classes.items() if h > 1}
    require((len(all_classes), len(classes), max(classes.values())) == (101, 88, 16),
            "elementary list")
    chars = {d: quadratic_data(d, h) for d, h in classes.items()}
    require((len(set.union(*chars.values())), sum(map(len, chars.values()))) == (80, 338),
            "character counts")
    return classes, chars


def main():
    ctx.prec = 256
    classes, chars = census()
    supported_fields(classes)
    additive(classes, chars)
    print("PASS 88 orders, 80 characters, 338 incidences")


if __name__ == "__main__":
    main()
