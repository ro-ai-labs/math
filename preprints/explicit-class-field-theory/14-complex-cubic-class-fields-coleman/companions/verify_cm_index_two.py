#!/usr/bin/env python3
"""The index-two step of the three-factor classification, top d <= 100000."""

from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt

from flint import acb, arb, ctx, fmpz_poly

from verify_cm_mixed import class_numbers
from verify_cm_sums import require


def forms(d):
    for a in range(1, isqrt(d//3)+1):
        for b in range(d % 2, a+1, 2):
            c, r = divmod(b*b+d, 4*a)
            if r or c < a or gcd(a, b, c) != 1:
                continue
            yield a, b, c
            if 0 < b < a < c:
                yield a, -b, c


def reduce_form(d, a, b):
    while True:
        b -= (b+a-1)//(2*a)*(2*a)
        c, r = divmod(b*b+d, 4*a)
        require(not r, ("invalid form", d, a, b))
        if a <= c:
            return a, abs(b) if a == c else b, c
        a, b = c, -b


def extend(form, d, g):
    """Extend ideals from level -d to -g with d=t^2 g."""
    if d == g:
        return form
    a, b, c = form
    t = isqrt(d//g)
    require(t*t*g == d, ("levels", d, g))
    # Replace Q(X,Y) by Q(X,kX+Y) to ensure a is prime to t.
    for k in range(t):
        A = a+b*k+c*k*k
        if gcd(A, t) == 1:
            B = b+2*c*k
            parity = g % 2
            require((B-t*parity) % 2 == 0, ("parity", d, g))
            B0 = parity+2*(((B-t*parity)//2)*pow(t, -1, A) % A)
            return reduce_form(g, A, B0)
    raise ArithmeticError(("coprime representative", form, t))


@lru_cache(maxsize=256)
def logs(d):
    y = arb(d).sqrt()
    data = {}
    for form in forms(d):
        a, b, c = form
        data[form] = abs((acb(-b, y)/(2*a)).modular_j()).log() if b >= 0 else data[a, -b, c]
    return data


def skew(x):
    avg = sum(x)/len(x)
    w = [v-avg for v in x]
    second = sum(v*v for v in w)
    third = sum(v*v*v for v in w)
    require(second > 0, "zero variance")
    return (third*third)/(second*second*second)


def special(d, e):
    # At a fixed prime above p, k of the h upper roots reduce to zero.
    # A two-element fibre cannot meet every translate when 2k < h.
    A, B = (fmpz_poly.hilbert_class_poly(-i) for i in (d, e))
    for p, _ in abs(A[0]).factor():
        if B[0] % p:
            k = next(i for i, c in enumerate(A) if c % p)
            if 0 < 2*k < A.degree() and p.is_prime():
                return int(p), k
    return None


def main():
    ctx.prec = 96
    H = class_numbers()
    counts = Counter()
    for d, h in enumerate(H[:100001]):
        if h % 2 or h < 4:
            continue
        for a, b in [(1, 4), (1, 9), (1, 16), (4, 9), (1, 36)]:
            e, r = divmod(a*d, b)
            if r or H[e]*2 != h:
                continue
            g = gcd(d, e)
            if H[g] != H[e]:
                counts["not-nested"] += 1
                continue
            if h >= 8:
                Y = defaultdict(list)
                for form, v in logs(d).items():
                    Y[extend(form, d, g)].append(v)
                require(len(Y) == H[e] == len(logs(e)) and all(len(w) == 2 for w in Y.values()),
                        ("fibres", d, e))
                if not skew([sum(w) for w in Y.values()]).overlaps(skew(list(logs(e).values()))):
                    counts["arch"] += 1
                    continue
            require(special(d, e) is not None, ("no certificate", d, e, h))
            counts["prime"] += 1
    require(counts == {"not-nested": 925, "arch": 9416, "prime": 37}, counts)
    print("PASS index two", dict(counts))


if __name__ == "__main__":
    main()
