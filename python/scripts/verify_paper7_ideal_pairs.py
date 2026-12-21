"""Check the primitive ideal Gram decomposition in Paper 07, split_lower.tex.

Enumerate the rows of R by lattice points. Independently construct the
smaller factor of each equal-norm pair from roots of the discriminant,
and multiply ideal classes by Gauss composition. All bounds are integral.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt


def reduced(a, b, c):
    """Reduce a positive form with the positive sign on boundary ties."""
    while True:
        t = (b+a-1) % (2*a) - a+1
        b, c = t, c+(t*t-b*b)//(4*a)
        if a <= c:
            return a, abs(b) if a == c else b, c
        a, b, c = c, -b, a


def compose(form, e, t):
    """Compose with [e,t,(t²+p)/(4e)] for odd e, using coprime leading terms."""
    a, b, c = form
    for j in range(e):
        u = a+b*j+c*j*j
        if gcd(u, e) == 1:
            v = b+2*c*j
            k = ((t-v)//2*pow(u, -1, e)) % e
            return reduced(u*e, v+2*u*k, (u*k*k+v*k+c)//e)
    raise ArithmeticError(f"No coprime representative for {form}, {e}")


def lattice_rows(p, X):
    """Reduced forms of discriminant -p, primitive vectors up to sign."""
    rows, inverse = defaultdict(list), {}
    for a in range(1, isqrt(p//3)+1):
        for b in range(1-a, a+1):
            c, rem = divmod(p+b*b, 4*a)
            if rem or a > c or (a == c and b < 0):
                continue
            form = a, b, c
            inverse[form] = reduced(a, -b, c)
            # 4a n = (2a x + b y)^2 + p y^2.
            for y in range(isqrt(4*a*X//p)+1):
                h = isqrt(4*a*X-p*y*y)
                for x in range(-((h+b*y)//(2*a)), (h-b*y)//(2*a)+1):
                    if (y or x > 0) and gcd(x, y) == 1:
                        rows[a*x*x+b*x*y+c*y*y].append(form)
    if len(inverse) % 2 != 1 or any(inverse[B] != A for A, B in inverse.items()):
        raise ArithmeticError(f"Bad class inverses at {p}")
    # Each split prime gives two choices for a full prime power.
    # An inert prime precludes primitivity, and X < p excludes ramification.
    counts = [1]*(X+1)
    for q in range(2, X+1):
        if counts[q] == 1:  # no smaller prime divisor
            factor = 2 if pow(q, (p-1)//2, p) == 1 else 0
            for n in range(q, X+1, q):
                counts[n] *= factor
    for n in range(1, X+1):
        if len(rows.get(n, ())) != counts[n]:
            raise ArithmeticError(f"Wrong primitive ideal count at {p=}, {n=}")
    return rows, inverse


def check(p, M, X, rows, inverse):
    Y = isqrt(isqrt(X))
    gram = Counter(pair for n, row in rows.items() if 2*n > X and gcd(n, 2*M) == 1
                   for pair in product(row, repeat=2))
    small, large = Counter(), Counter()
    for e in range(1, isqrt(X)+1, 2):
        if gcd(e, M) != 1:
            continue
        roots = [t for t in range(1, 2*e, 2) if (p+t*t) % (4*e) == 0]
        classes = [reduced(e, t, (p+t*t)//(4*e)) for t in roots]
        if Counter(classes) != Counter(rows.get(e, ())):
            raise ArithmeticError(f"Root and lattice counts differ at {p}, norm {e}")
        # e is the smaller norm. Interchanging the factors inverts B.
        part = small if e <= Y else large
        for t in roots:
            for d in range(max(e, X//(2*e))+1, X//e+1):
                if gcd(d, 2*M*e) != 1:
                    continue
                for D in rows.get(d, ()):
                    A, B = compose(D, e, t), compose(D, e, -t)
                    part[A, B] += 1

    def both_orders(part):
        return part + Counter({(A, inverse[B]): n for (A, B), n in part.items()})

    remainder = both_orders(large)
    if not gram or gram != both_orders(small) + remainder:
        raise ArithmeticError(f"Incorrect pair decomposition at {p=}, {M=}")
    # Each choice of the smaller factor leaves at most six directions
    # modulo sign for the other factor, by angular separation >= pi/6.
    if max(remainder.values(), default=0) > 12:
        raise ArithmeticError(f"Remainder bound failed at {p=}, {M=}")
    print(f"{p=:6} {M=:2} H={len(inverse):3} pairs={gram.total():4} "
          f"S={small.total():4} remainder={remainder.total():4}")


def main():
    cases = {223: (2,), 1031: (2,), 10007: (2,), 50023: (2,),
             249971: (1, 6, 14, 15, 30), 250007: (1, 2, 6, 10, 15, 30, 35)}
    for p, levels in cases.items():
        X = bisect_right(range(p+1), p*p, key=lambda x: x**3)-1
        rows, inverse = lattice_rows(p, X)
        for M in levels:
            check(p, M, X, rows, inverse)


if __name__ == "__main__":
    main()
