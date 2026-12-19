#!/usr/bin/env python3
"""Check the dominance constants and a nonabelian completely normal example."""

from fractions import Fraction
from itertools import permutations, product
from math import factorial

from flint import fmpz, fmpz_poly, nmod_mat

from verify_cm_sums import require


def bounds():
    a, t = Fraction(157, 100), Fraction(374, 100)
    require(t*t < 14 and sum((a*t)**j/factorial(j) for j in range(13)) > 350,
            "exponential bound")
    require(Fraction(350**2, 350**2-2079) < Fraction(102, 100), "denominator")

    def integral(b, z):
        return 2*(t**3/b + 3*t*t/b**2 + 6*t/b**3 + 6/b**4)/z

    total = Fraction(102, 500)*(integral(a, 350) + 2079*integral(2*a, 350**2))
    require(total < Fraction(22, 100), "integral bound")
    require((1-Fraction(22, 1600))**16 > Fraction(4, 5), "product bound")


def mul(g, h):
    return tuple(g[0][j] for j in h[0]), g[1]*h[1]


def subgroups():
    group = list(product(permutations(range(3)), (1, -1)))
    trivial = frozenset([group[0]])
    seen = {trivial}
    queue = [trivial]
    for S in queue:
        for g in group:
            if g in S:
                continue
            U = set(S) | {g}
            while True:
                V = {mul(x, y) for x in U for y in U}
                if V == U:
                    break
                U = V
            T = frozenset(U)
            if T not in seen:
                seen.add(T)
                queue.append(T)
    require(len(seen) == 16 and frozenset(group) in seen, "subgroups")
    return seen


def main():
    bounds()
    H = fmpz_poly.hilbert_class_poly(-23)
    J = fmpz_poly.hilbert_class_poly(-92)
    Y = fmpz_poly([3653750, -1487, 1])
    require(H.degree() == J.degree() == 3 and H.discriminant() < 0 and
            J.discriminant() < 0 and J(Y) % H == 0, "principal root identity")
    require(fmpz_poly.hilbert_class_poly(-4) == fmpz_poly([-1728, 1]), "order -4")
    sets = subgroups()
    p = 5237
    require(fmpz(p).is_prime(), "prime modulus")
    roots = (3562, 990, 2014)
    require(all(int(H(x)) % p == 0 for x in roots), "split reduction")
    require((369**2+1) % p == 0, "imaginary unit")
    w = next(j for j in range(p) if (j*j+23) % p == 0)
    count = 0
    for r, i, u, v in product(roots, (369, -369), (w, -w), (1, -1)):
        xs = (r,) + tuple(x for x in roots if x != r)

        def value(g):
            perm, sign = g
            inv = sum(perm[a] > perm[b] for a in range(3) for b in range(a+1, 3))
            x = xs[perm[0]]
            imag, radical = i*sign, (-1)**inv*u
            R = 1 + 3*imag + 9*radical + 27*v*imag*radical
            return (1728*x*int(Y(x))*R) % p

        for S in sets:
            M = nmod_mat([[value(mul(g, h)) for h in S] for g in S], p)
            require(M.det() != 0, ("singular", p, r, i, u, v, len(S)))
            count += 1
    print("PASS dominance and", count, "normal basis determinants modulo", p)


if __name__ == "__main__":
    main()
