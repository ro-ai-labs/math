"""Finite checks for the general octic proof and the seven-cycle alternative.

The affine group of F_8 tests the difference between orbits of subsets
and orbits with one index distinguished. No classification of groups is used.
The trace, projection and genus arguments are mathematical inputs.
"""

from itertools import combinations
from fractions import Fraction
from math import comb, gcd

from flint import fmpz_poly, nmod_poly


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def multiply_by_t(x):
    # Polynomial basis 1, t, t^2 over F_2, with t^3 + t + 1 = 0.
    return (x << 1) ^ (0b1011 if x & 4 else 0)


def affine_group():
    linear = tuple(range(8))
    for _ in range(7):
        for b in range(8):
            yield tuple(x ^ b for x in linear)
        linear = tuple(multiply_by_t(x) for x in linear)
    require(linear == tuple(range(8)), "multiplicative order")


def orbit(points, group):
    return {frozenset(g[x] for x in points) for g in group}


def incidence():
    group = list(affine_group())
    stab = [g for g in group if g[0] == 0]
    require(len(set(group)) == 56 and len(stab) == 7, "affine group")
    pair = {0, 1}
    triple = {0, 1, 2}
    full = sum(pair <= t for t in orbit(triple, group))
    fixed = sum(pair <= t for t in orbit(triple, stab))
    require((full, fixed) == (6, 2), "distinguished coordinate")
    for size, minimum in enumerate((6, 3, 15, 15, 6), start=3):
        for indices in combinations(range(8), size):
            sets = orbit(indices, group)
            require(sum(0 in t for t in sets) >= 7, "one index")
            require(sum(pair <= t for t in sets) >= minimum, "two indices")

    # All choices of the other three zeros in the seven-cycle.
    for indices in combinations(range(1, 8), 3):
        sets = orbit(indices, stab)
        require(len(sets) == 7, "cyclic orbit")
        for j in range(1, 8):
            require(sum(j in t for t in sets) == 3, "triple incidence")
        for i, j in combinations(range(1, 8), 2):
            require(any(t.isdisjoint((i, j)) for t in sets), "quadric test")
    print(f"Triple incidences through a pair: full {full}, stabilizer {fixed}")
    print("All 35 cyclic configurations cover every two-coordinate support")


def genus():
    cases = 0
    for e in range(2, 7):
        for a in range(1, e + 1):
            if e % a:
                continue
            n = e // a
            for f in range(1, 12):
                m = 2*e + f - 8
                if m < 1:
                    continue
                lower = 1 + 8*(e-1) - m
                upper = a*comb(n-1, 2) + (a-1)*(m-1) - 8*comb(a, 2)
                require(lower > upper, (e, a, n, f, lower, upper))
                cases += 1
    print(f"Genus bounds incompatible in {cases} cases")


def example():
    # Factorization over F_41 supplies an unramified Frobenius of order 7.
    f = nmod_poly([2, 2, 0, 0, 0, 0, 0, 0, 1], 41)
    quotient, remainder = divmod(f, nmod_poly([6, 1], 41))
    require(not remainder and quotient.degree() == 7, "linear factor")
    x = nmod_poly([0, 1], 41)
    require((x**41-x).gcd(quotient).degree() == 0, "linear root in septic")
    residue = x
    for _ in range(7):
        residue = residue**41 % quotient
    require(residue == x, "septic must divide x^(41^7)-x")
    print("x^8 + 2x + 2 has distinct factor degrees 1,7 modulo 41")


def degree_five():
    """The eight branch values give the actual exceptional tuple (3,1)."""
    t = fmpz_poly([0, 1])
    n, d = t**5 + 5*t, t**4 + 1
    h = n.derivative()*d - n*d.derivative()
    require(h == t**8 - 10*t**4 + 5, "critical polynomial")
    require(all(h[i] % 5 == 0 for i in range(8)) and h[0] % 25 != 0,
            "Eisenstein at five")
    f = t**8 - 125*t**4 + 3125
    require(f.resultant(f.derivative()) != 0 and n.resultant(d) != 0,
            "separable values and coprime map")
    # The resultant as a polynomial of z has degree at most eight.
    for z in range(-4, 5):
        require(h.resultant(n-z*d) == 2**16*f(z), "critical value polynomial")
    require(len(f.factor()[1]) == 1, "critical orbit")
    require((n**8 - 125*n**4*d**4 + 3125*d**8) % (h*h) == 0, "double zeros")
    print("Degree-five cover, eight simple critical values and resultant verified")


def general_cases():
    """Use only the inequalities proved in the text, including transitivity."""
    for w in (1, 2):
        sizes = [k for k in range(2, 8) if k//gcd(k, 8) <= w]
        require(sizes == [2, 4], ("shared supports", w, sizes))
    for h in range(4, 8):
        for k in range(2, 9-h):
            contribution = 7 + Fraction(2*(8-k), k)
            require(contribution > (8 if h == 4 else 10), (h, k))

    equality = set()
    for e in (2, 3):
        for g in range(comb(e-1, 2)+1):
            for w in range(e):
                for f in range(1, 7):
                    for m in range(1, 2*e + f - 4*w + 1):
                        if 2*m+2*g-2 < 8*(e-w):
                            continue
                        require(f >= 2*e+1-g, (e, g, w, f, m))
                        if f == 5:
                            equality.add((e, g, w, m))
                        if e == 3:
                            require(f == 6 and g == 1 and m == 2*e+f-4*w,
                                    ("cubic equality", f, g, m))
    require(equality == {(2, 0, 0, 9), (2, 0, 1, 5)}, equality)
    for _, _, w, m in equality:
        require(m % 2 == 1 and 2*m-2 == 8*(2-w), ("ramification", m))

    # Rule out small Pluecker degrees using the proved support bounds.
    for h in range(2, 8):
        for degree in range(1, 5):
            for singles in range(1, degree+1):
                k = 9-h
                if h >= 5 and singles == 1 and degree in (2, 3):
                    k = 2
                bound = 12*singles + (Fraction(32, k)-4)*(degree-singles)
                require(bound >= (24 if h >= 5 and degree >= 2 else 12), (h, degree, singles))
    print("Transitive incidence bounds and exceptional degrees 5 and 9 verified")


if __name__ == "__main__":
    degree_five()
    general_cases()
    incidence()
    genus()
    example()
