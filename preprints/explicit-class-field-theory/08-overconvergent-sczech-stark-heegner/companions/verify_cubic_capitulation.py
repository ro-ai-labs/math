"""Verify the sieve exponents and the finite inputs to the two examples.

The analytic lower bound uses the corollary's proof. This script uses no
L-value approximations. The checks use integer arithmetic throughout.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import gcd

from sympy import Poly, isprime, symbols


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_sieve():
    """Use rational inequalities only, including for the spherical code bound."""
    y = Fraction(1, 64)
    w = 1 - y
    loss = 12*y + Fraction(5152, 1000)*(w/3 + y)
    require(loss == Fraction("1.9585") < 2*w == Fraction("1.96875"),
            "uniform sextic tail")
    require(12*y + Fraction(3, 2) < 6*y + 2*w, "collisions between pencils")
    require((6*y + 2*w)/6 == Fraction(11, 32), "prescribed torsor exponent")
    print("First step of Theorem 21: saving in B", 2*w-loss, "initial exponent", (6*y+2*w)/6)

    cosine = Fraction(5001, 10000)
    a = Fraction(31, 400)
    beta = Fraction(661, 500)
    require((1 - cosine**2) * (1 + 2*a)**2 > 1, "angle parameter")
    require((1+a)**431 < a**31 * beta**400, "spherical code base")

    def patterns(total, least=1):
        if total == 0:
            yield ()
        for i in range(least, total + 1):
            for tail in patterns(total - i, i):
                yield (i, *tail)

    for factors in patterns(6):
        roots = factors.count(1)
        if roots:
            require(beta**(len(factors)-2) <= beta * roots, f"local weight {factors}")

    scale = Fraction(1, 6)
    class_cost = 24 * scale * Fraction(5, 12)
    cap_cost = Fraction(672, 1000) / class_cost
    require(beta ** cap_cost.denominator < 2 ** cap_cost.numerator, "class group cost")
    twist_cost = Fraction(6725, 10000) + Fraction(5, 10000)
    cutoff = Fraction(665, 1000)
    medium = cutoff - 1
    large = twist_cost - 2*cutoff + (beta - 1)
    require(medium == large == -Fraction(335, 1000) < -2*scale, "sieve margins")
    require(6*scale - 2*scale == Fraction(2, 3), "logarithmic exponent")
    print(f"Sieve exponents: errors {medium}, main {-2*scale}, total gain {4*scale}")

    # Compute the diagonal coset character directly on every pair of
    # cycle types. For a fixed g the fibre of x -> x^-1 g x counts
    # solutions of g x = x h.
    group = list(permutations(range(6)))

    def cycle_type(g):
        lengths = []
        seen = set()
        for i in range(6):
            if i in seen:
                continue
            start = len(seen)
            while i not in seen:
                seen.add(i)
                i = g[i]
            lengths.append(len(seen) - start)
        return tuple(sorted(lengths))

    sizes = Counter(map(cycle_type, group))
    require(len(sizes) == 11, "S6 conjugacy classes")
    counts = [0]*5
    for kind, size in sizes.items():
        if 1 in kind:
            counts[len(kind)-2] += size
        g = next(perm for perm in group if cycle_type(perm) == kind)
        conjugates = Counter()
        for x in group:
            inverse = [x.index(i) for i in range(6)]
            conjugates[tuple(inverse[g[x[i]]] for i in range(6))] += 1
        for h in group:
            expected = 720 if cycle_type(h) == kind else 0
            require(conjugates[h] * size == expected, "diagonal character")
    require(counts == [144, 210, 85, 15, 1], "fixed-letter cycle counts")
    gamma = Fraction(403, 1000)
    kappa = 1 - gamma
    weight = Fraction(1597, 1000)
    require(beta**1000 < 2**403 and beta**1000 < weight**597, "Holder bases")
    mean = sum(n*weight**j for j, n in enumerate(counts))/720
    require(mean < Fraction(1061, 1000) and weight**8 < 50, "Frobenius moment")
    moment = Fraction(63, 1000)
    require(mean + Fraction(1, 1000) < 1 + moment, "exceptional threshold")
    holder = Fraction(39, 1000)
    require(kappa * moment < holder, "Holder exponent")
    scale = Fraction(13, 40)
    cutoff = Fraction(347, 1000)
    medium = cutoff - 1
    large = holder - 2*cutoff
    require(large < medium < -2*scale, "refined margins")
    require(-2*scale - medium == Fraction(3, 1000), "refined saving")
    require(4*scale == Fraction(13, 10), "refined logarithmic exponent")
    print(f"S6 mean {mean}, errors {medium}, {large}, main {-2*scale}, gain {4*scale}")


def fisher(u, v, w):
    # Fisher's sha3eqns.40000-49999, 49379 b 2, second cubic.
    return (u**3 + 5*v**3 + 9*w**3 - 6*u*u*v - 9*u*u*w - v*v*u
            - 19*v*v*w - 12*w*w*u + 28*w*w*v - 14*u*v*w)


def residue_degree(f, q, roots):
    """The splitting field residue degree is the Frobenius order."""
    require(f.discriminant() % q != 0, f"ramified at {q}")
    found = tuple(i for i in range(q) if f.eval(i) % q == 0)
    require(found == roots, f"roots at {q}: {found}")
    return {0: 3, 1: 2, 3: 1}[len(found)]


def card(g, q, degree):
    """Count y^2+y=g(x) over F_q and extend by the Frobenius recurrence."""
    values = tuple(int(g.eval(i)) for i in range(q))
    count = 1 + sum((y*y + y - value) % q == 0
                    for value in values for y in range(q))
    trace = q + 1 - count
    prev, term = 2, trace
    for _ in range(1, degree):
        prev, term = term, trace*term - q*prev
    return q**degree + 1 - term


def main():
    check_sieve()
    t = symbols("t")
    g = Poly(t**3 + t**2 - 46386*t + 6949429, t)
    require((4*g + 1).discriminant() == -16*11**5*67**6, "Jacobian discriminant")
    require((16 + 48*46386) % 11 != 0, "nonintegral j at 11")
    cases = (
        (2, (1, 42, 4, 11), (269, 11903), (2,), (0,), (5, 24, 63), (), 1029704),
        (15, (1, 224, 2045, 5211), (61, 269056003), (0,), (4,), (19, 34, 58),
         (32, 57, 91), 104),
    )
    for b, coefficients, (r, s), r3, r11, r67, r101, size in cases:
        f = Poly(-fisher(-t-b, t, 1), t)
        require(tuple(f.all_coeffs()) == coefficients, f"line b={b}")
        d = int(f.discriminant())
        require(r != s and isprime(r) and isprime(s) and d == -r*s and d % 4 == 1,
                f"fundamental discriminant for b={b}")
        require(residue_degree(f, 17, ()) == 3, "irreducibility")
        require(residue_degree(f, 11, r11) == 2, "type 12 at 11")
        require(residue_degree(f, 67, r67) == 1, "type 111 at 67")
        require(pow(d, 5, 11) == 10 and pow(d, 33, 67) == 1, "root number inputs")
        n3 = card(g, 3, residue_degree(f, 3, r3))
        n101 = card(g, 101, residue_degree(f, 101, r101))
        require((n3, n101) == (15, size), "residue field point counts")
        # A prime dividing torsion must divide q times the reduction order.
        require(gcd(3*n3, 101*n101) == 1, "torsion exclusion")
        print(f"b={b}, D={d}, roots at 11 and 67: {r11}, {r67}, "
              f"reduction orders: {n3}, {n101}")


if __name__ == "__main__":
    main()
