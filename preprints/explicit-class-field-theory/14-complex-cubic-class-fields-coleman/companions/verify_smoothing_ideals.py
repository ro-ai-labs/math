"""Finite checks for the ideal smoothing and obstruction results of Paper 14.

The default checks use only the standard library. The --full option also
evaluates the two large integer powers in the certificate at 3**32 using
python-flint. No tables of primes or approximate arithmetic are used.
"""

import argparse
from fractions import Fraction
from itertools import permutations, product
from math import gcd, isqrt, lcm, prod


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def check_incidence(moduli):
    """Enumerate the cyclic subgroups of a finite product of cyclic groups."""
    elements = list(product(*(range(n) for n in moduli)))
    cyclic = set()
    for x in elements:
        order = lcm(*(n // gcd(n, a) for a, n in zip(x, moduli)))
        group = frozenset(tuple(j*a % n for a, n in zip(x, moduli)) for j in range(order))
        require(len(group) == order, "cyclic subgroup order")
        cyclic.add(group)

    weights = {}
    for group in sorted(cyclic, key=len, reverse=True):
        weights[group] = 1 - sum(w for larger, w in weights.items() if group < larger)
    require(sum(weights.values()) == 1, "zero coset")
    require(sum(len(h)*w for h, w in weights.items()) == prod(moduli), "weighted degree")
    for x in elements:
        require(sum(w for h, w in weights.items() if x in h) == 1, "coset multiplicity")
    return weights


def check_plane():
    """Multiplication by theta on the degree-two residue field at 17."""
    groups = check_incidence((17, 17))
    require(sorted(groups.values()) == [-17] + [1]*18, "plane weights")
    images = set()
    for h, weight in groups.items():
        # theta^2 + 6 theta + 3 = 0 in the residue field.
        image = frozenset(((-3*b) % 17, (a-6*b) % 17) for a, b in h)
        require(groups.get(image) == weight, "theta action on weighted paths")
        images.add(image)
    require(len(images) == len(groups), "theta permutation")


def check_signs():
    """The sign at a prime of K is the product along its Frobenius cycle."""
    counts = {(1, 1, 1): [0, 0], (1, 2): [0, 0], (3,): [0, 0]}
    for perm in permutations(range(3)):
        for signs in product([-1, 1], repeat=3):
            unused = set(range(3))
            cycles = []
            while unused:
                i = min(unused)
                degree, sign = 0, 1
                while i in unused:
                    unused.remove(i)
                    degree += 1
                    sign *= signs[i]
                    i = perm[i]
                cycles.append((degree, sign))
            pattern = tuple(sorted(d for d, _ in cycles))
            # For these splitting types augmentation suffices to classify support.
            # Test the resulting count at an odd norm independent of the cycles.
            works = gcd(*(17**d-s for d, s in cycles)) == 2
            expected = (len({s for d, s in cycles if d == 1}) == 2
                        or (2, -1) in cycles)
            require(works == expected, "sign criterion")
            counts[pattern][int(works)] += 1
    require(counts == {(1, 1, 1): [2, 6], (1, 2): [12, 12], (3,): [16, 0]},
            "signed Frobenius counts")


def check_arithmetic():
    require([t for t in range(17) if (t**3+t-1) % 17 == 0] == [6], "degree one")
    require(all((t*t+6*t+3) % 17 for t in range(17)), "degree two")
    require(all((t**3+t-1 - (t-6)*(t*t+6*t+3)) % 17 == 0
                for t in range(17)), "factorization")
    require(pow(-2-6, 8, 17) == 1 and pow(17, 5, 11) == 10, "signs at 17")
    # Column (Y+17, -1) times Y^(-2), in Z[Y]/(Y^m-1) for several orders.
    for m in (1, 3, 9, 27):
        b, c = [0]*m, [0]*m
        b[-1] += 1
        b[-2 % m] += 17
        c[-2 % m] -= 1
        value = [b[i-1]-17*b[i]-c[(i-2) % m]-289*c[i] for i in range(m)]
        require(value == [2] + [0]*(m-1), "degree-two identity")
    require(288*1 > 32*8+2 and (308*13+2)//12 == 333, "height bounds")

    q, t = 2657, 1464
    require(all(q % i for i in range(2, isqrt(q)+1)), "example norm is prime")
    require((t**3+t-1) % q == 0 and pow(-2-t, (q-1)//2, q) == q-1, "example sign")
    require(q % 9 in {13**2 % 9, -13**2 % 9}, "example shift")
    require(gcd(14, 1+q) == 2 and gcd(13**3+1, 13**2+q) == 314, "delayed failure")


def check_basis(m, k, v, w):
    require((pow(13, k, 3*m)+17) % (3*m) == 0, "shift")
    require(all((a+k*b) % m == 0 for a, b in (v, w)), "lattice membership")
    require(abs(v[0]*w[1]-v[1]*w[0]) == m, "lattice index")


def difference(v, integer=int):
    a, b = v
    x, y = integer(-13), integer(17)
    return x**max(a, 0)*y**max(b, 0) - x**max(-a, 0)*y**max(-b, 0)


def check_small_layers():
    """Compare the basis formula to the original gcd before the full check."""
    k = 0
    for n in range(1, 10):
        m = 3**n
        k, = [j for j in range(k, m, m//3) if (pow(13, j, 3*m)+17) % (3*m) == 0]
        v, w = (m, 0), (-k, 1)
        # Repeated Euclidean row operations keep the determinant unchanged.
        while w[0]:
            h = v[0] // w[0]
            v, w = w, (v[0]-h*w[0], v[1]-h*w[1])
            if abs(w[0]) <= abs(w[1]):
                break
        check_basis(m, k, v, w)
        require(gcd(difference(v), difference(w)) == gcd(13**m+1, (-13)**k-17) == 2,
                "short gcd at level " + str(n))


def check_deep_layer(full):
    m, k = 3**32, 740331328678887
    v, w = (24244407, -34460064), (-33822633, -28356647)
    check_basis(m, k, v, w)
    # log 3 < 11/10, since exp(11/10) > 3 by its first six terms.
    term, total = Fraction(1), Fraction(1)
    for i in range(1, 6):
        term *= Fraction(11, 10*i)
        total += term
    require(total > 3, "log bound")
    # Conditional on the 3^32 certificate, sum the geometric tail starting at 33.
    bound = Fraction(3, 4*3**33) * (1 + Fraction(11, 20)*Fraction(67, 2))
    require(bound < Fraction(3, 10**15), "density tail")
    if not full:
        print("Checked the shift and basis at 3^32. Use --full for the large gcd.")
        return
    from flint import fmpz
    x, y = difference(v, fmpz), difference(w, fmpz)
    require((x.bit_length(), y.bit_length()) == (140854232, 241065356), "gcd sizes")
    require(x.gcd(y) == 2, "gcd at 3^32")
    print("Gcd at m = 3^32 is 2. Density deficit is below 3 * 10^(-15).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="evaluate the large gcd with python-flint")
    args = parser.parse_args()
    for moduli in ((5, 5, 5), (5, 25), (5, 7)):
        check_incidence(moduli)
    check_plane()
    check_signs()
    check_arithmetic()
    check_small_layers()
    print("Checked incidence, the 17-plane, all 48 Frobenius patterns and the delayed failure.")
    check_deep_layer(args.full)


if __name__ == "__main__":
    main()
