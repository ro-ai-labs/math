"""Finite checks for Square divisors and points on quadratic twists.

We check the normalization counterexample, exponent bookkeeping and the
finite inputs for the rank-two example. Height and rank arguments and
the asymptotic estimates are on paper.
"""

from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt
from pathlib import Path

from flint import fmpz_poly


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def two_adic_counts(scale):
    # The two binary forms are a^6 + (scale*b)^6.
    modulus = 256
    result = Counter()
    powers = [pow(a, 6, modulus) for a in range(modulus)]
    for a in range(modulus):
        for b in range(modulus):
            if (a | b) & 1:
                value = (powers[a] + powers[scale*b % modulus]) % modulus
                require(value != 0, "valuation too large for this modulus")
                result[(value & -value).bit_length() - 1] += 1
    return result


def normalization():
    first = two_adic_counts(1)
    second = two_adic_counts(2)
    require(first == Counter({0: 32768, 1: 16384}), "first valuation law")
    require(second == Counter({0: 32768, 6: 8192, 7: 8192}), "second valuation law")

    def local(counts):
        require(all(v//2 in (0, 3) for v in counts), "weight")
        return sum(Q(n * (4 if v//2 == 3 else 1), 256**2)
                   for v, n in counts.items())

    a, b = map(local, (first, second))
    require((a, b) == (Q(3, 4), Q(3, 2)), "primitive measures")
    require(b/(2*a) == 1, "invariance with the real area change")
    # Check the earlier expression directly via root counts mod 4,16,64.
    # X = 2^(2/3), and X^3 = 4. The coefficients of (X-1)(1+X+X²)
    # telescope because the primitive mass above each threshold is 1/4.
    for scale, value in [(1, a), (2, b)]:
        tails = []
        for exponent in (2, 4, 6, 8):
            m = 2**exponent
            roots = sum((x**6 + scale**6) % m == 0 for x in range(m))
            tails.append(Q(roots*(m//2), m*m))
        require(tails[:3] == [tails[0]]*3 and tails[3] == 0, "root tails")
        require(1 + 3*tails[0] == value + Q(1, 4), "initial term")
    old_ratio = (b+Q(1, 4))/(2*(a+Q(1, 4)))
    require(old_ratio == Q(7, 8), "ratio before correction")
    print("Primitive factors", a, b, "corrected ratio", b/(2*a), "earlier ratio", old_ratio)


def reciprocal_cover():
    t = fmpz_poly([0, 1])
    cover = 4*t**10 + t**8 + t**6 + t**4 + t**2 + 4
    octic = 4*t**8 - 3*t**6 + 4*t**4 - 3*t**2 + 4
    require(cover == (t**2+1)*octic, "reciprocal quotient")
    require(octic.factor() == (1, [(octic, 1)]), "residual factor")
    require(cover.resultant(cover.derivative()) == 2**24 * 3**14 * 73**4,
            "bad primes of the cover")
    require({int(cover(i)) % 16 for i in range(16)} == {4, 8, 12},
            "fixed square divisor in the two charts")

    # On the unit circle t denotes the square of the first coordinate.
    b = 1-t
    u = t*b
    value = 4*(t**5+b**5) + u*(t**3+b**3) + u**2*(t+b)
    require(value == 4-19*u+18*u**2, "area estimate")

    mass = Q(3, 4)
    counts = []
    for p in range(3, 102, 2):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        q = p*p
        roots = sum(cover(i) % q == 0 for i in range(q))
        counts.append(roots)
        mass *= 1 - Q(1, q) - Q(roots*(q-p), q*q)
    table = ",".join(map(str, counts))
    manuscript = Path(__file__).with_name("rank_transfer.tex").read_text()
    require(len(counts) == 25 and table in manuscript, "odd-prime table")
    require(mass > Q(545, 1000), "finite local product")
    lower = Q(314, 800)*Q(545, 1000)*(1-Q(11, 202))
    require(lower > Q(1, 5), "lower bound from the term m=2")
    print("Reciprocal quintic, irreducible octic, 25 odd primes, lower bound", lower)


def branch_classes():
    f = fmpz_poly([4, 1, 1, 1, 1, 4])
    require(f.resultant(f.derivative()) == 2**6 * 3**7 * 73**2,
            "bad primes of the quintic")
    require(f(0) == 4 and f(1) == 12, "additional excluded primes")
    n = 1110
    require(n == 2*3*5*37 and f(4) == 4*n, "squarefree twist at t=2")
    for x, y in [(Q(4), Q(2)), (Q(1, 4), Q(1, 16))]:
        value = sum(int(a)*x**i for i, a in enumerate(f.coeffs()))
        require(n*y*y == value, "point on the twist")
    roots = [x for x in range(37) if f(x) % 37 == 0]
    require(roots == [4, 23, 28, 29, 36], "branch points")
    # Encode subsets of the five roots modulo the full set.
    classes = {0}
    for x in (4, pow(4, -1, 37), 36):
        bit = 1 << roots.index(x)
        classes |= {min(a ^ bit, 31 ^ a ^ bit) for a in classes}
    require(len(classes) == 8, "branch classes independent modulo two")
    require(8*3*73 < 2*3**8, "height cutoff at m=2")
    small = set()
    for a in range(-2, 3):
        for b in range(-2, 3):
            if gcd(a, b) != 1:
                continue
            h = 4*(a**8+b**8)-3*(a**6*b**2+a**2*b**6)+4*a**4*b**4
            small.add((max(abs(a), abs(b)), h, (a*a+b*b)*h))
    require(small == {(1, 4, 4), (1, 6, 12), (2, 888, 4440)},
            "all small pairs at m=2")
    print("Twist 1110, three independent branch classes at 37, small pairs verified")


def progression_lifts():
    # P = X^8 - c Y^8. Count actual primitive vector residues independently
    # of smooth lifting. Keep both possible valuations of P/m^2.
    cases = 0
    for p, c in [(3, 1), (5, 2), (7, 2)]:
        roots = sum((x**8-c) % p == 0 for x in range(p))
        affine = Counter((x**8-c*y**8) % p for x in range(p) for y in range(p))
        for e in [0, 1]:
            for j in [1, 2]:
                q = p**j
                scale = p**(2*e)
                modulus = scale*p**max(j, 2)
                powers = Counter((pow(x, 8, modulus), x % p != 0)
                                 for x in range(modulus))
                counts = Counter()
                for (x, xunit), nx in powers.items():
                    for (y, yunit), ny in powers.items():
                        value = (x-c*y) % modulus
                        if ((xunit or yunit) and value % scale == 0
                                and value % (scale*p*p) != 0):
                            counts[(value//scale) % q] += nx*ny
                if e == 0:
                    total = 1 - Q(1, p*p) - Q(roots*(p-1), p**3)
                else:
                    total = Q(roots*(p-1), p*scale)*(1-Q(1, p*p))
                require(Q(sum(counts.values()), modulus**2) == total,
                        "partition of the unrestricted local mass")
                for unit in (1, 2):
                    for a in range(q):
                        lhs = Q(q*counts[(a*unit**2) % q], modulus**2)
                        if a % p != 0 and e == 0:
                            rhs = Q(affine[(a*unit**2) % p], p)
                        elif j == 1 and a == 0:
                            rhs = Q(roots*(p-1)**2, p*p*scale)
                        elif j == 2 and a == 0:
                            rhs = Q(0)
                        else:
                            rhs = Q(roots*(p-1), p*scale)
                        require(lhs == rhs, (p, c, e, j, unit, a, lhs, rhs))
                        cases += 1
    print("Primitive octic residues and lifting checks", cases)


def joint_valuations():
    # One enumeration modulo the product, without reconstructing the
    # pairs by CRT. For P=X^8-Y^8, v_p(P)<4 forces primitivity at p.
    def valuation_mass(p, k):
        roots = sum((x**8-1) % p == 0 for x in range(p))
        if k == 0:
            return 1-Q(1, p*p)-Q(roots*(p-1), p*p)
        return Q(roots*(p-1)**2, p**(k+2))

    for r, s in [(2, 4), (4, 2)]:
        modulus = 3**r * 5**s
        powers = Counter(pow(x, 8, modulus) for x in range(modulus))
        differences = Counter()
        for x, nx in powers.items():
            for y, ny in powers.items():
                differences[(x-y) % modulus] += nx*ny
        joint = Counter()
        for value, count in differences.items():
            if value % 3**r == 0 or value % 5**s == 0:
                continue
            i = sum(value % 3**k == 0 for k in range(1, r))
            j = sum(value % 5**k == 0 for k in range(1, s))
            joint[i, j] += count
        for i in range(r):
            for j in range(s):
                expected = valuation_mass(3, i)*valuation_mass(5, j)
                require(Q(joint[i, j], modulus**2) == expected, (i, j, modulus))
        print("Joint valuation masses verified modulo", modulus)


def margins():
    # The worst degree is the smallest admissible one in each case.
    cutoff, box, saving = Q(1, 10000), 1+Q(1, 5000), Q(1, 50000)
    for s, d in [(1, 3), (2, 6)]:
        target = s - saving
        require(5*cutoff + box*(s-Q(1, 1000)) < target, "sieve")
        require(s-cutoff/4 < target, "sum over square parts")
        require(s+cutoff*(Q(2*s, d)-1) < target, "large square part")
        if s == 2:
            require(d+3*cutoff+box*(2-d) < target, "cusps")
        collision = Q(1, 2) if s == 1 else Q(3, 2)
        require(2*cutoff+box*collision < target, "distinct orbits")
    print("Both twist counts have room for the stated saving", saving, "in R")
    require(Q(2, 10)+box*(Q(7, 4)+Q(1, 100)) < box*(2-Q(1, 1000)),
            "uniform cost of the progression modulus")


if __name__ == "__main__":
    normalization()
    margins()
    reciprocal_cover()
    branch_classes()
    progression_lifts()
    joint_valuations()
