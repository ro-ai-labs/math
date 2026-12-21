"""Genus-two identities, branch diversity and exact compositum degrees.

Run with python3 -BO and python-flint. The counts use reduced fractions
with positive denominator and nonzero form value. The determinant test
uses height 64. The three Kummer ranks are computed up to height 256.
These finite calculations leave the asymptotic estimates to the manuscript.
"""

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, prod

from flint import fmpq as Q, fmpq_poly, fmpz


B = 64


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_genus_two():
    """Clear denominators and compare polynomials over the rationals."""
    t = fmpq_poly([0, 1])
    f = 3*(1-t**2)*(3125*t**4 + 875*t**2 + 608)
    require(f.degree() == 6 and f.gcd(f.derivative()) == 1, "singular sextic")
    # Bartz, Levin and Thamminana, Section 3, in ascending degree.
    coefficients = (2576, 8392, 11729, 8878, 3641, 640)
    den = 1-t
    num = Q(3, 5)*(1+t) - Q(7, 5)*den
    transformed = sum(c*num**i*den**(6-i) for i, c in enumerate(coefficients))
    require(transformed == Q(6, 25)**2*f, "change of genus-two model")

    def first(z):
        return z*(16*z**2 - 95*z + 160)

    def second(z, d):
        return z*(64*z**2 + 697*z*d + 4864*d**2)

    require(first(Q(125, 48)*(1-t**2)) == Q(25, 144)**2*f, "first quotient")
    require(second(Q(19, 6)*(1-t**2), t**2) == Q(19, 18)**2*f, "second quotient")
    for cubic, linear, quadratic, y, scale in (
        (first(t), 4*t+5, -20*t**2+85*t+16, 9, 256),
        (second(t, 1), 16*t+9, 528*t**2+1219*t+128, 75, 16384),
    ):
        require(cubic.degree() == 3 and cubic.gcd(cubic.derivative()) == 1,
                "singular elliptic quotient")
        require(cubic(1) == y*y and linear(1)*y == quadratic(1) != 0,
                "wrong point or sign at z=1")
        require(linear**2*cubic - quadratic**2 == scale*(t-1)**5,
                "order-five identity")
    print("Genus-two model, both elliptic quotients and order-five identities verified")


def form(k, a, b):
    return a*b if k == 1 else b*(a**k - 2*b**k)


def kernel_and_primes(k, b, value):
    factors = fmpz(abs(value)).factor()
    require(all(p.is_prime() for p, _ in factors), "nonprime factor")
    n = -1 if value < 0 else 1
    m = 1
    primes = []
    for prime, e in factors:
        p = int(prime)
        if e % 2:
            n *= p
        m *= p**(e//2)
        bound = B if k == 1 or b % p == 0 else B**2
        if e == 1 and p**4 > B and p <= bound:
            primes.append(p)
    require(n*m*m == value, "squarefree decomposition")
    require(n % prod(primes) == 0, "prime absent from the kernel")
    return n, tuple(sorted(primes))


def check_roots(k, primes, pairs):
    """A fixed tuple of projective roots determines at most one fraction."""
    modulus = prod(primes)
    require(modulus > 2*B**2, "modulus too small")
    roots = {}
    for a, b in pairs:
        # None denotes the point [1:0] at infinity.
        choice = tuple(None if b % p == 0 else a*pow(b, -1, p) % p
                       for p in primes)
        for p, x in zip(primes, choice):
            require(x is None or form(k, x, 1) % p == 0, "invalid root")
        roots[a, b] = choice
    for (a, b), (c, d) in combinations(pairs, 2):
        det = a*d - b*c
        require(0 < abs(det) <= 2*B**2, "determinant bound")
        same = roots[a, b] == roots[c, d]
        require(same == (det % modulus == 0), "projective congruence")
        require(not same, "repeated root choice")
    require(len(pairs) <= (k+1)**len(primes), "root count")


def count(k):
    fibers = defaultdict(list)
    selections = defaultdict(list)
    witnesses = {}
    passing = Counter()
    for b in range(1, B+1):
        for a in range(-B, B+1):
            if gcd(a, b) != 1:
                continue
            value = form(k, a, b)
            if value == 0:
                continue
            n, primes = kernel_and_primes(k, b, value)
            fibers[n].append((a, b))
            if prod(primes) > 2*B**2:
                passing[n] += 1
                selections[primes].append((a, b))
                witnesses.setdefault(n, primes)

    for primes, pairs in selections.items():
        check_roots(k, primes, pairs)
    # One witness per kernel suffices even for other representatives whose
    # selected primes differ, since all the witness primes divide the kernel.
    for n, primes in witnesses.items():
        check_roots(k, primes, fibers[n])

    return (sum(map(len, fibers.values())), len(fibers), sum(passing.values()),
            len(passing), len(selections), max(passing.values(), default=0))


def compositum_ranks(limit):
    """Kummer ranks of the three double covers in Theorem 17.

    Odd valuations give columns indexed by rational primes. Column -1
    records the sign. Use sparse elimination with the largest prime first
    and cross-check at smaller heights with an independent binary basis.
    """
    bases = [{}, {}, {}]
    dense = [{}, {}, {}]
    labels = {}
    for b in range(1, limit + 1):
        for a in range(-limit, limit + 1):
            if gcd(a, b) != 1:
                continue
            forms = (a*b*(a-b)*(a-2*b), b*(a*a-3*b*b)*(a-2*b),
                     b*(a**3-2*b**3))
            for i, value in enumerate(forms):
                if not value:
                    continue
                factors = fmpz(abs(value)).factor()
                require(prod(int(p)**j for p, j in factors) == abs(value), "product")
                row = {-1} if value < 0 else set()
                for p, j in factors:
                    p = int(p)
                    if p not in labels:
                        require(fmpz(p).is_prime(), "prime column")
                        labels[p] = len(labels) + 1
                    if j % 2:
                        row.add(p)
                if limit <= 64:
                    bits = sum(1 << labels.get(p, 0) for p in row)
                    while bits:
                        pivot = bits & -bits
                        if pivot not in dense[i]:
                            dense[i][pivot] = bits
                            break
                        bits ^= dense[i][pivot]
                while row:
                    pivot = max(row)
                    if pivot not in bases[i]:
                        bases[i][pivot] = row
                        break
                    row ^= bases[i][pivot]
    ranks = tuple(map(len, bases))
    if limit <= 64:
        require(ranks == tuple(map(len, dense)), "binary rank disagreement")
    return ranks


def check_quintic():
    """Triangular valuation witnesses for all 512 radicands in one interval."""
    cutoff = 1024
    values = [n**5 - 2 for n in range(cutoff // 2 + 1, cutoff + 1)]
    witnesses = []
    previous_product = 1
    for value in values:
        factors = fmpz(value).factor()
        require(prod(int(p)**j for p, j in factors) == value, "factor product")
        witness = next((int(p) for p, j in factors
                        if p > cutoff and j % 2 and previous_product % int(p)), None)
        require(witness is not None, f"no new prime for {value}")
        require(fmpz(witness).is_prime(), "witness primality")
        witnesses.append(witness)
        previous_product *= value

    # Recheck the triangular submatrix using integer divisions only.
    for i, prime in enumerate(witnesses):
        require(all(v % prime for v in values[:i]), "entry above diagonal")
        v, order = values[i], 0
        while v % prime == 0:
            v //= prime
            order += 1
        require(order % 2 == 1, "diagonal parity")
    print(f"Quintic: {len(witnesses)} triangular witnesses for n = 513,...,1024")

    # A single large prime divisor need not give a new square class.
    constant = 428717898
    require(constant % 4 == 2, "Eisenstein at two")
    require(101**5 - constant == 83 * (103 * 107)**2, "two hidden prime powers")
    require(all(fmpz(p).is_prime() for p in (83, 103, 107)), "exceptional primes")


if __name__ == "__main__":
    for limit, expected in ((16, (16, 58, 168)), (32, (25, 166, 666)),
                            (64, (44, 526, 2526)), (128, (77, 1773, 9776)),
                            (256, (136, 6096, 37753))):
        ranks = compositum_ranks(limit)
        require(ranks == expected, ("compositum ranks", limit, ranks))
        print("Height", limit, "compositum ranks", ranks)
    check_quintic()
    check_genus_two()
    print("B = 64, delta = 1/4, selected product > 8192")
    print("form  pairs  kernels  passing  passing kernels  prime sets  max passing per kernel")
    for k, label, expected in [
        (1, "ab", (5038, 914, 0, 0, 0, 0)),
        (2, "b(a^2-2b^2)", (5039, 2351, 2512, 1239, 1198, 4)),
        (11, "b(a^11-2b^11)", (5039, 5039, 1981, 1981, 1950, 1)),
    ]:
        result = count(k)
        require(result == expected, f"{label} gave {result}, expected {expected}")
        print(label, *result)
