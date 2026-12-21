"""Local checks for translated_radicals.tex. Run with python3 -BO.

For g of positive leading coefficient b, the norm polynomial of
b(m+qZ)-bθ is b^(d-1) g(m+qZ). By the Gauss valuation, removing the
common ideal factor from its norm amounts to dividing the polynomial
by its coefficient content. We test the resulting residue classes
against simple-root lifts of g and against the bad-prime bound.
These small-degree examples test local statements only.
"""

from fractions import Fraction
from math import comb, gcd


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def valuation(n, p):
    require(n != 0, "zero valuation input")
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def value(f, x):
    y = 0
    for c in reversed(f):
        y = y*x + c
    return y


def residual(f, m, q):
    """Coefficients of g(m+qZ) in ascending order, with content removed."""
    coeffs = [q**j * sum(comb(i, j)*f[i]*m**(i-j) for i in range(j, len(f)))
              for j in range(len(f))]
    content = gcd(*coeffs)
    return tuple(c//content for c in coeffs), content


def simple_lifts(f, p, depth):
    """Lift roots of the original g one digit at a time by the derivative."""
    derivative = tuple(i*f[i] for i in range(1, len(f)))
    roots = [x for x in range(p) if value(f, x) % p == 0]
    levels = {1: roots}
    modulus = p
    for k in range(2, depth+1):
        lifted = []
        for x in roots:
            inv = pow(value(derivative, x), -1, p)
            digit = -(value(f, x)//modulus)*inv % p
            lifted.append(x + digit*modulus)
        modulus *= p
        require(all(value(f, x) % modulus == 0 for x in lifted), ("lift", f, p, k))
        levels[k] = roots = lifted
    return levels


def check_prime(f, disc, p, depth):
    """Compare every residual class through p^depth, including p dividing q."""
    d, b = len(f)-1, f[-1]
    # Discriminant of the monic polynomial of bθ, obtained by scaling roots.
    scaled_disc = disc * b**((d-1)*(d-2))
    good = (b*scaled_disc) % p != 0
    if good:
        lifts = simple_lifts(f, p, depth+3)
    else:
        # Twice the maximum root distance valuation is at most v_p(disc).
        bound = d * p**((d-1)*valuation(scaled_disc, p)//2)
    total = nonempty = largest = 0
    for q in (1, -1, p, -p**2, p**3):
        h = valuation(q, p)
        for m in range(-8, 9):
            poly, content = residual(f, m, q)
            if good:
                require(valuation(content, p) == min(h, valuation(value(f, m), p)),
                        ("content", f, p, q, m))
            roots, modulus = {0}, 1
            for k in range(1, depth+1):
                label = (f, p, q, m, k)
                children = [z+t*modulus for z in roots for t in range(p)]
                modulus *= p
                roots = set()
                for z in children:
                    y = value(poly, z)
                    require(content*y == value(f, m+q*z), ("translation", label, z))
                    if y % modulus == 0:
                        roots.add(z)
                if good:
                    # Solve m+qz = x mod p^(h+k) for each lift x of g.
                    scale = p**h
                    inv = pow(q//scale, -1, modulus)
                    expected = {((x-m)//scale)*inv % modulus for x in lifts[h+k]
                                if (x-m) % scale == 0}
                    require(roots == expected, ("residual classes", label, roots, expected))
                    require(len(roots) <= (1 if h else len(lifts[1])), ("count", label))
                    nonempty += int(h > 0 and bool(roots))
                else:
                    require(len(roots) <= bound, ("bad-prime count", label, len(roots)))
                largest = max(largest, len(roots))
                total += 1
    return total, nonempty, largest


def check_grid(examples):
    total = nonempty = 0
    for f, disc in examples:
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
            count, hits, _ = check_prime(f, disc, p, 5)
            total += count
            nonempty += hits
    return total, nonempty


def main():
    # Each pair gives g, then its signed discriminant.
    monic = check_grid((((-3, 0, 1), 12), ((-2, 0, 0, 1), -108),
                        ((-1, -1, 0, 0, 1), -283)))
    nonmonic = check_grid((((2, 1, 2), -15), ((-5, 1, 3), 61),
                           ((-5, -3, 0, 2), -2484)))
    require(monic == (11475, 120), ("monic coverage", monic))
    require(nonmonic == (11475, 170), ("nonmonic coverage", nonmonic))
    for name, (count, hits) in (("Monic", monic), ("Nonmonic", nonmonic)):
        print(f"{name}: {count} local tests, {hits} nonempty good lifts with p dividing q")

    # The first two examples attain the discriminant bound.
    count = 0
    for d, a, p, peak in ((2, 17, 2, 4), (2, 3750, 5, 50),
                          (3, 10, 3, 3), (3, 1088, 2, 16)):
        f = (-a,) + (0,)*(d-1) + (1,)
        disc = 4*a if d == 2 else -27*a*a
        tests, _, maximum = check_prime(f, disc, p, 9)
        require(maximum == peak, ("bad-prime peak", f, p, maximum, peak))
        count += tests
    require(count == 3060, "bad-prime coverage")
    print(f"Bad primes: {count} local tests, maxima 4, 50, 3 and 16")

    for j in range(5, 101):
        require(2*j <= 5*(j//2), ("invisible multiplicity", j))
    # (r+7δ/2)/(8r) = 1/8 + 7/(16r(r+1)) decreases for r >= 3.
    worst = Fraction(1, 8) + Fraction(7, 16*3*4)
    require(worst == Fraction(31, 192) < Fraction(1, 6), "omitted prime budget")
    print("Omitted prime budget passed at r = 3")


if __name__ == "__main__":
    main()
