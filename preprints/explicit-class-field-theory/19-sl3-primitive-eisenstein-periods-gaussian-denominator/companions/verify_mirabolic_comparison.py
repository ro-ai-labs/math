"""Finite arithmetic for Integral comparison in the mirabolic tower of SL_n.

Run with python3 -IBO verify_mirabolic_comparison.py. No external dependencies.
The tests do not compute continuous cohomology or the completed comparison.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd


def require(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def vp(x, p):
    if not x:
        raise ValueError("valuation of zero")
    k = 0
    while x % p == 0:
        k += 1
        x //= p
    return k


def residue(x, modulus):
    return x.numerator * pow(x.denominator, -1, modulus) % modulus


def bernoulli(n):
    numbers = [Fraction(1)]
    for i in range(1, n+1):
        numbers.append(-sum(comb(i+1, j)*numbers[j] for j in range(i))/(i+1))
    return numbers


def restriction_checks():
    """Compare direct finite orbit sums to the Bernoulli and scalar formulas."""
    total = exceptional = normalizations = 0
    numbers = bernoulli(30)
    for n in range(3, 31):
        for p in (2, 3, 5, 7, 11, 13):
            def detector(t):
                N = p**t
                value = sum(comb(n, k)*numbers[k]*N**k for k in range(n+1))
                scale = (1+N)**n-1
                modulus = p**vp(scale, p)
                tau = residue(value * scale / (n*N), modulus)
                return scale, modulus, tau

            for t in range(1, 6):
                scale, modulus, tau = detector(t)
                special = p == 2 and t == 1
                order = modulus // gcd(tau, modulus)
                expected = p**(t+vp(n, p))
                if special:
                    require(order == (1 if n % 2 else expected), n, p, t, tau)
                    exceptional += 1
                else:
                    require(order == expected == modulus, n, p, t, tau)
                for step in (1, 2, 3):
                    if special and step == 1:
                        continue  # 5 is outside the closure of powers of 3.
                    m = p**step
                    deeper, ring, tau_deep = detector(t+step)
                    factor = sum(pow(1+b*p**t, n, ring) for b in range(m)) % ring
                    lhs = residue(Fraction(deeper, scale), ring) * tau % ring
                    require(lhs == factor * tau_deep % ring, n, p, t, step)
                    if not special:
                        require(gcd(factor, ring) == m, n, p, t, factor, ring)
                    total += 1
                # Sufficiently deep, replacing tau_s by 1 works modulo p^d_t.
                step = vp(n, p) + 2
                if not special:
                    deeper, ring, tau_deep = detector(t+step)
                    factor = sum(pow(1+b*p**t, n, ring)
                                 for b in range(p**step)) % ring
                    require((tau_deep-1) % modulus == 0, "deep", n, p, t)
                    require(residue(Fraction(deeper, scale), ring)*tau % ring ==
                            factor, "finite detector", n, p, t)
                    normalizations += 1
    return total, exceptional, normalizations


def graph_checks():
    """Test the orbit stabilizer and the translated section on finite quotients."""
    count = 0
    for p, t, r in ((2, 3, 2), (3, 2, 2), (5, 1, 1)):
        N, m = p**t, p**r
        c = 1+N
        # The lower block of diag(c,1/c,1) acts on shear coordinates
        # after division by c. Compute before cancellation modulo m.
        def graph(g):
            a, x, y = g
            u = pow(c, a, N*m)
            return ((u-1)//N, u*x % m, u*y % m)

        gens = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        for g in product(range(m), repeat=3):
            a, x, y = g
            require(graph(g) == g, "coordinates", p, g)
            for b, z, w in gens:
                gh = ((a+b) % m, (x+pow(c, -2*a, m)*z) % m,
                      (y+pow(c, -a, m)*w) % m)
                require(graph(gh) == tuple((u+v) % m for u, v in
                                            zip(graph(g), graph((b, z, w)))),
                        "additivity", p, g)
                count += 1
        labels = {(1, x, y) for x, y in product(range(N), repeat=2)}
        lifted = {(a+N*i, x+N*j, y+N*k) for a, x, y in labels
                  for i, j, k in product(range(p), repeat=3)}
        require(len(lifted) == p**3*N*N, "multiplicity", p, N)
        for i in range(p):
            first = 1+N*i
            require({(a, x, y) for a, x, y in lifted if a == first} ==
                    {(first, first*x % (N*p), first*y % (N*p))
                     for x, y in product(range(N*p), repeat=2)}, "orbit", p, i)
    return count


def weight_checks():
    """Enumerate all distinct root sums and all intermediate exterior weights."""
    count = 0
    boundary = None
    for h in range(2, 6):
        flows = {(0,)*h}
        for i, j in combinations(range(h), 2):
            flows = {tuple(x+d*((k == i)-(k == j)) for k, x in enumerate(w))
                     for w in flows for d in (-1, 0, 1)}
        for w in flows:
            for mask in range(1, (1 << h)-1):
                row = [x+((mask >> k) & 1) for k, x in enumerate(w)]
                spacing = gcd(*(y-row[0] for y in row[1:]))
                require(0 < spacing <= h+1, h, row, spacing)
                if h == 3 and spacing == 4:
                    boundary = row
                count += 1
    # A weight may become trivial on the determinant-one torus at p=h+2.
    # This alone gives no assertion about survival in cohomology.
    require(boundary is not None, "missing boundary weight")
    return count, boundary


def main():
    restrictions, dyadic, deep = restriction_checks()
    weights, boundary = weight_checks()
    print(f"PASS {restrictions} restrictions, {dyadic} level-two exceptions, "
          f"{deep} deep normalizations, {graph_checks()} graph checks and "
          f"{weights} weight tests. Boundary at h=3, p=5: {boundary}.")


if __name__ == "__main__":
    main()
