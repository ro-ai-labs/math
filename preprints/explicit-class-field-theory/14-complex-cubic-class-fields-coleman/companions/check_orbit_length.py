#!/usr/bin/env python3
"""Check reciprocal orbit formulas by exact arithmetic with the standard library.

Two families use odd parameters. Other checks use binary and ternary digit
sums. The auxiliary support checks assume residue characteristic prime to n.
Local tests include the cubic correction modulo p^2 and all sign words of
the wild family at three.
"""
import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def supports(n, e):
    """Test every nonempty support in Z/n for inertia order e."""
    def add(X, Y):
        # Weight a has t-degree a mod e in k^({n/e})[t]/(t^e).
        return {(a + b) % n for a in X for b in Y if a % e + b % e < e}

    total = generated = possible = short2 = short3 = 0
    for size in range(1, n + 1):
        for S in combinations(range(n), size):
            total += 1
            residue = [a // e for a in S if a % e == 0]
            if not residue or gcd(n // e, *residue) != 1:
                continue
            if e > 1 and not any(a % e == 1 for a in S):
                continue
            generated += 1

            # In W*jW, an unordered pair has scalar 0 for opposite
            # parities, +/-1 on the diagonal, and +/-2 otherwise.
            counts = Counter((a + b) % n for a, b in combinations_with_replacement(S, 2)
                             if a % 2 == b % 2 and a % e + b % e < e)
            if not counts[0] or any(t and c == 1 for t, c in counts.items()):
                continue
            possible += 1
            # Add 1 to the span only here, after testing W itself.
            linear = set(S) | {0}
            quadratic = add(linear, linear)
            if len(quadratic) == n:
                continue
            short2 += 1
            cubic = add(quadratic, linear)
            if len(cubic) == n:
                continue
            short3 += 1

            # W = C + D (even + odd). Then D^2 = C^2 - 1. In a reduced
            # fibre a nonzero D cannot have square with empty support.
            C = {a for a in S if a % 2 == 0}
            D = set(S) - C
            if e != 1 or not D or add(D, D) & (add(C, C) | {0}):
                raise AssertionError(("unresolved support", n, e, S))
            print(f"  n={n}, e={e}, S={S}, missing={sorted(set(range(n)) - cubic)},"
                  f" possible odd square={sorted(add(D, D))},"
                  f" possible even square minus one={sorted(add(C, C) | {0})}")
    if total != 2**n - 1:
        raise AssertionError("incomplete enumeration")
    print(n, e, total, generated, possible, short2, short3)


def prime_factors(number):
    """Distinct prime divisors by trial division for small test parameters."""
    divisor = 2
    while divisor * divisor <= number:
        if number % divisor == 0:
            yield divisor
            while number % divisor == 0:
                number //= divisor
        divisor += 1
    if number > 1:
        yield number


def dickson(n, x, p):
    a, b = 2, x
    for _ in range(n):
        a, b = b, (x * b - a) % p
    return a


def insert(basis, row, p):
    """Insert a row in a modular echelon basis indexed by leading position."""
    for i in range(len(row)):
        if not row[i]:
            continue
        if i not in basis:
            scale = pow(row[i], -1, p)
            basis[i] = tuple(x * scale % p for x in row)
            return
        row = tuple((x - row[i] * b) % p for x, b in zip(row, basis[i]))


def sharp_fibre(m):
    """Construct the fibre from m alone and span products by elimination."""
    if m < 5 or m % 2 == 0:
        raise ValueError("m must be odd and at least five")
    n = 2 * m
    p = 8 * m - 1
    while next(prime_factors(p)) != p:
        p += 8 * m

    # A root of X^2 - cX + 1 must have exact order p+1. D_j(c)=2
    # precisely when its j-th power is one.
    divisors = list(prime_factors(p + 1))
    c = next(x for x in range(1, p)
             if dickson(p + 1, x, p) == 2
             and all(dickson((p + 1) // q, x, p) != 2 for q in divisors))

    # Power basis in F_p[Z]/(Z^(2m) - c Z^m + 1).
    def multiply(left, right):
        poly = [0] * (2 * n - 1)
        for i, a in enumerate(left):
            if a:
                for j, b in enumerate(right):
                    poly[i + j] += a * b
        for j in range(len(poly) - 1, n - 1, -1):
            poly[j - m] += c * poly[j]
            poly[j - n] -= poly[j]
        return tuple(v % p for v in poly[:n])

    one = (1,) + (0,) * (n - 1)
    z = (0, 1) + (0,) * (n - 2)

    def frobenius(v):
        result, exponent = one, p
        while exponent:
            if exponent % 2:
                result = multiply(result, v)
            v = multiply(v, v)
            exponent //= 2
        return result

    orbit = []
    v = z
    for _ in range(n):
        orbit.append(v)
        v = frobenius(v)
    if v != z or len(set(orbit)) != n or multiply(orbit[m], z) != one:
        raise AssertionError(("Frobenius or reciprocity", m, p, c))

    linear = {}
    for g in orbit:
        insert(linear, g, p)
    basis = {0: one}
    ranks = [1]
    while len(basis) < n:
        for v in tuple(basis.values()):
            for g in linear.values():
                insert(basis, multiply(v, g), p)
        if len(basis) == ranks[-1]:
            raise AssertionError(("proper orbit algebra", m, p, c, ranks))
        ranks.append(len(basis))
    expected = [1, 5] + [min(n, 4 * d + 2) for d in range(2, n // 4 + 1)]
    if ranks != expected:
        raise AssertionError((m, p, c, ranks, expected))
    print(f"m={m}, p={p}, c={c}, ranks={ranks}")


def sharp_start(h):
    """First odd part in the uniform sharp range of Theorem 1."""
    if h < 1:
        raise ValueError("the two-part must be nontrivial")
    return max(7, 4 * h + 1)


def length_bound(n):
    """Sufficient product degree in the tame case, by the two explicit bounds."""
    if n < 2 or n % 2:
        raise ValueError("the degree must be positive and even")
    h = (n & -n).bit_length() - 1
    m = n >> h
    if m == 1 and h >= 4:
        return h - 1
    log_m = m.bit_length() - 1
    extra = min(max(log_m, (m + 2) // 4), 2 * log_m)
    # Theorem 1 also caps the contribution from the two-part at 2h
    # for h >= 2. Section 6 proves the missing endpoint of this inequality.
    return max(m // 2, h + (min(h, extra) if h >= 2 else extra))


def check_bounds():
    """Check rounding, including all small odd parts and every threshold tested."""
    for h in (1 << k for k in range(12, 21)):
        log_cap = h.bit_length() + 1
        m = 2 * (h + 2 * log_cap) + 1
        if m > 4 * h or length_bound(m << h) != m // 2:
            raise AssertionError(("large two-part", h, m))
    for h in range(1, 129):
        for m in range(1, 8 * h + 17, 2):
            n = m << h
            upper = length_bound(n)
            if h >= 2 and upper > max(m // 2, 2 * h):
                raise AssertionError(("uniform bound", h, m, upper))
            transition = 2 * h + 4 * (h.bit_length() - 1) + 9
            if m >= min(sharp_start(h), transition) and upper != m // 2:
                raise AssertionError(("sharp threshold", h, m, upper))
            if m == 1 and n + upper >= 2 * 3**upper:
                raise AssertionError(("ternary obstruction", h, upper))
            if n <= 16 and upper > 3:
                raise AssertionError(("small degree", n, upper))


def exclude_fourth_gap(n):
    """Enumerate possible supports missing a specified fourth sum in degree n=4m."""
    if n % 8 != 4 or n % 3 or n // 4 < 9 or n // 3 <= 8:
        raise ValueError("the two restriction estimates require n=4m, m odd >=9 and 3 | n")

    def pairs(S):
        counts = Counter((a + b) % n for a, b in combinations_with_replacement(S, 2)
                         if a % 2 == b % 2)
        return counts[0] > 0 and all(i == 0 or r >= 2 for i, r in counts.items())

    def visit(A, B, t):
        # A is increasing from 0, B = A+A, and t is outside B+B.
        # The two-mode case on C_(n/4) is treated separately in the proof.
        count = 0
        if gcd(n, *A) == 1 and all(len({a % m for a in A}) >= 5 for m in (n // 4, n // 3)):
            count = 1
            if pairs(A) or pairs(A[1:]):
                raise AssertionError((A, t))
        for x in range(A[-1] + 1, n):
            new = {(a + x) % n for a in A} | {2 * x % n}
            C = B | new
            if all((t - a) % n not in C for a in new):
                count += visit(A + (x,), C, t)
        return count

    return {t: visit((0,), {0}, t) for t in range(1, n) if n % t == 0}


def binary_pair(limit):
    """Check all product supports of the binary series through the first gap at limit."""
    if limit < 1:
        raise ValueError("the last product degree must be positive")

    def first_gap(d):
        return 1 + ((1 << d) - 1) * (1 << (d + 1).bit_length())

    size = first_gap(limit) + 1
    # Compute v=1/u modulo t^size from the sparse coefficients of u.
    powers = [1 << j for j in range((size - 1).bit_length())]
    inverse = bytearray(size)
    inverse[0] = 1
    for i in range(1, size):
        inverse[i] = sum(inverse[i - a] for a in powers if a <= i) % 2
    exponents = {i for i, a in enumerate(inverse) if a}
    if exponents != {i for i in range(size) if not (i & (i + 1))}:
        raise AssertionError(("binary reciprocal support", limit))
    support = exponents.union(powers)
    # The projections on the two components are independent whenever
    # a*u_i and a^(-1)*v_i differ in F4. Represent a and a^2 by 2 and 3.
    for i in support:
        if 2 * int(i == 0 or i in powers) == 3 * inverse[i]:
            raise AssertionError(("projection at weight", i))

    mask = (1 << size) - 1
    reached = 1
    for d in range(1, limit + 1):
        previous = reached
        for a in support:
            reached |= previous << a
        reached &= mask
        missing = mask ^ reached
        gap = (missing & -missing).bit_length() - 1
        if gap != first_gap(d):
            raise AssertionError(("binary first gap", d, gap, first_gap(d)))
        # Recompute membership by sliding the digit test over [i, i+d].
        actual = reached.to_bytes((size + 7) // 8, "little")
        last = next((b for b in range(size, size + d) if b.bit_count() <= d), size + d)
        for i in range(size - 1, -1, -1):
            if i.bit_count() <= d:
                last = i
            if (actual[i // 8] >> (i % 8) & 1) != (last <= i + d):
                raise AssertionError(("binary interval criterion", i, d))
    print(f"Binary reciprocal pair: verified d=1..{limit} through exponent {size - 1}")


def small_pairs():
    """Enumerate normalized coefficients over small fields, solving uv=1 successively."""
    for p, e in ((2, 16), (3, 12), (5, 10)):
        gap = e
        for free in product(range(p), repeat=e - 2):
            u = (1, 1, *free)
            v = [1]
            for i in range(1, e):
                v.append(-sum(u[i - j] * v[j] for j in range(i)) % p)
            support = [i for i in range(e) if u[i] or v[i]]
            square = {a + b for a in support for b in support}
            gap = min(gap, next((i for i in range(e) if i not in square), e))
        if gap <= 8 or (p == 5 and gap != 9):
            raise AssertionError(("two-factor bound", p, gap))
        print(f"All {p**(e - 2)} normalized pairs mod t^{e} over F_{p}, first gap={gap}")


def ternary_fibre(h):
    """Expand W by division, then compare every product space with the digit test."""
    if h < 1:
        raise ValueError("the exponent h must be positive")
    n = 1 << h
    # In F_3[[t]], u(0)=0 and u-u^3=t. Solve (1+u)W=1-u directly.
    u = bytearray(n)
    w = bytearray(n)
    w[0] = u[1] = 1
    powers = []
    for i in range(1, n):
        if i % 3 == 0:
            u[i] = u[i // 3]
        if u[i]:
            powers.append(i)
        w[i] = (-u[i] - sum(w[i - a] for a in powers)) % 3

    support = [i for i, c in enumerate(w) if c]
    norm = bytearray(n)
    for i in support:
        for j in support:
            if i + j >= n:
                break
            norm[i + j] = (norm[i + j] + (-1)**(j % 2) * w[i] * w[j]) % 3
    if not w[1] or norm[0] != 1 or any(norm[1:]):
        raise AssertionError(("tangent or reciprocity", h))

    # Integer lift of W(t)-W(-t) with linear term -t and even higher coefficients.
    lift = [0] * n
    lift[1] = 3
    for a in powers:
        for b in powers:
            if a + b <= n:
                lift[a + b - 1] -= 4
    if lift[1] != -1 or any(lift[::2]) or any(c % 2 for c in lift[2:]):
        raise AssertionError(("integer lift", h))
    if any((lift[i] - 2 * w[i]) % 3 for i in range(1, n, 2)):
        raise AssertionError(("reduction of lift", h))

    # The tame projections isolate precisely the nonzero coefficients.
    # Shift the previous support by each exponent, truncating at t^n.
    # One byte per exponent allows a direct comparison with ternary digit sums.
    digits = bytearray(n + h)
    for i in range(1, len(digits)):
        digits[i] = digits[i // 3] + i % 3
    mask = (1 << (8 * n)) - 1
    reached = 1
    ranks = [1]
    for d in range(1, h + 1):
        previous = reached
        for a in support:
            reached |= previous << (8 * a)
        reached &= mask
        ranks.append(reached.bit_count())
        predicted = digits[d:d + n].translate(bytes(int(s <= 2 * d) for s in range(256)))
        actual = reached.to_bytes(n, "little")
        if actual != predicted:
            i = next(i for i in range(n) if actual[i] != predicted[i])
            raise AssertionError(("product support", h, d, i, actual[i], digits[d + i]))
        first_gap = actual.find(b"\x00")
        expected_gap = 2 * 3**d - 1 - d
        if first_gap != (expected_gap if expected_gap < n else -1):
            raise AssertionError(("first gap", h, d, first_gap, expected_gap))
        if (ranks[-1] == n) != (n + d < 2 * 3**d):
            raise AssertionError(("length threshold", h, d, ranks))
        if ranks[-1] == n:
            print(f"n=2^{h}, p=3, tame fibre length={d}, ranks={ranks}")
            return ranks
    raise AssertionError(("incomplete ternary orbit algebra", h, ranks))


def projected_ranks(w, q, m, p, zeta):
    """Decompose into modes on Z/m and eliminate on the q positions."""
    # The shift by q fixes the q-coordinate. Use its two eigenvalues
    # to recover the profiles of frequencies +1 and -1 independently.
    n = len(w)
    step = m * pow(m, -1, q)
    ratio = pow(zeta, q, p)
    inverse = pow(ratio, -1, p)
    profiles = []
    for sign, other in ((1, inverse), (-1, ratio)):
        divisor = pow(pow(ratio, sign, p) - other, -1, p)
        profile = tuple((w[(v * step + q) % n] - other * w[v * step % n]) * divisor % p
                        for v in range(q))
        basis = {}
        for v in range(q):
            insert(basis, profile[v:] + profile[:v], p)
        if len(basis) != q:
            raise AssertionError(("singular profile", q, m, sign))
        profiles.append(profile)
    if any((profiles[0][j % q] * pow(zeta, j, p)
            + profiles[1][j % q] * pow(zeta, -j, p)) % p != w[j] for j in range(n)):
        raise AssertionError(("projection", q, m))

    # Each nonempty product can choose its position independently.
    # Only the empty product contributes a shared scalar.
    modes = {1, m - 1}
    ranks = [1]
    while True:
        ranks.append(q * len(modes) + int(0 not in modes))
        if len(modes) == m:
            return ranks
        modes |= {(a + b) % m for a in modes for b in (-1, 1)}


def labelled_fibre(h, layers, *, direct=False):
    """Build the labelled roots of the second unramified family over a split prime field.

    Choose p so that beta is itself an M-th power. Any beta of order > 4
    works in the construction. This checks the fibre, not specialization.
    """
    if layers < 3 or layers % 2 == 0:
        raise ValueError("the odd part of n must be at least three")
    if h < 2:
        raise ValueError("the exponent h must be at least two")
    q = 1 << h
    half = q // 2
    m, n = half * layers, q * layers
    p = 5 * m + 1
    while next(prime_factors(p)) != p:
        p += m
    divisors = list(prime_factors(p - 1))
    alpha = next(x for x in range(2, p)
                 if all(pow(x, (p - 1) // q, p) != 1 for q in divisors))
    beta = pow(alpha, m, p)
    theta = pow(alpha, (p - 1) // m, p)

    def label(j):
        value = alpha * pow(theta, half * (j % layers) + j % half, p) % p
        return value if j % q < half else pow(value, -1, p)

    w = tuple(label(i) for i in range(n))
    if (len(set(w)) != n or any(w[j] * w[(j + m) % n] % p != 1 for j in range(n))
            or any(pow(x, m, p) not in (beta, pow(beta, -1, p)) for x in w)):
        raise AssertionError(("labelled roots", layers, p))

    projected = projected_ranks(w, q, layers, p, pow(theta, half, p))
    expected = [1, 2 * q + 1] + [min(n, q * (2 * d + 1)) for d in range(2, max(2, layers // 2) + 1)]
    if projected != expected or len(projected) - 1 > length_bound(n):
        raise AssertionError((h, layers, p, projected, expected, length_bound(n)))
    if direct:
        linear = {}
        for j in range(n):
            insert(linear, w[j:] + w[:j], p)
        one = (1,) * n
        basis = {0: one}
        ranks = [1]
        # Only the previous dimension increment can contribute new products.
        frontier = [one]
        while len(basis) < n:
            before = set(basis)
            for v in frontier:
                for g in linear.values():
                    insert(basis, tuple(a * b % p for a, b in zip(v, g)), p)
            frontier = [basis[j] for j in basis.keys() - before]
            if not frontier:
                raise AssertionError(("proper orbit algebra", layers, p, ranks))
            ranks.append(len(basis))
        if ranks != projected:
            raise AssertionError(("direct vs projected", h, layers, p, ranks, projected))
    print(f"n={n}={q}*{layers}, p={p}, direct={direct}, "
          f"fibre length={len(projected) - 1}, bound={length_bound(n)}, "
          f"last ranks={projected[-2:]}")


def wild_span(signs, d, h):
    """Span the d factors of length h in residue characteristic three.

    For the alternating word also work modulo pi, twice the valuation of
    the uniformizer of the local base. Its scalar ring includes E*y^6.
    After extending to F9 the scaled orbit generators have F3 coefficients,
    so elimination over the prime field suffices.
    """
    size = d * h

    def mul(v, w):
        return tuple(sum(v[o + j] * w[o + k - j] for j in range(k + 1)) % 3
                     for o in range(0, size, h) for k in range(h))

    one = tuple(int(i % h == 0) for i in range(size))
    y = tuple(int(i % h == 1) for i in range(size))
    gens = [y]
    for a in range(6):
        # Hensel lift sqrt(1 + (-1)^a y^2) with the selected signs.
        target = tuple((b + (-1)**a * c) % 3 for b, c in zip(one, mul(y, y)))
        v = [signs[(a + i // h) % 6] * b % 3 for i, b in enumerate(one)]
        for k in range(1, h):
            square = mul(v, v)
            for o in range(0, size, h):
                v[o + k] = (target[o + k] - square[o + k]) * 2 * v[o] % 3
        if mul(v, v) != target:
            raise AssertionError("incorrect square root")
        gens.append(tuple(v))

    w = tuple((b + c) % 3 for b, c in zip(y, gens[1]))
    fourth = mul(mul(w, w), mul(w, w))
    basis = {0: one}
    scalars = [one]
    if size > 12:
        uniformizer = tuple(((-1)**(i // h) if i % h == 6 else 0) % 3
                            for i in range(size))
        scalars.append(uniformizer)
        insert(basis, uniformizer, 3)
    ranks = []
    for _ in range(3):
        for v in tuple(basis.values()):
            for g in gens:
                insert(basis, mul(v, g), 3)
        ranks.append(len(basis))
    for scalar in scalars:
        insert(basis, mul(scalar, fourth), 3)
    if len(basis) != size:
        raise AssertionError(("quartic failed", signs, ranks))
    return tuple(ranks)


def wild_ranks(signs):
    d = next(i for i in range(1, 7) if signs[i:] + signs[:i] == signs)
    ranks = wild_span(signs, d, 12 // d)
    if 12 - ranks[-1] != int(d <= 2):
        raise AssertionError(("unexpected cubic defect", signs, ranks))
    if d == 2:
        lifted = wild_span(signs, d, 12)
        if 24 - lifted[-1] != 2:
            raise AssertionError(("alternating word", signs, lifted))
    return d, ranks


def split_cubic(p):
    """Check both defects in (Z/p^2)[t]/(t^3-p) on four components."""
    modulus = p * p

    def lift_root(order):
        base = next(x for x in range(2, p) if pow(x, order, p) == 1
                    and all(pow(x, order // q, p) != 1 for q in prime_factors(order)))
        return pow(base, p, modulus)

    d, omega = lift_root(8), lift_root(3)
    i = d * d % modulus
    c = (i, i, -i, -i)
    one = (1, 0, 0) * 4

    def mul(v, u):
        result = []
        for j in range(0, 12, 3):
            poly = [0] * 3
            for a, b in product(range(3), repeat=2):
                carry, degree = divmod(a + b, 3)
                poly[degree] += p**carry * v[j + a] * u[j + b]
            result.extend(x % modulus for x in poly)
        return tuple(result)

    def sigma(v):
        return tuple(v[(j + 3) % 12] * omega**(j % 3) % modulus for j in range(12))

    def length(rows):
        # Eliminate unit pivots first. The remaining rows are multiples
        # of p, and after division determine the second layer.
        units, divided = {}, {}
        for row in rows:
            for j, pivot in units.items():
                row = tuple((x - row[j] * b) % modulus for x, b in zip(row, pivot))
            j = next((j for j, x in enumerate(row) if x % p), None)
            if j is None:
                insert(divided, tuple(x // p for x in row), p)
            else:
                scale = pow(row[j], -1, modulus)
                units[j] = tuple(x * scale % modulus for x in row)
        # Reproject divided rows, as new unit pivots may have appeared.
        layer = {}
        for row in list(units.values()) + list(divided.values()):
            insert(layer, tuple(x % p for x in row), p)
        return 24 - len(units) - len(layer)

    for ratio in (1, -1, d, pow(d, -1, modulus), 2):
        x = (1, ratio, 1, ratio)
        # W=C(1+u)/(1-u), u=tX/(2C). All terms of degree >=6 vanish.
        w = []
        for a, b in zip(c, x):
            u = b * pow(2 * a, -1, modulus) % modulus
            poly = [a, 0, 0]
            for j in range(1, 6):
                poly[j % 3] += 2 * a * u**j * p**(j // 3)
            w.extend(z % modulus for z in poly)
        orbit = [tuple(w)]
        for _ in range(11):
            orbit.append(sigma(orbit[-1]))
        if sigma(orbit[-1]) != orbit[0] or mul(orbit[0], orbit[6]) != one:
            raise AssertionError(("reciprocity", p, ratio))
        rows = [one] + orbit + [mul(a, b) for a, b in combinations_with_replacement(orbit, 2)]
        cubic = mul(mul(orbit[1], orbit[1]), orbit[6])
        defect = ratio % p in (1, p - 1) or pow(ratio, 4, p) == p - 1
        if length(rows) != int(defect) or length(rows + [cubic]) != 0:
            raise AssertionError(("local length or correction", p, ratio))
    print(f"Split degree twelve at p={p}: both defect types and cubic checked modulo p^2")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--m", nargs="+", type=int, default=(*range(5, 22, 2), 33),
                        help="odd parameters >= 5 for the first family")
    parser.add_argument("--four", nargs="+", type=int, default=(3, 5, 7, 9, 15, 33, 65),
                        help="odd parts >= 3 for degrees divisible by four")
    parser.add_argument("--family", type=int, nargs=2, action="append", metavar=("H", "M"),
                        help="also check degree 2^H * M, H >= 2, M odd >= 3 (repeatable)")
    parser.add_argument("--ternary", nargs=2, type=int, default=(1, 16),
                        metavar=("FIRST", "LAST"), help="inclusive exponents h >= 1")
    parser.add_argument("--binary", type=int, default=13, metavar="D",
                        help="verify the first binary gaps through product degree D >= 1")
    args = parser.parse_args()
    if args.binary < 1:
        parser.error("require --binary D with D >= 1")
    binary_pair(args.binary)
    small_pairs()
    print("Degree 36 candidates before the inverse-pair test:", exclude_fourth_gap(36))
    first, last = args.ternary
    if not 1 <= first <= last:
        parser.error("require 1 <= FIRST <= LAST")
    for h in range(first, last + 1):
        ranks = ternary_fibre(h)
        if len(ranks) - 1 > length_bound(1 << h):
            raise AssertionError(("ternary fibre exceeds bound", h, ranks))
    check_bounds()
    for m in args.m:
        sharp_fibre(m)
    for layers in args.four:
        labelled_fibre(2, layers, direct=True)
    for h in range(3, 6):
        labelled_fibre(h, 7, direct=True)
    for h in range(3, 7):
        labelled_fibre(h, sharp_start(h), direct=(h == 3))
    labelled_fibre(3, 81, direct=True)
    for h, layers in args.family or []:
        labelled_fibre(h, layers)
    print("n e nonempty generating pair_test deficient_N2 deficient_N3")
    for n in (12, 16):
        for e in range(1, n + 1):
            if n % e == 0:
                supports(n, e)
    print("All cubic deficiencies excluded by the odd-square test.")
    print("Wild family at three: sign period, ranks N1..N3, word count")
    for (period, ranks), count in sorted(Counter(map(wild_ranks, product((-1, 1), repeat=6))).items()):
        print(period, ranks, count)
    for prime in (73, 97, 193):
        split_cubic(prime)
    print("PASS")
