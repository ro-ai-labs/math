#!/usr/bin/env python3
"""Finite checks for the intersection and transfer bounds. Run with python3 -IBO.

Enumerate the augmentation annihilators, binary moment kernels and sharp
finite group examples. The number field realization uses separate theorems.
"""

from collections import Counter
from itertools import combinations, product
from math import gcd


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def augmentation(p, d):
    """Test every subfamily of the projective characters on F_p^d."""
    vectors = list(product(range(p), repeat=d))
    labels = [x for x in vectors if next((a for a in x if a), 0) == 1]
    rows = [[sum(a*b for a, b in zip(x, y)) % p for y in labels] for x in vectors]
    # The lift-sum bound p^(d-1) suffices for the dual of the cokernel.
    modulus = p**(d-1)
    width = p - 1
    r = len(labels)
    dual = []
    for flat in product(range(modulus), repeat=r*width):
        f = [(0,) + flat[i:i+width] for i in range(0, r*width, width)]
        if all(sum(g[a] for g, a in zip(f, row)) % modulus == 0 for row in rows):
            support = sum(1 << i for i, g in enumerate(f) if any(g))
            dual.append((support, [modulus // gcd(modulus, *g) for g in f]))
    # Extend functions on any subfamily by zero, then project to each target.
    row_masks = [sum(1 << i for i, a in enumerate(row) if a) for row in rows]
    hist = Counter()
    for family in range(1, 1 << r):
        if family.bit_count() < 2:
            continue
        for i in range(r):
            if family >> i & 1:
                order = max(orders[i] for s, orders in dual if s & family == s)
                independent = any(row & family == 1 << i for row in row_masks)
                require((order == 1) == independent, (p, d, family, i, order))
                hist[order] += 1
    return dict(sorted(hist.items()))


def moment_minimum(d, t, cm):
    """Exhaust all assignments W_e in e wedge V satisfying the moment tests."""
    n = 1 << d
    monomials = [x for x in range(n) if x.bit_count() < t]
    pairs = list(combinations(range(d), 2))
    basis = {}
    kernel = []
    # For each e omit one vector supported on a nonzero bit of e.
    # The remaining coordinate vectors give a basis modulo the line <e>.
    index = 0
    for e in range(n//2 if cm else 1, n):
        for j in range(d):
            if 1 << j == e & -e:
                continue
            wedge = sum(1 << i for i, (a, b) in enumerate(pairs)
                        if (j == a and e >> b & 1) or (j == b and e >> a & 1))
            col = sum(wedge << (i*len(pairs)) for i, mask in enumerate(monomials)
                      if e & mask == mask)
            tag = 1 << index
            index += 1
            while col:
                pivot = col.bit_length()
                if pivot not in basis:
                    basis[pivot] = col, tag
                    break
                x, y = basis[pivot]
                col ^= x
                tag ^= y
            else:
                kernel.append(tag)
    require(0 < len(kernel) <= 20, (d, t, cm, len(kernel)))
    # Gray code enumeration. Count the nonzero (d-1)-bit blocks.
    mask = sum(1 << i for i in range(0, index, d-1))
    word = 0
    minimum = n
    for k in range(1, 1 << len(kernel)):
        word ^= kernel[(k & -k).bit_length() - 1]
        support = word
        for j in range(1, d-1):
            support |= word >> j
        minimum = min(minimum, (support & mask).bit_count())
    expected = (1 << (t+1)) - (1 if cm and t >= 2 else 2)
    require(minimum == expected, (d, t, cm, minimum, expected))
    return (1 << len(kernel)) - 1, minimum


def transfer_boundary(m):
    """Moment equations and the extra square equation for the odd affine family."""
    d = m + 1
    n = 1 << d
    masks = [x for x in range(n) if x.bit_count() < m-1]
    pairs = list(combinations(range(d), 2))
    basis = {}
    count = 0
    # Delete the purely imaginary coordinate, use all remaining odd points.
    for e in range(n//2+1, n):
        for j in range(m):
            count += 1
            wedge = sum(1 << i for i, (a, b) in enumerate(pairs)
                        if (j == a and e >> b & 1) or (j == b and e >> a & 1))
            square = sum(1 << g for g in range(n)
                         if g >> j & 1 and (g & e).bit_count() % 2 == 0)
            col = square | sum(wedge << (n+i*len(pairs)) for i, mask in enumerate(masks)
                               if e & mask == mask)
            while col:
                pivot = col.bit_length()
                if pivot not in basis:
                    basis[pivot] = col
                    break
                col ^= basis[pivot]
    require(count - len(basis) == 1, ("transfer boundary", m))


def generated(one, generators, multiply):
    found = {one}
    todo = [one]
    while todo:
        x = todo.pop()
        for g in generators:
            y = multiply(x, g)
            if y not in found:
                found.add(y)
                todo.append(y)
    return found


def regular_transfer(m):
    """Check all basis translations of (Z/q)[H] and all sign weights."""
    q = 1 << m
    # H has one imaginary bit above m real bits. Its odd characters
    # give q coordinate maps on the regular module, each of order q.
    weights = [tuple((-1)**((u & h).bit_count() % 2) for u in range(q, 2*q))
               for h in range(2*q)]
    require(len(set(weights)) == 2*q, "faithful sign family")
    require(weights[0] == (1,)*q, "primitive inertia")
    for h, row in enumerate(weights):
        require(sum(row) % q == 0, "regular sum")
        for a, basis in enumerate(weights):
            require(weights[h ^ a] == tuple(x*y for x, y in zip(row, basis)),
                    "crossed action")


def example(m, cm):
    """Compute actual finite intersection quotients for every target.

    Elements of P are (h,v), acting by signs of h on the translation v.
    Subgroups in the translation group are stored as vectors alone.
    """
    q = 1 << m
    top = q if cm else q//2
    labels = (list(range(q+1, 2*q)) if cm else
              [u for u in range(1, q) if u != top])
    signs = [tuple((-1)**((u & h).bit_count() % 2) for u in labels)
             for h in range(2*top)]
    zero = (0,)*len(labels)
    one = (0, zero)
    gens = [(top, zero if cm else (1,)*len(labels))]
    for j in range(top.bit_length()-1):
        gens.append((1 << j, tuple((u >> j) & 1 for u in labels) if cm else zero))

    def act(h, v):
        return tuple((s*x) % q for s, x in zip(signs[h], v))

    def mul(g, z):
        h, v = g
        k, w = z
        return h ^ k, tuple((x+s*y) % q for x, s, y in zip(v, signs[h], w))

    def inv(g):
        h, v = g
        return h, tuple((-s*x) % q for s, x in zip(signs[h], v))

    def comm(g, z):
        return mul(mul(g, z), inv(mul(z, g)))

    def normal_span(elements):
        # All conjugates of these translations are obtained by the sign action.
        require(all(h == 0 for h, _ in elements), "non-translation")
        vectors = {act(k, v) for _, v in elements for k in range(2*top)}
        return generated(zero, vectors - {zero},
                         lambda v, w: tuple((a+b) % q for a, b in zip(v, w)))

    def derived(generators):
        return normal_span([comm(x, y) for x, y in combinations(generators, 2)])

    group = generated(one, gens, mul)
    require({h for h, _ in group} == set(range(2*top)), "sign projection")
    derived_group = derived(gens)
    if cm:
        for h, v in group:
            b = h % q
            require((sum(v) + (q//2 if b else 0)) % q == 0, "coordinate sum")
            if h & top and mul((h, v), (h, v)) == one:
                require(b == 0, "involution over conjugation")
    else:
        require(all(sum(v) % q == 0 for v in derived_group), "derived sum")

    kernels = []
    rotations = []
    for i in range(len(labels)):
        def inside(g):
            return signs[g[0]][i] == 1

        # Schreier generators for U_i with coset representatives 1 and t.
        t = next(g for g in gens if not inside(g))
        schreier = set()
        for a in (one, t):
            for g in gens:
                x = mul(a, g)
                schreier.add(x if inside(x) else mul(x, inv(t)))
        schreier.discard(one)
        require(len(generated(one, schreier, mul)) * 2 == len(group), "Schreier index")
        if cm:
            # Standard index-two transfer on generators modulo U_i'.
            transfers = [mul(g, mul(mul(t, g), inv(t))) if inside(g) else mul(g, g)
                         for g in gens]
            vectors = [comm(x, y) for x, y in combinations(schreier, 2)]
            kernel = normal_span(vectors + transfers)
            rotations.append({(h, v) for h, v in group if signs[h][i] == 1})
        else:
            kernel = derived(schreier)
        require(all(v[i] == 0 for v in kernel), ("coordinate descent", i))
        kernels.append(kernel)

    # For R the numerator is P'. For T it is U_i, with every other
    # transfer kernel lying in U_i here since it consists of translations.
    sizes = set()
    for i, kernel in enumerate(kernels):
        other = set.intersection(*(s for j, s in enumerate(kernels) if i != j))
        denominator = {tuple((x+y) % q for x, y in zip(v, w))
                       for v in kernel for w in other}
        numerator = rotations[i] if cm else {(0, v) for v in derived_group}
        require(all((0, v) in numerator for v in denominator), "quotient inclusion")
        require(all(v[i] == 0 for v in denominator), "coordinate on quotient")
        require(len(numerator) % len(denominator) == 0, "quotient order")
        sizes.add(len(numerator)//len(denominator))
        expected = q if cm else q//2
        require(len({v[i] for _, v in numerator}) == expected, "coordinate order")
        # Direct exponent check in the quotient, independent of coordinates.
        order = 1
        powers = numerator
        while any(h or v not in denominator for h, v in powers):
            powers = {mul(x, x) for x in powers}
            order *= 2
            require(order <= expected, "exponent too large")
        require(order == expected, "exponent too small")
    return len(group), len(labels), sorted(sizes), order


def main():
    for p, d, expected in [(2, 2, {1: 6, 2: 3}), (2, 3, {1: 154, 2: 280, 4: 7}),
                           (3, 2, {1: 12, 3: 16})]:
        hist = augmentation(p, d)
        require(hist == expected, (p, d, hist))
        print(f"p={p}, d={d}   augmentation exponent counts {hist}")
    for m in range(2, 8):
        transfer_boundary(m)
    print("Transfer boundary dimension one for m = 2 through 7.")
    for m in range(1, 7):
        regular_transfer(m)
    print("Regular transfer families verified for r = 2, 4, 8, 16, 32, 64.")
    examples = {(False, 2): (16, 2, [2], 2), (False, 3): (4096, 6, [4], 4),
                (True, 2): (32, 3, [8], 4), (True, 3): (8192, 7, [32], 8)}
    for cm in (False, True):
        total = 0
        minima = []
        for d in range(3 if cm else 2, 8):
            t = d - (2 if cm else 1)
            count, minimum = moment_minimum(d, t, cm)
            total += count
            minima.append(minimum)
        count, _ = moment_minimum(4, 1 if cm else 2, cm)
        require(total + count == (262410 if cm else 524533), "moment solution count")
        print(f"CM={cm}   {total+count} nonzero moment solutions, minima {minima}")
        for m in (2, 3):
            result = example(m, cm)
            require(result == examples[cm, m], ("group data", m, cm, result))
            size, r, orders, exponent = result
            print(f"{'T' if cm else 'R'}   r={r}   |P|={size}   "
                  f"quotient orders {orders}   exponent {exponent}   all targets")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
