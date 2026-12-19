#!/usr/bin/env python3
"""Exhaustive tests of the filtered injection minimum. Run python3 -IBO."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import prod


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


# A group type is a sorted tuple of exponents of its cyclic summands.
# Vectors in G/2G are bit masks. Subspaces are sets of these vectors.
def flags(r, e):
    subs = {frozenset({0})}
    for x in range(1, 1 << r):
        subs |= {U | {u ^ x for u in U} for U in subs}
    return [W for W in product(subs, repeat=e)
            if all(U <= V for U, V in zip(W, W[1:]))]


def partitions(n, least=1):
    if not n:
        yield ()
    for i in range(least, n+1):
        for rest in partitions(n-i, i):
            yield (i,)+rest


def preimages(A, B, cols):
    # All preimages of F_(a-1)(B) on top, for this induced mod-2 map.
    images = [0]
    for x in cols:
        images.extend([x ^ y for y in images])
    return tuple(frozenset(v for v, y in enumerate(images) if y < 1 << k)
                 for k in (sum(b < a for b in B) for a in range(1, max(A)+1)))


def injections(A, B):
    # Entry i->j is 2^max(b_j-a_i,0) times a residue mod 2^min(a_i,b_j).
    # Its low bit determines both induced maps, on G/2G and on G[2].
    options = []
    for a in A:
        top = sum(1 << j for j, b in enumerate(B) if b <= a)
        soc = sum(1 << j for j, b in enumerate(B) if b >= a)
        options.append([(x & soc, x & top) for x in range(1 << len(B)) if x & soc])
    maps = Counter()

    def extend(i, span, cols):
        if i < 0:
            maps[cols] += 1
            return
        for s, t in options[i]:
            if s not in span:
                extend(i-1, span + tuple(s ^ v for v in span), (t,)+cols)

    extend(len(A)-1, (0,), ())
    lifts = 1 << sum(min(a, b)-1 for a in A for b in B)
    by_flag = Counter()
    for cols, count in maps.items():
        by_flag[preimages(A, B, cols)] += count*lifts
    # Independent cardinality check by choosing images in decreasing order.
    sizes = [sum(b >= a for b in B) for a in reversed(A)]
    expected = prod(max(0, 2**s-2**i)*2**(len(B)-s) for i, s in enumerate(sizes))
    check(sum(by_flag.values()) == expected*lifts, "injection count", A, B)
    return by_flag, sum(maps.values())


def height(A, x):
    return A[x.bit_length()-1] if x else 0


def adapted_bases(A):
    choices = [[v for v in range(1 << len(A)) if height(A, v) == a] for a in A]
    bases = []
    for basis in product(*choices):
        span = {0}
        for v in basis:
            span |= {x ^ v for x in span}
        if len(span) == 1 << len(A):
            bases.append(basis)
    return bases


def construct(A, W, bases):
    # Verify the proposed normal form on all actual group elements.
    basis = next(T for T in bases if all(
        1 << sum(x in U for x in T) == len(U) for U in W))
    mark = tuple(int(v in W[a-1]) for a, v in zip(A, basis))
    B = tuple(a+k for a, k in zip(A, mark))
    source, target = set(), set()
    for c in product(*(range(1 << a) for a in A)):
        x = tuple(sum(t*((v >> i) & 1) for t, v in zip(c, basis)) % (1 << a)
                  for i, a in enumerate(A))
        y = tuple(t << k for t, k in zip(c, mark))
        source.add(x)
        target.add(y)
        top = sum((t % 2) << i for i, t in enumerate(x))
        h = max((b for b, t in zip(B, y) if t % 2), default=0)
        check(all(top not in U or h < a for a, U in enumerate(W, 1)), "flag", A, W)
    check(len(source) == len(target) == 1 << sum(A), "injection", A, W)
    return tuple(sorted(B))


def expected(A, W):
    F = [frozenset(v for v in range(1 << len(A)) if height(A, v) <= a)
         for a in range(max(A)+1)]
    return sum(len(U & F[a]).bit_length()-len(U & F[a-1]).bit_length()
               for a, U in enumerate(W, 1))


def generators(A, W):
    F = [frozenset(v for v in range(1 << len(A)) if height(A, v) <= a)
         for a in range(max(A)+1)]
    def dimension(U):
        return len(U).bit_length()-1
    return max((dimension(W[t-1] & F[t])-dimension(W[t-1] & F[t-1]) if t else 0)
               + dimension(U)-dimension(U & F[t])
               for t, U in enumerate(W+(W[-1],)))


def test(A):
    r = len(A)
    WS = flags(r, max(A))
    bases = adapted_bases(A)
    best = {W: r+1 for W in WS}
    types = {W: set() for W in WS}
    fewest = {W: r+1 for W in WS}
    lowbits = total = 0
    # The injection G -> product Z/2^(a_i+1) by doubling has index 2^r.
    # An overgroup at index 2^k needs at most r+k generators.
    for k in range(r+1):
        for B in partitions(sum(A)+k):
            if not (r <= len(B) <= r+k) or max(B) < max(A):
                continue
            data, patterns = injections(A, B)
            lowbits += patterns
            total += sum(data.values())
            for W in WS:
                for T in data:
                    if not all(U <= V for U, V in zip(W, T)):
                        continue
                    # T[0] is the kernel on reduction modulo two.
                    ng = len(B)-r+len(T[0]).bit_length()-1
                    check(ng >= generators(A, W), "generator bound", A, B, W)
                    if best[W] >= k:
                        best[W] = k
                        types[W].add(B)
                        fewest[W] = min(fewest[W], ng)
    for W in WS:
        check(fewest[W] == generators(A, W), "generators", A, W)
        check(best[W] == expected(A, W), "minimum", A, W, best[W])
        check(types[W] == {construct(A, W, bases)}, "optimal type", A, W)
    if A == (1, 2, 3):
        W = (frozenset({0, 7}),)*3
        check(best[W] == 1 and types[W] == {(1, 2, 4)}, "mixed line")
        V = frozenset(range(8))
        check(best[W[:1]+(V, V)] == 2, "mixed flag")
    return len(WS), lowbits, total, Counter(best.values())


def worst(A):
    # Abstract nested test spaces. Each new coordinate first acts at
    # a specified level. Enumerate all permitted columns of each length.
    e = max(A)
    profiles = 0
    for dims in combinations_with_replacement(range(4), e):
        entries = [next(a for a, d in enumerate(dims, 1) if d > i)
                   for i in range(dims[-1])]
        predicted = min(d+sum(b > a for b in A) for a, d in enumerate((0,)+dims))
        largest = 0
        for cols in product(*(range(1 << dims[b-1]) for b in A)):
            rows = [sum(((c >> i) & 1) << j for j, c in enumerate(cols))
                    for i in range(len(entries))]
            U = {0}
            W = []
            for a in range(1, e+1):
                for v, t in zip(rows, entries):
                    if t == a:
                        U |= {v ^ u for u in U}
                W.append(frozenset(U))
            largest = max(largest, expected(A, W))
        check(largest == predicted, "worst", A, dims, predicted, largest)
        profiles += 1
    return profiles


def caveats():
    # A descending family is a counterexample to the unmodified formula.
    A = (1, 2)
    W = (frozenset({0, 2}), frozenset({0}))
    check(expected(A, W) == 0, "descending", A)
    for B, possible in [((1, 2), False), ((1, 3), True)]:
        data, _ = injections(A, B)
        check(any(W[0] <= T[0] for T in data) == possible, "descending obstruction")

    # An optimal quotient can be cyclic of order 4, even though the
    # adapted-basis construction gives an elementary quotient of order 4.
    A, B = (1, 3), (2, 4)
    W = (frozenset({0, 1}), frozenset({0, 1}), frozenset(range(4)))
    image = {((2*i+j) % 4, 2*j) for i in range(2) for j in range(8)}
    check(len(image) == 16 and (0, 2) not in image and (0, 4) in image, "cyclic quotient")
    check(expected(A, W) == 2 and preimages(A, B, (0, 1)) == W, "cyclic optimum")


if __name__ == "__main__":
    cases = bits = actual = 0
    census = Counter()
    groups = [A for r in range(1, 4) for A in combinations_with_replacement((1, 2, 3), r)]
    for A in groups:
        n, b, t, hist = test(A)
        cases += n
        bits += b
        actual += t
        census.update(hist)
    profiles = sum(worst(A) for A in groups)
    print("PASS quotient generators and", profiles, "worst-case profiles")
    caveats()
    print("PASS", len(groups), "source types,", cases, "flags, counts by log index", dict(census))
    print("PASS", bits, "injective bit matrices representing", actual, "injections")
    print("PASS mixed levels, descending counterexample and cyclic optimal quotient")
