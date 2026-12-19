"""Finite index checks for tame_comparison.tex. Run with python3 -IBO.

These test finite abelian groups, independently of the arithmetic comparison.
The auxiliary prime 3 is used only in the finite calculation.
"""

from itertools import product
from math import prod


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def gram_orbit(seed, prime, modulus):
    """Binary Gram matrices (a,b,c) in all bases, using swap, shear and scaling."""
    units = {i for i in range(modulus) if i % prime}
    unit = next(u for u in sorted(units)
                if {pow(u, j, modulus) for j in range(len(units))} == units)
    found, pending = {seed}, [seed]
    while pending:
        a, b, c = pending.pop()
        for h in ((c, b, a), (a, a+b, a+2*b+c), (unit*unit*a, unit*b, c)):
            gram = tuple(x % modulus for x in h)
            if gram not in found:
                found.add(gram)
                pending.append(gram)
    return found


def check_binary(p, depth):
    """Use the two cyclic resolutions and enumerate all mixed boundaries."""
    m = p**depth
    nonsquare = next(i for i in range(1, p) if pow(i, (p-1)//2, p) == p-1)
    forms = [gram_orbit((1, 0, m-nonsquare), p, m), gram_orbit((0, 1, 0), p, m)]
    # Their union has 18, 486 and 13,122 forms for p=3 at depths 1, 2 and 3.
    expected = {(a, b, c) for a, b, c in product(range(m), repeat=3)
                if (a*c-b*b) % p}
    check(forms[0].isdisjoint(forms[1]) and forms[0] | forms[1] == expected,
          "binary orbits", p, depth)
    tests = 0
    for s in range(1, 5):
        mod = p**s
        for k in range(1, min(depth, s)+1):
            best = [-1, -1]
            for i in range(depth+1):
                for j in range(i+1):
                    # Cyclic orders p^i, p^j in a basis adapted to the subgroup.
                    x, y = p**(s-k+depth-i), p**(s-k+depth-j)
                    boundaries = {((-t*p**j) % mod, (t*p**i) % mod)
                                  for t in range(mod)}
                    for w, orbit in enumerate(forms):
                        tests += len(orbit)
                        for a, b, c in orbit:
                            if a*x % mod or c*y % mod:
                                continue
                            if j and (b*x % mod, b*y % mod) not in boundaries:
                                continue
                            best[w] = max(best[w], i+j)
            for w in (0, 1):
                actual = 2*depth-best[w]
                target = 2*k-w*max(0, min(depth, s)+k-depth)
                check(actual == target, "binary index", p, depth, s, k, w, actual)
    return len(expected), tests


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def lattices(p, mods):
    """Enumerate triangular row Hermite bases L containing the periods.

    Each subgroup lifts uniquely to a lattice between diag(mods) and Z^r.
    Alongside L compute its relation matrix R with R L = diag(mods).
    Only the nonzero triangular part of each row is stored.
    """
    if not mods:
        yield (), ()
        return
    for rows, rels in lattices(p, mods[:-1]):
        d = len(rows)
        pivot = 1
        while pivot <= mods[-1]:
            for prefix in product(*(range(row[-1]) for row in rows)):
                coeff = [0]*d + [mods[-1]//pivot]
                rest = [-coeff[-1]*v for v in prefix]
                for i in reversed(range(d)):
                    coeff[i], rem = divmod(rest[i], rows[i][-1])
                    if rem:
                        break
                    for j in range(i):
                        rest[j] -= coeff[i]*rows[i][j]
                else:
                    yield rows+(prefix+(pivot,),), rels+(tuple(coeff),)
            pivot *= p


def subgroup_data(p, mods, rows, rels):
    """List actual elements, find the socle and tabulate possible lift changes."""
    rank = len(mods)
    gens = [row+(0,)*(rank-len(row)) for row in rows]
    periods = [m//row[-1] for m, row in zip(mods, rows)]
    columns = list(zip(*gens))
    for i, relation in enumerate(rels):
        check(all(dot(relation, col) == (m if i == j else 0)
                  for j, (col, m) in enumerate(zip(columns, mods))),
              "lattice period", mods, rows, i)
    elements = {tuple(dot(column, t) % m for column, m in zip(columns, mods))
                for t in product(*(range(d) for d in periods))}
    check(len(elements) == prod(periods), "subgroup size", mods, rows)
    socle = [tuple(x//(m//p) for x, m in zip(g, mods)) for g in elements
             if all(p*x % m == 0 for x, m in zip(g, mods))]
    changes = {tuple(dot(r, t) % p for r in rels)
               for t in product(range(p), repeat=rank)}
    check(len(socle)*len(changes) == p**rank, "relations", mods, rows)
    return gens, socle, changes, frozenset(elements)


def vanishes_by_characters(p, mods, gens, rels, changes, weights):
    """Restrict the H^1 and integral H^2 factors without using the socle.

    Evaluating the first factor on g gives the integral H^2 character
    h -> sum_i (g_i mod p) w_i h_i / m_i mod 1. Its reduction vanishes iff it has
    a p-th root on the subgroup. Divide lifted values by p, then try all
    possible changes by multiples of 1/p against the subgroup relations.
    """
    denom = max(mods)
    for g in gens:
        coeff = [(x % p)*w*(denom//m) for x, w, m in zip(g, weights, mods)]
        lifts = [dot(coeff, h) % denom for h in gens]
        errors = [dot(r, lifts) for r in rels]
        check(all(e % denom == 0 for e in errors), "character", mods, g)
        if tuple((-e//denom) % p for e in errors) not in changes:
            return False
    return True


def check_mixed(p, depths):
    """Compare character lifts, orthogonality and the optimal subgroup index."""
    mods = tuple(p**a for a in depths)
    nonsquare = next(x for x in range(1, p) if pow(x, (p-1)//2, p) == p-1)
    # A diagonal form in odd characteristic has just two square classes per entry.
    best = {w: 0 for w in product((1, nonsquare), repeat=len(mods))}
    seen = set()
    for rows, rels in lattices(p, mods):
        gens, socle, changes, elements = subgroup_data(p, mods, rows, rels)
        check(elements not in seen, "duplicate subgroup", mods, rows)
        seen.add(elements)
        for weights in best:
            zero = vanishes_by_characters(p, mods, gens, rels, changes, weights)
            orthogonal = all(sum(a*b*w for a, b, w in zip(g, v, weights)) % p == 0
                             for g in gens for v in socle)
            check(zero == orthogonal, "restriction", mods, rows, weights)
            if zero:
                best[weights] = max(best[weights], len(elements))
    for weights, size in best.items():
        short = [w for w, a in zip(weights, depths) if a == 1]
        witt = len(short)//2
        if len(short) % 2 == 0 and pow((-1)**witt*prod(short), (p-1)//2, p) != 1:
            witt -= 1
        check(size*p**(len(depths)-witt) == prod(mods),
              "mixed index", mods, weights, size)
    return len(seen), len(best)*len(seen)


def check_examples():
    # Two depth-one primes at 5, where the diagonal line cancels the obstruction.
    check(all((q*q-1) % 5 == 0 and (q*q-1) % 25 for q in (19, 29)),
          "depth at 5")
    check(all((x*x+4*x*x) % 5 == 0 for x in range(5)), "isotropic line")
    # The same embedded order-seven class on a subgroup of type (49,7).
    check((197**2-1) % 49 == 0 and (197**2-1) % 343, "depth at 7")
    v = (1, 30, -31)
    check(sum(v) == 0 and dot(v, v) % 49 == 0, "isotropic lift")
    for mod, expected in ((7, False), (49, True)):
        pair = (mod//7, 0)
        boundaries = {((-7*t) % mod, (49*t) % mod) for t in range(mod)}
        check((pair in boundaries) == expected, "change of precision", mod)


def main():
    check_examples()
    binary = [(3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1), (7, 2)]
    forms, tests = zip(*(check_binary(p, a) for p, a in binary))
    check(sum(forms[:3]) == 13626, "binary form count at 3", forms)
    shapes = [(3, (1, 2)), (3, (1, 3)), (3, (1, 1, 2)), (3, (1, 2, 2)),
              (3, (1, 2, 3)), (3, (1, 1, 1, 2)), (5, (1, 1)), (5, (1, 2)),
              (5, (1, 1, 2)), (5, (1, 2, 2)), (7, (1, 2)), (7, (1, 1, 2))]
    groups, pairs = zip(*(check_mixed(p, depths) for p, depths in shapes))
    print(f"PASS 2 examples, {sum(forms)} binary forms, {sum(tests)} restriction tests, "
          f"{len(shapes)} products, {sum(groups)} subgroups, "
          f"{sum(pairs)} restriction comparisons")


if __name__ == "__main__":
    main()
