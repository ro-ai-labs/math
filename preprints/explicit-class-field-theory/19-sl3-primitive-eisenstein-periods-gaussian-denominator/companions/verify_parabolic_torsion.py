"""Finite checks for the parabolic torsion calculation in Paper 19.

Run with python3 -IBO verify_parabolic_torsion.py. The passage from arithmetic
cohomology to finite groups is a manuscript argument, not assumed by the
matrix enumerations below.
"""

from itertools import combinations, product
from math import gcd


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


# Encode [z 0 0; x a b; y c d] by (a,b,c,d,x,y,z). The SL2 block has
# x=y=0 and z=1. All matrices used here have determinant one.
I = (1, 0, 0, 1, 0, 0, 1)
T = (1, 1, 0, 1, 0, 0, 1)


def mul(g, h, m):
    a, b, c, d, x, y, z = g
    e, f, j, k, r, s, t = h
    return ((a*e+b*j) % m, (a*f+b*k) % m, (c*e+d*j) % m, (c*f+d*k) % m,
            (x*t+a*r+b*s) % m, (y*t+c*r+d*s) % m, z*t % m)


def inv(g, m):
    a, b, c, d, x, y, z = g
    return (z*d % m, -z*b % m, -z*c % m, z*a % m,
            (b*y-d*x) % m, (c*x-a*y) % m, (a*d-b*c) % m)


def conjugate(g, h, m):
    return mul(mul(g, h, m), inv(g, m), m)


def subgroup(gens, m):
    seen, todo = {I}, [I]
    while todo:
        g = todo.pop()
        for s in gens:
            h = mul(g, s, m)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return seen


def derived(gens, m):
    """Take the normal closure of the generator commutators."""
    for g in gens:
        check(mul(g, inv(g, m), m) == I, "inverse", m, g)
    seeds = {mul(conjugate(g, h, m), inv(h, m), m)
             for g, h in combinations(gens, 2)} - {I}
    while True:
        group = subgroup(seeds, m)
        extra = {conjugate(g, s, m) for g in gens for s in seeds} - group
        if not extra:
            return group
        seeds.update(extra)


def check_groups(m):
    units = [u for u in range(m) if gcd(u, m) == 1]
    diagonals = [(u, 0, 0, 1, 0, 0, pow(u, -1, m)) for u in units]
    gens = [(0, m-1, 1, 0, 0, 0, 1), T]
    sl = {(a, b, c, d, 0, 0, 1) for a, b, c, d in product(range(m), repeat=4)
          if (a*d-b*c) % m == 1}
    check(subgroup(gens, m) == sl, "S,T generation", m)
    comm = derived(gens, m)
    order = gcd(12, m)
    check(len(sl) == order*len(comm), "SL2 index", m)
    # Label each coset by the exponent of the proposed generator E12(1).
    labels, power = {}, I
    for i in range(order):
        labels.update((mul(power, h, m), i) for h in comm)
        power = mul(power, T, m)
    check(labels.keys() == sl and power in comm, "generator", m)
    for u, g in zip(units, diagonals):
        for h in sl:
            check(labels[conjugate(g, h, m)] == u*labels[h] % order,
                  "determinant action", m, u, h)

    if m <= 5:
        # Check both the kernel z=1 and the full first-row parabolic.
        gens.append((1, 0, 0, 1, 1, 0, 1))
        kernel = subgroup(gens, m)
        check(len(kernel) == m*m*len(sl) == order*len(derived(gens, m)),
              "parabolic kernel", m)
        gens.extend(diagonals[1:])
        size = len(units)*len(kernel)
        index = len(units)*gcd(2, m)
        check(len(subgroup(gens, m)) == size == index*len(derived(gens, m)),
              "full parabolic", m)
    return len(sl), len(comm), order, len(units)*len(sl)


def cocycle_count(n, stabilized):
    """Count normalized crossed homomorphisms on the product of unit groups."""
    # chi(2)=-1 at 11 and i at 13, represented by exponents of i.
    step = {11: 2, 13: 1}[n]
    chi = {pow(2, j, n): step*j % 4 for j in range(n-1)}
    check(len(chi) == n-1 and chi[3] == 0 and chi[n-1] == 2, "character", n)
    # In K/O normalize f(2,1)=0 by a coboundary. Commutation forces all
    # values into ker(chi(2)-1), of order two, with trivial unit action.
    # Keep one F2 unknown per unit and reduce every cocycle equation.
    second = (1, 2) if stabilized else (1,)
    bits = {g: 1 << i for i, g in enumerate(product(chi, second))}
    normal = bits[2, 1]
    pivots = {normal.bit_length(): normal}
    for (a, b), (c, d) in product(bits, repeat=2):
        check(chi[a*c % n] == (chi[a]+chi[c]) % 4, "multiplicativity", n)
        row = bits[a, b] ^ bits[c, d] ^ bits[a*c % n, b*d % 3]
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    count = 1 << (len(bits)-len(pivots))
    check(count == (2 if stabilized else 1), "normalized cocycles", n, count)
    return count


def main():
    print("m  |SL2|  |derived|  |abelianization|  diagonal checks")
    for m in (2, 3, 4, 5, 8, 9, 11, 13):
        print(m, *check_groups(m))
    for n in (11, 13):
        counts = [cocycle_count(n, level3) for level3 in (False, True)]
        print(f"N={n} predicted H^2 torsion orders (base, level 3) = {counts}")
    print("PASS 8 SL2 groups, 4 SL3 parabolics and their kernels, 4 unit groups")


if __name__ == "__main__":
    main()
