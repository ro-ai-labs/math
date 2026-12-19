#!/usr/bin/env python3
"""Finite tests for Tame inertia and the Northcott property over number fields.

These tests cover the homomorphisms on finite trees and the two norm
identities. The class fields, conductors and integral bases are checked
independently by tame_pairs.gp and tame_obstacle.gp.
"""

from math import gcd


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def check_splittings():
    # An epimorphism C_{md} -> C_m is multiplication by a unit a mod m.
    # Check every such map for small m, including two distinct eligible d.
    count = 0
    for m in range(2, 65):
        for d in (m - 1, 2 * m - 1):
            n = m * d
            require((m + 1) * (n + 1) % (m * m) == 1, (m, d))
            for a in range(1, m):
                if gcd(a, m) != 1:
                    continue
                lift = d * pow(a * d, -1, m)
                # Independent check by enumeration in the subgroup killed by m.
                hits = [x for x in range(0, n, d) if a * x % m == 1]
                require(hits == [lift], (m, d, a))
                count += 1
    return count


def check_section(root, width, depth):
    # A finite prefix of the forest. Group orders satisfy the norm
    # congruence, but the simulated vertex norms need not be prime powers.
    orders = [root]
    edges = []
    level = [0]
    for _ in range(depth):
        children = []
        for v in level:
            m = orders[v]
            for j in range(width):
                d = (j + 2) * m - 1
                u = len(orders)
                orders.append(m * d)
                children.append(u)
                a = (m - 1) if not j else 1
                edges.append((v, u, a))
        level = children

    def section(z):
        x = [z[0]] + [0] * len(edges)
        for t, (v, u, a) in zip(z, edges):
            m = orders[v]
            d = orders[u] // m
            x[u] = d * ((t - x[v]) * pow(a * d, -1, m) % m)
        return x

    # Test the images of every generator and all defining relations.
    for j, (parent, _, _) in enumerate(edges):
        z = [int(i == j) for i in range(len(edges))]
        x = section(z)
        require(all(orders[parent] * t % n == 0 for t, n in zip(x, orders)), j)
        target = [(x[v] + a * x[u]) % orders[v] for v, u, a in edges]
        require(target == z, (root, j))
    diagonal = [int(v == 0) for v, _, _ in edges]
    require(section(diagonal) == [1] + [0] * len(edges), root)
    return len(edges)


def norm(m):
    # In the cubic basis 1,t,t^2, multiplication by t sends
    # (a,b,c) to (c,a-c,b). For z use Phi_7 or Phi_8.
    n = 6 if m == 7 else 4
    size = 3 * n
    cols = []

    def t_mul(x):
        return x[2*n:] + [a - c for a, c in zip(x[:n], x[2*n:])] + x[n:2*n]

    def z_mul(x):
        y = []
        for k in range(0, size, n):
            block = x[k:k+n]
            high = block[-1]
            y.extend([a - (high if m == 7 or i == 0 else 0)
                      for i, a in enumerate([0] + block[:-1])])
        return y

    for j in range(size):
        x = [int(i == j) for i in range(size)]
        b = x
        for _ in range(1 if m == 7 else 6):
            b = t_mul(b)
        for _ in range(2 if m == 7 else 1):
            b = [u - v for u, v in zip(b, z_mul(b))]
        cols.append([a + (7 if m == 7 else -16) * c for a, c in zip(x, b)])

    # Fraction-free determinant of the transpose of multiplication by y.
    prev = sign = 1
    for j in range(size - 1):
        pivot = next(i for i in range(j, size) if cols[i][j])
        if pivot != j:
            cols[pivot], cols[j] = cols[j], cols[pivot]
            sign = -sign
        for i in range(j + 1, size):
            for k in range(j + 1, size):
                value = cols[j][j] * cols[i][k] - cols[i][j] * cols[j][k]
                cols[i][k], rem = divmod(value, prev)
                require(not rem, (m, j, i, k))
        prev = cols[j][j]
    return sign * cols[-1][-1]


def main():
    maps = check_splittings()
    edges = sum(check_section(m, w, depth)
                for m in (2, 6, 7, 8, 12, 30)
                for w, depth in ((1, 8), (2, 5), (3, 4)))
    for m, q in [(7, 21374865688416398047), (8, 126189968047609)]:
        require(norm(m) == (m + 1) * q, ("absolute norm", m))
        require((q - 1) % m == 0 and gcd((q - 1) // m, m) == 1, ("order", m))
    print(f"PASS {maps} split maps, {edges} section generators, 2 absolute norms")


if __name__ == "__main__":
    main()
