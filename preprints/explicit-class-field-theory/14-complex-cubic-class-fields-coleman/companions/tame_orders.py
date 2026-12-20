"""Moment generators and the local order formula for any finite abelian group.

Only the Python standard library is required. The shortest path implementation
is for small and medium groups. orders6.close uses a faster method when all
line defects are at most one.
"""
from heapq import heappop, heappush
from itertools import product
from math import isqrt, prod


def prime_factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def moment_generator(p, moments):
    """Return a primitive root a modulo p² and P_S in ascending degree.

    The coefficient at degree j belongs to the nonzero column a**j mod p.
    Give the origin the negative sum of the coefficients.
    """
    if p < 3 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
        raise ValueError("p must be an odd prime")
    indices = sorted(set(moments))
    if any(not isinstance(i, int) or not 1 <= i <= p-2 for i in indices):
        raise ValueError("moments must be integers between 1 and p-2")
    n = p*(p-1)
    factors = tuple(prime_factors(n))
    a = next(x for x in range(2, p*p)
             if x % p and all(pow(x, n//q, p*p) != 1 for q in factors))
    row = [1]
    for i in indices:
        power = a**i
        row = [u-power*v for u, v in zip([0]+row, row+[0])]
    return a, row


def local_order(dims, e, weights, defects):
    """Compute line lengths, total length and conductor exponent in Lemma 2.

    dims gives cyclic orders of the dual group. weights gives the inertia
    weights of its cyclic generators. defects is the list of nonnegative
    line lengths in lexicographic grid order, with the last index fastest.
    """
    dims = tuple(dims)
    weights = tuple(weights)
    defects = list(defects)
    if not isinstance(e, int) or e <= 0 or len(weights) != len(dims):
        raise ValueError("invalid inertia data")
    if any(not isinstance(n, int) or n < 1 or not isinstance(w, int) or n*w % e
           for n, w in zip(dims, weights)):
        raise ValueError("weights must define a homomorphism")
    if len(defects) != prod(dims) or any(not isinstance(a, int) or a < 0 for a in defects):
        raise ValueError("one nonnegative defect per character is required")
    grid = list(product(*(range(n) for n in dims)))
    r = [sum(a*b for a, b in zip(x, weights)) % e for x in grid]
    if len(set(r)) != e:
        raise ValueError("inertia weights are not surjective")
    # Edge g -> g+x has length r(x)+e*a(x). Empty path costs zero.
    cost = [i+e*a for i, a in zip(r, defects)]
    dist = {grid[0]: 0}
    todo = [(0, grid[0])]
    seen = set()
    while todo:
        d, x = heappop(todo)
        if x in seen:
            continue
        seen.add(x)
        for t, y in zip(cost, grid):
            z = tuple((i+j) % n for i, j, n in zip(x, y, dims))
            if z not in dist or d+t < dist[z]:
                dist[z] = d+t
                heappush(todo, (d+t, z))
    b = [(dist[x]-i)//e for x, i in zip(grid, r)]
    return b, sum(b), max(0, max(dist.values())-e+1)
