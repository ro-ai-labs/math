#!/usr/bin/env python3
"""Compute trivial-character winding ranks for Paper 07 over Q.

Each level-p newform contributes two oldforms at level 2p. One copy
remains after quotienting by pullback. The winding rank is the increase
in rank when the filtered paths are appended to a Manin presentation.
All entries are integers. python-flint computes their ranks over Q.
Pass --verify to repeat the calculation using a second presentation
and Farey parents in place of continued fractions.
"""

import argparse
from functools import lru_cache
from math import gcd, isqrt

from flint import fmpz_mat


PRIMES = (47, 59, 71, 79, 83, 103, 107, 127, 131, 139, 151, 167,
          191, 199, 223, 227, 239, 263)


def _require_prime(p):
    if p < 7 or any(p % k == 0 for k in range(2, isqrt(p) + 1)):
        raise ValueError("Expected a prime at least 7")


def _projective(p, twice):
    """Enumerate P^1(Z/NZ) using slopes modulo p and, if needed, modulo 2."""
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]

    def index(c, d):
        k = d % p
        i = c * inv[k] % p if k else p
        if twice:
            i += (p + 1) * (c % 2 if d % 2 else 2)
        return i

    rows = []
    for j in range(3 if twice else 1):
        for i in range(p + 1):
            c, d = (i, 1) if i < p else (1, 0)
            if twice:
                a, b = (j, 1) if j < 2 else (1, 0)
                c += ((a - c) % 2) * p
                d += ((b - d) % 2) * p
            if index(c, d) != len(rows):
                raise ArithmeticError("CRT slope mismatch")
            rows.append((c, d))
    return rows, index


def _plus_quotient(rows, index):
    """Quotient by S and complex conjugation before the order-three relations.

    The commuting involutions act on symbols by -1 and +1 respectively.
    An orbit with both signs on one symbol vanishes over Q.
    """
    lookup = [None] * len(rows)
    dimension = 0
    for i, (c, d) in enumerate(rows):
        if lookup[i] is not None:
            continue
        positive = {i, index(-c, d)}
        negative = {index(d, -c), index(d, c)}
        if positive & negative:
            for j in positive | negative:
                lookup[j] = (0, 0)
        else:
            for j in positive:
                lookup[j] = (dimension, 1)
            for j in negative:
                lookup[j] = (dimension, -1)
            dimension += 1
    return lookup, dimension


def presentation(p, twice=False):
    """Return integral Manin relations and winding vectors at p or 2p."""
    _require_prime(p)
    level = (2 if twice else 1) * p
    rows, index = _projective(p, twice)
    lookup, size = _plus_quotient(rows, index)
    relations = set()
    for c, d in rows:
        rel = [0] * size
        for a, b in ((c, d), (d, -c-d), (-c-d, c)):
            i, sign = lookup[index(a, b)]
            rel[i] += sign
        if any(rel):
            relations.add(tuple(rel))

    @lru_cache(maxsize=None)
    def paths(denominator):
        # Sum the paths {b/d, infinity} by consecutive convergents.
        total = [0] * size
        for b in range(denominator):
            r, s, sign = 1, 0, 1
            d = denominator
            while d:
                q, rem = divmod(b, d)
                r, s = s, r + q*s
                i, factor = lookup[index(sign*r, s)]
                total[i] += factor
                b, d, sign = d, rem, -sign
        return total

    @lru_cache(maxsize=None)
    def winding(n):
        terms = [paths(d) for d in range(1, n+1)
                 if n % d == 0 and gcd(n//d, level) == 1]
        return [sum(col) for col in zip(*terms)]

    # (T_3 - 4) T_n w = T_{3n} w - 4 T_n w + 3 T_{n/3} w.
    vectors = []
    for n in range(1, len(rows)//6 + 1):
        correction = winding(n//3) if n % 3 == 0 else [0]*size
        vectors.append(tuple(a - 4*b + 3*c
                             for a, b, c in zip(winding(3*n), winding(n), correction)))
    return sorted(relations), vectors


def winding_level(p, twice=False):
    """Compute the genus and rational plus winding rank at p or 2p."""
    relations, vectors = presentation(p, twice)
    size = len(vectors[0])
    rank = fmpz_mat(relations).rank() if relations else 0
    augmented = fmpz_mat(relations + vectors).rank()
    index = (3 if twice else 1) * (p + 1)
    cusps = 4 if twice else 2
    e2 = 2 if p % 4 == 1 else 0
    e3 = 2 if not twice and p % 3 == 1 else 0
    genus, rem = divmod(12 + index - 3*e2 - 4*e3 - 6*cusps, 12)
    if rem or size - rank != genus + cusps - 1 or not 0 <= augmented - rank <= genus:
        raise ArithmeticError(f"Inconsistent plus dimension at p={p}, twice={twice}")
    return {"level": p*(2 if twice else 1), "index": index,
            "sturm_bound": len(vectors), "genus": genus,
            "columns": size, "relations": len(relations), "relation_rank": rank,
            "augmented_rank": augmented, "winding_rank": augmented - rank}


def dual_winding_rank(p, twice=False):
    """Independent rank check in the uncompressed Manin dual over Q.

    Enumerate all unit multiples of representatives, retain all three
    relations, and expand paths by left Farey parents. The basis of
    the rational nullspace may be scaled by nonzero integers.
    """
    _require_prime(p)
    level = p * (2 if twice else 1)
    units = [u for u in range(1, level) if gcd(u, level) == 1]
    positions, rows = {}, []
    for c in range(level):
        for d in range(level):
            if (c, d) in positions or gcd(c, d, level) != 1:
                continue
            for u in units:
                positions[c*u % level, d*u % level] = len(rows)
            rows.append((c, d))
    size = len(rows)
    if size != (3 if twice else 1)*(p + 1) or len(positions) != len(units)*size:
        raise ArithmeticError("Unexpected projective orbit count")

    def index(c, d):
        return positions[c % level, d % level]

    R = fmpz_mat(3*size, size)
    for i, (c, d) in enumerate(rows):
        for j in (0, 1, 2):
            R[3*i + j, i] = 1
        R[3*i, index(d, -c)] += 1
        R[3*i + 1, index(d, -c-d)] += 1
        R[3*i + 1, index(-c-d, c)] += 1
        R[3*i + 2, index(-c, d)] -= 1
    dual, dim = R.nullspace()
    dual = fmpz_mat([[dual[i, j] for j in range(dim)] for i in range(size)])

    if dual.rank() != dim or not (R * dual).is_zero():
        raise ArithmeticError("Invalid Manin dual basis")

    @lru_cache(maxsize=None)
    def paths(d):
        total = [0]*size
        for a in range(d):
            common = gcd(a, d)
            x, y = a//common, d//common
            while x:
                # The left parent u/v has x*v-y*u=1 and 0<v<y.
                v = pow(x, -1, y)
                total[index(-v, y)] += 1
                x, y = (x*v - 1)//y, v
        total[index(0, 1)] += d
        return total

    filtered = []
    for n in range(1, size//6 + 1):
        col = [0]*size
        for m, k in ((3*n, 1), (n, -4), (n//3 if n % 3 == 0 else 0, 3)):
            for a in range(1, m + 1):
                if m % a == 0 and gcd(a, level) == 1:
                    col = [c + k*e for c, e in zip(col, paths(m//a))]
        filtered.append(col)
    return dim, (fmpz_mat(filtered) * dual).rank()


def prime_row(p, *, verify=False):
    """Count central zeros among trivial-character newforms at p and 2p.

    Conjugates count individually. Each level-p newform with nonzero
    central value contributes two dimensions to the level-2p winding
    space. Thus r_new = h_{2p} - 2h_p counts newforms of exact level
    2p with nonzero central value.
    """
    low, high = winding_level(p), winding_level(p, True)
    if verify:
        for twice, data in ((False, low), (True, high)):
            dim, rank = dual_winding_rank(p, twice)
            if dim != data["columns"] - data["relation_rank"] or rank != data["winding_rank"]:
                raise ArithmeticError(f"Dual winding mismatch at level {data['level']}")
    gp, g2p = low["genus"], high["genus"]
    hp, h2p = low["winding_rank"], high["winding_rank"]
    new = g2p - 2*gp
    r_new = h2p - 2*hp
    if not 0 <= r_new <= new:
        raise ArithmeticError(f"Bad old/new decomposition for p={p}")
    return dict(p=p, gp=gp, g2p=g2p, hp=hp, h2p=h2p, g_new=new, r_new=r_new,
                z_p=gp-hp, z_new=new-r_new, z_triv=(g2p-gp)-(h2p-hp))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="also check the full Manin dual")
    parser.add_argument("primes", type=int, nargs="*", default=PRIMES)
    args = parser.parse_args()
    for i, p in enumerate(args.primes):
        row = prime_row(p, verify=args.verify)
        if i == 0:
            print(*row.keys())
        print(*row.values(), flush=True)


if __name__ == "__main__":
    main()
