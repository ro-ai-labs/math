"""Exact Stark and smoothing indices for the seven period-five ray levels.

Run python3 -BO stark_index5.py with python-flint 0.9.0. All operations
use integers or finite fields. Matrices on the lower levels have rank 240.
"""
from itertools import product
from math import gcd, lcm, prod

from flint import fmpz_mat, nmod_mat

from inertia5 import ALLOWED, A, B, G, N, ONE, crt, mul, norm, power, residue
from verify_cyclic_trace import require

PRIMES = {19: (2, 0, 1), 61: (0, 4, 1), 271: (-1, 6, 2)}
MODULI = (19, 61, 271, 1159, 5149, 16531, 314089)
HALF = [g for g in G if g[0] == 1]
INDEX = {r: i for i, (_, r) in enumerate(HALF)}


def artin(v):
    (s, i), = [(s, i) for s in (-1, 1) for i in range(9)
               if s*6**i % 19 == v[19]]
    r = crt(v[61], v[271])*s*pow(B, -i, N) % N
    g, = [(s, r*A**j % N) for j in range(5) if pow(r*A**j, 12, 61) == 1]
    return g


def local():
    inertia, frob = {}, {}
    for p, r in ALLOWED:
        b = PRIMES[p]
        require(norm(b) == p and residue(b, r, p) == 0, "positive generator")
        frob[p] = artin({q: 1 if q == p else residue(b, u, q) for q, u in ALLOWED})
        inertia[p] = {artin({q: x if q == p else 1 for q in PRIMES})
                      for x in range(1, p)}
        require(len(inertia[p]) == p-1, "inertia")
    require(frob == {19: (1, 9800), 61: (-1, 6602), 271: (-1, 10208)}, "local lifts")
    return inertia, frob


def ranks(inertia, frob):
    coords = {g: (270*(i//3240), 45*(i//270 % 12), 2*(i % 270))
              for i, g in enumerate(G)}
    used = set()
    support = {}
    losses = {}
    expected = iter(zip((1, 2, 3, 12, 51, 180, 3230),
                        (1, 3, 6, 15, 65, 240, 3240)))
    for m in MODULI:
        alive = set()
        for u, v in product(range(12), range(270)):
            def trivial(g):
                a, b, c = coords[g]
                return (a+u*b+v*c) % 540 == 0
            cond = prod(p for p in PRIMES if not all(map(trivial, inertia[p])))
            missing = tuple(p for p in PRIMES if m % p == 0 and cond % p and trivial(frob[p]))
            if m == MODULI[-1]:
                losses[missing] = losses.get(missing, 0)+1
            if m % cond or missing:
                continue
            alive.add((u, v))
        support[m] = alive
        used |= alive
        require((len(alive), len(used)) == next(expected), ("ranks", m))
        print(m, len(alive), len(used))
    require(losses == {(): 3230, (19,): 9, (271,): 1}, "Euler losses")
    needed = {1159, 16531, 314089}
    require(set.union(*(support[m] for m in needed)) == used, "three levels")
    for m in needed:
        require(set.union(*(s for k, s in support.items() if k != m)) != used,
                ("rank drop", m))
    require(pow(369997080, (446153867-1)//2, 446153867) == 1
            and (369997080**3-369997080-1) % 446153867 == 0,
            "square symbol at second ray-trivial prime")


def rows(m, inertia):
    # All signed coset sums at level m, one row from each pair.
    kernel = {ONE}
    for p in PRIMES:
        if m % p:
            kernel = {mul(x, y) for x in kernel for y in inertia[p]}
    seen = set()
    for r in HALF:
        if r in seen:
            continue
        row = {u: s for s, u in (mul(h, r) for h in kernel)}
        require(len(row) == len(kernel), "no negative stabilizer")
        seen.update((1, u) for u in row)
        yield [row.get(u, 0) for _, u in HALF]


def action(Y, pivots, S):
    # Restrict the sum of translations S to the saturated lower-level space.
    positions = []
    for j in pivots:
        positions.append([(sign, INDEX[HALF[j][1]*pow(r, -1, N) % N]) for sign, r in S])
    return fmpz_mat([[sum(s*y[k] for s, k in pos) for pos in positions] for y in Y])


def two_primes():
    for p, u, b, r in ((7, 5, (-1, 0, 2), 6750), (97, 51, (0, 5, -2), 8405)):
        require(norm(b) == p and residue(b, u, p) == 0 and (u**3-u-1) % p == 0
                and pow(u, (p-1)//2, p) == p-1, "prime and sign")
        require(artin({q: residue(b, v, q) for q, v in ALLOWED}) == (-1, r),
                "Artin pair")
    a, b = 6750, 8405
    require(pow(a, 108, N) == 1 and pow(b, 15, N) == pow(a, 66, N)
            and gcd(7**108-1, (-97)**15-(-7)**66) == 2, "scalar relations")
    subgroup = {pow(a, i, N)*pow(b, j, N) % N for i in range(108) for j in range(15)}
    even = {r for r, k in INDEX.items() if (k//270+k) % 2 == 0}
    require(subgroup == even and len(even) == 1620, "index-two subgroup")


def coinvariants(M, top, Y, pivots, eye, pair, primitive):
    # Present the lattice by a free R generator and a basis for its
    # intersection with the lower-level space. Impose the overlap relations.
    V, den = M.inv().numer_denom()

    def coords(X):
        result = (X*V).tolist()
        require(all(x % den == 0 for row in result for x in row), "integral action")
        return [[int(x//den) % 2 for x in row] for row in result]

    count = 2 if pair else 1
    relations = []
    for r in ((6750, 8405) if pair else (crt(32, 1), crt(1, 6))):
        T = action(Y, pivots, [(1, r)])-eye
        relations.extend([[0]*count+v for v in coords(M*T)])
    for y, row in zip(Y, coords(top)):
        cosets = [0]*count
        for k, x in enumerate(y):
            cosets[(k//270+k) % count] ^= x % 2
        relations.append(cosets+row)
    rank = nmod_mat(relations, 2).rank()
    require(rank == 240+count-4, "odd logarithm coinvariants")
    augmented = relations+[[0]*count+primitive]
    require(nmod_mat(augmented, 2).rank() == rank, "primitive row in smoothing ideal")
    print("PASS", "two-prime" if pair else "full", "relation rank", rank)


def volume(inertia, frob):
    X = fmpz_mat([r for m in MODULI[3:6] for r in rows(m, inertia)])
    Y = [[int(x) for x in z] for z in X.hnf().tolist() if any(z)]
    pivots = [next(j for j, x in enumerate(v) if x) for v in Y]
    n = len(pivots)
    eye = fmpz_mat([[int(i == j) for i in range(n)] for j in range(n)])
    require(X.nrows() == 246 and n == 240 and
            fmpz_mat([[v[j] for j in pivots] for v in Y]) == eye, "saturated basis")

    # Restrict the scaled Euler operators to V. At the same time
    # accumulate pivot coordinates of scale * (1 - product of Euler factors).
    D = {}
    z = fmpz_mat(1, n)
    scale = 1
    for p, I in inertia.items():
        group = [mul(h, power(frob[p], -1)) for h in I]
        D[p] = len(I)*eye-action(Y, pivots, group)
        signs = {r: sign for sign, r in group}
        require(len(signs) == len(I), "signed inertia transversal")
        row = fmpz_mat([[signs.get(HALF[j][1], 0) for j in pivots]])
        z = z*D[p]+scale*row
        scale *= len(I)
    mat = []
    levels = []
    for m in MODULI:
        if m == MODULI[-1]:
            R = eye
        else:
            R = fmpz_mat([[v[j] for j in pivots] for v in rows(m, inertia)])
        for p in PRIMES:
            R = R*D[p] if m % p == 0 else R*len(inertia[p])
        mat.extend(R.tolist())
        levels.extend([m]*R.nrows())
    H = fmpz_mat(mat).hnf().tolist()
    require(len(H) == 492 and not any(map(any, H[n:])), "lower basis shape")
    M = fmpz_mat(H[:n])
    require(abs(M.det()) == 4*scale**n, "covolume")
    print("PASS Stark lattice covolume 4")
    V, den = M.inv().numer_denom()
    numerators = (z*V).tolist()[0]
    order = lcm(*(den//gcd(x, den) for x in numerators))
    require(order == 3240, "least primitive Stark multiplier")
    primitive = [int(order*x//den) % 2 for x in numerators]
    print("PASS primitive Stark multiplier", order)
    transformed = (fmpz_mat(mat)*V).tolist()
    require(all(x % den == 0 for row in transformed for x in row), "level coordinates")
    coords = [[x//den for x in row] for row in transformed]
    for omit, expected in (((19, 61), 1), ((271,), 4), ((5149,), 4)):
        rows_kept = [r for m, r in zip(levels, coords) if m not in omit]
        reduced = fmpz_mat(rows_kept).hnf().tolist()
        require(abs(fmpz_mat(reduced[:n]).det()) == expected, ("level index", omit))
    print("PASS five levels necessary and sufficient")
    for pair in (False, True):
        coinvariants(M, R, Y, pivots, eye, pair, primitive)
    print("PASS primitive smoothed multiplier", order//2)


def main():
    inertia, frob = local()
    ranks(inertia, frob)
    two_primes()
    volume(inertia, frob)


if __name__ == "__main__":
    main()
