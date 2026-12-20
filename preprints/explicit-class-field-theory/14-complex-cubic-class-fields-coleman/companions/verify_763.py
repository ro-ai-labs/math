"""Certify distinct logarithms and the distribution tests at 763.

Run python3 -BO verify_763.py after verify_perm6.py. The triple search
uses 64-bit integers only, with the input errors verified in Arb.
"""
from collections import defaultdict
from itertools import permutations, product

from verify_affine6 import analytic, ctx, group_rows, np, require
from formula_orbit import PARAMS, orbits, UNIT_POWER, Q, block_counts
from math import gcd, factorial
from flint import acb, arb

LEFT, RIGHT = 2, 3
PERIOD = LEFT * RIGHT
P, R = (PARAMS[n][0] for n in (LEFT, RIGHT))
N, _, B, A, _ = PARAMS[PERIOD]
EXTRA = N // (P*R)
require(P*R*EXTRA == N and gcd(P*R, EXTRA) == 1, "coprime projection")
ERROR = 2  # absolute error per logarithm, in units of 2^-48


def orbit(x, h, m, d):
    return min(x*pow(h, j, m) % m for j in range(d))


def representatives():
    _, _, reps, ix, old = orbits(PERIOD)
    order, _ = group_rows([(0, row) for row in ix], old)
    return [reps[j] for j in order]


def logs(u):
    def entry(a):
        y = int(a[0]) % (1 << 64)+(int(a[1]) << 64)
        return arb(y, 1)/(1 << 64)

    def one(j, t):
        x, y = u[j, 0, t]
        return abs(acb(entry(x), entry(y))).log()

    def pack(v):
        t = v*(1 << 48)
        x = int(t.mid().floor().unique_fmpz())
        require(abs(t-x) < ERROR and abs(x) < 1 << 54, "log enclosure")
        return x

    pure, mixed = {}, {}
    for j, k in enumerate(representatives()):
        if k % R and (k % P or k % EXTRA):
            z = orbit(k, B, N, UNIT_POWER*PERIOD)
            if z not in pure:
                pure[z] = pack(-sum(one(j, t) for t in range(1, Q)))
        if k % EXTRA == 0 and k % P and k % R:
            a = orbit(k, A, P, LEFT)
            b = orbit(k, A, R, RIGHT)
            mixed[a, b] = pack(one(j, 1))
    require(len(pure) == 2*block_counts(PERIOD)[PERIOD, Q-1] and
            len(mixed)*PERIOD == (P-1)*(R-1), "class counts")
    for labels in pure, mixed:
        v = sorted(labels.values())
        require(min(b-a for a, b in zip(v, v[1:])) > 2*ERROR, "distinct logs")
    vv = sorted([s*z for z in mixed.values() for s in (-1, 1)])
    require(min(b-a for a, b in zip(vv, vv[1:])) > 2*ERROR, "distinct signed logs")
    return pure, mixed


def triples(values, groups):
    require(all(len(g) == 3 and len(set(g)) == 3 for g in groups), "triples")
    v = np.array(sorted(values.values()), dtype=np.int64)
    for g in groups:
        target = sum(values[k] for k in g)
        count = 0
        radius = 2*ERROR*len(g)
        for i in range(len(v)-2):
            # One entry per j in [i+1,len(v)-2]. Count k>j.
            t = target-v[i]-v[i+1:-1]
            start = np.arange(i+2, len(v))
            lo = np.maximum(start, np.searchsorted(v, t-radius, side="left"))
            hi = np.maximum(start, np.searchsorted(v, t+radius, side="right"))
            count += int(np.sum(hi-lo))
        require(count == 1, "unique triple")
    print("PASS", len(groups), "unique triples among", len(v), "entries", flush=True)


def fibers(pure, mixed):
    groups = defaultdict(list)
    for k in pure:
        if k % EXTRA == 0:
            groups[orbit(k, B, R, UNIT_POWER*RIGHT)].append(k)
    require(len(groups)*UNIT_POWER*RIGHT == R-1, "pure groups")
    triples(pure, list(groups.values()))

    f = sorted(set(a for a, b in mixed))
    g = sorted(set(b for a, b in mixed))
    require(len(f)*LEFT == P-1 and len(g)*RIGHT == R-1, "mixed coordinates")
    triples(mixed, [[(a, b) for a in f] for b in g])

    # H acts freely on each of two orbits of size 18 on g. A permutation
    # commuting with H over g is determined by one S_3 per orbit.
    def act(t, a):
        return orbit(t*a, A, P, LEFT)

    idx, roots = {}, []
    for b in g:
        if b in idx:
            continue
        roots.append(b)
        for t in [s*B**j for s in (-1, 1) for j in range(UNIT_POWER)]:
            z = orbit(t*b, A, R, RIGHT)
            require(z in g and z not in idx, "free action")
            idx[z] = (len(roots)-1, {act(t, a): i for i, a in enumerate(f)}, t)
    require(len(roots)*(Q-1) == len(g), "two orbits")

    kept = []
    for pair in product(permutations(f), repeat=len(roots)):
        def phi(a, z):
            i, j, t = idx[z]
            return act(t, pair[i][j[a]])

        if all(abs(sum(mixed[a, z]-mixed[phi(a, z), z] for z in g)) <= 2*ERROR*len(g) for a in f):
            kept.append(pair)
    require(kept == [(tuple(f),)*len(roots)], "row products")
    print("PASS only the identity among", factorial(len(f))**len(roots), "permutations")


def ray_arithmetic():
    """Recover the Euler products, power exponents and the signed Smith matrix."""
    from math import prod
    from flint import fmpz_mat
    from formula_orbit import RESIDUE, X, I, add, det, mm, lam0

    # In each residue field evaluate 1-beta+beta^2, 1+lambda+lambda^2,
    # and 1-lambda respectively. Verify that each generates its prime.
    generators = {P: add(add(I, X, -1), mm(X, X)),
                  R: add(add(I, lam0), mm(lam0, lam0)), Q: add(I, lam0, -1)}
    roots = {P: B % P, R: B % R, Q: RESIDUE}

    def residue(gen, p):
        return sum(row[0]*roots[p]**i for i, row in enumerate(gen)) % p

    for p, gen in generators.items():
        require(det(gen) == p and residue(gen, p) == 0, "prime generator")

    def mult(a, b, level):
        return tuple(x*y % p for p, x, y in zip(level, a, b))

    def power(row, j, level):
        return tuple(pow(x, j, p) for p, x in zip(level, row))

    def group(level):
        beta = tuple(roots[p] for p in level)
        units = {power(beta, i, level) for i in range(UNIT_POWER*PERIOD)}
        require(power(beta, len(units), level) == (1,)*len(level), "unit order")
        return units

    euler = []
    for level in ((P, R), (P, R, Q)):
        factors = []
        for p in level:
            base = tuple(l for l in level if l != p)
            units = group(base)
            if tuple(l-1 for l in base) in units:
                continue
            half = prod(l-1 for l in base)//(2*len(units))
            prime = tuple(residue(generators[p], l) for l in base)
            for i in range(1, half+1):
                g = power(prime, i, base)
                minus = tuple(-x % l for x, l in zip(g, base))
                if g in units or minus in units:
                    require(minus in units and half % i == 0, "sign class")
                    beta = tuple(roots[l] for l in base)
                    k = next(k for k in range(len(units)) if power(beta, k, base) == minus)
                    print("Euler projection", level, p, half, i, k, flush=True)
                    factors.append(2**(half//i))
                    break
            else:
                raise ArithmeticError("missing Frobenius order")
        euler.append(prod(factors))
    require(euler == [4, 64], "Euler products")

    full = (P, R, Q)
    units = group(full)

    def label(a):
        return min(mult(a, u, full) for u in units)

    def opposite(a):
        return label(tuple(-x for x in a))

    classes = {label(x) for x in product(*(range(1, l) for l in full))}
    basis = sorted(g for g in classes if g < opposite(g))
    n = len(basis)
    require(n*2 == len(classes) == 216, "mixed classes")
    indices = {g: (i, 1) for i, g in enumerate(basis)}
    indices.update({opposite(g): (i, -1) for i, g in enumerate(basis)})
    delta = {label((1, 1, t)) for t in range(1, Q)}
    lift = tuple(residue(generators[Q], l) for l in (P, R))+(1,)
    h = len(delta)
    r = n//h
    terms = [label(mult(g, power(lift, j, full), full)) for g in delta for j in range(r)]
    require(len({indices[g][0] for g in terms}) == n, "signed coset basis")
    matrix = [[2*int(i == j) for j in range(n)] for i in range(n)]
    for j, g in enumerate(basis):
        for t in terms:
            i, sign = indices[label(mult(g, t, full))]
            matrix[i][j] += sign
    smith = fmpz_mat(matrix).snf()
    last = 2*((h+1)**r+1)
    require([int(smith[i, i]) for i in range(n)] == [1]+[2]*(n-2)+[last], "Smith factors")
    lower = (R-1)//len(group((R,)))
    d = gcd(Q**r+1, sum(Q**j for j in range(0, 2*r, lower)))
    require((d, Q*d) == (129961, 2469259) and last//gcd(last, 4*d) == 181, "powers")
    print("PASS Euler products", euler, "exponents", d, Q*d,
          "Smith factors 1, 2 repeated", n-2, "times and", last, flush=True)


def check763(u):
    ray_arithmetic()
    fibers(*logs(u))


if __name__ == "__main__":
    with ctx.workprec(128):
        ctx.threads = 4
        check763(analytic()[2])
