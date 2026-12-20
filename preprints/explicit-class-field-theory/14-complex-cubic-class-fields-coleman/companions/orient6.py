"""Orient period-six Artin translations assuming the common-translation theorem.

Run python3 -BO orient6.py in the companions directory with python-flint.
Uses a single balanced monomial, only proper levels, and no numerical
decisions about Frobenius. The calculated integers use a certified bound
at the real embedding of the cubic.
"""
from functools import lru_cache
from math import gcd

from flint import acb, arb, ctx, fmpz_mat, fmpz_poly

from formula_orbit import PARAMS, Q, RESIDUE, UNIT_POWER, divisors, X, power, det, adj, mv
from inertia4 import norm, residue
from orbit45 import gamma_sums
from units4 import embedding
from verify_cyclic_trace import e, require

PERIOD = 6
N, W, BETA, LAM, _ = PARAMS[PERIOD]
# Maximal proper divisors on which the full period survives.
LEVELS = tuple(sorted(N//p for p in divisors(N) if len(divisors(p)) == 2 and
                      all(pow(LAM, j, N//p) != 1 for j in range(1, PERIOD))))
# (norm, reduction of beta, positive generator in 1,beta,beta^2)
PRIMES = ((5, 2, (2, -1, 0)), (11, 6, (-1, 2, 0)), (23, 10, (-1, 0, 3)))
POS, NEG = (0, 1, 8), (4, 10, 14)
ONE = (1, 1)


@lru_cache(None)
def orbits(m):
    require(N % m == 0 and pow(LAM, PERIOD, m) == 1, "level")
    ids, reps, old = {}, [], set()
    for k in range(1, m):
        if k not in ids:
            row = len(reps)
            reps.append(k)
            cycle = {k*pow(LAM, i, m) % m for i in range(PERIOD)}
            if len(cycle) != PERIOD:
                require(gcd(k, m) != 1, "primitive row has shorter period")
                old.add(row)
            for x in cycle:
                ids[x] = row
    return ids, reps, old


def label(g, m):
    s, k = g
    ids, reps, _ = orbits(m)
    return s, reps[ids[k % m]]


def mul(x, y, m):
    return label((x[0]*y[0], x[1]*y[1]), m)


def inv(x, m):
    return label((x[0], pow(x[1], -1, m)), m)


def group(m):
    return [(s, k) for s in (1, -1) for k in orbits(m)[1] if gcd(k, m) == 1]


def artin(v):
    (s, i), = [(s, i) for s in (1, -1) for i in range(UNIT_POWER)
               if s*pow(RESIDUE, i, Q) % Q == residue(v, RESIDUE, Q)]
    return label((s, s*residue(v, BETA, N)*pow(BETA, -i, N)), N)


def check_primes():
    x = fmpz_poly([0, 1])
    labels = [pow(-RESIDUE, j, Q) for j in range(Q-1)]
    # The origin coefficient is determined by the sum. In the remaining
    # coordinates the determinant is the cyclic resultant for dilation.
    rows = []
    common = 0
    for pos, neg in [(POS, NEG), ((0, 1, 2), (3, 6, 13))]:
        require(len(pos) == len(neg) and all(
            (sum(t**d for t in pos)-sum(t**d for t in neg)) % Q == 0 for d in (1, 2)
        ), "moments")
        col = [pos.count(t)-neg.count(t) for t in labels]
        poly = fmpz_poly(col)
        determinant = abs(int(poly.resultant(x**(Q-1)-1)))
        require(determinant != 0, "cyclic invertibility of the test")
        common = gcd(common, determinant)
        print("table", pos, neg, "absolute resultant", determinant,
              "index over moments", determinant//Q**2)
        rows.extend(col[i:]+col[:i] for i in range(len(col)))
    require(common == Q**2, "dilation criterion")
    # Check the combined lattice directly, also for the translated triple.
    h = fmpz_mat(rows).hnf()
    a, b = 1, 2
    reflected = (a, b, -a-b)
    v = [sum((t-u) % Q == 0 for u in reflected) -
         sum((t+u) % Q == 0 for u in reflected) for t in range(Q)]
    translates = [(v[i:]+v[:i])[1:] for i in range(Q)]
    # Reorder additive columns to the signed multiplicative chart.
    h2 = fmpz_mat([[row[t-1] for t in labels] for row in translates]).hnf()
    require(h.tolist()[:Q-1] == h2.tolist()[:Q-1] and
            abs(fmpz_mat(h.tolist()[:Q-1]).det()) == Q**2, "both lattices")
    subgroup = {ONE}
    for p, r, v in PRIMES:
        require(p > 1 and all(p % i for i in range(2, p)) and gcd(p, Q*N) == 1,
                "prime norm")
        require(norm(v) == p and (r**3-r-1) % p == residue(v, r, p) == 0,
                ("prime generator", p))
        x = z = artin(v)
        expanded = set(subgroup)
        while z not in subgroup:
            expanded.update(mul(z, y, N) for y in subgroup)
            z = mul(z, x, N)
        subgroup = expanded
        print("prime", p, "label", x, "subgroup size", len(subgroup), flush=True)
    require(subgroup == set(group(N)), "Artin generators")
    kernels = {g for g in subgroup if all(label(g, m) == ONE for m in LEVELS)}
    require(kernels == {ONE}, "projections separate")


def analytic(m):
    """Signed translates of a balanced monomial at all primitive k*T/C6*(N/m)."""
    ids, reps, old = orbits(m)
    points = [tuple(k*w % m for w in W) for k in range(m)]
    require(all(t and s for x, t, s in points[1:]), "no strip walls")
    c = [(1, t) for t in POS] + [(-1, t) for t in NEG]
    require(sum(s for s, t in c) == 0 and
            all(sum(s*t**j for s, t in c) % Q == 0 for j in (1, 2)), "admissible")
    cubic = sum(s*t**3 for s, t in c)
    tol = arb(2)**(32-ctx.prec)
    with ctx.extraprec(48):
        beta, _ = embedding()
        lam = beta**(-UNIT_POWER)
        T, S = (lam-1)/Q, (1-1/lam)/Q
        f = gamma_sums(PERIOD, points, ids, reps, old, T, S, tol)
        phase = e(arb((-13*PERIOD*cubic) % Q)/Q)
        err = arb(0, (2*PERIOD*len(c)*tol).upper())
        pad = acb(err, err)
        result = {}
        for k in reps:
            if gcd(k, m) != 1:
                continue
            a, b = f[ids[k]], f[ids[m-k]]
            exponent = sum(s*(a[t]-b[-t]) for s, t in c)
            z = phase*(exponent+pad).exp()
            require(abs(z) > 0 and z.is_finite(), "nonzero value")
            result[1, k], result[-1, k] = z, 1/z
        return result


def trace_matrix():
    # Build the trace pairing in the integral basis from the cubic.
    tr = [sum(a[i][i] for i in range(3)) for a in (power(X, k) for k in range(5))]
    return tuple(tuple(tr[i+j] for i in range(3)) for j in range(3))


PAIR = trace_matrix()
DEN, DUAL = det(PAIR), adj(PAIR)


@lru_cache(None)
def trace_data(prec, bound):
    bc, br = embedding()
    shift = 2
    while not (bound * br**(2-shift) < arb(1)/8):
        shift += 1
    return shift, [(bc**i, arb(0, (bound*br**i).upper()))
                   for i in range(-shift, 3-shift)]


def recover(z, bound):
    t = []
    shift, data = trace_data(ctx.prec, bound)
    for scale, error in data:
        n = (2*(scale*z).real + error).unique_fmpz()
        require(n is not None, ("no unique integral trace", z))
        t.append(int(n))
    for _ in range(shift):
        t.append(t[-3]+t[-2])
    coords = mv(DUAL, t[-3:])
    require(all(x % DEN == 0 for x in coords), "trace pairing")
    return tuple(x//DEN for x in coords)


def orient(m, candidates):
    values = analytic(m)
    G = group(m)
    require(set(G) == set(values), "signed labels")
    require(all(abs(z) < 173 for z in values.values()), "test size")
    print("level", m, "size", len(G), "trace shift", trace_data(ctx.prec, len(G))[0],
          flush=True)

    def correlation(a, powers):
        z = sum(powers[g] * values[mul(g, a, m)] for g in G)
        return recover(z, len(G))

    @lru_cache(None)
    def base(a):
        return correlation(a, values)

    for p, r, v in PRIMES:
        expected = label(artin(v), m)
        todo = {label(g, m) for g in candidates[p]}
        powers = {g: z**p for g, z in values.items()}
        steps = [len(todo)]
        tests = []
        for a in G:
            if len(todo) <= 1:
                break
            residue_p = residue(correlation(a, powers), r, p)
            tests.append((a, residue_p))
            todo = {b for b in todo if residue(base(mul(a, inv(b, m), m)), r, p)
                    == residue_p}
            require(expected in todo, ("wrong Artin orientation", p, m, expected, a))
            steps.append(len(todo))
        require(todo == {expected}, ("ambiguous Frobenius", p, m))
        candidates[p] = {g for g in candidates[p] if label(g, m) in todo}
        print(" ", p, expected, steps, tests, "left upstairs", len(candidates[p]), flush=True)
    print("distinct base correlations tested", base.cache_info().currsize, flush=True)


def main():
    check_primes()
    full = set(group(N))
    candidates = {p: set(full) for p, r, v in PRIMES}
    for m in LEVELS:
        orient(m, candidates)
    for p, r, v in PRIMES:
        require(candidates[p] == {artin(v)}, ("unique arithmetic Frobenius", p))
    print("PASS arithmetic orientation on all", len(full), "signed labels")


if __name__ == "__main__":
    with ctx.workprec(256):
        ctx.threads = 4
        main()
