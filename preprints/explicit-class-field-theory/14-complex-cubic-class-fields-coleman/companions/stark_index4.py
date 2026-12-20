"""Stark logarithm lattices for the eleven period-four ray moduli. python-flint 0.9.0."""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm

from flint import fmpz_mat, nmod_mat

from inertia4 import ALLOWED, G, ONE, mul, norm, power, residue
from verify_cyclic_trace import require

PRIMES = {5: (1, 0, 1), 7: (-1, 0, 2), 19: (2, 0, 1), 37: (-2, 3, 0)}
HALF = [r for s, r in G if s == 1]
MODULI = (19, 35, 95, 133, 259, 665, 703, 1295, 3515, 4921, 24605)


def artin(v):
    (s, i), = [(s, i) for s in (-1, 1) for i in range(9)
               if s*6**i % 19 == v[19]]
    r = next(a for a in range(1, 1295) if all(a % p == v[p] for p in (5, 7, 37)))
    r = s*r*pow(642, -i, 1295) % 1295
    return next((s, r*993**j % 1295) for j in range(4) if r*993**j % 5 == 1)


def local():
    inertia, frob = {}, {}
    for p, r in ALLOWED:
        b = PRIMES[p]
        require(norm(b) == p and residue(b, r, p) == 0, "positive generator")
        frob[p] = artin({q: 1 if q == p else residue(b, u, q) for q, u in ALLOWED})
        inertia[p] = {artin({q: a if q == p else 1 for q in PRIMES})
                      for a in range(1, p)}
        require(len(inertia[p]) == p-1, "inertia")
    return inertia, frob


def vectors():
    inertia, frob = local()
    for m in MODULI:
        kernel = {ONE}
        for p in PRIMES:
            if m % p:
                kernel = {mul(x, y) for x in kernel for y in inertia[p]}
        a = Counter({x: Fraction(1) for x in kernel})
        for p in PRIMES:
            if m % p == 0:
                out = a.copy()
                for y in inertia[p]:
                    u = mul(power(frob[p], -1), y)
                    for x, v in a.items():
                        out[mul(x, u)] -= v/(p-1)
                a = out
        row = {r: a[1, r]-a[-1, r] for r in HALF}
        yield m, kernel, row


def two_primes(M):
    """Test two smoothing operators on a Hermite basis modulo 2."""
    require(pow(51, 12, 1295) == pow(431, 9, 1295)*51**3 % 1295 == 1
            and gcd(101**12-1, 17**9*101**3+1) == 2, "two scalar relations")
    inv, den = M.inv().numer_denom()
    lookup = {r: i for i, r in enumerate(HALF)}
    rows = []
    for p, b, t, sign, r in ((17, (1, 0, 2), 5, 1, 431),
                              (101, (4, 0, 1), 20, -1, 51)):
        require(norm(b) == p and residue(b, t, p) == 0 and (t**3-t-1) % p == 0
                and pow(t, (p-1)//2, p) == (-sign) % p, "prime and sign")
        require(artin({q: residue(b, u, q) for q, u in ALLOWED}) == (sign, r),
                "Artin pair")
        perm = [lookup[u*pow(r, -1, 1295) % 1295] for u in HALF]
        translated = fmpz_mat([[v[j] for j in perm] for v in M.tolist()])
        entries = ((translated-M)*inv).tolist()
        require(all(x % den == 0 for row in entries for x in row), "integral action")
        rows.extend([[int(x//den) % 2 for x in row] for row in entries])
    rank = nmod_mat(rows, 2).rank()
    require(rank == 211, "two auxiliary primes")
    print("PASS: primes 17 and 101, rank modulo two", rank)


def main():
    data = list(vectors())
    scale = lcm(*(x.denominator for _, _, row in data for x in row.values()))
    require(scale == 216 and len(HALF) == 216, "denominator and dimension")
    print("scale", scale, local()[1])
    expected = iter(zip((1, 1, 1, 3, 3, 6, 9, 12, 36, 54, 216),
                        (1, 1, 1, 3, 3, 6, 8, 11, 35, 50, 209),
                        (1, 2, 2, 4, 7, 9, 17, 25, 52, 92, 216)))
    rows = []
    for m, ker, row in data:
        used = set()
        part = []
        for r in HALF:
            if r in used:
                continue
            used.update(u*r % 1295 for s, u in ker)
            part.append([int(scale*row[t*pow(r, -1, 1295) % 1295]) for t in HALF])
        rows.extend(part)
        ranks = len(part), fmpz_mat(part).rank(), fmpz_mat(rows).rank()
        require(ranks == next(expected), ("rank", m, ranks))
        print(m, *ranks, flush=True)
    H = fmpz_mat(rows).hnf()
    M = fmpz_mat(H.tolist()[:216])
    require(len(rows) == 342 and not any(map(any, H.tolist()[216:])), "HNF shape")
    volume = Fraction(abs(int(M.det())), scale**216)
    require(volume == 8, "minus lattice covolume")
    print("PASS: covolume", volume)
    # Compute (2, g-1 : g in G) times the lattice in its scaled coordinates.
    # c acts by -1, so only two more group generators are needed.
    extra = [[2*x for x in row] for row in M.tolist()]
    for a, b in ((3, 1), (1, 2)):
        g, = [r for r in HALF if r % 7 == a and r % 37 == b]
        lookup = {r: i for i, r in enumerate(HALF)}
        perm = [lookup[t*pow(g, -1, 1295) % 1295] for t in HALF]
        extra.extend([[v[j]-x for j, x in zip(perm, v)] for v in M.tolist()])
    H2 = fmpz_mat(extra).hnf()
    require(not any(map(any, H2.tolist()[216:])), "augmentation HNF shape")
    det = abs(int(fmpz_mat(H2.tolist()[:216]).det()))
    index = Fraction(det, abs(int(M.det())))
    require(index == 32, "augmentation index")
    print("PASS: augmentation index", index)
    two_primes(M)


if __name__ == "__main__":
    main()
