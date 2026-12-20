"""Exact ray arithmetic for period-six algebraicity transfer.

Run python3 -IBO verify_transfer6.py. Standard library only.
"""
from itertools import combinations, permutations
from math import gcd, isqrt, lcm, prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p)+1))


def evaluate(v, x, p):
    a, b, c = v
    return (a+b*x+c*x*x) % p


def mul(u, v):
    # beta^3 = beta+1.
    a, b, c = u
    d, e, f = v
    h = b*f+c*e
    return a*d+h, a*e+b*d+h+c*f, a*f+b*e+c*d+c*f


def norm(v):
    a, b, c = v
    d, e, f = mul(v, (0, 1, 0))
    g, h, i = mul(v, (0, 0, 1))
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)


def plus(v, k):
    return v[0]+k, v[1], v[2]


FACTORS = ((7, 5, 6), (19, 6, 9), (109, 26, 27), (271, 145, 54))
RAYS = {19: (2,), 109: (4,), 133: (6,), 2071: (2, 36),
        763: (12,), 5149: (90,), 14497: (6, 36), 29539: (540,),
        36043: (6, 90), 206773: (6, 540), 561241: (18, 540),
        3928687: (6, 18, 540)}


def minor(A, rows, cols):
    total = 0
    for perm in permutations(cols):
        inversions = sum(i > j for i, j in combinations(perm, 2))
        total += (-1)**inversions*prod(A[i][j] for i, j in zip(rows, perm))
    return total


def smith(subset):
    # Present the residue groups in primitive root coordinates, then
    # impose the single relation given by the unit beta.
    n = len(subset)
    A = [[p-1 if i == j else 0 for j in range(n)]
         for i, (p, x, _) in enumerate(subset)]
    logs = []
    for p, x, _ in subset:
        g = next(a for a in range(2, p) if len({pow(a, k, p) for k in range(p-1)}) == p-1)
        logs.append(next(k for k in range(p-1) if pow(g, k, p) == x))
    A.append(logs)
    result = []
    last = 1
    for r in range(1, n+1):
        d = gcd(*(minor(A, u, v) for u in combinations(range(n+1), r)
                  for v in combinations(range(n), r)))
        check(d > 0 and d % last == 0, "determinant divisors")
        if d > last:
            result.append(d//last)
        last = d
    return tuple(result)


def divisors():
    z = (1, 0, 0)
    for _ in range(6):
        z = mul(z, (-3, 1, 1))
    delta = plus(z, -1)
    check(delta == (1887, -176, -943) and -norm(delta) == 19*206773 ==
          prod(p for p, _, _ in FACTORS), "period-six modulus")
    for p, x, d in FACTORS:
        check(prime(p) and (x**3-x-1) % p == evaluate(delta, x, p) == 0, "residue")
        check(next(i for i in range(1, p) if pow(x, i, p) == 1) == d, "unit order")
        if p != 19:
            check(159493 % p == x and pow(x, -9, p) == 134987 % p, "cyclic labels")
    check([x for x in range(19) if (x**3-x-1) % 19 == 0] == [6], "degree one at 19")
    check([x for x in range(271) if (x**3-x-1) % 271 == 0] == [46, 80, 145]
          and next(i for i in range(1, 271) if pow(80, i, 271) == 1) == 45,
          "distinct primes over 271")
    rays, omitted = {}, set()
    for r in range(1, len(FACTORS)+1):
        for subset in combinations(FACTORS, r):
            m = prod(p for p, _, _ in subset)
            d = lcm(*(order for _, _, order in subset))
            check(54 % d == 0, "full period")
            if any(all(pow(x, j, p) == p-1 for p, x, _ in subset) for j in range(d)):
                check(pow(159493, 27, m) == m-1, "reflection")
                omitted.add(m)
                continue
            h = prod(p-1 for p, _, _ in subset)//d
            check(prod(smith(subset)) == h and smith(subset) == RAYS[m], ("ray group", m))
            if m not in (19, 109, 133, 2071):
                check(d == 54, ("single period", m))
            rays[m] = h
    check(omitted == {7, 271, 1897}, "omitted divisors")
    check(rays.keys() == RAYS.keys() and sum(rays.values()) == 72762, "all ray classes")
    check(sum(v for m, v in rays.items() if m not in (19, 109, 133, 2071)) == 72678,
          "new ray classes")
    print("PASS 12 ray groups, 72762 classes, 72678 at eight new moduli")
    return delta


def auxiliary_pair(delta):
    a, b = 2965351, 8165387
    for u, p in (((1, 1, -1), a), ((-1, 1, 0), b)):
        check(prime(p) and norm(plus(mul(delta, u), 1)) == p, "auxiliary norm")
        check(pow(-23, (p-1)//2, p) == p-1, "unique degree-one prime")
    check(1506888*(a-1)-547243*(b-1) == 2, "Bezout identity")
    print("PASS common smoothing primes and Bezout identity")


def descent():
    beta, c = 159493, 1-134987
    for m, j, u, count in ((763, 6, 3, 1), (29539, 54, 27, 5), (206773, 54, 27, 30)):
        units = {pow(beta, i, m) for i in range(54)}
        size = prod(RAYS[m])
        check(pow(c, j, m) == -pow(beta, u, m) % m, "reflection for c")
        check(next(d for d in range(1, size+1) if pow(c, d, m) in units) == 2*j
              and 2*j*count == size, "orbits of c")
    for m, p, x, v, s, u in ((763, 271, 145, (6, -3, 1), 6, 21),
                              (29539, 7, 5, (1, -1, 1), 15, 15)):
        check(norm(v) == p and evaluate(v, x, p) == 0, "omitted prime")
        g = evaluate(v, beta, m)
        check(pow(g, s, m) == -pow(beta, u, m) % m, "reflection for omitted prime")
        units = {pow(beta, i, m) for i in range(54)}
        check(next(d for d in range(1, 2*s+1) if pow(g, d, m) in units) == 2*s,
              "order of omitted prime")
    check((19**54+1) % (19**6+1) == 0 and (19**54+1) % 4 == 2, "common exponent")
    units = {pow(beta, i, 109) for i in range(27)}
    check(next(j for j in range(1, 5) if pow(c, j, 109) in units) == 4, "fiber at 109")
    d = (19**54+1)//2
    g = sum(19**(4*j) for j in range(27))
    check(181*gcd(d, g) == d, "odd radical relation")
    print("PASS reflection powers, distribution generators and factor 181")


if __name__ == "__main__":
    auxiliary_pair(divisors())
    descent()
