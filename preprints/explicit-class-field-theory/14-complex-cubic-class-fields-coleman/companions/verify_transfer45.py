"""Exact ray and auxiliary data for the period-four and period-five comparison.

Run python3 -IBO verify_transfer45.py. Standard library only.
"""
from itertools import combinations
from math import isqrt, lcm, prod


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


FACTORS = {
    4: ((5, 2, 4), (7, 5, 6), (19, 6, 9), (37, 13, 36)),
    5: ((19, 6, 9), (61, 57, 15), (271, 80, 45)),
}


def auxiliary_pair():
    u = (-3, 1, 1)
    lam4 = mul(mul(u, u), mul(u, u))
    c5 = (1, 0, 0)
    for _ in range(4):
        c5 = plus(mul(c5, u), 1)
    delta = mul(plus(lam4, -1), c5)
    check(delta == (18913, -53, -10738), "common modulus")
    p, q = 250251919, 446153867
    for coeff, r in (((1, 1, -1), p), ((-2, -3, -2), q)):
        check(prime(r) and norm(plus(mul(coeff, delta), 1)) == r, "auxiliary norm")
        check(pow(-23, (r-1)//2, r) == r-1, "unique degree-one prime")
    check(-18344478*(p-1)+10289591*(q-1) == 2, "Bezout identity")
    print("PASS common smoothing primes and Bezout identity")


def verify(n):
    v = (1, 0, 0)
    for _ in range(n):
        v = mul(v, (-3, 1, 1))
    D = plus(v, -1)
    factors = FACTORS[n]
    primes = {p for p, _, _ in factors}
    check(len(primes) == len(factors) and -norm(D) == prod(primes), "squarefree norm")
    for p, x, d in factors:
        check(prime(p) and (x**3-x-1) % p == evaluate(D, x, p) == 0, "residue root")
        check(next(i for i in range(1, p) if pow(x, i, p) == 1) == d, "unit order")

    m, j = {4: (4, 28), 5: (20, 30)}[n]
    for p, x, _ in factors:
        if p != 19:
            check(pow(1-pow(x, -9, p), m, p) == pow(x, j, p), "orbit closure")
    rays = {}
    for length in range(1, len(factors)+1):
        for subset in combinations(factors, length):
            order = lcm(*(d for _, _, d in subset))
            check(9*n % order == 0, "period")
            if any(all(pow(x, j, p) == p-1 for p, x, _ in subset) for j in range(order)):
                continue
            modulus = prod(p for p, _, _ in subset)
            h, rem = divmod(prod(p-1 for p, _, _ in subset), order)
            check(not rem and h % 2 == 0 and modulus not in rays, "ray order")
            rays[modulus] = h
            print(f"n={n}  N(f)={modulus:<6}  h={h:<4}  e={9*n//order}")
    check((len(rays), sum(rays.values())) == {4: (11, 684), 5: (7, 6984)}[n], "coverage")
    return rays


if __name__ == "__main__":
    auxiliary_pair()
    left, right = verify(4), verify(5)
    check(left.keys() & right.keys() == {19} and left[19] == right[19] == 2, "overlap")
    check(len(left | right) == 17 and sum((left | right).values()) == 7666, "total")
    print("PASS 17 totally complex ray moduli, 7666 ray classes")
