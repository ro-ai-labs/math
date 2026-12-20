"""Exact conductor, support and projection counts for the period-six unit theorem.

Use python3 -BO character_counts6.py beside verify_transfer6.py.
No evaluation of gamma functions or class numbers is needed.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd, prod

from formula_orbit import PARAMS, Q, RESIDUE, UNIT_POWER, I, lam0, mv, divisors
from verify_transfer6 import RAYS, check, evaluate, mul, norm, plus, prime

PERIOD = 6
N, _, beta, _, _ = PARAMS[PERIOD]
primes = tuple(p for p in divisors(N) if prime(p))
roots = {p: beta % p for p in primes}
roots[Q] = RESIDUE
check(prod(primes) == N and gcd(N, Q) == 1, "squarefree period")
lam = mv(lam0, I[0])
pi = {PARAMS[2][0]: (1, -1, 1),
      PARAMS[3][0]: plus(tuple(a+b for a, b in zip(lam, mul(lam, lam))), 1),
      N//(PARAMS[2][0]*PARAMS[3][0]): (6, -3, 1),
      Q: (1-lam[0], -lam[1], -lam[2])}


def subsets(s):
    for k in range(len(s)+1):
        yield from combinations(s, k)


def multiply(a, b, level):
    return tuple(x*y % p for x, y, p in zip(a, b, level))


def generator(p, level):
    return tuple(evaluate(pi[p], roots[l], l) for l in level)


def enlarge(subgroup, g, level):
    result = set(subgroup)
    power = g
    while power not in subgroup:
        result.update(multiply(power, x, level) for x in subgroup)
        power = multiply(power, g, level)
    return result


@lru_cache(None)
def units(level):
    g = tuple(roots[p] for p in level)
    return enlarge({(1,)*len(level)}, g, level)


def odd(level, killed=()):
    """Odd characters of the smaller ray group trivial on omitted Frobenius classes."""
    group = units(level)
    for p in killed:
        group = enlarge(group, generator(p, level), level)
    if tuple(p-1 for p in level) in group:
        return 0
    size, rem = divmod(prod(p-1 for p in level), 2*len(group))
    check(rem == 0, "odd character count")
    return size


def order_up_to_sign(p, level):
    """First power of the omitted prime congruent to a signed unit."""
    g = generator(p, level)
    beta_row = tuple(roots[l] for l in level)
    v = g
    for j in range(1, odd(level)+1):
        b = (1,)*len(level)
        for k in range(len(units(level))):
            if v == b:
                return j, 1, k
            if all((x+y) % l == 0 for x, y, l in zip(v, b, level)):
                return j, -1, k
            b = multiply(b, beta_row, level)
        v = multiply(v, g, level)
    raise ArithmeticError("Frobenius order")


def ranks(level):
    full, active = 0, 0
    for omit in subsets(level):
        lower = tuple(l for l in level if l not in omit)
        s = (-1)**len(omit)
        full += s*odd(lower)
        active += s*odd(lower, omit)
    return full, active


def cover():
    """Recover missing character spaces using minimal proper divisors."""
    top = tuple(roots)
    missing = odd(top) - ranks(top)[1]
    total = 0
    for p in top:
        lower = tuple(l for l in top if l != p)
        lost = odd(lower, (p,))
        total += lost
        if not lost:
            continue
        # The intersection with another loss is counted on the common quotient.
        for q in lower:
            common = tuple(l for l in lower if l != q)
            check(odd(common, (p, q)) == 0, "disjoint losses")
        exact = 0
        for omit in subsets(lower):
            base = tuple(l for l in lower if l not in omit)
            exact += (-1)**len(omit)*odd(base, (p,))
        print("recover at", prod(lower), "characters", lost, "primitive", exact)
        check(exact > 0, "necessity of this divisor")
    check(total == missing and ranks(top)[0] > 0, "minimal full-rank set")


def main():
    for p, x in roots.items():
        check(prime(p) and (x**3-x-1) % p == 0, "residue field")
        check(norm(pi[p]) == p and evaluate(pi[p], x, p) == 0, "ideal generator")
    projected = 0
    seen = set()
    for level in subsets(tuple(roots)):
        f = prod(level)
        half = odd(level)
        check((half > 0) == (f in RAYS), "real place")
        if not half:
            continue
        seen.add(f)
        check(2*half == prod(RAYS[f]), "ray order")
        full, active = ranks(level)
        check(0 <= full <= active <= half, "Fourier support")
        print("norm, half-order, primitive, active", f, half, full, active)
        if len(units(level)) != PERIOD*UNIT_POWER:
            continue
        check(2*full > half, "full conductor majority")
        if Q not in level:
            continue
        loss = 0
        for p in primes:
            if p not in level:
                r, sign, k = order_up_to_sign(p, level)
                print(" omitted", p, "order, sign, exponent", r, sign, k)
                lost = odd(level, (p,))
                check(lost == (half//r if sign > 0 else 0), "Euler loss")
                loss += lost
        check(2*(full-loss) > half, "common character majority")
        projected += 1
    check(seen == set(RAYS) and projected == 5, "retained levels")
    cover()
    print("PASS conductor counts, projected character bounds and ranks")


if __name__ == "__main__":
    main()
