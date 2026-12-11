"""Verify the fixed tripling trace and the scope of ambient Cartier data on toy E7."""

import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))
from sympy import isprime

from blueprint_obj1_cm_comparison_microscope import (
    canonical_padic_deuring_lift,
    complete_add_mod_M,
    find_frobenius_eisenstein,
    proj_mul_mod_M,
)
from elliptic_unit_trace_blind_recovery import hensel_lift_omega


def product(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c - b*d


def norm(z):
    a, b = z
    return a*a - a*b + b*b


def tripling_trace(alpha):
    units = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
    eps, = [e for e in units if all((x-y) % 3 == 0 for x, y in zip(alpha, e))]
    u = product(alpha, (eps[0]-eps[1], -eps[1]))
    square = product(u, u)
    numerator = product((u[0]-1, u[1]), (square[0]+7*u[0]+1, square[1]+7*u[1]))
    assert all(c % 54 == 0 for c in numerator)
    return tuple(c//18 for c in numerator)


def point_count(p):
    squares = {y*y % p for y in range(1, p)}
    hits = [(x*x*x + 7) % p for x in range(p)]
    n = 1 + sum(1 if r == 0 else 2 * (r in squares) for r in hits)
    x = next(i for i, r in enumerate(hits) if r in squares)
    return n, (x, pow(hits[x], (p+1)//4, p))


def verify(p):
    assert isprime(p) and p % 12 == 7 and pow(7, (p-1)//2, p) == p-1
    n, generator = point_count(p)
    assert isprime(n) and n > 3 and n != p
    half = (n-1)//2
    (a, b), _ = find_frobenius_eisenstein(p, n)
    trace = tripling_trace((a-1, b))
    M = p**3
    omega = hensel_lift_omega(-a * pow(b, -1, p), p, 3)
    fixed = (*canonical_padic_deuring_lift(*generator, p, n, prec=3), 1)
    triple = proj_mul_mod_M(3, fixed, M)
    rotated = (omega*fixed[0] % M, fixed[1], 1)
    points = [(0, 1, 0)] * 3
    totals = [0, 0, 0]
    for _ in range(half):
        xs = []
        for i, step in enumerate((fixed, triple, rotated)):
            points[i] = complete_add_mod_M(points[i], step, M)
            X, _, Z = points[i]
            xs.append(X * pow(Z, -1, M) % M)
        weight = pow(xs[0], -1, M)
        for i, x in enumerate(xs):
            totals[i] = (totals[i] + weight*x) % M
    expected = (trace[0] + omega*trace[1]) % M
    assert totals == [half % M, expected, half*omega % M]
    assert totals[0] % p != totals[2] % p
    hasse = math.comb((p-1)//2, (p-1)//3) * pow(7, (p-1)//6, p) % p
    assert hasse == (p+1-n) % p
    lam = (1-a)*pow(b, -1, n) % n
    assert (18*(trace[0]+lam*trace[1])+1) % n == 0
    return dict(p=p, n=n, alpha=[a-1,b], tripling_trace=trace, mod_p3=totals[1],
                abs_over_n32=round(math.sqrt(norm(trace)/n**3), 8),
                cartier_scalar=hasse, identity_and_cm_mod_p=[totals[0]%p, totals[2]%p])


if __name__ == "__main__":
    primes = [43, 67, 79, 163, 211, 823, 991, 1051, 2143, 4159, 8467, 16879, 32803]
    print(json.dumps([verify(p) for p in primes], indent=2))
