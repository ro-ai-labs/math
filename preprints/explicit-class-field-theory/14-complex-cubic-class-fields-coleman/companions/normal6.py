"""Normality of every nonzero power of the pure and mixed units at period six.

Call normality(Z,X) on Z=descend6.analytic(), X=pure6_analytic.pure_approx(Z).
"""
from functools import lru_cache
from itertools import product
from math import gcd

import numpy as np
from descend6 import grid, dft, LEVELS, N
from pure6_analytic import classes, mixed, LEVELS as PURE
from verify_cyclic_trace import require
from flint import ctx, arb
from phase6 import B, Q, RESIDUE, UNIT_POWER
from verify_transfer6 import evaluate, norm, prime


def test(dims, rows, a, kernel):
    """The input is pulled back along a quotient with the given kernel size."""
    h, r = divmod(len(rows), kernel)
    require(not r, "kernel order")
    y = np.array([a[k]**s for s, k in rows], dtype=object).reshape(dims)
    # Approximate selection merely supplies a common scale. The displayed
    # strict inequality on the quotient proves existence of a dominant term.
    scale = abs(max(y.flat, key=lambda x: float(abs(x))))
    u = y/scale
    v = u.copy()
    for n in range(1, 1000):
        if sum(abs(x) for x in v.flat) < 2*kernel:
            return n
        # Coefficients on the quotient inflate with factor kernel.
        require(sum(abs(x) > kernel*arb(2)**-20 for x in dft(v).flat) == h,
                ("Fourier nonvanishing", n))
        v *= u
    raise AssertionError("no dominant term")


def normality(Z, X):
    with ctx.workprec(128):
        for m in sorted(LEVELS):
            dims, rows = grid(m)
            result = {}
            if m in PURE:
                _, ids, reps, _ = classes(m)
                H = mixed(Z, m)
                J = {(N//m)*r: 1/H[k] for r, k in ids.items()}
                require(len(rows) == 18*len(reps), "pure kernel")
                result["X"] = test(dims, rows, X, 18)
                result["J"] = test(dims, rows, J, 18)
            result["U"] = test(dims, rows, Z, 1)
            if m in PURE:
                theta = {k: X[k]*Z[k] for s, k in rows if s == 1}
                result["theta"] = test(dims, rows, theta, 1)
            print("PASS", m, "normality, first dominance exponents", result, flush=True)


@lru_cache(None)
def prime_generators(p):
    """One generator for each degree-one prime of norm p."""
    roots = {r for r in range(p) if (r**3-r-1) % p == 0}
    found = {}
    bound = 1
    while roots:
        for b in product(range(-bound, bound+1), repeat=3):
            if max(map(abs, b)) != bound or norm(b) != p:
                continue
            for r in tuple(roots):
                if not evaluate(b, r, p):
                    found[r] = b
                    roots.remove(r)
        bound += 1
    return tuple(found.values())


def maximum_ratios(values):
    """The floating-point comparison is a proposal, verified with Arb."""
    sizes = [abs(x) for x in values]
    i = max(range(len(sizes)), key=lambda j: float(sizes[j]))
    M = sizes.pop(i)
    require(all(M > x > 0 for x in sizes), "strict maximum")
    return M, [x/M for x in sizes]


def cutoff(values):
    """Bound all primes at once."""
    M, ratios = maximum_ratios(values)

    def dominates(k):
        return M**2 * sum(t**k for t in ratios) < 1

    lo, hi = 0, 1
    while not dominates(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if dominates(mid):
            hi = mid
        else:
            lo = mid
    return hi


def normal_powers(values, dense, dims):
    """One value per conjugate for dominance, possibly inflated array for DFT."""
    _, ratios = maximum_ratios(values)
    power = 1
    while not sum(x**power for x in ratios) < 1:
        a = np.array([x**power for x in dense()], dtype=object).reshape(dims)
        require(sum(abs(x) > 0 for x in dft(a).flat) == len(values),
                ("smoothed normality", power))
        power += 1
    return power


def verify_level(z, X, m, pure):
    dims, rows = grid(m)
    base = N//m
    if pure:
        _, ids, reps, _ = classes(m)
        original = [X[base*k] for k in reps]
        modulus = m
    else:
        original = [(X[k]*z[k])**s for s, k in rows]
        modulus = Q*m
    limit = cutoff(original)
    done, checks, largest = 0, 0, 1
    for p in range(2, limit):
        if gcd(p, 6*modulus) != 1 or not prime(p):
            continue
        for b in prime_generators(p):
            v = evaluate(b, B, m)
            require(gcd(v, m) == 1, "prime to modulus")
            if pure:
                a = {k: X[base*k]**p/X[base*(v*k % m)] for k in reps}
                values = list(a.values())

                def dense():
                    return [a[ids[s*(k//base) % m]] for s, k in rows]
            else:
                r = evaluate(b, RESIDUE, Q)
                (sign, i), = [(s, i) for s in (-1, 1) for i in range(UNIT_POWER)
                              if s*pow(RESIDUE, i, Q) % Q == r]
                w = sign*v*pow(B, -i, m) % m
                values = [x**p/(X[k*w % N]*z[k*w % N])**(s*sign)
                          for x, (s, k) in zip(original, rows)]

                def dense():
                    return values

            exponent = normal_powers(values, dense, dims)
            done += 1
            checks += exponent-1
            largest = max(largest, exponent)
    print("PASS smoothing normality", modulus, "cutoff", limit, "primes", done,
          "DFTs", checks, "max exponent threshold", largest, flush=True)


def smooth_normality(z, X):
    for m in LEVELS:
        if m in PURE:
            verify_level(z, X, m, True)
        verify_level(z, X, m, False)
