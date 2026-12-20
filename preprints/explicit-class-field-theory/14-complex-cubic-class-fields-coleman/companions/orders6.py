"""Global certification of the mixed period-six orders. See verify_orders6.py."""
from collections import Counter
from functools import lru_cache
from math import gcd, lcm, prod

import numpy as np
from flint import fmpz, fmpz_poly as Poly, nmod_poly as Mod

from anchor6 import absolute_norm, divide, evaluate, scalar
from character_counts6 import pi, roots
from descend6 import (LEVELS, N, Q, RESIDUE, SHIFTS, arrays, candidate, character_reps,
                      cmul, dft, grid, label, proposal, require, rev)
from local19 import E, local19
from verify_transfer6 import evaluate as residue, norm


def mixed_inertia(m):
    """Lift a generator of each residue multiplicative group."""
    dims, rows = grid(m)
    index = {label((s, k//(N//m)), m): i for i, (s, k) in enumerate(rows)}
    h = prod(dims)
    require(len(index) == h and gcd(h, Q*m) == 1, "tame group")
    out = {}
    for p in roots:
        if Q*m % p:
            continue
        require(norm(pi[p]) == p and not residue(pi[p], roots[p], p), "prime generator")
        a = next(j for j in range(2, p) if len({pow(j, i, p) for i in range(p-1)}) == p-1)
        if p == Q:
            g = SHIFTS[a]
        else:
            c = m//p
            g = (1, 1+c*((a-1)*pow(c, -1, p) % p))
        out[p] = index[label(g, m)]
    require(prod(out) == Q*m, "mixed modulus")
    return dims, out


@lru_cache(None)
def exponent(d, ell):
    """A common exponent of the multiplicative groups in the residue algebra."""
    require(gcd(23*d, ell) == 1 and fmpz(ell).is_prime(), "etale residue test")
    fac = Mod([-1, -1, 0, 1], ell).factor()[1]
    require(sum(x.degree() for x, _ in fac) == 3, "cubic residue factors")
    t = next(i for i in range(1, d+1) if pow(ell, i, d) == 1 % d)
    return ell**lcm(t, *(x.degree() for x, _ in fac))-1


def reduce_coeffs(x, ell):
    return tuple(Mod([int(t) % ell for t in a], ell) for a in x)


def cpow(x, n, P):
    if n == 1:
        return x
    y = cpow(cmul(x, x, P), n//2, P)
    return cmul(x, y, P) if n & 1 else y


def no_common_zero(diag, d, P, ell):
    """Zero-locus idempotent restricted to the complement of q."""
    a = reduce_coeffs((P,), ell)[0]
    v = reduce_coeffs(scalar(-RESIDUE, 1) if ell == Q else scalar(1), ell)
    for x in diag:
        u, y, z = cpow(reduce_coeffs(x, ell), exponent(d, ell), a)
        v = cmul(v, (1-u, -y, -z), a)
        if not any(v):
            return True
    return False


def saturated(m, *families):
    """Check normalized trace pairings away from q, separately per family."""
    dims, idx = mixed_inertia(m)
    counts = [Counter() for _ in families]
    for d, labels in character_reps(dims):
        P = Poly.cyclotomic(d)
        scale = scalar(1)
        for p, k in idx.items():
            if labels[k]:
                scale = cmul(scale, scalar(*pi[p]), P)
        for rows, count in zip(families, counts):
            diag, g = [], 0
            for row in rows:
                x = divide(evaluate(row, labels, P, d), scale, P)
                diag.append(x)
                g = gcd(g, absolute_norm(x, P))
                if g == 1:
                    break
            require(g > 0, "nonzero normalized Gram entry")
            for p, _ in fmpz(g).factor():
                ell = int(p)
                # Residue characters in characteristic ell have order prime to ell.
                if d % ell:
                    require(no_common_zero(diag, d, P, ell), ("common zero", m, d, ell))
                    count[ell] += 1
    print("PASS", m, "saturated away from q, residue tests", counts, flush=True)


def ratios(U, U_values, m):
    """Autocorrelations of squared inertia ratios. Use inverse pairs in the lower half."""
    dims, rows = grid(m)
    for t in range(2, Q//2+1):
        if t > pow(t, -1, Q):
            continue
        e, r = SHIFTS[t]
        other = np.array([U[r*k % N]**(s*e) for s, k in rows], dtype=object).reshape(dims)
        v = dft((U_values/other)**2)
        yield proposal(rev(v)*v)


def sumset(x, y):
    """Sum of supports in a finite product of cyclic groups."""
    if x.sum() > y.sum():
        x, y = y, x
    a = np.zeros_like(y)
    axes = tuple(range(y.ndim))
    for ix in zip(*np.nonzero(x)):
        a |= np.roll(y, ix, axis=axes)
    return a


def close(s, weights, even):
    """All sums of supported characters whose weights add without carrying."""
    require(s.flat[0] and s[weights == 0].sum() == 1, "scalar residues")
    for k in range(2, E):
        for parity in (True, False):
            layer = (weights == k) & (even == parity)
            if np.all(s[layer]):
                continue
            for i in range(1, k//2+1):
                for a in (True, False):
                    x = s & (weights == i) & (even == a)
                    y = s & (weights == k-i) & (even == (a == parity))
                    if not x.any() or not y.any():
                        continue
                    if x.sum()+y.sum() > layer.sum():
                        s |= layer
                    else:
                        s |= sumset(x, y)
                    if np.all(s[layer]):
                        break
                if np.all(s[layer]):
                    break
    return s


def orders(m, lower, r, even, contains_U):
    """Add the permitted low odd logarithm terms to the balanced support."""
    require(contains_U[r == 1].any(), "nonzero cotangent term")
    n = int((r == 0).sum())
    scalar = np.all(even[r == 0])
    for allow in ((), (2,), (1,), (1, 2)):
        extra = (~even) & np.isin(r, allow) & contains_U
        s = close((lower == 0) | extra, r, even)
        missing = ~s
        if not allow:
            require(np.any(missing & contains_U), "minimal multiplier")
        if scalar and len(allow) == 2:
            require(missing.sum() == n-1, "scalar plus radical")
        print(m, "allowed", allow, "length", int(missing.sum()),
              "conductor", int(r[missing].max()+1),
              "losses", [(i, int((missing & (r == i)).sum())) for i in range(E)
                         if np.any(missing & (r == i))], flush=True)


def mixed_orders(U):
    for m in LEVELS:
        tables = arrays(U, m)
        corr = candidate(tables)
        lower, r, even, gain = local19(m, tables, corr)
        orders(m, lower, r, even, gain > 0)
        saturated(m, [corr[i, i] for i in range(1, len(tables))],
                  list(ratios(U, tables[0], m)))
