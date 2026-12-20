"""Local defects of the four period-six monomials at q=(19,beta-6).

Use local19(m, tables, corr) with arrays(z,m) and candidate(tables) from
descend6, or run python3 -BO local19.py. No stored tables are required.
"""
from functools import lru_cache
from math import gcd, lcm, prod

import numpy as np
from flint import ctx, nmod_poly as Poly

from descend6 import (A, B, LEVELS, N, PERIOD, Q, RESIDUE, analytic, arrays,
                      candidate, dft, grid, recover, rev)
from verify_cyclic_trace import require

E = Q-1
EXP = lcm(2, *(d for chart in LEVELS.values() for _, d in chart))
DEG = next(i for i in range(1, EXP+1) if pow(Q, i, EXP) == 1)
PREC = 5
M = Q**PREC


def unramified_root():
    """Find a sparse unramified model and a primitive EXP-th root modulo M."""
    require(DEG % 2 == 0 and DEG >= PREC, "sparse model and lift")
    x = Poly([0, 1], Q)
    primes = [d for d in range(2, EXP+1) if EXP % d == 0 and
              all(d % k for k in range(2, d))]
    for a in range(Q):
        for b in range(1, Q):
            f = x**DEG+a*x**(DEG//2)+b
            if pow(x, EXP, f) != 1 or any(pow(x, EXP//p, f) == 1 for p in primes):
                continue
            if f.factor()[1] != [(f, 1)]:
                continue
            z = Poly([0, 1], M)
            F = z**DEG+a*z**(DEG//2)+b
            w = pow(z, Q**DEG, F)
            require(pow(w, EXP, F) == 1 and
                    all(pow(w, EXP//p, F) != 1 for p in primes), "lifted root")
            return z, F, w
    raise ArithmeticError("no unramified model")


def beta_lift():
    b = RESIDUE
    for _ in range(1, PREC):
        b = (b-(b**3-b-1)*pow(3*b**2-1, -1, M)) % M
    require(b % Q == RESIDUE and (b**3-b-1) % M == 0, "Hensel lift")
    return b


@lru_cache(None)
def ring():
    z, F, w = unramified_root()
    b = beta_lift()
    print("q-adic model", F, "root", w, "beta", b, flush=True)

    def coordinates(u, n):
        return np.array([[int(v[i]) for i in range(DEG)]
                         for v in (pow(u, j, F) for j in range(n))], dtype=np.int64)

    roots = coordinates(w, EXP)
    reduce = coordinates(z, 2*DEG-1)
    weights = np.full(EXP, -1, dtype=np.int64)
    for k in range(E):
        j, = [i for i in range(0, EXP, EXP//E)
              if roots[i, 0] % Q == pow(-RESIDUE, k, Q)
              and not np.any(roots[i, 1:] % Q)]
        weights[j] = k
    return roots, reduce, weights, b


def valuation(x, dims):
    """Truncated valuations of all Fourier coordinates in the unramified ring."""
    roots, reduce, _, b = ring()
    require(all(EXP % d == 0 for d in dims) and
            max(DEG*EXP, 2*DEG-1, 3)*M**2 < 2**63, "integer range")
    a = np.asarray(x % M, dtype=np.int64)
    vals = ((a[:, 0]+a[:, 1]*b+a[:, 2]*(b*b % M)) % M).reshape(dims+(1,))
    for i in sorted(range(len(dims)), key=lambda j: -dims[j]):
        d = dims[i]
        t = np.arange(d, dtype=np.int64)
        mat = roots[-(EXP//d)*t[:, None]*t[None, :] % EXP]
        v = np.moveaxis(vals, i, -2)
        y = np.zeros(v.shape[:-1]+(2*DEG-1,), dtype=np.int64)
        # Polynomial convolution in the basis 1,z,...,z^(DEG-1).
        for j in range(DEG):
            y[..., j:j+v.shape[-1]] += np.ascontiguousarray(mat[:, :, j]) @ v
        vals = np.moveaxis(((y % M) @ reduce) % M, -2, i)
    return sum(np.all(vals % Q**i == 0, axis=-1).astype(np.int64)
               for i in range(1, PREC+1))


def weights_and_signs(m, dims, rows):
    """Evaluate every character on inertia generator (-1,[-B^-1]) and j."""
    _, _, weights, _ = ring()
    coset = {-pow(B, -1, m)*pow(A, i, m) % m for i in range(PERIOD)}
    v, = [i for i, (s, k) in enumerate(rows) if s == -1 and k//(N//m) in coset]
    ix = np.unravel_index(v, dims)
    coord = np.indices(dims, dtype=np.int64)
    e = sum(a*t*(EXP//d) for a, t, d in zip(coord, ix, dims)) % EXP
    r = weights[e]
    require(dims[0] == 2 and np.all(r >= 0) and
            all(np.count_nonzero(r == k)*E == len(rows) for k in range(E)),
            "inertia weights")
    return r, coord[0] == 0


def residue_test(m, U, C00):
    """At q all residues are signs, fixed on decomposition cosets."""
    h = U.size
    units = {pow(B, i, m) for i in range(PERIOD*(E//2))}
    require(len(units) == PERIOD*(E//2) and gcd(Q, h) == 1, "unit period")
    f = next(i for i in range(1, h+1) if pow(1-A, i, m) in units)
    require(any(-pow(1-A, i, m) % m in units for i in range(f)), "j in D")
    t, rem = divmod(h, E*f)
    require(not rem and t < 2*Q, "number of decomposition cosets")
    b = RESIDUE
    a, d, e = recover(sum(U.flat), h)
    require((a+b*d+b*b*e-h) % Q == 0, "trace of U")
    v = np.asarray(C00 % Q, dtype=np.int64)
    require(np.all((v[:, 0]+b*v[:, 1]+b*b*v[:, 2]-h) % Q == 0),
            "traces of U times translates")
    print("level", m, "residue degree", f, "primes over q", t, flush=True)


def correlation(a, b):
    """Exact C(a,b) reduced modulo M in the integral basis, real bound h."""
    values = rev(dft(rev(dft(a))*dft(b)))/a.size
    return np.array([[v % M for v in recover(z, a.size)] for z in values.flat],
                    dtype=np.int64)


def local19(m, tables, corr=None):
    """Return local defects, inertia weights and j-even flags on the dual grid."""
    dims, rows = grid(m)
    require(len(tables) == 5 and all(v.shape == dims for v in tables), "input grid")
    if corr is None:
        corr = candidate(tables)
    U, A1 = tables[:2]
    residue_test(m, U, corr[0, 0])
    r, even = weights_and_signs(m, dims, rows)
    leading = (r == 1) & (valuation(corr[0, 0], dims) == 1)
    require(leading.any() and (not np.all(even[r == 0]) or np.all(leading[r == 1])),
            "cotangent space")
    print("first-weight witnesses", int(leading.sum()), "of", int((r == 1).sum()), flush=True)
    nontrivial = np.ones(dims, dtype=np.bool_)
    nontrivial.flat[0] = False
    forced = ((r == 1) | (r == 2) | ((r == 0) & nontrivial) |
              ((r >= 3) & (r <= 5) & even)).astype(np.int64)

    v = [valuation(corr[1, i], dims) for i in range(5)]
    require(np.all(v[1] < PREC), "exact primary valuations")
    d = np.minimum.reduce(v[1:])
    paired = d+rev(d)-v[1]-(r != 0).astype(np.int64)
    gain = np.maximum(0, d-v[0])
    lower = np.maximum(forced, gain)
    if np.any(lower+rev(lower) != paired):
        v2 = valuation(correlation(A1, U**2), dims)
        lower = np.maximum(lower, d-v2)
    require(np.all(lower+rev(lower) == paired), "exact directional valuations")
    require(np.all(lower <= 1), "elementary divisors")
    counts = [int(lower[r == k].sum()) for k in range(E)]
    print("PASS", m, "defects", counts, "length", sum(counts),
          "gain from U", int(gain.sum()), flush=True)
    return lower, r, even, gain


if __name__ == "__main__":
    with ctx.workprec(384):
        ctx.threads = 4
        z = analytic()
        for level in LEVELS:
            local19(level, arrays(z, level))
