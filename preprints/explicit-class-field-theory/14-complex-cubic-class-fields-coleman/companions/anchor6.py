"""Pure square orders, trace lattices and shared cubic norm arithmetic."""
from math import gcd, prod

import numpy as np
from flint import fmpz_poly as Poly, nmod_poly as Mod

from descend6 import character_reps, cmul, dft, rev
from pure6_analytic import classes
from formula_orbit import divisors, RESIDUE, UNIT_POWER
from orient6 import recover
from phase6 import B, N, Q, PERIOD
from verify_cyclic_trace import require


def scalar(a, b=0, c=0):
    return tuple(Poly([v]) for v in (a, b, c))


def plus(x, y, sign=1):
    return tuple(a+sign*b for a, b in zip(x, y))


def adjugate(x, P):
    a, b, c = x
    z = (((a+c)**2-b*(b+c)) % P, (c*(b+c)-b*(a+c)) % P,
         (b*b-c*(a+c)) % P)
    norm, v, w = cmul(x, z, P)
    require(not v and not w, "cubic adjugate")
    return norm, z


def absolute_norm(x, P):
    return abs(int(P.resultant(adjugate(x, P)[0])))


def divide(x, y, P):
    """Divide by a nonzero constant of the cubic, checking exactness."""
    norm, adj = adjugate(y, P)
    require(norm.degree() == 0, "nonzero cubic divisor")
    v = tuple(a//int(norm[0]) for a in cmul(x, adj, P))
    require(cmul(v, y, P) == x, "integral quotient")
    return v


def inertia(m, keys):
    """A character ramifies exactly when nontrivial on the indicated kernel."""
    T = Poly([0, 1])
    lam = scalar(-3, 1, 1)
    generators = [scalar(1, -1, 1), plus(plus(scalar(1), lam), cmul(lam, lam, T)),
                  scalar(6, -3, 1)]
    out = []
    for v in generators:
        p = absolute_norm(v, T)
        a, b, c = (int(x[0]) for x in v)
        require(len(divisors(p)) == 2 and (a+b*B+c*B*B) % p == 0, "prime generator")
        if m % p:
            continue
        w = m//p
        units = {pow(B, j, w) for j in range(PERIOD*UNIT_POWER)}
        out.append((p, v, [i for i, k in enumerate(keys) if (k//(N//m)) % w in units]))
    require(prod(p for p, _, _ in out) == m, "prime list")
    return out


def evaluate(row, labels, P, d):
    # The proposal check bounds the sum of absolute input coordinates by 2^52.
    return tuple(Poly(np.bincount(labels, weights=a, minlength=d).astype(np.int64).tolist()) % P
                 for a in row.T)


def residue(v):
    return Mod([int(x) % Q for x in v], Q)


def at_q(x):
    a, b, c = x
    return residue(a+RESIDUE*b+RESIDUE**2*c)


def anchor_lattice(m, keys, anchors, correlations):
    """Use correlations in order X, X^3, X^5 after the descent tests."""
    dims = anchors[0].shape
    h = prod(dims)
    require(len(keys) == h and gcd(h, Q) == 1, "pure degree")
    inert = inertia(m, keys)
    T = Poly([0, 1])
    c = scalar(4, -1, -1)
    require(absolute_norm(c, T) == Q and not at_q(c), "mixed prime")
    c2 = cmul(c, c, T)
    tr = {i: scalar(*recover(sum(a.flat), h*(Q-1))) for i, a in enumerate(anchors, 1)}
    shifted = {i: divide(plus(v, scalar(h)), c, T) for i, v in tr.items()}
    for j in (2, 3):
        for row in (tr, shifted):
            require(gcd(*(absolute_norm(row[i], T) for i in (1, j, 4))) == 1,
                    "scalar traces generate")
    require(len(correlations) == 3, "power list")
    nonconstant = [False]*3
    bad = [set() for _ in correlations]
    for d, labels in character_reps(dims):
        P = Poly.cyclotomic(d)
        w = residue(P)
        for t, corr in enumerate(correlations):
            xx = evaluate(corr[0, 0], labels, P, d)
            norm = absolute_norm(xx, P)
            require(norm != 0, "power resolvent")
            bad[t].update(p for p in (2, 3, 5, Q) if norm % p == 0)
            if d > 1:
                v = at_q(xx)
                nonconstant[t] |= bool(v)
                w = w.gcd(v)
                for i in range(1, 5):
                    require(not at_q(evaluate(corr[0, i], labels, P, d)), "anchor modulo q")
        if d == 1:
            continue
        require(w.degree() == 0, "power coverage modulo q")
        scale = c2
        for p, gen, indices in inert:
            if any(labels[i] for i in indices):
                scale = cmul(scale, gen, P)

        def gram(i, j):
            return divide(evaluate(correlations[0][i, j], labels, P, d), scale, P)

        diag = {i: gram(i, i) for i in tr}
        norms = {i: absolute_norm(diag[i], P) for i in tr}
        for j in (2, 3):
            g = gcd(norms[1], norms[j], norms[4])
            if g > 1:
                for v in (plus(diag[1], diag[j]), plus(diag[1], diag[4]),
                          plus(gram(1, 4), gram(4, 1)), plus(gram(1, 4), gram(4, 1), -1)):
                    g = gcd(g, absolute_norm(v, P))
                    if g == 1:
                        break
            require(g == 1, "normalized pairings generate")
    require(all(nonconstant), "sharp multiplier")
    print("PASS", m, "anchor lattice, local normal failures among 2,3,5,19",
          [sorted(cases) for cases in bad], flush=True)


def autocorrelation(v):
    t = dft(v)
    vals = rev(dft(rev(t)*t))/v.size
    rows = [recover(z, v.size) for z in vals.flat]
    require(tuple(rows[v.size//2]) == (v.size, 0, 0), "real involution")
    # Every partial sum in evaluate() is then an exactly represented integer.
    require(all(sum(map(abs, col)) < 2**52 for col in zip(*rows)), "bin sums")
    return np.array(rows, dtype=np.int64)


def smooth_pure(m, keys, x):
    dims, h = x.shape, x.size
    inert = inertia(m, keys)
    (p, gen, fixed), = [item for item in inert if h//2 in item[2]]
    require(gcd(m, h) == 1 and h % len(fixed) == 0 and h//len(fixed) < p, "inertia")
    t = plus(scalar(*recover(sum(x.flat), h)), scalar(h))
    divide(t, gen, Poly([0, 1]))
    _, ids, _, _ = classes(m)
    labels = [k//(N//m) for k in keys]
    pos = {k: i for i, k in enumerate(labels)}
    shift = [pos[ids[2*k % m]] for k in labels]
    require(sorted(shift) == list(range(h)), "doubling permutation")
    w = x**2
    u = w.ravel()[shift].reshape(dims)
    v = u.ravel()[shift].reshape(dims)
    tests = [w, w*u, w/v, w*u*v]
    rows = [autocorrelation(a) for a in tests]
    for d, character in character_reps(dims):
        P = Poly.cyclotomic(d)
        scale = scalar(1)
        for _, g, indices in inert:
            if any(character[j] for j in indices):
                scale = cmul(scale, g, P)
        if d > 1 and not any(character[j] for j in fixed):
            scale = cmul(scale, cmul(gen, gen, P), P)
        values = [evaluate(row, character, P, d) for row in rows]
        require(gcd(*(absolute_norm(divide(z, scale, P), P) for z in values)) == 1,
                "generation by pure squares")
        q = residue(P)
        for z in values:
            q = q.gcd(at_q(z))
        require(q.degree() == 0, "complete coverage at the mixed prime")
    print("PASS", m, "pure square order, index", p, "to power", h//len(fixed)-1,
          flush=True)
