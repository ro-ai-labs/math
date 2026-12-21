"""Exact cellular chains from sections of the rank-four Voronoi fan.

A proposed incidence is accepted only after checking the boundary of
the resulting chain over Z. No generic-position assumption enters the
certificate. See the accompanying text for the construction.
"""
from functools import lru_cache
from itertools import permutations
from hashlib import sha256

from flint import fmpz_mat

import sl4_w4_engine as w4


def add(out, chain, scale=1):
    for cell, x in chain.items():
        total = out.get(cell, 0) + scale * x
        if total:
            out[cell] = total
        else:
            out.pop(cell, None)


def action(degree, g, chain):
    out = {}
    for cell, x in chain.items():
        image, sign = w4.act_cell(degree, g, cell)
        out[image] = sign * x
    return out


def transpose(g):
    return tuple(zip(*g))


def multiply(g, h):
    return tuple(tuple(sum(a*b for a, b in zip(row, col))
                       for col in transpose(h)) for row in g)


def translate(g, mat):
    return multiply(multiply(g, mat), transpose(g))


def entries(mat):
    return tuple(mat[i][j] for i in range(4) for j in range(i, 4))


@lru_cache(maxsize=16384)
def ray(v):
    return tuple(-v[i]*v[j] for i in range(4) for j in range(i, 4))


def crosses(simplex, key):
    # Positive relation between the two sets of matrices, unique up to scale.
    cols = simplex + tuple(ray(v) for v in key)
    if len(cols) != 11:
        raise ArithmeticError("Wrong dimension for complementary section")
    ker, dim = fmpz_mat(list(cols)).transpose().nullspace()
    if dim != 1:
        return False
    a = ker[0, 0]
    return a != 0 and all(ker[i, 0]*a > 0 for i in range(1, 11))


def vertex(mat):
    """Descend tr(M Q) on the edges of the Ryshkov polyhedron."""
    q_forms = (((2, 1, 1, 1), (1, 2, 1, 1), (1, 1, 2, 1), (1, 1, 1, 2)),
               ((2, -1, 0, 0), (-1, 2, -1, -1), (0, -1, 2, 0), (0, -1, 0, 2)))

    def height(key):
        i, g, _ = w4.canon_rep(0, key)
        q = translate(transpose(w4.mat_inv_sl4(g)), q_forms[i])
        return sum(a*b for r, s in zip(mat, q) for a, b in zip(r, s))

    current = w4.V0_KEY
    while True:
        i, g, _ = w4.canon_rep(0, current)
        adjacent = [w4.act_cell(0, g, x[-1])[0] for x in w4.WALL_STEPS[i]]
        new = min(adjacent, key=height)
        if height(new) >= height(current):
            return current
        current = new


def incident(k, key):
    if k == 1:
        i, g, _ = w4.canon_rep(0, key)
        for wall in w4.WALL_STEPS[i]:
            yield w4.act_cell(1, g, wall[0])[0]
    else:
        for i in range(len(key)):
            yield key[:i] + key[i+1:]


def section(simplex, boundary):
    """Follow a transverse section, cancelling one boundary face at a time."""
    k = len(simplex)-1
    pending = dict(boundary)
    out = {}
    while pending:
        face = next(reversed(pending))
        choices = [key for key in incident(k, face)
                   if key not in out and crosses(simplex, key)]
        if len(choices) != 1:
            raise ArithmeticError(f"Indeterminate section in degree {k}, try another base")
        key, = choices
        bdy = dict(w4.cell_bdy(k, key))
        mult = pending[face] * bdy[face]
        out[key] = mult
        add(pending, bdy, -mult)
    if w4.partial_W(k, out) != boundary:
        raise ArithmeticError(f"Section boundary mismatch in degree {k}")
    return out


def base_form(trace_gram, seed):
    """Integer perturbation of a large multiple of the inverse trace form."""
    adj, _ = fmpz_mat(trace_gram).inv().numer_denom()
    def entry(i, j):
        digest = sha256(f"{seed} {min(i,j)} {max(i,j)}".encode()).digest()
        return int(adj[i, j])*10**9 + int.from_bytes(digest[:2], "big")
    mat = tuple(tuple(entry(i, j) for j in range(4)) for i in range(4))
    if any(fmpz_mat([r[:i] for r in mat[:i]]).det() <= 0 for i in range(1,5)):
        raise ArithmeticError("Base form is not positive definite")
    return mat


def chains(gs, mat):
    """Straighten the six ordered simplices, translating common facets once."""
    if len(gs) != 3 or any(w4.det4_rows(g) != 1 for g in gs):
        raise ValueError("Expected three matrices in SL4(Z)")
    if any(multiply(g,h) != multiply(h,g) for g in gs for h in gs):
        raise ValueError("Expected commuting generators")
    mats = [tuple(tuple(int(i == j) for i in range(4)) for j in range(4))]
    for g in gs:
        mats += [multiply(m, g) for m in mats]
    points = [entries(translate(g, mat)) for g in mats]
    v0 = vertex(mat)

    @lru_cache(maxsize=None)
    def fill(indices):
        start = indices[0]
        if start:
            return action(len(indices)-1, mats[start], fill(tuple(i-start for i in indices)))
        if len(indices) == 1:
            return {v0: 1}
        boundary = {}
        for j in range(len(indices)):
            add(boundary, fill(indices[:j] + indices[j+1:]), (-1)**j)
        return section(tuple(points[i] for i in indices), boundary)

    paths = [fill((0, 1 << i)) for i in range(3)]
    faces = {}
    for i, j in ((0, 1), (0, 2), (1, 2)):
        a, b = 1 << i, 1 << j
        faces[i, j] = dict(fill((0, a, a+b)))
        add(faces[i, j], fill((0, b, a+b)), -1)
    torus = {}
    for i, j, k in permutations(range(3)):
        sign = 1 if (j-i) % 3 == 1 else -1
        add(torus, fill((0, 1 << i, (1 << i)+(1 << j), 7)), sign)
    fill.cache_clear()
    check_cubical(gs, v0, paths, faces, torus)
    return v0, paths, faces, torus


def check_cubical(gs, base, paths, faces, torus):
    """Check all seven identities in the cellular complex over the integers."""
    def delta(k, i, chain):
        out = action(k, gs[i], chain)
        add(out, chain, -1)
        return out

    def verify(k, chain, expected):
        if not all(x == int(x) for x in chain.values()):
            raise ArithmeticError("Nonintegral cellular chain")
        if w4.partial_W(k, chain) != expected:
            raise ArithmeticError(f"Cubical boundary mismatch in degree {k}")

    for i in range(3):
        verify(1, paths[i], delta(0, i, {base: 1}))
    boundary = {}
    for i, (j, k) in enumerate(((1, 2), (0, 2), (0, 1))):
        expected = delta(1, j, paths[k])
        add(expected, delta(1, k, paths[j]), -1)
        verify(2, faces[j, k], expected)
        add(boundary, delta(2, i, faces[j, k]), (-1)**i)
    verify(3, torus, boundary)


def decompose(degree, chain):
    """Round-trip every signed transport used for the integration."""
    result = []
    for key, x in sorted(chain.items()):
        orbit, g, sign = rep = w4.canon_rep(degree, key)
        if w4.det4_rows(g) != 1 or abs(sign) != 1 or x != int(x):
            raise ArithmeticError("Invalid transport or coefficient")
        source = w4.ORBITS[degree][orbit]["key"]
        if w4.act_cell(degree, g, source) != (key, sign):
            raise ArithmeticError("Transport does not reconstruct the oriented cell")
        result.append((rep, int(x)))
    return result
