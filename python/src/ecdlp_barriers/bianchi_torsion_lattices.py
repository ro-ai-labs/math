"""Ordinary integral cup images, including their intersection with torsion.

The relator exponent matrix D presents H² of the presentation complex.
Adjoining higher cells cuts out the manifold H² by a map to a free group.
Thus D presents the correct torsion group, and adjoining cup columns also
gives the correct torsion in the quotient by the cups.
"""
from __future__ import annotations

from collections import Counter
from heapq import heappop, heappush
from itertools import combinations
from math import prod

from flint import fmpz_mat


def _smith(matrix):
    """Return rank and nonunit invariant factors."""
    diagonal = matrix.snf()
    factors = [abs(int(diagonal[i, i])) for i in range(min(matrix.nrows(), matrix.ncols()))
               if diagonal[i, i]]
    return len(factors), [x for x in factors if x > 1]


def _rows(rows, width):
    """A row basis for the same integer lattice, keeping the width at rank zero."""
    rows = sorted({tuple(r) for r in rows if any(r)})
    if not rows:
        return fmpz_mat(0, width)
    return fmpz_mat([r for r in fmpz_mat(rows).hnf().tolist() if any(r)])


def _integral(matrix):
    numerator, denominator = matrix.numer_denom()
    if denominator != 1:
        raise AssertionError("Nonintegral change of lattice")
    return numerator


def _join(left, right):
    if left.nrows() != right.nrows():
        raise ValueError("Block matrix dimensions disagree")
    if not left.nrows():
        return fmpz_mat(0, left.ncols() + right.ncols())
    return fmpz_mat([x + y for x, y in zip(left.tolist(), right.tolist())])


def _compress(cx, chars, pairs, cup_int):
    """Unimodularly split unit pivots from [D | alternating cup columns].

    Eliminating one unit column discards its pivot row in the cokernel.
    Rows clearing to zero on the left record genuine integral periods.
    Only the nonunit residual block needs a dense Hermite transformation.
    """
    incidence = [set() for _ in cx["gens"]]
    active, heap, periods = {}, [], set()

    def save(z):
        if any(x % 2 for x in z):
            raise AssertionError("Odd alternating cup period")
        if any(z):
            periods.add(tuple(int(x // 2) for x in z))

    def register(i, row, z):
        if not row:
            save(z)
            return
        active[i] = (row, z)
        for c in row:
            incidence[c].add(i)
        if any(abs(x) == 1 for x in row.values()):
            heappush(heap, (len(row), i))

    for i, word in enumerate(cx["rels"]):
        counts = Counter()
        prefix = [0] * len(chars)
        z = [0] * len(pairs) if cup_int is None else [column.get(i, 0) for column in cup_int]
        for g, sign in word:
            counts[g] += sign
            v = [sign * col[g] for col in chars]
            if cup_int is None:
                for j, (a, b) in enumerate(pairs):
                    z[j] += prefix[a] * v[b] - prefix[b] * v[a]
            for j, x in enumerate(v):
                prefix[j] += x
        if any(prefix):
            raise AssertionError("Input character does not annihilate the relators")
        register(i, {g: x for g, x in counts.items() if x}, z)

    split = 0
    while heap:
        length, i = heappop(heap)
        if i not in active or len(active[i][0]) != length:
            continue
        row, base = active[i]
        col = min((c for c in row if abs(row[c]) == 1),
                  key=lambda c: (len(incidence[c]), c), default=None)
        if col is None:
            continue
        split += 1
        del active[i]
        for c in row:
            incidence[c].remove(i)
        for j in sorted(incidence[col]):
            r, z = active.pop(j)
            multiple = r[col] * row[col]
            for c in r:
                incidence[c].remove(j)
            for c, x in row.items():
                value = r.get(c, 0) - multiple * x
                if value:
                    r[c] = value
                else:
                    r.pop(c, None)
            register(j, r, [x - multiple * y for x, y in zip(z, base)])

    cols = sorted(set().union(*(row.keys() for row, _ in active.values())))
    if active:
        d = fmpz_mat([[row.get(c, 0) for c in cols] for row, _ in active.values()])
        h, u = d.hnf(transform=True)
        a = u * fmpz_mat([z for _, z in active.values()])
        top, top_cups = [], []
        for row, z in zip(h.tolist(), a.tolist()):
            if any(row):
                top.append(row)
                top_cups.append(z)
            else:
                save(z)
        h, a = fmpz_mat(top), fmpz_mat(top_cups)
    else:
        h, a = fmpz_mat(0, 0), fmpz_mat(0, len(pairs))
    return split, cols, h, a, _rows(periods, len(pairs))


def _cup_quotients(h, a, p, boundary, values, pairs, torsion, combination=None):
    """Represent the ordinary cups in coker(H) ⊕ Z^rank(P)."""
    d, r = h.nrows(), p.nrows()
    # On a signed relator, Alt = 2*AW + D*b, b(g) = phi(g)*psi(g).
    # The discarded unit columns of D are zero in all retained rows.
    if d:
        b = fmpz_mat([[v[i] * v[j] for i, j in pairs] for v in values.tolist()])
        ordinary = a - h * b
        if any(x % 2 for x in ordinary.entries()):
            raise AssertionError("Inexact ordinary cup correction")
        w = fmpz_mat([[x // 2 for x in row] for row in ordinary.tolist()])
    else:
        w = a

    # Only combinations in the integral kernel of P can be torsion.
    hnf, u = p.transpose().hnf(transform=True)
    kernel = [z for row, z in zip(hnf.tolist(), u.tolist()) if not any(row)]
    wk = w * fmpz_mat(kernel).transpose() if kernel else fmpz_mat(d, 0)
    f = _rows(_join(h, wk).transpose().tolist(), d).transpose()
    if f.ncols() != d:
        raise AssertionError("Residual torsion presentation does not have full row rank")
    # F Z^d is the preimage in Z^d of the torsion subgroup generated by cups.
    torsion_in_image = _smith(_integral(f.inv() * h))[1] if d else []
    torsion_quotient = _smith(f)[1]
    block = _join(h, w).tolist() + _join(fmpz_mat(r, h.ncols()), p).tolist()
    total_quotient = _smith(fmpz_mat(block))[1] if block else []
    free_quotient = _smith(p)[1]
    if prod(torsion_in_image) * prod(torsion_quotient) != prod(torsion):
        raise AssertionError("Inconsistent torsion index")
    if prod(total_quotient) != prod(free_quotient) * prod(torsion_quotient):
        raise AssertionError("Inconsistent total cup index")
    result = {
        "free_quotient": free_quotient,
        "boundary_quotient": _smith(boundary)[1],
        "torsion_in_image": torsion_in_image,
        "torsion_quotient": torsion_quotient,
        "total_quotient": total_quotient,
    }
    if combination is not None:
        if set(combination).difference(pairs):
            raise ValueError("Cup indices must be distinct and increasing")
        z = fmpz_mat([[combination.get(pair, 0)] for pair in pairs])
        if any((p * z).entries()):
            result["combination_order"] = 0
        else:
            # The order of Wz in T is |T| / |T / <Wz>|.
            quotient = _smith(_join(h, w * z))[1]
            result["combination_order"] = prod(torsion) // prod(quotient)
    return result


def integral_torsion_cups(cx, eis_p, cup_int=None, tori_int=None, *, combination=None):
    """Compute ranks and nonunit Smith factors of integral cup subquotients.

    Optional sparse columns are alternating on relators and ordinary on tori.
    They must follow the lexicographic order of pairs of input characters.
    Quotient lists record only the torsion part. Each listed factor d denotes Z/d.
    If combination maps zero-based pairs of input indices to integer coefficients,
    also report the order of this particular cup combination (0 for infinite).
    """
    n = len(eis_p)
    pairs = list(combinations(range(n), 2))
    if not pairs or any(len(v) != len(cx["gens"]) for v in eis_p):
        raise ValueError("Supply at least two characters on the presentation generators")
    if cup_int is not None and len(cup_int) != len(pairs):
        raise ValueError("Wrong number of alternating cup columns")
    if tori_int is not None and len(tori_int) != len(pairs):
        raise ValueError("Wrong number of boundary cup columns")
    if not cx["tori"]:
        boundary = fmpz_mat(0, len(pairs))
    elif tori_int is None:
        def slope(word):
            return [sum(sign * v[g] for g, sign in word) for v in eis_p]

        slopes = [(slope(u), slope(v)) for u, v in cx["tori"]]
        boundary = fmpz_mat([[u[i] * v[j] - u[j] * v[i] for i, j in pairs] for u, v in slopes])
    else:
        boundary = fmpz_mat([[col.get(i, 0) for col in tori_int] for i in range(len(cx["tori"]))])
    if any(map(sum, boundary.transpose().tolist())):
        raise AssertionError("Boundary periods do not sum to zero")

    split, cols, h, a, p = _compress(cx, eis_p, pairs, cup_int)
    rank, torsion = _smith(h)
    if rank != h.nrows():
        raise AssertionError("Unexpected dependence in the Hermite basis")
    values = fmpz_mat([[v[c] for v in eis_p] for c in cols]) if cols else fmpz_mat(0, n)
    chosen = _cup_quotients(h, a, p, boundary, values, pairs, torsion, combination)

    # The columns of V R^-1 are saturated characters when R spans the rows
    # of the generator-by-character matrix V. Alternate first, then correct
    # the ordinary representative separately for the new characters.
    basis = _rows(zip(*eis_p), n)
    if basis.nrows() != n:
        raise AssertionError("Dependent degree-one characters")
    b = basis.tolist()
    exterior = fmpz_mat([[b[i][k] * b[j][l] - b[i][l] * b[j][k] for k, l in pairs]
                         for i, j in pairs])
    change = exterior.inv()
    saturated = _cup_quotients(
        h, _integral(a * change), _integral(p * change), _integral(boundary * change),
        _integral(values * basis.inv()), pairs, torsion,
    )
    result = {
        "relator_rank": split + rank,
        "cup_rank": p.nrows(),
        "boundary_rank": boundary.rank(),
        "torsion_smith": torsion,
        "character_smith": _smith(basis)[1],
        "chosen_characters": chosen,
        "saturated_characters": saturated,
    }
    if combination is not None:
        result["combination_order"] = chosen.pop("combination_order")
    return result
