"""Integral cup periods on a presentation complex, with torsion removed.

The rows [D | A] consist of exponent sums and alternating cup values on
relators. Unimodular row operations preserve the full lattice of periods
on ker(D^t), even for a presentation with redundant relators.
"""
from __future__ import annotations

from heapq import heappop, heappush
from itertools import combinations

from flint import fmpz_mat


def _basis(rows, width):
    """Row basis for the same integer lattice, without zero rows."""
    unique = sorted({tuple(row) for row in rows if any(row)})
    if not unique:
        return fmpz_mat(0, width)
    return fmpz_mat([r for r in fmpz_mat(unique).hnf().tolist() if any(r)])


def _smith(matrix):
    diagonal = matrix.snf()
    return [abs(int(diagonal[i, i])) for i in range(min(matrix.nrows(), matrix.ncols()))
            if diagonal[i, i]]


def _periods(n_gens, rel_rows, cup_on_rels):
    """Split off sparse unit pivots, then use row Hermite reduction."""
    active = {}
    incidence = [set() for _ in range(n_gens)]
    heap = []
    values = {}
    periods = set()

    def save_period(z):
        # The signed generator counts vanish here. Only now is halving valid.
        if any(x % 2 for x in z):
            raise AssertionError("Odd alternating cup value on a closed cycle")
        if any(z):
            periods.add(tuple(int(x // 2) for x in z))

    def register(i, row):
        if not row:
            save_period(values.pop(i))
            return
        active[i] = row
        for c in row:
            incidence[c].add(i)
        if any(abs(x) == 1 for x in row.values()):
            heappush(heap, (len(row), i))

    for i, (row, z) in enumerate(zip(rel_rows, zip(*cup_on_rels), strict=True)):
        values[i] = z
        register(i, row)

    split = 0
    while heap:
        length, i = heappop(heap)
        if i not in active or len(active[i]) != length:
            continue
        row = active[i]
        col = min((c for c in row if abs(row[c]) == 1),
                  key=lambda c: (len(incidence[c]), c), default=None)
        if col is None:
            continue
        split += 1
        active.pop(i)
        base = values.pop(i)
        for c in row:
            incidence[c].remove(i)
        for j in sorted(incidence[col]):
            r = active.pop(j).copy()
            multiple = r[col] * row[col]
            for c in r:
                incidence[c].remove(j)
            for c, x in row.items():
                a = r.get(c, 0) - multiple * x
                if a:
                    r[c] = a
                else:
                    r.pop(c, None)
            values[j] = [x - multiple * y for x, y in zip(values[j], base)]
            register(j, r)

    rank = split
    if active:
        cols = sorted(set().union(*active.values()))
        small = fmpz_mat([[r.get(c, 0) for c in cols] for r in active.values()])
        h, t = small.hnf(transform=True)
        rhs = t * fmpz_mat([values[i] for i in active])
        for r, z in zip(h.tolist(), rhs.tolist()):
            if any(r):
                rank += 1
            else:
                save_period(z)
    return rank, split, _basis(periods, len(cup_on_rels))


def _normalize(matrix, change):
    """Apply exterior-square change of basis to integral period rows."""
    numerator, denominator = (matrix * change).numer_denom()
    if denominator != 1:
        raise AssertionError("Nonintegral periods after saturating the characters")
    return numerator


def _invariants(periods, boundary):
    # The zero rows of U B^t form the integral kernel in the cup domain.
    h, u = boundary.transpose().hnf(transform=True)
    kernel = [w for row, w in zip(h.tolist(), u.tolist()) if not any(row)]
    cusp = _smith(periods * fmpz_mat(kernel).transpose()) if kernel else []
    total = _smith(periods)
    bdry = _smith(boundary)
    if len(cusp) + len(bdry) != len(total):
        raise AssertionError("Boundary kernel and cup ranks disagree")
    return {"total": total, "boundary": bdry, "cuspidal": cusp}


def integral_cup_lattices(n_gens, rel_rows, eis_vecs, cup_on_rels, boundary_rows):
    """Smith factors of ordinary cup images before and after H^1 saturation.

    All H^2 lattices are measured in the free quotient of integral cohomology.
    The boundary matrix has one row per torus and one column per cup.
    """
    rank, split, periods = _periods(n_gens, rel_rows, cup_on_rels)
    boundary = fmpz_mat(boundary_rows).transpose()
    n = len(eis_vecs)
    basis = _basis(zip(*eis_vecs), n)
    if basis.nrows() != n:
        raise AssertionError("The chosen degree-one characters are dependent")
    # If V lists character values by generator and B spans its rows, V B^-1
    # spans the saturated character lattice. The 2x2 minors act on the cups.
    pairs = list(combinations(range(n), 2))
    b = basis.tolist()
    exterior = fmpz_mat([[b[i][a]*b[j][c] - b[i][c]*b[j][a] for a, c in pairs]
                         for i, j in pairs])
    change = exterior.inv()
    ordinary = _invariants(periods, boundary)
    saturated = _invariants(_normalize(periods, change), _normalize(boundary, change))
    if any(len(ordinary[k]) != len(saturated[k]) for k in ordinary):
        raise AssertionError("Changing rational bases changed a rank")
    return {
        "period_basis": periods.tolist(),
        "relator_rank": rank,
        "unit_pivots": split,
        "character_smith": _smith(basis),
        "chosen_characters": ordinary,
        "saturated_characters": saturated,
    }
