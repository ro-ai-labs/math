#!/usr/bin/env python3
"""Compare the group and cellular lattices of Paper 19 at levels 11 and 13.

Run python3 -BO verify_group_lattice.py with python-flint, NumPy and SymPy.
The signed JSON files give the raw cellular cocycles in Paper 19 orbit order.
This checks their closedness, cusp normalizations and integral period ideals.
Identification of the rational Hecke eigenline is a separate calculation.

All boundaries here use integral matrix actions and exact incidences from
Paper 13. Importing that module also initializes a floating-point path finder.
No path search, numerical rounding or transfer cache enters the calculation.
"""

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys

from flint import fmpz_mat, nmod_mat

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "13-sl3-overconvergent-cubic-class-fields" / "src"))
import sl3_ultrafast_up as w

mul, inv, I = w.mat_mul, w.mat_inv_sl3, w.I3
GENERATORS = (
    ((1, 1, 0), (0, 1, 0), (0, 0, 1)),
    ((0, 0, 1), (1, 0, 0), (0, 1, 0)),
    ((0, 1, 0), (-1, 0, 0), (0, 0, 1)),
)
# The indices (6, 5, 4, 3) in Paper 13 mean cells of dimensions (0, 1, 2, 3).
# Counts are over the coefficient ring. Boundary ranks and Smith data below
# are over Z, using the ordered basis (1, i) at level 13.
CELLS = {
    (11, False): (11, 25, 30),
    (13, False): (15, 33, 40),
    (11, True): (97, 257, 280, 97),
    (13, True): (129, 345, 374, 129),
}
SURVIVING = {11: (52, 209, 247, 79), 13: (76, 289, 335, 108)}
# Number of free arrows, vertex relations, edge relations, rank of d_2.
PRESENTATION = {
    (11, False): (46, 89, 25, 35),
    (13, False): (60, 103, 30, 90),
    (11, True): (323, 158, 99, 226),
    (13, True): (423, 178, 114, 588),
}
PROJECTION = {11: (90, [12]), 13: (244, [3, 6, 12, 12])}
CUSP = {11: [-672, 0], 13: [960, 1344]}
CONTENT = {11: [[28]], 13: [[8, 8], [0, 16]]}


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def integer(x):
    require(int(x) == x, f"nonintegral incidence {x}")
    return int(x)


def projective(v, p):
    a = next(a for a in v if a % p)
    return tuple((b * pow(a, -1, p)) % p for b in v)


class Level:
    """Cell representatives, signed transports and stabilizers for one subgroup."""

    def __init__(self, level, stabilized):
        self.level = level
        self.stabilized = stabilized
        self.degree = 1 if level == 11 else 2
        units = ((1, 0), (0, 1), (-1, 0), (0, -1))
        step = 2 if level == 11 else 1
        self.character = {pow(2, j, level): units[step * j % 4] for j in range(level - 1)}
        require(len(self.character) == level - 1, "2 must generate the unit group")

        # Last-in-first-out discovery fixes the ordering of the signed inputs.
        reps = {self.coset(I): I}
        stack = [I]
        while stack:
            g = stack.pop()
            for h in GENERATORS:
                a = mul(g, h)
                key = self.coset(a)
                if key not in reps:
                    reps[key] = a
                    stack.append(a)
        index = (level**2 + level + 1) * (13 if stabilized else 1)
        require(len(reps) == index, "incomplete coset enumeration")

        self.cells, self.stabs, self.lookup, self.surv = {}, {}, {}, {}
        dimensions = (6, 5, 4, 3) if stabilized else (6, 5, 4)
        for k in dimensions:
            self.cells[k], self.stabs[k], self.surv[k] = [], [], {}
            for typ, (rep, stab) in enumerate(w.ORBITS[k]):
                for key, h in reps.items():
                    if (k, typ, key) in self.lookup:
                        continue
                    x = w.act_cell(k, h, rep)[0]
                    hs = [mul(h, s) for s in stab]
                    group = [mul(a, inv(h)) for a in hs if self.coset(a) == key]
                    j = len(self.cells[k])
                    self.cells[k].append(x)
                    self.stabs[k].append(group)
                    for a in hs:
                        self.lookup[k, typ, self.coset(a)] = j, inv(a)
                    if all(self.chi(a) == (w.act_cell(k, a, x)[1], 0) for a in group):
                        self.surv[k][j] = len(self.surv[k])
        counts = tuple(len(self.cells[k]) for k in dimensions)
        require(counts == CELLS[level, stabilized], f"cell counts {counts}")
        if stabilized:
            counts = tuple(len(self.surv[k]) for k in dimensions)
            require(counts == SURVIVING[level], f"surviving cell counts {counts}")

    def chi(self, g):
        return self.character[g[0][0] % self.level]

    def coset(self, g):
        row = projective(g[0], self.level)
        if not self.stabilized:
            return row
        return row, projective([r[0] for r in inv(g)], 3)

    def transport(self, k, x):
        """Return j,g,sign with g in Gamma and g.cell[j] = sign*x."""
        typ, h, _ = w.canon_rep(k, x)
        j, a = self.lookup[k, typ, self.coset(h)]
        g = mul(h, a)
        y, sign = w.act_cell(k, g, self.cells[k][j])
        require(self.coset(g) == self.coset(I) and x == y, "incorrect cell transport")
        return j, g, sign

    def twisted(self, size, terms):
        """Evaluate sum c*g.[j] in the right module z.g = chi(g)*z."""
        re, im = [0] * size, [0] * size
        for j, g, c in terms:
            a, b = self.chi(g)
            re[j] += integer(c) * a
            im[j] += integer(c) * b
        if self.degree == 1:
            require(not any(im), "nonreal coefficient at level 11")
            return [re]
        return [re + im, [-x for x in im] + re]

    def project(self, k, chain):
        terms = []
        for x, c in chain.items():
            j, g, sign = self.transport(k, x)
            if j in self.surv[k]:
                terms.append((self.surv[k][j], g, sign * c))
        return self.twisted(len(self.surv[k]), terms)


def resolution(L):
    """Rows of [d_2 | projection to surviving faces] on the free resolution."""
    # Lift each geometric edge endpoint arbitrarily into the free vertex set.
    # Within each fiber use an arrow t(v,s) from v to s.v for each s != 1.
    edges, vertical = [], {}
    for edge in L.cells[5]:
        boundary = []
        for v, c in w.partial_W1({edge: 1}).items():
            i, g, _ = L.transport(6, v)
            boundary.append((i, g, integer(c)))
        require(sorted(c for _, _, c in boundary) == [-1, 1], "edge endpoints")
        edges.append(boundary)
    for i, group in enumerate(L.stabs[6]):
        for s in group:
            if s != I:
                vertical[i, s] = len(edges)
                edges.append([(i, I, -1), (i, s, 1)])

    def boundary(terms):
        b = defaultdict(int)
        for j, g, c in terms:
            for i, h, t in edges[j]:
                b[i, mul(g, h)] += c * t
        return {key: v for key, v in b.items() if v}

    rows, counts = [], Counter()
    width = len(edges) * L.degree
    faces = len(L.surv[4]) if L.stabilized else 0

    def add(kind, terms, face=None):
        # The endpoints above each geometric vertex sum to zero. Connect
        # them to a common lift by vertical arrows before twisting.
        roots = {}
        for (i, g), c in boundary(terms).items():
            root = roots.setdefault((i, w.act_cell(6, g, L.cells[6][i])[0]), g)
            if root != g:
                h = mul(inv(root), g)
                terms.append((vertical[i, h], root, -c))
        require(not boundary(terms), f"nonzero lifted boundary in {kind}")
        for a, row in enumerate(L.twisted(len(edges), terms)):
            row.extend([0] * (L.degree * faces))
            if face is not None and faces:
                row[width + a * faces + face] = 1
            rows.append(row)
        counts[kind] += 1

    for i, group in enumerate(L.stabs[6]):
        for g in group:
            for h in group:
                if g == I or h == I:
                    continue
                terms = [(vertical[i, g], I, 1), (vertical[i, h], g, 1)]
                if mul(g, h) != I:
                    terms.append((vertical[i, mul(g, h)], I, -1))
                require(not boundary(terms), "vertex multiplication relation")
                add("vertex", terms)

    for j, group in enumerate(L.stabs[5]):
        for s in group:
            if s != I:
                edge, sign = w.act_cell(5, s, L.cells[5][j])
                require(edge == L.cells[5][j], "edge stabilizer")
                add("edge", [(j, s, 1), (j, I, -sign)])

    # Include every face, even when it admits no invariant cochain.
    for j, face in enumerate(L.cells[4]):
        terms = []
        for edge, c in w.partial_W2({face: 1}).items():
            i, g, sign = L.transport(5, edge)
            terms.append((i, g, sign * integer(c)))
        add("face", terms, L.surv[4].get(j))

    data = len(edges), counts["vertex"], counts["edge"]
    require(data == PRESENTATION[L.level, L.stabilized][:3], f"resolution counts {data}")
    require(counts["face"] == len(L.cells[4]), "missing lifted faces")
    return rows, width


def eliminate(rows, width):
    """Pivot on integral units in the first width columns.

    Each pivot is cleared in all later rows and in deferred rows. It contributes
    a unit Smith factor. A combination with zero boundary has zero coefficients
    on all these pivots in the transformed basis. Retain all trailing columns.
    """
    pivots, deferred = {}, []

    def reduce_row(v):
        for j, p in pivots.items():
            a = v.get(j, 0)
            if a:
                for i, b in p.items():
                    c = v.get(i, 0) - a * b
                    if c:
                        v[i] = c
                    else:
                        v.pop(i, None)
        return v

    for row in rows:
        v = reduce_row({i: x for i, x in enumerate(row) if x})
        j = next((i for i, x in v.items() if i < width and abs(x) == 1), None)
        if j is None:
            if v:
                deferred.append(v)
        else:
            pivots[j] = v if v[j] == 1 else {i: -x for i, x in v.items()}

    residual = [reduce_row(v) for v in deferred]
    keys = sorted({i for r in residual for i in r if i < width})
    require(not pivots.keys() & set(keys), "uncleared unit pivot")
    boundary = fmpz_mat([[r.get(i, 0) for i in keys] for r in residual if r])
    extra = [[r.get(i, 0) for i in range(width, len(rows[0]))] for r in residual if r]
    return len(pivots), boundary, extra


def nonzero_rows(matrix):
    return [list(map(int, row)) for row in matrix.tolist() if any(row)]


def smith(rows):
    """Return rank and nonunit elementary divisors in invariant-factor order."""
    units, m, _ = eliminate(rows, len(rows[0]))
    if not m.nrows():
        return units, []
    # Two Hermite reductions remove redundant rows and columns over Z.
    a = fmpz_mat(nonzero_rows(m.hnf()))
    b = fmpz_mat(nonzero_rows(a.transpose().hnf()))
    require(b.nrows() == b.ncols(), "unexpected Hermite rank")
    return units + b.nrows(), [int(x) for x in b.snf().entries() if x > 1]


def group_cycles(L):
    rows, width = resolution(L)
    units, d, projection = eliminate(rows, width)
    h, u = d.hnf(transform=True)
    require(u * d == h and abs(u.det()) == 1, "incorrect Hermite transform")
    # H_1 torsion is the torsion of coker(d_2), since im(d_1) is free.
    rank, torsion = smith(nonzero_rows(h))
    rank += units
    require(rank == PRESENTATION[L.level, L.stabilized][3], f"d_2 rank {rank}")
    require(width - rank == L.degree * len(L.cells[6]), "nonzero H_1 free rank")
    require(torsion == ([2] if L.stabilized else []), f"H_1 torsion {torsion}")
    label = "stabilized" if L.stabilized else "base"
    print(f"N={L.level} {label}, d_2 rank {rank}, H_1 Smith factors {torsion}")
    if not L.stabilized:
        return None

    # The zero rows of U*d identify generators for the kernel, since U is
    # unimodular. Apply that very same U to the projection coordinates.
    image = (u * fmpz_mat(projection)).tolist()
    cycles = [[int(x) for x in v] for r, v in zip(h.tolist(), image) if not any(r) and any(v)]
    result = smith(cycles)
    require(result == PROJECTION[L.level], f"group cycle image {result}")
    print(f"  Projected rank {result[0]}, comparison Smith factors {result[1]}")
    return fmpz_mat(cycles)


def cellular_boundary(L, k, boundary):
    # Group rows by real and imaginary parts as in L.twisted's columns.
    blocks = [L.project(k + 1, boundary(L.cells[k][j])) for j in L.surv[k]]
    return fmpz_mat([block[i] for i in range(L.degree) for block in blocks])


def check_scalar_primitive(L):
    """Check Corollary 4 and the torsion table in parabolic_torsion.tex."""
    b1 = cellular_boundary(L, 5, lambda e: w.partial_W1({e: 1}))
    b2 = cellular_boundary(L, 4, lambda f: w.partial_W2({f: 1}))
    require((b2 * b1).is_zero(), "scalar boundary squared")
    rank = b2.rank()
    require(nmod_mat(b1, 3).rank() == b1.ncols(), "unexpected H^0 mod 3")
    require(nmod_mat(b2, 3).rank() == rank == b2.ncols() - b1.ncols(),
            "H^1 or nonunit pivot at 3")
    # At level 13, reducing by 1+i sends i to 1. Recover a matrix over F_2
    # from the real and imaginary parts in the first block of rows.
    size = len(L.surv[5])
    if L.degree == 2:
        mod_pi = nmod_mat([[x+y for x, y in zip(row[:size], row[size:])]
                           for row in b2.tolist()[:len(L.surv[4])]], 2)
    else:
        mod_pi = nmod_mat(b2, 2)
    expected = {(11, False): (13, 11), (11, True): (157, 143),
                (13, False): (17, 14), (13, True): (213, 196)}
    r, s = expected[L.level, L.stabilized]
    require(rank == L.degree*r and mod_pi.rank() == s, "scalar ranks")
    require(nmod_mat(b2, 2).rank() == L.degree*s, "additive rank mod 2")
    print(f"N={L.level} stabilized={L.stabilized} ranks over K, mod pi, mod 3:"
          f" {r}, {s}, {r}. Cellular torsion (O/2)^{r-s}")
    return b2


def cellular_check(L, cycles, b2):
    data = json.loads((HERE / f"signed{L.level}.json").read_text())
    re, im = data["phi_re"], data["phi_im"]
    require(len(re) == len(im) == len(L.surv[4]), "wrong cocycle length")
    require(all(type(x) is int for x in re + im), "nonintegral cocycle")
    if L.degree == 1:
        require(not any(im), "nonreal cocycle at level 11")
        phi = fmpz_mat([re]).transpose()
    else:
        phi = fmpz_mat([re + [-x for x in im], im + re]).transpose()

    b3 = cellular_boundary(L, 3, w.partial_W3_single)
    require((b3 * b2).is_zero(), "cellular boundary squared")
    require((cycles * b2).is_zero(), "projected chains do not close")
    require(b2.nrows() - b2.rank() == PROJECTION[L.level][0], "projected rank not full")
    require((b3 * phi).is_zero(), "cocycle not closed")
    for cell in L.cells[3]:
        boundary = w.partial_W3_single(cell)
        require(not w.partial_W2(boundary), "nonzero universal boundary squared")
        require((fmpz_mat(L.project(4, boundary)) * phi).is_zero(), "three-cell evaluation")

    face = ((0, 0, 1), (0, 1, -1), (0, 1, 0), (1, 0, 0))
    cusp = defaultdict(int)
    for a in range(3):
        for b in range(3):
            g = ((1, 0, 0), (a, 1, 0), (b, 0, 1))
            x, sign = w.act_cell(4, g, face)
            cusp[x] -= sign
    require(len(cusp) == 9 and len(w.partial_W2(cusp)) == 22, "width-three cusp")
    z = fmpz_mat([L.project(4, cusp)[0]])
    require((z * b2).is_zero(), "cusp not closed")
    period = list(map(int, (z * phi).entries())) + [0] * (2 - L.degree)
    require(period == data["raw_cusp"] == CUSP[L.level], f"cusp {period}")
    content = nonzero_rows((cycles * phi).hnf())
    require(content == CONTENT[L.level], f"group period lattice {content}")
    # Compute the period ideal on *all* cellular cycles as well, so that
    # primitivity after passage to group cycles can be checked directly.
    augmented = [list(map(int, r+v)) for r, v in zip(b2.tolist(), phi.tolist())]
    _, boundary, values = eliminate(augmented, b2.ncols())
    small = fmpz_mat([r+v for r, v in zip(boundary.tolist(), values)])
    end = boundary.ncols()
    periods = [r[end:] for r in nonzero_rows(small.hnf()) if not any(r[:end])]
    require(periods == content, "cellular period lattice")
    print(f"  Cusp {period}, common period Hermite basis {content}")


def main():
    for level in (11, 13):
        base = Level(level, False)
        group_cycles(base)
        check_scalar_primitive(base)
        stabilized = Level(level, True)
        cellular_check(stabilized, group_cycles(stabilized), check_scalar_primitive(stabilized))


if __name__ == "__main__":
    main()
