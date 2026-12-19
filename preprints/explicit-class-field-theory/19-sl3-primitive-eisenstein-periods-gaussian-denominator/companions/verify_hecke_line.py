#!/usr/bin/env python3
"""Identify the signed cocycles used in the Paper 19 comparison.

Rebuild the chain correspondence in a fresh directory using Paper 13.
No Paper 19 branch, certificate or cached Hecke matrices are needed.
Use python3 -B verify_hecke_line.py with the repository dependencies.
"""

from collections import defaultdict
from itertools import product
import json
from math import lcm
from pathlib import Path
import sys
import tempfile

import flint

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "13-sl3-overconvergent-cubic-class-fields" / "src"))
import sl3_ultrafast_up as w
import sl3_g0dbl_u3_probe as up

mul, inv, I = w.mat_mul, w.mat_inv_sl3, w.I3


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def lower(a, b):
    return ((1, 0, 0), (a, 1, 0), (b, 0, 1))


def square():
    """Oriented commutator filling for the lower transvections."""
    u, v = lower(1, 0), lower(0, 1)
    face = ((0, 0, 1), (0, 1, -1), (0, 1, 0), (1, 0, 0))

    def edge(z):
        return tuple(sorted(face + (z,)))

    a = {edge((1, 0, -1)): 1, edge((1, 1, -1)): -1}
    b = {edge((1, -1, 0)): -1, edge((1, -1, 1)): -1}
    loop = defaultdict(int)
    for path, end in ((a, u), (b, v)):
        check(w.partial_W1(path) == {w.V0_KEY: -1, w.cone_of_g(end): 1}, "edge path")
    for path, g, s in ((a, I, 1), (b, u, 1), (a, v, -1), (b, I, -1)):
        for e, c in path.items():
            f, t = w.act_cell(5, g, e)
            loop[f] += c * s * t
    check(w.partial_W2({face: -1}) == {e: v for e, v in loop.items() if v}, "square")
    for a, b in product(range(3), repeat=2):
        f, s = w.act_cell(4, lower(a, b), face)
        yield f, -s


def hecke_transfer():
    # Paper 13 searches for paths numerically, checks boundaries over Q.
    # Its assertions are part of this verification. Never load a saved pickle.
    if not __debug__:
        raise RuntimeError("Run without -O so that Paper 13 checks its chain maps")
    with tempfile.TemporaryDirectory() as temp:
        up.CACHE_G0DBL_P3 = str(Path(temp) / "transfer.pkl")
        pack = up.build_or_load_G0dbl_p3()
    for chain in pack["tau_0"]:
        check(all(sum(q.values()) == 1 for q in chain), "augmentation")
    for k in (6, 5, 4):
        orbits = pack["orbits_3"][k]
        transfer = pack[f"tau_{6-k}"]
        check(len(transfer) == len(orbits), "missing orbit")
        for (_, _, cell, stab), chains in zip(orbits, transfer):
            check(len(chains) == 9, "coset count")
            for g, sign in stab:
                check(w.act_cell(k, g, cell) == (cell, sign), "stabilizer")
                for i, ch in enumerate(chains):
                    j, h = up.hecke_action_U3dbl(g, i)
                    image = {}
                    for x, val in ch.items():
                        y, t = w.act_cell(k, h, x)
                        image[y] = t * val * sign
                    check(image == chains[j], "transfer equivariance")
    tau = pack["tau_2"]
    den = lcm(*(c.denominator for orbit in tau for ch in orbit for c in ch.values()))
    data = [[[(*w.canon_rep(4, f), int(den * c)) for f, c in ch.items()]
             for ch in orbit] for orbit in tau]

    def action(cell):
        typ, g, _ = w.canon_rep(4, cell)
        i, s = pack["cell_to_orb3"][4][typ, up.coset_G0dbl3(g)]
        _, a, x, _ = pack["orbits_3"][4][i]
        t = mul(g, inv(mul(a, s)))
        y, sign = w.act_cell(4, t, x)
        check(y == cell, "wrong cell in correspondence")
        for r, ch in enumerate(data[i]):
            _, h = up.hecke_action_U3dbl(t, r)
            for typ2, b, orient, c in ch:
                yield typ2, mul(h, b), orient * sign * c

    return den, action


def verify(p, den, action):
    from verify_group_lattice import Level, CUSP
    level = Level(p, True)
    degree = level.degree
    check(level.character[3] == (1, 0), "character at three")

    def matrix(k, evaluate):
        blocks = [evaluate(level.cells[k][j]) for j in level.surv[k]]
        return flint.fmpz_mat([b[i] for i in range(degree) for b in blocks])

    b = matrix(4, lambda f: level.project(5, w.partial_W2({f: 1})))
    d = matrix(3, lambda x: level.project(4, w.partial_W3_single(x)))

    # Record the orientation of a chosen translate a of the universal
    # representative. Then g = (g a^{-1}) a, with g a^{-1} in the subgroup.
    lookup = {}
    for (k, typ, coset), (j, h) in level.lookup.items():
        if k == 4 and j in level.surv[4]:
            face, sign = w.act_cell(4, inv(h), w.ORBITS[4][typ][0])
            check(face == level.cells[4][j], "orientation")
            lookup[typ, coset] = level.surv[4][j], h, sign

    def transfer_row(x):
        terms = []
        for typ, g, c in action(x):
            entry = lookup.get((typ, level.coset(g)))
            if entry is not None:
                j, h, sign = entry
                terms.append((j, mul(g, h), sign * c))
        return level.twisted(len(level.surv[4]), terms)

    diff = matrix(4, transfer_row)
    for i in range(diff.nrows()):
        diff[i, i] -= den
    vector = json.loads((HERE / f"signed{p}.json").read_text())
    # Real part of the functional on z = a + i b, in the basis (a,b).
    coords = vector["phi_re"] + ([-x for x in vector["phi_im"]] if degree == 2 else [])
    phi = flint.fmpz_mat([coords]).transpose()
    cusp = flint.fmpz_mat(level.project(4, dict(square())))
    check((d*b).is_zero() and (d*phi).is_zero() and (cusp*b).is_zero(), "chain identity")
    expected = CUSP[p]
    # The second row evaluates on i times the cycle, so recover Im via a minus sign.
    values = list(map(int, (cusp*phi).entries()))
    check([values[0], -values[1] if degree == 2 else 0] == expected == vector["raw_cusp"],
          "incorrect cusp orientation")
    rank = b.rank()
    check(flint.fmpz_mat([u+v for u, v in zip(b.tolist(), (diff*phi).tolist())]).rank()
          == rank, "not a fixed class")
    h = b.nrows() - rank - d.rank()
    check(h == degree * (11 if p == 11 else 14), "rational cohomology rank")
    # The choices of coboundary witness have dimension dim ker b. Subtract
    # dim im b as well to pass from fixed classes represented by cycles to H^2.
    system = flint.fmpz_mat([r + [0]*b.ncols() for r in d.tolist()] +
                            [u+v for u, v in zip(diff.tolist(), b.tolist())])
    block_rank = system.rank()
    check(block_rank == b.nrows() - degree, "fixed space is not a line")
    print(f"Level {p} over Q: #faces={b.nrows()}, ranks {rank}, {d.rank()}, "
          f"{block_rank}, fixed dimension {degree}, cusp {expected}")


if __name__ == "__main__":
    transfer = hecke_transfer()
    for level in (11, 13):
        verify(level, *transfer)
