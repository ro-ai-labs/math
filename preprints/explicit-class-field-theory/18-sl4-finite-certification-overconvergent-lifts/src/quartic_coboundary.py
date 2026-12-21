#!/usr/bin/env python3
"""Verify the degree-one mod-3 primitive of the middle Smith witness.

Run with --cache-dir pointing to the Paper 17 cache or its parent.  In each
two-cell shape use the first CRT representative in (u,w) order of every
Gamma-orbit.  The three primitive entries per orbit are ordered z3,z2,z1.
Only the reduced mass-zero representation is tested.  Stabilizer orders
are checked separately to justify lifting by integral averaging.
"""
import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import pickle

import numpy as np


ROOT = Path(__file__).resolve().parents[1]
PREP = "sl4_p3_112_prep_v1.pkl"
ENGINE = "w4_engine_data_v2.pkl"
CPU_WITNESS = "paper18_cpu_witness.npz"
SHA256 = {
    PREP: "26cf6ab64886c0d3885f87a31a9b57377a9b41124e06b5dee6ef35d36024e2d1",
    ENGINE: "09d1227781baa88338cdc2ef46ddbd0662a67f24724263e9a2d491263c572c44",
    CPU_WITNESS: "10063a107f5414f49bde6ad9c3271303994b981400b6199ec703187ccc47b839",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def checked_bytes(path):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == SHA256[path.name], f"Bad SHA-256 for {path}")
    return raw


def reduce6(g):
    # The character at 2 and the degree-one action at 3 both factor mod 6.
    return (np.asarray(g, dtype=object) % 6).astype(np.int64)


def inverse6(g):
    """Adjugate of an SL4 matrix modulo 6."""
    h = np.empty_like(g)
    for i in range(4):
        for j in range(4):
            a, b, c = np.delete(np.delete(g, j, 0), i, 1)
            h[i, j] = (-1)**(i + j) * np.dot(a, np.cross(b, c))
    h %= 6
    require(np.array_equal(g @ h % 6, np.eye(4, dtype=int)), "Bad SL4 inverse")
    return h


def coset(g, gi):
    """Key of Gamma g from the first two rows mod 2 and the inverse line mod 3."""
    u, v = g[:2] % 2
    w = gi[:, 0] % 3
    return tuple(u), min(tuple(v), tuple((u + v) % 2)), tuple(w * w[np.flatnonzero(w)[0]] % 3)


def rho(g):
    """epsilon(g) times D/a for g = [[a,b],[0,D]] mod 3, in reversed basis."""
    g = g % 6
    require(tuple(g[0] % 2) == (1, 0, 0, 0) and tuple(g[1, 1:] % 2) == (1, 0, 0),
            "Transport fails the mod-2 level condition")
    require(g[0, 0] % 3 and not (g[1:, 0] % 3).any(),
            "Transport fails the mod-3 level condition")
    return (-1)**int(g[1, 0] % 2) * g[0, 0] * g[:0:-1, :0:-1] % 3


def crt_reps(prep):
    crt = []
    for u in prep["u_list"]:
        for w in prep["w_list"]:
            h = reduce6(prep["h_u_map"][u]) @ reduce6(prep["p_w_map"][w]) % 6
            hi = reduce6(prep["p_w_inv"][w]) @ reduce6(prep["h_u_inv"][u]) % 6
            require(np.array_equal(h @ hi % 6, np.eye(4, dtype=int)), "Bad CRT inverse")
            require(coset(h, hi) == (*u, w), "Bad CRT key")
            crt.append((h, hi))
    require(len(crt) == 4200, "Incomplete CRT transversal")
    return crt


def check_two_cells(engine, crt, primitive):
    # For each representative h and ambient automorphism s, remember (hs)^-1
    # and its orientation. Equal cosets differ by a stabilizer of the cell.
    lookup = {}
    orders = Counter()
    cells = engine["orbits"][2]
    require(len(cells) == 2, "Unexpected number of two-cell shapes")
    for j, cell in enumerate(cells):
        auts, signs = cell["sl_auts"], cell["ori_signs"]
        require(len(auts) == len(signs) == 8, "Unexpected two-cell automorphisms")
        group = [(s, inverse6(s), sign) for s, sign in zip(map(reduce6, auts), signs)]
        for h, hi in crt:
            key = (j, coset(h, hi))
            if key in lookup:
                continue
            orbit = sum(orders.values())
            order = 0
            for s, si, sign in group:
                target = (j, coset(h @ s, si @ hi))
                previous = lookup.setdefault(target, (orbit, si @ hi % 6, sign))
                require(previous[0] == orbit, "Overlapping two-cell orbits")
                if target == key:
                    order += 1
                    lhs = sign * rho(h @ s @ hi) @ primitive[orbit]
                    require(np.array_equal(lhs % 3, primitive[orbit]),
                            f"Stabilizer failure on two-cell {orbit}")
            require(order in (1, 2, 4, 8), "Noninvertible stabilizer order")
            orders[order] += 1
    require(len(lookup) == 8400 and sum(orders.values()) == 2240, "Incomplete two-cell table")
    return lookup, orders


def check_coboundary(prep, engine, crt, lookup, primitive, target):
    faces = []
    for i in range(len(engine["orbits"][3])):
        terms = []
        for j, raw, sign, _, _ in engine["bdy"][3, i]:
            g = reduce6(raw)
            terms.append((j, g, inverse6(g), sign))
        faces.append(terms)
    require(len(prep["orbs_G3"]) == len(target), "Three-cell count mismatch")
    for row, (ui, wi, i, rep, _) in enumerate(prep["orbs_G3"]):
        h, hi = crt[ui * len(prep["w_list"]) + wi]
        require(np.array_equal(h, reduce6(rep)), "Three-cell representative mismatch")
        value = np.zeros(3, dtype=np.int64)
        for j, g, gi, sign in faces[i]:
            # h g = gamma h_2 s. The face contributes its incidence sign
            # times the orientation of s and the twisted action of gamma.
            col, hsi, orientation = lookup[j, coset(h @ g, gi @ hi)]
            value += sign * orientation * rho(h @ g @ hsi) @ primitive[col]
        require(np.array_equal(value % 3, target[row]), f"Coboundary failure on three-cell {row}")


def verify(cache_dir, witness_path=ROOT / "results" / "quartic_primitive.npz"):
    directory = Path(cache_dir)
    if not (directory / PREP).is_file():
        directory /= "cache"
    prep = pickle.loads(checked_bytes(directory / PREP))
    engine = pickle.loads(checked_bytes(directory / ENGINE))
    cpu_bytes = checked_bytes(ROOT / "results" / CPU_WITNESS)
    with np.load(io.BytesIO(cpu_bytes), allow_pickle=False) as data:
        target = data["xs_M5"][1, :, 1:4].astype(np.int64) % 3
    require(target.shape == (2726, 3) and target.any(), "Bad degree-one x2 target")
    with np.load(witness_path, allow_pickle=False) as data:
        require(data.files == ["witness"], "Unexpected primitive archive")
        v = data["witness"]
    require(v.shape == (6720,) and v.dtype == np.int8 and np.isin(v, [-1, 0, 1]).all(),
            "Bad primitive coordinates")
    primitive = v.astype(np.int64).reshape(-1, 3) % 3
    crt = crt_reps(prep)
    lookup, orders = check_two_cells(engine, crt, primitive)
    check_coboundary(prep, engine, crt, lookup, primitive, target)
    return {
        "two_cell_stabilizer_orders": dict(sorted(orders.items())),
        "primitive_nonzero_entries": int(np.count_nonzero(v)),
        "degree_one_coboundary_equations": target.size,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache-dir", type=Path, required=True)
    print(json.dumps(verify(parser.parse_args().cache_dir), indent=2))
