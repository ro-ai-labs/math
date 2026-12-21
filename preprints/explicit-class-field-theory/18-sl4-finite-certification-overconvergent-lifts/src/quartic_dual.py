"""Verify the obstruction on integral mass-zero three-cocycles for Paper 18.

Given the degree-one matrix B = I - U mod 3 and its authenticated preparation
table, check ell B = (1,1,1) J delta^3. Evaluate ell on the boundary of the
two-cochain with first moment vector (0,0,1) on orbit 0, in z3,z2,z1 order.
The test uses the three-cell incidences directly and requires no elimination.
"""
import io
from math import lcm
from pathlib import Path
import pickle

import numpy as np

from quartic_coboundary import (ENGINE, ROOT, checked_bytes, coset, crt_reps,
                                inverse6, reduce6, require, rho)
from quartic_tail import _checked_bytes


TAU2 = "sl4_tau2_G0dbl_p3.pkl"
TAU2_SHA = "9303ce0b88a1f59b42dc0466ae5e863bf92d1319370cc8e713ccb7bffabeef86"
DUAL_SHA = "4dc29c8fd418e0d7c19461ec9aea54d6ed7362278cd49aa8286bcc7cd7948fdc"


def _transfer_denominator(directory):
    """Check that the factor 3 from the mass-zero chart clears every pole."""
    tau = pickle.loads(_checked_bytes(directory / TAU2, TAU2_SHA))["tau_2"]
    require(len(tau) == 32 and all(len(row) == 27 for row in tau),
            "Incomplete two-cell transfer")
    count, denom = 0, 1
    for row in tau:
        for branch in row:
            for coefficient in branch.values():
                count += 1
                denom = lcm(denom, coefficient.denominator)
    require((count, denom) == (267013, 384), "Unexpected two-cell transfer denominators")
    return denom


def _boundary_row(prep):
    """Sum the three J rows, acting on first moments modulo 3."""
    row = np.zeros((2726, 3), dtype=np.int64)
    for orbit, components in ((0, (0, 2)), (1, (2,))):
        for coefficient, raw, source in prep["bdy4_terms"][orbit]:
            # The stored coefficient already includes the character.
            g = reduce6(raw)
            require(g[0, 0] % 3 and not (g[1:, 0] % 3).any(), "Bad four-cell transport")
            action = g[0, 0] * g[:0:-1, :0:-1]
            for i in components:
                row[source] += int(coefficient) * action[i]
    return row.ravel() % 3


def _test_boundary(prep, engine):
    """Compute delta^2 of the single-orbit test vector, including transport signs."""
    crt = crt_reps(prep)
    h0, h0i = crt[0]
    key = coset(h0, h0i)
    value = np.array([0, 0, 1], dtype=np.int64)
    cell = engine["orbits"][2][0]
    require(len(cell["sl_auts"]) == len(cell["ori_signs"]) == 8,
            "Incomplete first two-cell automorphism table")
    support = {}
    stabilizers = set()
    for raw, sign in zip(cell["sl_auts"], cell["ori_signs"]):
        s = reduce6(raw)
        si = inverse6(s)
        target = coset(h0 @ s, si @ h0i)
        support.setdefault(target, (si @ h0i % 6, sign))
        if target == key:
            stabilizers.add(tuple(s.ravel()))
            fixed = sign * rho(h0 @ s @ h0i) @ value % 3
            require(np.array_equal(fixed, value), "Test cochain violates its stabilizer")
    identity = np.eye(4, dtype=int)
    require(stabilizers == {tuple((sign * identity % 6).ravel()) for sign in (-1, 1)}
            and len(support) == 4, "Unexpected first two-cell stabilizer")

    # Only faces of shape 0 in the chosen Gamma-orbit can contribute.
    faces = []
    for i in range(len(engine["orbits"][3])):
        terms = []
        for j, raw, sign, _, _ in engine["bdy"][3, i]:
            if j == 0:
                g = reduce6(raw)
                terms.append((g, inverse6(g), sign))
        faces.append(terms)
    require(len(prep["orbs_G3"]) == 2726, "Unexpected three-cell count")
    result = np.zeros((2726, 3), dtype=np.int64)
    for row, (ui, wi, i, rep, _) in enumerate(prep["orbs_G3"]):
        h, hi = crt[ui * len(prep["w_list"]) + wi]
        require(np.array_equal(h, reduce6(rep)), "Three-cell representative mismatch")
        for g, gi, sign in faces[i]:
            transport = support.get(coset(h @ g, gi @ hi))
            if transport is not None:
                hsi, orientation = transport
                result[row] += sign * orientation * rho(h @ g @ hsi) @ value
    return result.ravel() % 3


def verify(cache_dir, B, prep):
    """Check the dual witness against a freshly built degree-one matrix."""
    directory = Path(cache_dir)
    if not (directory / ENGINE).is_file():
        directory /= "cache"
    require(B.shape == (8178, 8178) and np.issubdtype(B.dtype, np.integer)
            and B.min() >= 0 and B.max() <= 2, "Bad degree-one matrix")
    raw = _checked_bytes(ROOT / "results" / "quartic_dual.npz", DUAL_SHA)
    with np.load(io.BytesIO(raw), allow_pickle=False) as archive:
        require(archive.files == ["ell"], "Unexpected dual archive")
        ell = archive["ell"]
    require(ell.shape == (8178,) and ell.dtype == np.uint8 and ell.max() <= 2,
            "Bad dual coordinates")
    ell = ell.astype(np.int32)
    require(np.array_equal(ell @ B % 3, _boundary_row(prep)), "Dual row identity failed")
    engine = pickle.loads(checked_bytes(directory / ENGINE))
    pairing = int(ell @ _test_boundary(prep, engine) % 3)
    require(pairing == 2, "Dual test on the first two-cell failed")
    return {
        "dual_row_equations": int(ell.size),
        "dual_coboundary_pairing": pairing,
        "two_cell_transfer_denominator_lcm": _transfer_denominator(directory),
    }
