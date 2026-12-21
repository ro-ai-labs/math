"""Correction tensors for digits ten and eleven of the Paper 17 torus integrals.

Start with the published M=12 integral. Under the Paper 18 precision bounds,
the seed, regularizing faces and period are unchanged through both digits.
Set E = (Phi_infinity - Phi_12)_1 / 3**9 and H = 3 * (Phi_infinity)_12.
The two contributions to digit ten, after division by 3**9, are

    K1, K12 = kernels(cache_dir, [tag])[tag]
    apply(K1, E), apply(K12, H)

The general kernels11 formula includes degrees 2 and 3. The witness in
Theorem A4 makes both contributions vanish in these eight examples.
Every input has one row per orbit and one column per triple in triples(d)
for its degree d. The answer is in Paper 17's power basis. Computing the
input moments and proving their precision are separate tasks.

Supply the unpacked paper17_cold_v4_cpu_replay archive as cache_dir.
All pickles are checked against Paper 17's manifest before loading.
"""
import argparse
import gzip
import hashlib
import json
from math import comb
from pathlib import Path
import pickle
from runpy import run_path

import numpy as np


PAPERS = Path(__file__).resolve().parents[2]
P17 = PAPERS / "17-sl4-overconvergent-quartic-class-fields"
P18 = PAPERS / "18-sl4-finite-certification-overconvergent-lifts"
TAGS = ("D16448", "D99584", "D80672", "D50432")
NORB = 2726
P17_SHA = "940b14214d59fee29e80b034982f7c3b08595ac7c14610dc91cae0f0f74e1144"


def exact_inputs():
    raw = (P17 / "results/paper17_exact_witnesses.json.gz").read_bytes()
    if hashlib.sha256(raw).hexdigest() != P17_SHA:
        raise ValueError("Unexpected Paper 17 input manifest")
    return json.loads(gzip.decompress(raw))


def triples(d):
    return [(i, j, d-i-j) for i in range(d+1) for j in range(d-i+1)]


def apply(kernel, moments, modulus=3):
    """Apply one normalized correction tensor to an integral moment array."""
    if modulus not in (3, 9):
        raise ValueError("Expected modulus 3 or 9")
    x = np.asarray(moments)
    if x.shape != kernel.shape[:2] or x.dtype.kind not in "iu":
        raise ValueError(f"Expected integral row array of shape {kernel.shape[:2]}")
    value = (x % modulus).astype(np.int64).ravel() @ kernel.reshape(-1, 4)
    return tuple(int(t % modulus) for t in value)


def _load(cache_dir, name, hashes):
    digest = hashes[name]
    data = (Path(cache_dir) / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Paper 17 archive hash mismatch for {name}")
    return pickle.loads(data)


def _coset(g):
    a = tuple(x & 1 for x in g[0])
    b = tuple(x & 1 for x in g[1])
    c = tuple(x ^ y for x, y in zip(a, b))
    return ((a, b), 1) if b < c else ((a, c), -1)


def _states(prep, m):
    """Matrices p_w^{-1} h_u^{-1} g_tr and their signed orbit indices."""
    mats = np.empty((105, 4, 40, 4, 4), dtype=np.int64)
    oids = np.empty((105, 4, 40), dtype=np.int64)
    signs = np.empty_like(oids)
    for ui, u in enumerate(prep["u_list"]):
        lam = _coset(prep["h_u_map"][u])[1]
        for wi, w in enumerate(prep["w_list"]):
            basis = (np.array(prep["p_w_inv"][w]) % m) @ (np.array(prep["h_u_inv"][u]) % m)
            for oi in range(4):
                oid, g, ori, eps = prep["map_G3"][ui, wi, oi]
                mats[ui, oi, wi] = basis @ (np.array(g) % m) % m
                oids[ui, oi, wi] = oid
                signs[ui, oi, wi] = lam * ori * eps
    return mats, oids, signs


def _tables(field, omega):
    """Represent F_81 elements using four ternary digits in the power basis."""
    m = field.MOD

    def encode(word):
        return sum((x % 3) * 3**i for i, x in enumerate(word))

    def project(x):
        return field.sub(x, field.frob(x))

    words = [tuple(x // 3**i % 3 for i in range(4)) for x in range(81)]
    mul = np.array([[encode(field.mul(x, y)) for y in words] for x in words])
    powers = np.array([[encode(field.pow_elem(x, e)) for x in words] for e in range(13)])
    projection = np.array([project(x) for x in words]) % 3
    # Degree 12 has nine unit multinomials: exponents 9+3 (possibly
    # on the same variable). Both powers modulo 9 depend only on x mod 3.
    high = [field.pow_elem(x, 9) for x in words]
    low = [field.pow_elem(x, 3) for x in words]
    p93 = np.array([[project(field.mul(x, y)) for y in low] for x in high])

    # In degree 1 we need full ratios a_i/a_0 mod m. Precompute the
    # multiplication matrix of 1/a_0 for every unit of the quotient ring.
    matrices = np.zeros((m**4, 4, 4), dtype=np.int64)
    for code in range(m**4):
        word = tuple(code // m**i % m for i in range(4))
        if encode(word):
            inv = field.inv(word)
            matrices[code] = [field.mul(inv, words[3**i]) for i in range(4)]
    p1 = np.array([project(words[3**i]) for i in range(4)]) * pow(omega, -1, m) % m
    return mul, powers, projection, p93, matrices, p1


def _coefficients(m, omega):
    """Normalized multinomial coefficients of the log series.

    After factoring 3^9 from the normalized integral, the terms of
    degrees 1, 2, 3, 12 have respective factors 1, -3/2, 3, -1/4
    divided by omega. We omit the common 3 in degrees 2 and 3.
    """
    for d, denom in ((2, -2), (3, 1), (12, -4)):
        if d != 12 and m == 3:
            continue
        mod = m if d == 12 else 3
        for slot, t in enumerate(triples(d)):
            mult = comb(d, t[0]) * comb(d-t[0], t[1])
            factor = mult * pow(denom * omega, -1, mod) % mod
            if factor:
                yield d, slot, t, factor


def _field_kernels(td, uidx, states, field, omega, tables):
    """Sum the normalized log kernels over the 40 charts of each torus cell."""
    m = field.MOD
    mats, oids, signs = states
    mul, powers, projection, p93, inverses, p1 = tables
    degrees = (1, 12) if m == 3 else (1, 2, 3, 12)
    out = {d: np.zeros((NORB, len(triples(d)), 4), dtype=np.int64) for d in degrees}
    cells = td["T_decomp"]
    for start in range(0, len(cells), 4096):
        chunk = cells[start:start+4096]
        ui, oi, gs, sg = [], [], [], []
        for (orbit, g, orient), mult in chunk:
            u, lam = _coset(g)
            ui.append(uidx[u])
            oi.append(orbit)
            gs.append(g)
            sg.append(mult * orient * lam)
        left = (np.asarray(td["B"], dtype=np.int64) % m) @ (np.asarray(gs, dtype=np.int64) % m)
        forms = (left[:, None] @ mats[ui, oi]).reshape(-1, 4, 4) % m
        # Group terms by orbit once for all monomials in this chunk.
        dest = oids[ui, oi].ravel()
        order = np.argsort(dest, kind="stable")
        offsets = np.r_[0, np.flatnonzero(np.diff(dest[order])) + 1]
        rows = dest[order[offsets]]
        signs_here = (np.array(sg)[:, None] * signs[ui, oi]).ravel()[order, None] % m
        a = forms[order].transpose(0, 2, 1)
        codes = a[:, 0] @ np.array([1, m, m**2, m**3])
        if np.any(np.all(a[:, 0] % 3 == 0, axis=1)):
            raise ArithmeticError("Non-unit chart origin")
        ratios = a[:, 1:] @ inverses[codes] % m
        # slots run in z,y,x order, in contrast with the columns x,y,z
        out[1][rows] += np.add.reduceat((ratios[:, ::-1] @ p1) * signs_here[:, None], offsets, axis=0)
        c = ((ratios % 3) @ np.array([1, 3, 9, 27])).T
        for d, slot, t, factor in _coefficients(m, omega):
            if d == 12 and factor % 3:
                i = t.index(max(t))
                j = i if t[i] == 12 else t.index(3)
                projected = p93[c[i], c[j]]
            else:
                # The remaining degree-12 coefficients already contain 3,
                # and the outer factor of 3 for degrees 2,3 is external.
                factors = [powers[e, x] for x, e in zip(c, t) if e]
                value = factors[0]
                for x in factors[1:]:
                    value = mul[value, x]
                projected = projection[value]
            out[d][rows, slot] += factor * np.add.reduceat(projected * signs_here, offsets, axis=0)

    return tuple(out[d] % (3 if d in (2, 3) else m) for d in degrees)


def _kernels(cache_dir, tags, precision):
    witness = exact_inputs()
    hashes = witness["cold_build_sha256"]
    period = witness["saturation_and_period"]
    if (int(period["canonical_primitive_period_v3"]) != 1
            or int(period["canonical_primitive_period_unit_prec_K"]) < precision):
        raise ValueError("Unexpected period valuation or insufficient unit precision")
    m = 3**precision
    omega = int(period["canonical_primitive_period_unit_mod3_K"]) % m
    prep = _load(cache_dir, "sl4_p3_112_prep_v1.pkl", hashes)
    states, uidx = _states(prep, m), prep["u_idx"]
    del prep
    field = run_path(str(P17 / "verify_paper17.py"))["ExactQ81"]
    output, tables = {}, {}
    for tag in tags:
        td = _load(cache_dir, f"torus_p3_{tag}.pkl", hashes)
        poly = tuple(x % m for x in td["poly"])
        ring = field(poly, precision)
        if poly not in tables:
            tables[poly] = _tables(ring, omega)
        output[tag] = _field_kernels(td, uidx, states, ring, omega, tables[poly])
    return output


def kernels(cache_dir, tags=TAGS):
    """Map tags to two integral tensors of shapes (2726,3,4), (2726,91,4)."""
    return _kernels(cache_dir, tags, 1)


def kernels11(cache_dir, tags=TAGS):
    """Map tags to degree 1, 2, 3, 12 tensors for the next two digits.

    For e_d = (Phi_infinity - Phi_12)_d / 3**9 and H as above, sum
    apply(K1,e_1,9) + 3*apply(K2,e_2) + 3*apply(K3,e_3) + apply(K12,H,9)
    coordinatewise mod 9. Multiply by 3**9 and add the published M=12
    value to obtain the normalized integral modulo 3**11.
    """
    return _kernels(cache_dir, tags, 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache_dir")
    parser.add_argument("tags", nargs="*")
    args = parser.parse_args()
    with np.load(P18 / "results/paper18_cpu_witness.npz", allow_pickle=False) as data:
        xs = data["xs_M5"][:, :, 1:4]
    for tag, (k1, k12) in kernels(args.cache_dir, args.tags or TAGS).items():
        print(tag, "degree-one witnesses", [apply(k1, x) for x in xs],
              "nonzero coefficients", np.count_nonzero(k1), np.count_nonzero(k12))


if __name__ == "__main__":
    main()
