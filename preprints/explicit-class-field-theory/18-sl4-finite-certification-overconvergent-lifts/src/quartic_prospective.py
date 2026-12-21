#!/usr/bin/env python3
"""Replay the two prospective comparisons of Papers 17 and 18.

The default recomputes the signed predictions and the corrections from
published raw integrals and linear functionals. With --cache-dir, generate
the chains from scratch, evaluate M=12 and rebuild both functionals.
The common operator certificates are checked separately by verify_paper18.py
and quartic_precision.py --full. Run without -O.
"""
import argparse
import io
import json
import os
from pathlib import Path
import sys

import flint
import numpy as np

import quartic_evaluate as qe
import quartic_precision as qp
from quartic_tail import _checked_bytes

sys.path.insert(0, str(qe.P17))
import prospective_fields as arithmetic
import verify_paper17 as v

DIGEST = "e897ead8946220aa5e24b843e7640283c18d05297bfdb1519f70f721ba142d9d"
SIZES = {123968: ((40, 34, 46), (1286, 1810, 1101), 20397),
         640256: ((75, 59, 79), (3561, 3412, 5046), 70938)}
MOD = 3**11


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def data(path, digest):
    return np.load(io.BytesIO(_checked_bytes(path, digest)), allow_pickle=False)


def rebuild(cache, hashes, fields, generators, omega, packed):
    # The cellular engine opens its tables at import. Check them first.
    for name in ("w4_engine_data_v2.pkl", "w4_complex.pkl"):
        _checked_bytes(cache / name, hashes[name])
    prep = qe._load(cache, "sl4_p3_112_prep_v1.pkl", hashes)
    phi = qe._load(cache, "Phi_sl4_112_p3_v1_M12.pkl", hashes)
    with data(qp.CERT, qp.CERT_SHA) as cert:
        require(np.array_equal(phi["Phi"], cert["Phi"]), "M=12 certificate mismatch")
    os.environ["SL4_CACHE_DIR"] = str(cache)
    sys.path.insert(0, str(qe.P17 / "src"))
    import sl4_torus_sections as sections
    from sl4_p3_112_eval import integrate_torus

    states = qe._states(prep, 9)
    for disc, poly in fields.items():
        tag, gs = f"D{disc}", generators[disc]
        mat = sections.base_form(v.trace_gram_matrix(flint, poly), seed=1)
        _, paths, faces, torus = sections.chains(gs, mat)
        sizes = tuple(map(len, paths)), tuple(map(len, faces.values())), len(torus)
        require(sizes == SIZES[disc], f"{tag} support sizes changed")
        print(tag, "checked cubical boundaries", sizes, flush=True)
        # No CM unit or target enters the integral or either functional.
        td = dict(tag=tag, poly=poly, Gs=gs, B=np.eye(4, dtype=np.int64),
                  T_decomp=sections.decompose(3, torus),
                  Fs_decomp={k: sections.decompose(2, f) for k, f in faces.items()})
        raw = integrate_torus(prep, phi, td, check_doubling=False, compare_unit=False)
        require(raw["K_vec"] == 15 and raw["sh_eff"] == 1 and
                np.array_equal(raw["I_reg_raw"], packed[tag+"_raw"]),
                f"{tag} raw integral mismatch")
        ring = v.ExactQ81(tuple(x % 9 for x in poly), 2)
        k1, _, _, k12 = qe._field_kernels(td, prep["u_idx"], states, ring,
                                          omega % 9, qe._tables(ring, omega % 9))
        require(np.array_equal(k1 % 3, packed[tag+"_1"]) and
                np.array_equal(k12, packed[tag+"_12"]), f"{tag} kernel mismatch")
        print(tag, "integral and both correction tensors reproduced", flush=True)


def corrected(tag, poly, omega, packed, middle, w, h):
    raw = packed[tag+"_raw"]
    require(raw.shape == (4,) and np.all((0 <= raw) & (raw < 3**15))
            and not (raw % 9).any(), f"{tag} unscaling failed")
    require(v.ExactQ81(poly, 15).trace(tuple(map(int, raw))) == 0, f"{tag} trace")
    # First remove the remaining storage factor 3, then Omega = 3*omega.
    old = raw // 9 * pow(omega, -1, MOD) % MOD
    k1, k12 = packed[tag+"_1"], packed[tag+"_12"]
    require(k1.shape == (2726, 3, 4) and k12.shape == (2726, 91, 4), "Bad shape")
    require(not any(qe.apply(k1, middle)), f"{tag} degree-one ambiguity survives")
    linear = np.array(qe.apply(k1, w))
    tail = np.array(qe.apply(k12, h, 9))
    correction = (3*linear + tail) % 9
    result = (old + 3**9 * correction) % MOD
    print(tag, "M=12", old, "K1 w", linear, "K12 H12", tail, "corrected", result)
    return result.tolist()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache-dir", type=Path, help="rebuild from the Paper 17 CPU archive")
    args = parser.parse_args()
    if not __debug__:
        parser.error("The Paper 17 evaluator requires assertions")
    witness = qe.exact_inputs()
    period = witness["saturation_and_period"]
    omega = int(period["canonical_primitive_period_unit_mod3_K"])
    require(int(period["canonical_primitive_period_v3"]) == 1 and
            int(period["canonical_primitive_period_unit_prec_K"]) >= 11, "Bad period")
    with data(qp.CERT, qp.CERT_SHA) as cert:
        h = qp.tail_for_log(cert["Phi"].astype(np.int64))
    with data(qp.RESULTS / "paper18_cpu_witness.npz", qp.CPU_SHA) as cpu:
        middle = cpu["xs_M5"][1, :, 1:4].astype(np.int64)
    with data(qp.RESULTS / "quartic_periods.npz", qp.PERIOD_SHA) as common:
        w = common["w"].astype(np.int64)
    generators = arithmetic.certify()
    rows = json.loads(_checked_bytes(arithmetic.PREDICTIONS, arithmetic.DIGEST))["fields"]
    fields = {r["disc"]: r["poly"] for r in rows}
    with data(qp.RESULTS / "quartic_prospective.npz", DIGEST) as packed:
        if args.cache_dir:
            rebuild(args.cache_dir.resolve(), witness["cold_build_sha256"], fields,
                    generators, omega, packed)
        else:
            print("Packed replay. Pass --cache-dir to rebuild chains, integrals and tensors.")
        values = {d: corrected(f"D{d}", poly, omega, packed, middle, w, h)
                  for d, poly in fields.items()}
    for row in rows:
        disc = row["disc"]
        require(values[disc] == row["arithmetic"], f"D{disc} arithmetic model failed")
        require(any((x-y) % 9 for x, y in zip(values[disc], row["constant"])),
                f"D{disc} constant multiplier not excluded modulo 9")
        print(f"D{disc} matches exponent {row['arithmetic_exponent']} modulo 3^11 "
              "and excludes exponent 8 modulo 9")


if __name__ == "__main__":
    main()
