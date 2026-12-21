#!/usr/bin/env python3
"""Replay the Paper 18 correction from the published M=12 periods to 3^11.

Default: replay the period and unit calculations using the packed linear
functionals and degree-one witness. With --full also verify the witness
equations, primitive, transfer, and all eight torus kernels from the Paper
17 archive. Run the existing verify_paper18.py separately for A1--A3.
"""
import argparse
import io
from itertools import combinations, product
from math import comb
from pathlib import Path
import pickle
from runpy import run_path

import flint
import numpy as np

from quartic_coboundary import verify as check_primitive
from quartic_dual import verify as check_dual
from quartic_evaluate import P17, P18, TAGS, apply, exact_inputs, kernels11
from quartic_tail import (CERT, CERT_SHA, PREP_SHA, _checked_bytes, degree12_mod3,
                          degree12_mod9, monomials)
from sl4_certify_paper18 import (CPUOperatorContext, MOD, deg_profile,
                                 eval_bdy_deg1_mod9, require, resolve_cache_paths)

RESULTS = P18 / "results"
VARIANTS = {"D16448_G1sq": 2, "D16448_shear12": 1,
            "D16448_swap12": -1, "D16448_swapshear12": -1}
ALL = (*TAGS, *VARIANTS)
PERIOD_SHA = "cea0198ea157f2e79b233cd68f06bca838f479037ab438bcf9bd7efd71a6a7c1"
CPU_SHA = "10063a107f5414f49bde6ad9c3271303994b981400b6199ec703187ccc47b839"
PUBLISHED = {
    "D16448": (62841, 57042, 21930, 112554),
    "D99584": (150303, 160821, 78660, 164208),
    "D80672": (147204, 49428, 100404, 77310),
    "D50432": (135162, 49176, 133002, 166971),
}


def tail_for_log(phi):
    """Use I^3 to compute exactly the degree-12 columns visible mod 9."""
    low = (phi // 27 % 9).astype(np.int32)
    slots = {a: i for i, a in enumerate(t for d in range(12) for t in monomials(d))}
    # All columns are needed mod 3 in the streamed residual.
    h = degree12_mod3().astype(np.int32)
    for k, a in enumerate(monomials(12)):
        indices = [i for i in range(3) for _ in range(a[i] // 3)]
        if len(indices) < 3:
            mult = comb(12, a[0]) * comb(12 - a[0], a[1])
            require(mult % 9 == 0, f"Unresolved coefficient {a}")
            continue
        value = np.zeros(len(phi), dtype=np.int32)
        for size in (1, 2, 3):
            for subset in combinations(indices[:3], size):
                b = tuple(n - 2*subset.count(i) for i, n in enumerate(a))
                value += (-1)**(size+1) * low[:, slots[b]]
        require(np.array_equal(value % 3, h[:, k]), f"Tail reduction failed at {a}")
        h[:, k] = value % 9
    return h


def selected_boundary(ctx, x):
    """Compute J delta^3 x mod 3^24. Only two four-cell orbits occur."""
    ctx.setup(13)
    rows = ctx.p["bdy4_terms"][:2]
    coeff, matrices, sources = zip(*(term for row in rows for term in row))
    g = np.asarray(matrices, dtype=object)
    require(not (g[:, 1:, 0] % 3).any(), "Nonintegral boundary chart")
    g[:, 1:, 0] //= 3
    g[:, 0, 1:] *= 3
    g = np.ascontiguousarray(g % MOD, dtype=np.uint64)
    src = np.ascontiguousarray(sources, dtype=np.int32)
    out = np.zeros((len(g), ctx.D), dtype=np.uint64)
    ctx.cpu.apply_vec_batch_mod3k(
        len(g), ctx.cp(g), ctx.cp(src), *ctx.args[2:8], ctx.cp(x), ctx.cp(out))
    sums = np.add.reduceat(out[:, 1:4].astype(object) * np.array(coeff)[:, None],
                           [0, len(rows[0])], axis=0)
    return (sums.ravel()[[0, 2, 5]] % MOD).astype(np.int64)


def check_cohomology(cache, ctx):
    print("Primitive:", check_primitive(cache), flush=True)
    B = ctx.build_deg1_mod3()
    print("Dual:", check_dual(cache, B, ctx.p), flush=True)
    return B


def deep_check(cache, library, phi, h, packed):
    cache, prep, library = resolve_cache_paths(cache, P17, library)
    full_tail = degree12_mod9(prep)
    visible = [i for i, a in enumerate(monomials(12)) if sum(t//3 for t in a) >= 3]
    require(np.array_equal(h[:, visible], full_tail[:, visible]), "I^3 reduction mismatch")
    ctx = CPUOperatorContext(pickle.loads(_checked_bytes(prep, PREP_SHA)), str(library))
    x = np.ascontiguousarray(np.hstack((phi, 27 * (h % 3))), dtype=np.uint64)
    j = selected_boundary(ctx, x)
    require(not (j % 3**14).any() and (j // 3**14 % 3).tolist() == [1, 0, 1],
            "Unexpected boundary residual")
    print("Computing the streamed M=13 residual...", flush=True)
    r = ctx.apply_stream_residual(x)
    profile = deg_profile(r, ctx.deg, 13)
    require(profile[1:12] == [15]*11, f"Unexpected residual profile {profile}")
    b = (-r[:, 1:4].astype(np.int64) // 3**15) % 3
    require(np.array_equal(b, packed["b"]), "Degree-one right hand side mismatch")
    w = packed["w"].astype(np.int64)
    B = check_cohomology(cache, ctx)
    require(np.array_equal(B @ w.ravel() % 3, b.ravel()), "B w mismatch")
    padded = np.pad(w, ((0, 0), (0, 6)))
    jw = [sum(c * eval_bdy_deg1_mod9(g, padded[oid]) for c, g, oid in row)
          for row in ctx.p["bdy4_terms"][:2]]
    jw = np.asarray(jw).ravel()[[0, 2, 5]]
    require(not ((jw + j // 3**14) % 3).any(), "J_1 w mismatch")
    print("Residual and witness equations verified. Rebuilding eight kernels...", flush=True)
    del ctx, B
    for tag, (k1, _, _, k12) in kernels11(cache, ALL).items():
        require(np.array_equal(k1 % 3, packed[tag + "_1"]), f"{tag} K1 mismatch")
        require(np.array_equal(k12, packed[tag + "_12"]), f"{tag} K12 mismatch")
        require(apply(k12, h, 9) == apply(k12, full_tail, 9), f"{tag} tail mismatch")
    print("Full operator and torus replay passed.", flush=True)


def periods(packed, h, h6):
    """Compute all periods before loading any benchmark unit or search data."""
    data = exact_inputs()["torus_evaluations"]
    rows = {**data["benchmark_fields"], **data["homology_variants"]}
    with np.load(io.BytesIO(_checked_bytes(RESULTS / "paper18_cpu_witness.npz", CPU_SHA)),
                 allow_pickle=False) as cpu:
        middle = cpu["xs_M5"][1, :, 1:4].astype(np.int64)
        H = cpu["H"].astype(np.int64)
    b, w = packed["b"].astype(np.int64), packed["w"].astype(np.int64)
    require(b.shape == w.shape == (2726, 3) and np.all(b < 3) and np.all(w < 3),
            "Malformed degree-one witness")
    require(not (H @ b.ravel() % 3).any(), "Nonzero obstruction")
    values = {}
    for tag in ALL:
        k1, k12 = packed[tag + "_1"], packed[tag + "_12"]
        require(k1.shape == (2726, 3, 4) and k12.shape == (2726, 91, 4), "Bad kernels")
        require(not any(apply(k1, middle)), f"{tag} does not kill the middle direction")
        linear = np.array(apply(k1, w))
        tail = np.array(apply(k12, h, 9))
        # Confirm independently that only six degree-six columns govern digit ten.
        tenth = np.zeros(4, dtype=np.int64)
        for k, a in enumerate(monomials(12)):
            if not (k12[:, k, :] % 3).any():
                continue
            require(max(a) >= 9 and all(i % 3 == 0 for i in a), "Bad tenth-digit support")
            b6 = tuple(n-6 if n >= 9 else n for n in a)
            u = monomials(6).index(b6)
            tenth += h6[:, u] @ k12[:, k, :]
        require(not ((tenth - tail) % 3).any(), f"{tag} degree-six check failed")
        old = np.array(rows[tag]["by_M"]["M12"]["I_prim"], dtype=np.int64)
        correction = (3*linear + tail) % 9
        values[tag] = tuple(map(int, (old + 3**9 * correction) % 3**11))
        if tag in VARIANTS:
            det = VARIANTS[tag]
            require(rows[tag]["expected_det"] == det, f"{tag} determinant mismatch")
            require(values[tag] == tuple(det*t % 3**11 for t in values["D16448"]),
                    f"{tag} homology relation failed")
        print(tag, "correction", tuple(map(int, correction)), "period", values[tag])
    return values, rows


def unit_target(field, cfg, k):
    """Evaluate the conjectured right hand side separately in Paper 17's basis."""
    reg, _ = field["certify_oriented_regulator_sign"](flint, cfg["poly"], cfg["B_basis"], cfg["Gs"])
    high = field["ExactQ81"](cfg["poly"], k+1)
    one = (1, 0, 0, 0)
    root = next(r for r in product(range(3), repeat=4)
                if tuple(x % 3 for x in high.mul(r, r)) == (2, 0, 0, 0))
    for _ in range(k.bit_length()+1):
        err = high.add(high.mul(root, root), one)
        root = high.sub(root, high.mul(err, high.inv(high.scale(2, root))))
    require(high.mul(root, root) == high.scale(-1, one), "Bad lift of i")
    bi = high.mul(cfg["B_u"], root)
    num, den = high.add(cfg["A_u"], bi), high.sub(cfg["A_u"], bi)
    if high.v3_elem(num) < high.v3_elem(den):
        num, den = den, num
    require((high.v3_elem(num), high.v3_elem(den)) == (1, 0), "Unit orientation failed")
    out = field["ExactQ81"](cfg["poly"], k)
    x = out.mul(tuple(t // 3 for t in num), out.inv(tuple(t % out.MOD for t in den)))
    log = out.log3(x)
    return out.scale(-8 * reg, out.sub(log, out.frob(log)))


def compare(values, rows):
    source = run_path(str(P17 / "verify_paper17.py"))

    def key(poly):
        return min(tuple(poly), tuple(t * (-1)**i for i, t in enumerate(poly)))

    for cfg in source["BENCHMARK_FIELDS"]:
        tag = cfg["tag"]
        value = values[tag]
        require(value == PUBLISHED[tag], f"{tag} printed value mismatch")
        require(source["ExactQ81"](cfg["poly"], 11).trace(value) == 0, f"{tag} trace")
        old = tuple(rows[tag]["by_M"]["M12"]["I_prim"])
        hits = []
        for digits, vector in ((10, old), (10, value), (11, value)):
            result = source["exhaustive_4d_trace_ellipsoid_cert"](
                flint, cfg["expected_max_order_poly"], vector, B3=digits,
                zalpha_to_ok_mat=cfg.get("zalpha_to_ok"))
            hits.append((result["matching_signed_traces"],
                         {key(row["p8"]) for row in result["classes"]}))
        expected = {key(source["exact_minpoly_of_unit"](
            flint, cfg["poly"], cfg["A_u"], cfg["B_u"], mult_i=twist)["p8_asc"])
                    for twist in (False, True)}
        require(len(expected) == 2 and hits == [(0, set()), (4, expected), (4, expected)],
                f"{tag} exhaustive recognition failed")
        for digits in (11, 14):
            target = unit_target(source, cfg, digits)
            require(tuple(t % 3**11 for t in target) == value, f"{tag} signed target mismatch")
        print(tag, "signed comparison passed, e=1 classes 0 (old B=10), 2 (corrected B=10 and 11)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--cohomology", action="store_true", help="only check the primitive and dual row")
    mode.add_argument("--full", action="store_true", help="also check the operators from the archive")
    parser.add_argument("--cache-dir", type=Path)
    parser.add_argument("--lib-path", type=Path)
    args = parser.parse_args()
    if (args.full or args.cohomology) and not args.cache_dir:
        parser.error("the operator replay requires --cache-dir")
    if args.cohomology:
        cache, prep, lib = resolve_cache_paths(args.cache_dir, P17, args.lib_path)
        check_cohomology(cache, CPUOperatorContext(pickle.loads(_checked_bytes(prep, PREP_SHA)), str(lib)))
        return
    if not __debug__:
        parser.error("Paper 17 requires assertions enabled. Run without -O.")
    with np.load(io.BytesIO(_checked_bytes(CERT, CERT_SHA)), allow_pickle=False) as data:
        phi = data["Phi"].astype(np.int64)
    h = tail_for_log(phi)
    h6 = (phi[:, comb(8, 3):comb(9, 3)] // 27) % 3
    with np.load(io.BytesIO(_checked_bytes(RESULTS / "quartic_periods.npz", PERIOD_SHA)),
                 allow_pickle=False) as packed:
        if args.full:
            deep_check(args.cache_dir, args.lib_path, phi, h, packed)
        else:
            print("Packed replay. Witness equations and kernel construction require --full.")
        values, rows = periods(packed, h, h6)
    compare(values, rows)


if __name__ == "__main__":
    main()
