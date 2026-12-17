#!/usr/bin/env python3
"""
Build and permanently cache exact index-1 totally positive 3-torus fundamental domains
(P_i, F_ij, T_K, plus SL_4(Z) canon_rep decompositions) for our non-Galois S_4 totally real quartic fields
at level Gamma_{1,1,2}(2) [eps=(-1)^g10, p=3]:
  1. D = 16448: x^4 - 2x^3 -  6x^2        + 2  (r=0, R+=41.8, h=1 pure 3-unit 81 Y^8 - 108 Y^7 + ... + 81)
  2. D = 50432: x^4        - 10x^2 - 12x  - 1  (r=1, R+=68.4, h=1 pure 3-unit 81 Y^8 + 144 Y^6 + ... + 81)
  3. D = 99584: x^4 - 2x^3 -  8x^2        + 4  (r=0, R+=87.5, h=1 pure 3-unit 81 Y^8 +  36 Y^6 + ... + 81)
  4. D = 80672: x^4        -  9x^2 -  8x  + 2  (r=0, R+=153.3, h=1 pure 3-unit 81 Y^8 + 108 Y^7 + ... + 81)
"""
import os
import pickle
import sys
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np

import sl4_w4_engine as w4
import sl4_ryshkov_morse as rm
import sl4_verify_112_targets as v112

CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache"))


def act_ch(k, G, ch):
    out = defaultdict(Fraction)
    for ck, cv in ch.items():
        ic, sg = w4.act_cell(k, G, ck)
        out[ic] += cv * sg
    return {k_: v_ for k_, v_ in out.items() if v_ != 0}


def add_ch(*pairs):
    out = defaultdict(Fraction)
    for sc_, ch in pairs:
        for k_, v_ in ch.items():
            out[k_] += sc_ * v_
    return {k_: v_ for k_, v_ in out.items() if v_ != 0}


def build_torus_from_Gs(tag, poly, r, B, Rp, Gs, A_u, B_u, true_p8, out_path):
    if os.path.exists(out_path):
        print(f"[{tag}] Already cached at {out_path}!", flush=True)
        return
    t0 = time.time()
    G1, G2, G3 = Gs
    Ps = [rm.ryshkov_path(w4.act_cell(0, G, w4.V0_KEY)[0], w4.V0_KEY) for G in Gs]
    print(f"[{tag}] Ryshkov paths: {[len(P) for P in Ps]} edges ({time.time()-t0:.2f}s)", flush=True)
    Fs = {}
    for i in range(3):
        for j in range(i + 1, 3):
            z1 = add_ch((1, Ps[i]), (-1, act_ch(1, Gs[j], Ps[i])), (1, act_ch(1, Gs[i], Ps[j])), (-1, Ps[j]))
            Fs[(i, j)], st = rm.ryshkov_morse_fill(1, z1)
            print(f"[{tag}] F_{i+1}{j+1}: {len(Fs[(i,j)])} faces in {st} steps ({time.time()-t0:.2f}s)", flush=True)
    z2 = add_ch(
        (1, act_ch(2, G1, Fs[(1, 2)])), (-1, Fs[(1, 2)]),
        (-1, act_ch(2, G2, Fs[(0, 2)])), (1, Fs[(0, 2)]),
        (1, act_ch(2, G3, Fs[(0, 1)])), (-1, Fs[(0, 1)]),
    )
    print(f"[{tag}] Filling Z_2 ({len(z2)} faces) into 3-torus T_K...", flush=True)
    T, st = rm.ryshkov_morse_fill(2, z2, max_steps=200000, verbose=True)
    print(f"[{tag}] DONE! T_K has {len(T)} 3-cells in {st} Morse steps ({time.time()-t0:.2f}s)!", flush=True)

    # Assert exact integrality of every cell multiplicity before int() conversion!
    for ck, cv in T.items():
        assert cv.denominator == 1, f"[{tag}] Non-integral 3-cell coeff {cv}!"
    for pair_k, ch in Fs.items():
        for fk, fv in ch.items():
            assert fv.denominator == 1, f"[{tag}] Non-integral 2-cell coeff {fv} in F_{pair_k}!"

    # Deterministic pre-decomposition of T and Fs into SL_4(Z) canon_rep!
    T_decomp = [(w4.canon_rep(3, ck), int(cv)) for ck, cv in sorted(T.items())]
    Fs_decomp = {k: [(w4.canon_rep(2, fk), int(fv)) for fk, fv in sorted(ch.items())] for k, ch in sorted(Fs.items())}
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    tmp_p = out_path + ".tmp"
    with open(tmp_p, "wb") as f:
        pickle.dump({
            'tag': tag, 'poly': poly, 'r': r, 'B': B, 'reg_plus': Rp,
            'A_u': A_u, 'B_u': B_u, 'true_p8': true_p8,
            'Gs': Gs, 'Ps': Ps, 'Fs': Fs, 'T': T,
            'T_decomp': T_decomp, 'Fs_decomp': Fs_decomp,
        }, f)
    os.replace(tmp_p, out_path)
    print(f"[{tag}] Saved to {out_path}!", flush=True)
    # Free large per-torus Morse/canonicalization caches so multi-torus runs stay bounded in RAM and exit promptly.
    w4.reset_caches()
    rm._VERTS_CACHE.clear()


def build_one_torus(tag, poly, r, A_u, B_u, true_p8, build_homology_variants=False):
    out_path = os.path.join(CACHE_DIR, f"torus_p3_{tag}.pkl")
    Gs, B, Rp, _ = v112.get_exact_units_and_cm(poly, r, tag)
    build_torus_from_Gs(tag, poly, r, B, Rp, Gs, A_u, B_u, true_p8, out_path)
    if build_homology_variants:
        G1, G2, G3 = Gs
        G1sq = w4.mat_mul(G1, G1)
        G1G2 = w4.mat_mul(G1, G2)
        G2G3 = w4.mat_mul(G2, G3)
        variants = [
            (f"{tag}_G1sq", (G1sq, G2, G3)),
            (f"{tag}_swap12", (G2, G1, G3)),
            (f"{tag}_shear12", (G1G2, G2, G3)),
            (f"{tag}_swapshear12", (G2, G1, G2G3)),
        ]
        for vtag, vGs in variants:
            vpath = os.path.join(CACHE_DIR, f"torus_p3_{vtag}.pkl")
            build_torus_from_Gs(vtag, poly, r, B, Rp, vGs, A_u, B_u, true_p8, vpath)


if __name__ == "__main__":
    TARGETS = [
        ("D16448", [1, -2, -6, 0, 2], 0, [1, 1, -1, 0], [1, -1, 0, 0],
         [81, -108, 36, 108, -134, 108, 36, -108, 81]),
        ("D99584", [1, -2, -8, 0, 4], 0, [-6, -9, -1, 1], [0, 1, 0, 0],
         [81, 0, 36, -96, -26, -96, 36, 0, 81]),
        ("D80672", [1, 0, -9, -8, 2], 0, [-6, 7, 2, -1], [-4, 0, 0, 0],
         [81, 108, 117, 144, 124, 144, 117, 108, 81]),
        ("D50432", [1, 0, -10, -12, -1], 1, [-3, -7, -2, 1], [-8, -9, -1, 1],
         [81, 0, 144, 48, 130, 48, 144, 0, 81]),
    ]
    only = set(sys.argv[1:]) if len(sys.argv) > 1 else None
    for args in TARGETS:
        if only is not None and args[0] not in only:
            continue
        build_one_torus(*args, build_homology_variants=(args[0] == "D16448"))
