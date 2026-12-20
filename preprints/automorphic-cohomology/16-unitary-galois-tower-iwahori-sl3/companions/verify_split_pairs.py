"""Reproduce the lattice calculation in split_generation.tex.

Run python3 -IB verify_split_pairs.py /path/to/export/src with the Paper 16
dependencies installed. The directory must contain the three source files from
Neon revision 5917fea7a06aee860991bca1260deb6b591ace59 or the integrated
saturation-checked revision ec727becbaefd3f8a08314cf00209b7f60dba03c. The first
nullspace column depends on FLINT's choice of basis. Use python-flint 0.9.0.
"""

import argparse
from hashlib import sha256
from itertools import permutations, product
from math import gcd
from pathlib import Path
import sys


SOURCES = {
    "verify_sl3_towers_19_43.py": (
        "b04ff8b53d37e6cf1e7e30aca20dd24d8bd54935625fdcd992779975936d5a37",
        "098526403d3aa40fa3faca42342424245ae7a85f446106406c8bfad8d47d671c",
    ),
    "verify_eigenpair127.py": (
        "5304751a0b7f0791a24d75626e4ca29cd0e6e7df5c51f414e29cc68a48610131",
    ),
    "modular_symbols_sl3.py": (
        "df658e8fd4d583d39ac9673c93dc87958404b73b2abf0fc7bf1f367a6e71b3cd",
    ),
}


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def smith_pair(pair):
    from flint import fmpz_mat

    smith = fmpz_mat(pair.tolist()).snf()
    return int(smith[0, 0]), int(smith[1, 1])


def check_level(p, c, hecke):
    import numpy as np
    import verify_sl3_towers_19_43 as source

    reps, pair, dimension, orbits = source._extract_integral_eigenpair(p, (4, c, 1))
    expected = (10, 312) if p == 19 else (24, 3456)
    require((dimension, orbits) == expected, f"unexpected dimensions at {p}")
    for column in pair.T:
        require(gcd(*column.tolist()) == 1, f"imprimitive column at {p}")
    before = smith_pair(pair)
    require(before == (1, 115 if p == 19 else 1), f"Smith factors at {p}")
    if p == 19:
        require(np.all((pair[:, 1] - 52 * pair[:, 0]) % 115 == 0), "congruence")
        # Both columns change at once, keeping the T_{2,1} companion matrix.
        numerator = pair @ np.array([[11, -8], [2, 9]], dtype=np.int64)
        require(np.all(numerator % 115 == 0), "nonintegral saturated pair")
        pair = numerator // 115
    require(smith_pair(pair) == (1, 1), f"unsaturated orbit pair at {p}")
    require(np.max(np.abs(pair)) == (30 if p == 19 else 40), "unexpected height")
    move, _ = source._build_flag_actions_p(p)
    values = source._expand_to_all_flags(p, reps, pair, move)
    flags = np.arange((p * p + p + 1) * (p + 1), dtype=np.int64)
    require(len(flags) == len(values), "flag count")
    source._check_all_flags_relations(values, move)
    for perm in permutations(range(3)):
        base = source.I3[:, perm]
        sign = source.det3(base)
        for i, j in product((-1, 1), repeat=2):
            g = base * [i, j, sign * i * j]
            require(np.array_equal(values[move(flags, g)], sign * values),
                    f"signed permutation at {p}")
    print(f"p={p}: {before} -> (1, 1), all {len(flags)} flags", flush=True)
    # Multiplication by a_t = u + v a_2 in the basis (1, a_2).
    for t, (u, v) in hecke.items():
        mat = np.array([[u, -4 * v], [v, u - c * v]], dtype=np.int64)
        conjugate = np.trace(mat) * np.eye(2, dtype=np.int64) - mat
        terms = (source.hecke_T1_terms(t, use_nonneg=(t <= 3)),
                 source.hecke_T2_terms(t))
        for k, (leaves, action) in enumerate(zip(terms, (mat, conjugate)), 1):
            actual = source._apply_hecke_action(values, move, leaves, flags)
            require(np.array_equal(actual, values @ action), f"T_{t},{k} at {p}")
            print(f"  T_{t},{k} passed ({len(leaves)} summands)", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("The imported verifier uses assertions. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path, help="Paper 16 src directory (5917fea or integrated ec727be)")
    parser.add_argument("--pylibs", type=Path, help="optional local dependency directory")
    args = parser.parse_args()
    for name, digests in SOURCES.items():
        require(sha256((args.src / name).read_bytes()).hexdigest() in digests,
                f"{name} differs from revisions 5917fea and ec727be")
    if args.pylibs:
        sys.path.insert(0, str(args.pylibs.resolve()))
    sys.path.insert(0, str(args.src.resolve()))
    check_level(19, 1, {2: (0, 1), 3: (-3, -2), 5: (0, -2)})
    check_level(43, 3, {2: (0, 1), 3: (1, 0), 5: (-9, -4), 11: (-4, -6)})
    print("Both saturated pairs and all fourteen Hecke actions passed.")


if __name__ == "__main__":
    main()
