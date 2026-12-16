"""Independent verifier for the level-127 integral eigenpair certificate (pair127.tsv.gz).

Does NOT import modular_symbols_sl3.py.
Uses pure NumPy (no FLINT) for checks (1)--(3), T_{2,2}, T_{5,1}, and (7), and FLINT LLL for
higher-determinant unimodular subdivisions (det > 7: det 9 for T_{3,2}, det 25 for T_{5,2},
and det 127 for omega):
  1. SHA-256 certificate integrity check.
  2. Reconstruction on all 2,080,896 flags of I_127 \\ SL_3(Z) and exact check of
     the 24-element signed-permutation relations and Manin 3-term relations.
  3. Direct determinant-t Hecke operators T_{2,1}, T_{3,1} via lower-triangular
     Hermite representatives and nonnegative recursive subdivision on all 2,080,896 flags.
  4. Opposite determinant-t^2 Hecke operators T_{2,2}, T_{3,2} confirming exact
     conjugation T_{2,2} = 3 and T_{3,2} = 1 - T_{3,1} on all 2,080,896 flags.
  5. Determinant-5 and determinant-25 Hecke operators T_{5,1} = -3*T_{3,1} and
     T_{5,2} = -3*(1 - T_{3,1}) on 5,000 deterministic flags (fast mode) or all
     2,080,896 flags (full mode).
  6. Direct check of the Iwahori length-0 normalizer omega = [[0,0,127],[1,0,0],[0,1,0]]
     acting as +1 on 30 deterministic nonzero SL_3(Z) frames (using FLINT LLL for
     the det-127 unimodular subdivision).
  7. Negative-input tamper regression ensuring single-entry corruption is caught.
"""
from __future__ import annotations

import gzip
import hashlib
from itertools import permutations, product
from pathlib import Path
from typing import Any

import numpy as np

P = 127
I3 = np.eye(3, dtype=np.int64)
INVERSE = np.array([0] + [pow(i, -1, P) for i in range(1, P)], dtype=np.int64)
N_FLAGS = (P * P + P + 1) * (P + 1)
EXPECTED_SHA256 = "d6b0669e85b7db2d95ca91ad72b5c7032d5cec1126b8af15df02e50e6457110b"
EXPECTED_ORBITS = 86658


def normalize(X: np.ndarray):
    X = X % P
    lead = (X[:, 0] == 0).astype(int) + ((X[:, 0] == 0) & (X[:, 1] == 0))
    factor = X[np.arange(len(X)), lead]
    assert np.all(factor)
    X = X * INVERSE[factor, None] % P
    key = np.where(lead == 0, P * X[:, 1] + X[:, 2], P * P + np.where(lead == 1, X[:, 2], P))
    return key, X


def build_flag_actions():
    rows = np.array(
        [(1, i, j) for i in range(P) for j in range(P)]
        + [(0, 1, i) for i in range(P)]
        + [(0, 0, 1)],
        dtype=np.int64,
    )
    dirs = np.array([(1, i) for i in range(P)] + [(0, 1)], dtype=np.int64)
    order = np.array([[1, 2], [0, 2], [0, 1]], dtype=np.int64)
    pivot = np.argmax(rows != 0, axis=1)
    free = order[pivot]
    cols = np.zeros((len(rows), P + 1, 3), dtype=np.int64)
    r = np.arange(len(rows))
    for j in (0, 1):
        cols[r, :, free[:, j]] = dirs[:, j]
    cols[r, :, pivot] = -np.sum(rows[:, None, :] * cols, axis=2) % P
    keys, cols = normalize(cols.reshape((-1, 3)))
    perm = np.argsort(keys.reshape((-1, P + 1)), axis=1)
    assert np.all(np.diff(np.sort(keys.reshape((-1, P + 1)), axis=1), axis=1) > 0)
    which = (P + 1) * r[:, None] + np.argsort(perm, axis=1)
    C = cols[((P + 1) * r[:, None] + perm).ravel()]
    R = np.repeat(rows, P + 1, axis=0)
    assert np.all(np.sum(R * C, axis=1) % P == 0)

    def move(indices: np.ndarray, g: np.ndarray) -> np.ndarray:
        a, b, c = g
        invt = np.array([np.cross(b, c), np.cross(c, a), np.cross(a, b)], dtype=np.int64)
        assert int(np.dot(a, invt[0])) % P != 0
        left = normalize(R[indices] @ g)[0]
        right = C[indices] @ invt % P
        v, w = right[np.arange(len(indices))[:, None], free[left]].T
        assert np.all((v != 0) | (w != 0))
        return which[left, np.where(v == 0, P, w * INVERSE[v] % P)]

    def flag_of_matrix(M: np.ndarray) -> int:
        a, b, c = M
        invt = np.array([np.cross(b, c), np.cross(c, a), np.cross(a, b)], dtype=np.int64)
        assert int(np.dot(a, invt[0])) % P != 0
        left = int(normalize(M[0:1])[0][0])
        col = invt[2] % P
        v, w = col[free[left]]
        assert v != 0 or w != 0
        return int(which[left, P if v == 0 else (w * INVERSE[v] % P)])

    return move, flag_of_matrix


def det3(A: np.ndarray) -> int:
    return int(A[0] @ np.cross(A[1], A[2]))


def adj3(A: np.ndarray) -> np.ndarray:
    return np.array(
        [np.cross(A[1], A[2]), np.cross(A[2], A[0]), np.cross(A[0], A[1])],
        dtype=np.int64,
    ).T


def subdivide_nonneg(A: np.ndarray):
    """Recursive subdivision using nonnegative kernel residues (pure NumPy)."""
    d = det3(A)
    assert d > 0
    if d == 1:
        yield A
        return
    for v in product(range(d), repeat=3):
        if any(v) and np.all((A @ np.array(v, dtype=np.int64)) % d == 0):
            w = (A @ np.array(v, dtype=np.int64)) // d
            for j in range(3):
                if v[j]:
                    H = A.copy()
                    H[:, j] = w
                    assert det3(H) == v[j]
                    yield from subdivide_nonneg(H)
            return
    raise ArithmeticError("Missing subdivision")


def subdivide_balanced(A: np.ndarray):
    """Balanced-residue / FLINT-LLL subdivision for general positive det (e.g. t=5, 25, 127)."""
    d = det3(A)
    assert d > 0
    if d == 1:
        yield A
        return
    if d <= 7:
        best_v = None
        best_max = d + 1
        rng = list(range(-(d // 2), d // 2 + 1))
        for v_t in product(rng, repeat=3):
            if any(v_t) and np.all((A @ np.array(v_t, dtype=np.int64)) % d == 0):
                mx = max(abs(x) for x in v_t)
                if mx < best_max:
                    best_max = mx
                    best_v = np.array(v_t, dtype=np.int64)
                    if mx == 1:
                        break
        assert best_v is not None and best_max < d
        v = best_v
    else:
        from flint import fmpz_mat

        adj = adj3(A)
        rows = [[int(x) for x in col] for col in adj.T]
        for i in range(3):
            row = [0, 0, 0]
            row[i] = int(d)
            rows.append(row)
        hnf = fmpz_mat(rows).hnf()
        basis = fmpz_mat([[int(hnf[i, j]) for j in range(3)] for i in range(3)])
        red = basis.lll()
        v = np.array([int(red[0, j]) for j in range(3)], dtype=np.int64)
        assert any(v) and np.all((A @ v) % d == 0)
        assert max(abs(int(x)) for x in v) < d

    w = (A @ v) // d
    for j in range(3):
        if v[j] != 0:
            H = A.copy()
            H[:, j] = w if v[j] > 0 else -w
            assert det3(H) == abs(int(v[j]))
            yield from subdivide_balanced(H)


def hecke_T1_terms(t: int, use_nonneg: bool = True) -> list[np.ndarray]:
    terms: list[np.ndarray] = []
    subdiv = subdivide_nonneg if use_nonneg else subdivide_balanced
    for j in range(3):
        for tail in product(range(t), repeat=2 - j):
            D = I3.copy()
            D[j, j] = t
            D[j + 1 :, j] = tail
            adj = adj3(D)
            assert np.array_equal(adj @ D, t * I3)
            for H in subdiv(D):
                terms.append(adj @ H)
    return terms


def hecke_T2_terms(t: int) -> list[np.ndarray]:
    terms: list[np.ndarray] = []
    seen_lines = set()
    for j in range(3):
        for tail in product(range(t), repeat=2 - j):
            D = I3.copy()
            D[j, j] = t
            D[j + 1 :, j] = tail
            D2 = adj3(D).T
            assert det3(D2) == t * t
            assert np.array_equal(D.T @ D2, t * I3)
            nz = [tuple(int(x) % t for x in row) for row in D2 if any(int(x) % t for x in row)]
            r0 = nz[0]
            lead = next(x for x in r0 if x != 0)
            inv = pow(lead, -1, t)
            seen_lines.add(tuple((x * inv) % t for x in r0))
            for H in subdivide_balanced(D2):
                terms.append(D.T @ H)
    assert len(seen_lines) == t * t + t + 1
    return terms


def verify_eigenpair(cert_path: Path, full_t5: bool = False, verbose: bool = False) -> dict[str, Any]:
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")

    raw_bytes = cert_path.read_bytes()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    assert sha256 == EXPECTED_SHA256, f"Certificate SHA-256 mismatch: {sha256}"

    with gzip.open(cert_path, "rt") as f:
        ids, a, b = np.loadtxt(f, dtype=np.int64).T
    assert len(ids) == EXPECTED_ORBITS and np.all(np.diff(ids) > 0) and 0 <= ids[0] <= ids[-1] < N_FLAGS
    pair = np.column_stack((a, b))
    assert np.any(a) and np.all((-2**32 < pair) & (pair < 2**32))

    move, flag_of_matrix = build_flag_actions()
    values = np.zeros((N_FLAGS, 2), dtype=np.int64)
    values[ids] = pair
    for perm in permutations(range(3)):
        J = I3[:, perm]
        sign = det3(J)
        for u, v in product([-1, 1], repeat=2):
            g = J * [u, v, u * v * sign]
            values[move(ids, g)] = sign * pair
    assert np.array_equal(values[ids], pair)

    # 1. Signed permutations and Manin 3-term relations across all 2,080,896 flags
    rot = I3[:, [1, 2, 0]]
    swap = I3[:, [1, 0, 2]] * [1, 1, -1]
    diag = np.diag([-1, -1, 1])
    U = I3.copy()
    U[0, 1] = 1
    for start in range(0, N_FLAGS, 100000):
        z = np.arange(start, min(start + 100000, N_FLAGS))
        for g, sign in [(rot, 1), (swap, -1), (diag, 1)]:
            assert np.array_equal(values[move(z, g)], sign * values[z])
        assert np.array_equal(values[z], values[move(z, U)] + values[move(z, U.T)])
    if verbose:
        print(f"Verified signed permutations & Manin relations on all {N_FLAGS} flags.", flush=True)

    # 2. Direct Hecke operators T_{2,1}, T_{3,1} (nonnegative recursive subdivision)
    leaf_counts: dict[str, int] = {}
    for t in (2, 3):
        terms = hecke_T1_terms(t, use_nonneg=True)
        leaf_counts[f"T_{t}_1"] = len(terms)
        for start in range(0, N_FLAGS, 100000):
            z = np.arange(start, min(start + 100000, N_FLAGS))
            actual = sum(values[move(z, g)] for g in terms)
            u, v = values[z].T
            expected = 3 * values[z] if t == 2 else np.column_stack((v, v - 4 * u))
            assert np.array_equal(actual, expected)
        if verbose:
            print(f"Verified T_{{{t},1}} ({len(terms)} leaves) on all {N_FLAGS} flags.", flush=True)

    # 3. Opposite Hecke operators T_{2,2}, T_{3,2} (unitarity/conjugation check!)
    for t in (2, 3):
        terms = hecke_T2_terms(t)
        leaf_counts[f"T_{t}_2"] = len(terms)
        for start in range(0, N_FLAGS, 100000):
            z = np.arange(start, min(start + 100000, N_FLAGS))
            actual = sum(values[move(z, g)] for g in terms)
            u, v = values[z].T
            expected = 3 * values[z] if t == 2 else np.column_stack((u - v, 4 * u))
            assert np.array_equal(actual, expected)
        if verbose:
            print(f"Verified T_{{{t},2}} ({len(terms)} leaves) on all {N_FLAGS} flags.", flush=True)

    # 4. T_{5,1} = -3 * T_{3,1} and T_{5,2} = -3 * (1 - T_{3,1})
    terms_5_1 = hecke_T1_terms(5, use_nonneg=False)
    terms_5_2 = hecke_T2_terms(5)
    leaf_counts["T_5_1"] = len(terms_5_1)
    leaf_counts["T_5_2"] = len(terms_5_2)
    rng = np.random.default_rng(2026)
    if full_t5:
        chunks = [np.arange(start, min(start + 100000, N_FLAGS)) for start in range(0, N_FLAGS, 100000)]
        t5_flags_checked = N_FLAGS
    else:
        chunks = [rng.choice(N_FLAGS, size=5000, replace=False)]
        t5_flags_checked = 5000
    for z in chunks:
        u, v = values[z].T
        actual_5_1 = sum(values[move(z, g)] for g in terms_5_1)
        expected_5_1 = np.column_stack((-3 * v, 12 * u - 3 * v))
        assert np.array_equal(actual_5_1, expected_5_1)
        actual_5_2 = sum(values[move(z, g)] for g in terms_5_2)
        expected_5_2 = np.column_stack((-3 * u + 3 * v, -12 * u))
        assert np.array_equal(actual_5_2, expected_5_2)
    if verbose:
        print(
            f"Verified T_{{5,1}}=-3*a_3 ({len(terms_5_1)} leaves) and T_{{5,2}}=-3*bar(a_3) "
            f"({len(terms_5_2)} leaves) on {t5_flags_checked} flags.",
            flush=True,
        )

    # 5. Direct Iwahori length-0 normalizer omega = [[0,0,127],[1,0,0],[0,1,0]] action = +1
    omega = np.array([[0, 0, 127], [1, 0, 0], [0, 1, 0]], dtype=np.int64)
    omega_frames = 0
    for _ in range(40):
        g0 = I3.copy()
        for _ in range(12):
            i, j = rng.choice(3, size=2, replace=False)
            g0[i] += int(rng.choice([-2, -1, 1, 2])) * g0[j]
        assert det3(g0) == 1
        val0 = values[flag_of_matrix(g0)]
        if val0[0] == 0 and val0[1] == 0:
            continue
        val_omega = np.zeros(2, dtype=np.int64)
        for H in subdivide_balanced(omega @ g0):
            val_omega += values[flag_of_matrix(H)]
        assert np.array_equal(val_omega, val0)
        omega_frames += 1
        if omega_frames == 30:
            break
    assert omega_frames == 30
    if verbose:
        print(f"Verified Iwahori length-0 normalizer omega = +1 on {omega_frames} nonzero SL_3(Z) frames.", flush=True)

    # 6. Negative-input tamper regression
    tampered = values.copy()
    nz_idx = int(np.flatnonzero(values[:, 0])[0])
    tampered[nz_idx, 0] += 1
    z_check = np.array([nz_idx], dtype=np.int64)
    tamper_detected = not np.array_equal(
        tampered[z_check],
        tampered[move(z_check, U)] + tampered[move(z_check, U.T)],
    )
    assert tamper_detected, "Tamper regression failed to detect single-entry corruption!"

    return {
        "certificate_sha256": sha256,
        "orbits": EXPECTED_ORBITS,
        "total_flags": N_FLAGS,
        "max_abs_entry": int(np.abs(pair).max()),
        "leaf_counts": leaf_counts,
        "t5_flags_checked": t5_flags_checked,
        "omega_frames_checked": omega_frames,
        "tamper_regression_detected": tamper_detected,
        "eigenvalues": {
            "T_2_1": "3",
            "T_2_2": "3",
            "T_3_1": "a_3 (a_3^2 - a_3 + 4 = 0)",
            "T_3_2": "1 - a_3",
            "T_5_1": "-3 * a_3",
            "T_5_2": "-3 * (1 - a_3)",
            "omega": "+1",
        },
    }


if __name__ == "__main__":
    cert = Path(__file__).resolve().parent.parent / "results" / "pair127.tsv.gz"
    res = verify_eigenpair(cert, full_t5=False, verbose=True)
    print(res)
