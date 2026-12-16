"""Exact H^3 modular-symbol ranks and Hecke actions T_{2,1}, T_{3,1}, T_{2,1}+T_{3,1}
for congruence subgroups of SL_3(Z) at untwisted Iwahori levels (q=1) and mixed
odd-Legendre tame row + local parahoric/Iwahori levels (q, ell).

All relations and lifted bases are verified integrally over Z (never relying on
LLL or modular reduction for the lower bound; modular nullity gives the exact
upper bound and integral row/minor verification gives the matching lower bound).
"""
from __future__ import annotations

import gzip
import heapq
from itertools import permutations, product
from math import gcd, lcm
from pathlib import Path
from random import Random
import sys
import time
from typing import Any

import numpy as np


def _require_assertions() -> None:
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled (do not pass -O).")


def _format_factors(factors: list[tuple[Any, int]]) -> list[dict[str, Any]]:
    """Serialize FLINT fmpz_poly factor list canonically (sorted by deg, coeffs)."""
    out = []
    for poly, mult in factors:
        coeffs = [int(c) for c in poly.coeffs()]
        out.append({"coeffs": coeffs, "degree": len(coeffs) - 1, "multiplicity": int(mult)})
    out.sort(key=lambda item: (item["degree"], item["multiplicity"], item["coeffs"]))
    return out


def projective(p: int):
    rows = [(1, i, j) for i in range(p) for j in range(p)]
    rows += [(0, 1, i) for i in range(p)] + [(0, 0, 1)]
    index = np.full((p, p, p), -1, dtype=np.int32)
    sign = np.zeros_like(index)
    rows_arr = np.array(rows, dtype=np.int32)
    for i in range(1, p):
        ix = tuple((rows_arr * i % p).T)
        index[ix] = np.arange(len(rows_arr))
        sign[ix] = 1 if pow(i, (p - 1) // 2, p) == 1 else -1

    def transform(g: np.ndarray):
        ix = tuple((rows_arr @ g % p).T)
        return index[ix], sign[ix]

    return rows_arr, transform


def symbols(q: int, ell: int, level: str):
    if q == 1:
        Q_len = 1

        def tq(g: np.ndarray):
            return np.array([0], dtype=np.int32), np.array([1], dtype=np.int32)

    else:
        Q_rows, tq = projective(q)
        Q_len = len(Q_rows)

    L, tl = projective(ell)
    pairs = [np.where(block @ L.T % ell == 0) for block in np.array_split(L, max(1, len(L) // 256))]
    c = np.concatenate([a[1] for a in pairs])
    r = np.repeat(np.arange(len(L)), ell + 1)
    assert np.all((L[r] * L[c]).sum(axis=1) % ell == 0)
    nf_full = len(r)
    flags = np.full((len(L), len(L)), -1, dtype=np.int32)
    flags[r, c] = np.arange(nf_full)
    assert nf_full == (ell**2 + ell + 1) * (ell + 1)
    nf = {"I": nf_full, "P": len(L), "Q": len(L), "K": 1}[level]
    n = Q_len * nf

    def act(g: np.ndarray, det_expected: int = 1):
        a, b, d = g
        cof = np.array([np.cross(b, d), np.cross(d, a), np.cross(a, b)])
        assert int(np.dot(cof[0], a)) == det_expected
        qr, qs = tq(g)
        if level == "I":
            lf = flags[tl(g)[0][r], tl(cof)[0][c]]
        elif level == "P":
            lf = tl(g)[0]
        elif level == "Q":
            lf = tl(cof)[0]
        elif level == "K":
            lf = np.array([0], dtype=np.int32)
        else:
            raise ValueError(f"Unknown level {level}")
        assert lf.min() >= 0
        return (qr[:, None] * nf + lf).ravel(), np.repeat(qs, nf)

    if n >= 2**30:
        raise ValueError("Outside 32-bit coset range")
    best = np.full(n, n, dtype=np.int32)
    orient = np.zeros_like(best)
    killed = np.zeros(n, dtype=bool)
    I = np.eye(3, dtype=np.int32)
    for perm in permutations(range(3)):
        s = (-1) ** sum(perm[i] > perm[j] for i in range(3) for j in range(i + 1, 3))
        for a, b in product([1, -1], repeat=2):
            h, sgn = act(I[:, perm] * [a, b, s * a * b])
            sgn *= s
            killed |= (h == best) & (orient != sgn)
            better = h < best
            orient[better] = sgn[better]
            best[better] = h[better]
    assert np.all(killed == killed[best])
    ids = np.cumsum((best == np.arange(n)) & ~killed, dtype=np.int32)
    code = np.where(killed, 0, orient * ids[best])

    rel = [code]
    for i, j in [(0, 1), (1, 0)]:
        g = I.copy()
        g[i, j] = 1
        h, sgn = act(g)
        rel.append(-sgn * code[h])
    rel_arr = np.stack(rel, axis=1)
    rel_arr.sort(axis=1)
    rel_arr = np.where((rel_arr[:, 0] + rel_arr[:, 2] < 0)[:, None], -rel_arr[:, ::-1], rel_arr)
    reps = np.flatnonzero((best == np.arange(n)) & ~killed)

    def hecke(Z: np.ndarray, t: int) -> np.ndarray:
        assert t in (2, 3)
        output = np.zeros_like(Z[:-1])
        factor = 1 if q == 1 or pow(t, (q - 1) // 2, q) == 1 else -1
        for line in projective(t)[0]:
            v = np.where(line > 1, -1, line)
            for j in np.flatnonzero(v):
                g = t * I
                g[:, j] = v * v[j]
                h, sgn = act(g, t * t)
                a = code[h[reps]]
                output += (factor * sgn[reps] * np.sign(a))[:, None] * Z[np.abs(a) - 1]
        return output

    hecke.reps = reps  # type: ignore[attr-defined]
    hecke.cosets = int(n)  # type: ignore[attr-defined]
    return int(ids[-1]), np.unique(rel_arr, axis=0), hecke


def sparse_reduce(n: int, triples: np.ndarray, p: int):
    rows: list[dict[int, int]] = []
    cols: list[set[int]] = [set() for _ in range(n)]
    heap: list[tuple[int, int]] = []
    for triple in triples.tolist():
        row: dict[int, int] = {}
        for j in triple:
            if j:
                k = abs(j) - 1
                row[k] = (row.get(k, 0) + (1 if j > 0 else -1)) % p
        row = {k: a for k, a in row.items() if a}
        if not row:
            continue
        i = len(rows)
        rows.append(row)
        for k in row:
            cols[k].add(i)
        heapq.heappush(heap, (len(row), i))

    n_relations = len(rows)
    rank = 0
    history: list[tuple[int, list[tuple[int, int]]]] = []
    active = set(range(n))
    while heap:
        m, i = heapq.heappop(heap)
        row = rows[i]
        if len(row) != m:
            continue
        if m > 20:
            break
        k = min(row, key=lambda j: len(cols[j]))
        inv = pow(row[k], -1, p)
        for j in row:
            cols[j].remove(i)
        for t in list(cols[k]):
            target = rows[t]
            a = target[k] * inv % p
            oldlen = len(target)
            for j, b in row.items():
                v = (target.get(j, 0) - a * b) % p
                if v:
                    if j not in target:
                        cols[j].add(t)
                    target[j] = v
                else:
                    del target[j]
                    cols[j].remove(t)
            if target and len(target) != oldlen:
                heapq.heappush(heap, (len(target), t))
        history.append((k, [(j, (-b * inv) % p) for j, b in row.items() if j != k]))
        rows[i] = {}
        active.remove(k)
        rank += 1
    core = [row for row in rows if row]
    stats = {
        "relations": n_relations,
        "sparse_pivots": rank,
        "remaining_rows": len(core),
        "remaining_cols": len(active),
    }
    return core, sorted(active), history, stats


def dense_kernel(rows: list[dict[int, int]], cols: list[int], p: int) -> np.ndarray:
    from flint import nmod_mat

    if not rows:
        return np.eye(len(cols), dtype=np.int64)
    Random(1616).shuffle(rows)
    names = {j: i for i, j in enumerate(cols)}
    basis = None
    d = len(cols)
    for start in range(0, len(rows), len(cols) + 100):
        chunk = rows[start : start + len(cols) + 100]
        A = nmod_mat(len(chunk), len(cols), p)
        for i, row in enumerate(chunk):
            for j, b in row.items():
                A[i, names[j]] = b
        B = A if basis is None else A * basis
        K, k = B.nullspace()
        if k == 0:
            return np.zeros((len(cols), 0), dtype=np.int64)
        K = nmod_mat(d, k, [K[i, j] for i in range(d) for j in range(k)], p)
        basis = K if basis is None else basis * K
        d = k
    return np.array(basis.tolist(), dtype=np.int64)


def export_pair(reps: np.ndarray, Z: np.ndarray, action: dict[int, Any], dest: Path) -> None:
    from flint import fmpz_mat

    A = action[3]
    J = fmpz_mat(np.eye(A.nrows(), dtype=int).tolist())
    W = A * A - A + 4 * J
    den = lcm(*(int(x.q) for x in W.entries()))
    K, d = fmpz_mat([[int(x * den) for x in row] for row in W.tolist()]).nullspace()
    assert d == 2
    v = fmpz_mat([[K[i, 0]] for i in range(A.nrows())])
    w = A * v
    assert action[2] * v == 3 * v and action[2] * w == 3 * w and A * w == w - 4 * v
    den_w = lcm(*(int(x.q) for x in w.entries()))
    B = fmpz_mat([[v[i, 0] * den_w, int(w[i, 0] * den_w)] for i in range(A.nrows())])
    out = fmpz_mat(Z.tolist()) * B
    div = gcd(*(int(x) for x in out.entries()))
    data = [(int(j), int(out[i, 0]) // div, int(out[i, 1]) // div) for i, j in enumerate(reps)]
    assert max(abs(x) for row in data for x in row[1:]) < 2**32
    with dest.open("wb") as stream, gzip.GzipFile(filename="", fileobj=stream, mode="wb", mtime=0) as f:
        for j, a, b in data:
            f.write(f"{j}\t{a}\t{b}\n".encode("ascii"))


def _restrict_charpoly(A_primary: Any, poly_coeffs: list[int], A_other: Any) -> tuple[int, list[dict[str, Any]]]:
    """Compute dim ker(poly(A_primary)) and exact Z-factored charpoly of A_other restricted to it."""
    from flint import fmpq_mat, fmpz_mat, fmpz_poly

    d = A_primary.nrows()
    I_q = fmpq_mat([[1 if i == j else 0 for j in range(d)] for i in range(d)])
    W = fmpq_mat(d, d)
    P = I_q
    for c in poly_coeffs:
        W = W + c * P
        P = P * A_primary
    den = lcm(*(int(x.q) for x in W.entries()))
    K, dimK = fmpz_mat([[int(x * den) for x in r] for r in W.tolist()]).nullspace()
    if dimK == 0:
        return 0, []
    K_sub = fmpq_mat([[K[i, j] for j in range(dimK)] for i in range(d)])
    OK = A_other * K_sub
    piv_r: list[int] = []
    for r in range(d):
        cand = piv_r + [r]
        if fmpq_mat([[K_sub[i, j] for j in range(dimK)] for i in cand]).rank() == len(cand):
            piv_r = cand
            if len(piv_r) == dimK:
                break
    assert len(piv_r) == dimK
    R = (
        fmpq_mat([[K_sub[i, j] for j in range(dimK)] for i in piv_r]).inv()
        * fmpq_mat([[OK[i, j] for j in range(dimK)] for i in piv_r])
    )
    assert K_sub * R == OK
    cp = R.charpoly()
    assert all(x.q == 1 for x in cp.coeffs())
    fac = fmpz_poly([int(x) for x in cp.coeffs()]).factor()
    assert int(fac[0]) == 1
    # When the restricted characteristic polynomial is a power of a single linear factor
    # (X - c)^dimK, also assert the stronger scalar matrix identity R == c * I directly.
    if len(fac[1]) == 1 and fac[1][0][0].degree() == 1:
        c_scalar = -int(fac[1][0][0].coeffs()[0])
        I_sub = fmpq_mat([[c_scalar if i == j else 0 for j in range(dimK)] for i in range(dimK)])
        assert R == I_sub
    return int(dimK), _format_factors(fac[1])


def certify_level(
    q: int,
    ell: int,
    level: str,
    aux_prime: int = 1000003,
    export_dest: Path | None = None,
    joint_checks: list[tuple[str, int, list[int], int]] | None = None,
    verbose: bool = False,
) -> dict[str, Any]:
    _require_assertions()
    from flint import fmpz, fmpz_mat, fmpz_poly, nmod_mat

    if aux_prime >= 10**7 or q == ell:
        raise ValueError("Invalid parameters")
    primes_to_check = (aux_prime, ell) if q == 1 else (aux_prime, q, ell)
    if not all(v > 3 and fmpz(v).is_prime() for v in primes_to_check):
        raise ValueError("Use primes > 3 with q distinct from ell")

    t0 = time.monotonic()
    n, rel, hecke = symbols(q, ell, level)
    rows, cols, history, stats = sparse_reduce(n, rel, aux_prime)
    B = dense_kernel(rows, cols, aux_prime)
    d = int(B.shape[1])

    result: dict[str, Any] = {
        "q": q,
        "ell": ell,
        "level": level,
        "aux_prime": aux_prime,
        "cosets": int(hecke.cosets),
        "symbols": n,
        "relations": stats["relations"],
        "sparse_pivots": stats["sparse_pivots"],
        "remaining_rows": stats["remaining_rows"],
        "remaining_cols": stats["remaining_cols"],
        "h3_dim": d,
    }

    if d == 0:
        if verbose:
            print(f"q={q} ell={ell} {level}: H^3=0 ({time.monotonic()-t0:.2f}s)", flush=True)
        return result

    assert d <= 128 and aux_prime < 10**7 and 128 * aux_prime * 10**8 < 2**63
    X = np.zeros((n + 1, d), dtype=np.int64)
    X[cols] = B
    for k, pairs in reversed(history):
        for j, c in pairs:
            X[k] += c * X[j]
        X[k] %= aux_prime

    idx = np.abs(rel) - 1
    sgn = np.sign(rel)

    def residual(Z: np.ndarray) -> np.ndarray:
        return (Z[idx] * sgn[:, :, None]).sum(axis=1)

    assert not np.any(residual(X) % aux_prime)

    piv: list[int] = []
    rng = np.random.default_rng(16)
    kernel = np.eye(d, dtype=np.int64)
    for i in rng.permutation(n):
        i_int = int(i)
        v = (X[i_int] @ kernel) % aux_prime
        if not np.any(v):
            continue
        piv.append(i_int)
        if len(piv) == d:
            break
        j = int(np.flatnonzero(v)[0])
        v = v * pow(int(v[j]), -1, aux_prime) % aux_prime
        kernel = np.delete((kernel - kernel[:, j, None] * v) % aux_prime, j, axis=1)
    assert len(piv) == d
    inv = nmod_mat(X[piv].tolist(), aux_prime).inv()
    X = (X @ np.array(inv.tolist(), dtype=np.int64)) % aux_prime

    sample = X[rng.integers(0, n, size=(2 * d + 10, 24))].sum(axis=1) % aux_prime
    Z = None
    for _ in range(6):
        size = d + len(sample)
        M = np.eye(size, dtype=np.int64) * aux_prime
        M[:d, :d] = X[piv].T
        M[:d, d:] = sample.T
        V = fmpz_mat(M.tolist()).lll().tolist()[:d]
        D = np.array(V, dtype=np.int64)[:, :d]
        assert all(abs(int(v)) < 10**8 for v in D.flat)
        Z = (X @ D.T + aux_prime // 2) % aux_prime - aux_prime // 2
        bad = np.any(residual(Z), axis=0)
        if not np.any(bad):
            break
        where = np.argmax(np.abs(Z[:, bad]), axis=0)
        sample = np.vstack([sample, X[np.unique(where)]])

    assert Z is not None and not np.any(residual(Z)), "Integral reconstruction failed"
    assert fmpz_mat(Z[piv].tolist()).rank() == d
    result["max_basis_coeff"] = int(np.abs(Z).max())

    action: dict[int, Any] = {}
    for t in (2, 3):
        Y = hecke(Z, t)
        A = fmpz_mat(Z[piv].tolist()).inv() * fmpz_mat(Y[piv].tolist())
        den = lcm(*(int(x.q) for x in A.entries()))
        C = np.array([int(x * den) for x in A.entries()], dtype=object).reshape((d, d))
        for i in range(0, n, 2048):
            part = slice(i, min(n, i + 2048))
            assert fmpz_mat(Z[part].tolist()) * fmpz_mat(C.tolist()) == fmpz_mat(Y[part].tolist()) * den
        action[t] = A
        poly = A.charpoly()
        assert all(x.q == 1 for x in poly.coeffs())
        fac = fmpz_poly([int(x) for x in poly.coeffs()]).factor()
        assert int(fac[0]) == 1
        result[f"T{t}_factors"] = _format_factors(fac[1])

    assert action[2] * action[3] == action[3] * action[2]
    both = (action[2] + action[3]).charpoly()
    assert all(x.q == 1 for x in both.coeffs())
    fac_both = fmpz_poly([int(x) for x in both.coeffs()]).factor()
    assert int(fac_both[0]) == 1
    result["T2_plus_T3_factors"] = _format_factors(fac_both[1])

    if joint_checks:
        joint_out: dict[str, Any] = {}
        for label, prim_t, coeffs, other_t in joint_checks:
            dimK, fac_r = _restrict_charpoly(action[prim_t], coeffs, action[other_t])
            joint_out[label] = {"dim": dimK, f"T{other_t}_restricted_factors": fac_r}
        result["joint_kernels"] = joint_out

    if export_dest is not None:
        assert (q, ell, level) == (1, 127, "I")
        export_pair(hecke.reps, Z[:-1], action, export_dest)

    if verbose:
        print(
            f"q={q} ell={ell} {level} (p_aux={aux_prime}): H^3={d}, "
            f"max_coeff={result['max_basis_coeff']} ({time.monotonic()-t0:.2f}s)",
            flush=True,
        )
    return result


def verify_direct_mixed_hecke(q: int = 11, ell: int = 13, verbose: bool = False) -> dict[str, Any]:
    """Independently verify twisted mixed-level Hecke formula (including eta(t) = -1)
    by applying direct Gamma-preserving lower-triangular representatives alpha_k to
    random SL_3(Z) frames and comparing against hecke(Z, t) on C_eta^v.
    """
    _require_assertions()
    from flint import fmpz_mat, nmod_mat
    from verify_eigenpair127 import det3, subdivide_balanced

    p_aux = 1000003
    n, rel, hecke = symbols(q, ell, "I")
    rows, cols, history, _ = sparse_reduce(n, rel, p_aux)
    B = dense_kernel(rows, cols, p_aux)
    d = int(B.shape[1])
    assert d > 0
    X = np.zeros((n + 1, d), dtype=np.int64)
    X[cols] = B
    for k, pairs in reversed(history):
        for j, c in pairs:
            X[k] += c * X[j]
        X[k] %= p_aux
    idx, sgn = np.abs(rel) - 1, np.sign(rel)
    piv: list[int] = []
    rng = np.random.default_rng(16)
    kernel = np.eye(d, dtype=np.int64)
    for i in rng.permutation(n):
        v = (X[int(i)] @ kernel) % p_aux
        if not np.any(v):
            continue
        piv.append(int(i))
        if len(piv) == d:
            break
        j = int(np.flatnonzero(v)[0])
        v = v * pow(int(v[j]), -1, p_aux) % p_aux
        kernel = np.delete((kernel - kernel[:, j, None] * v) % p_aux, j, axis=1)
    inv = nmod_mat(X[piv].tolist(), p_aux).inv()
    X = (X @ np.array(inv.tolist(), dtype=np.int64)) % p_aux
    sample = X[rng.integers(0, n, size=(2 * d + 10, 24))].sum(axis=1) % p_aux
    Z = None
    reconstructed = False
    for _ in range(6):
        M = np.eye(d + len(sample), dtype=np.int64) * p_aux
        M[:d, :d] = X[piv].T
        M[:d, d:] = sample.T
        D_lll = np.array(fmpz_mat(M.tolist()).lll().tolist()[:d], dtype=np.int64)[:, :d]
        Z = (X @ D_lll.T + p_aux // 2) % p_aux - p_aux // 2
        bad = np.any((Z[idx] * sgn[:, :, None]).sum(axis=1), axis=0)
        if not np.any(bad):
            reconstructed = True
            break
        sample = np.vstack([sample, X[np.unique(np.argmax(np.abs(Z[:, bad]), axis=0))]])
    assert Z is not None and reconstructed
    assert not np.any((Z[idx] * sgn[:, :, None]).sum(axis=1))
    assert fmpz_mat(Z[piv].tolist()).rank() == d

    Q_rows, _ = projective(q)
    L_rows, _ = projective(ell)
    pairs_l = [np.where(blk @ L_rows.T % ell == 0) for blk in np.array_split(L_rows, max(1, len(L_rows) // 256))]
    c_arr = np.concatenate([a[1] for a in pairs_l])
    r_arr = np.repeat(np.arange(len(L_rows)), ell + 1)
    flag_map = np.full((len(L_rows), len(L_rows)), -1, dtype=np.int32)
    flag_map[r_arr, c_arr] = np.arange(len(r_arr))
    nf = len(r_arr)

    q_idx = np.full((q, q, q), -1, dtype=np.int32)
    q_sgn = np.zeros_like(q_idx)
    for i in range(1, q):
        ix = tuple((Q_rows * i % q).T)
        q_idx[ix] = np.arange(len(Q_rows))
        q_sgn[ix] = 1 if pow(i, (q - 1) // 2, q) == 1 else -1
    l_idx = np.full((ell, ell, ell), -1, dtype=np.int32)
    for i in range(1, ell):
        l_idx[tuple((L_rows * i % ell).T)] = np.arange(len(L_rows))

    N_cos = len(Q_rows) * nf
    full_vals = np.zeros((N_cos, d), dtype=np.int64)
    full_vals[hecke.reps] = Z[:-1]
    I3 = np.eye(3, dtype=np.int64)
    Q_all = np.repeat(Q_rows, nf, axis=0)
    R_all = np.tile(L_rows[r_arr], (len(Q_rows), 1))
    C_all = np.tile(L_rows[c_arr], (len(Q_rows), 1))
    for perm in permutations(range(3)):
        s_perm = (-1) ** sum(perm[i] > perm[j] for i in range(3) for j in range(i + 1, 3))
        for u_s, v_s in product([1, -1], repeat=2):
            g = I3[:, perm] * [u_s, v_s, s_perm * u_s * v_s]
            a_r, b_r, c_r = g
            cof = np.array([np.cross(b_r, c_r), np.cross(c_r, a_r), np.cross(a_r, b_r)], dtype=np.int64)
            qi = q_idx[tuple((Q_all[hecke.reps] @ g % q).T)]
            qs = q_sgn[tuple((Q_all[hecke.reps] @ g % q).T)]
            li = l_idx[tuple((R_all[hecke.reps] @ g % ell).T)]
            ci = l_idx[tuple((C_all[hecke.reps] @ cof % ell).T)]
            full_vals[qi * nf + flag_map[li, ci]] = (s_perm * qs)[:, None] * Z[:-1]

    def eval_F(M_mat: np.ndarray) -> np.ndarray:
        assert det3(M_mat) == 1
        a_r, b_r, c_r = M_mat
        cof = np.array([np.cross(b_r, c_r), np.cross(c_r, a_r), np.cross(a_r, b_r)], dtype=np.int64)
        rq = tuple(int(x) % q for x in M_mat[0])
        qi, qs = int(q_idx[rq]), int(q_sgn[rq])
        rl = tuple(int(x) % ell for x in M_mat[0])
        cl = tuple(int(x) % ell for x in cof[2])
        lf = int(flag_map[int(l_idx[rl]), int(l_idx[cl])])
        assert lf >= 0
        return qs * full_vals[qi * nf + lf]

    tested_counts: dict[str, int] = {}
    eta_vals: dict[str, int] = {}
    for t in (2, 3):
        Y_t = hecke(Z, t)
        A_t = fmpz_mat(Z[piv].tolist()).inv() * fmpz_mat(Y_t[piv].tolist())
        den_t = lcm(*(int(x.q) for x in A_t.entries()))
        C_t = np.array([int(x * den_t) for x in A_t.entries()], dtype=np.int64).reshape((d, d))
        alphas = []
        for j in range(3):
            for tail in product(range(t), repeat=2 - j):
                D_rep = I3.copy()
                D_rep[j, j] = t
                D_rep[j + 1 :, j] = tail
                eta_a = 1 if pow(int(D_rep[0, 0]), (q - 1) // 2, q) == 1 else -1
                alphas.append((eta_a, D_rep))
        assert len(alphas) == t * t + t + 1
        cnt = 0
        for _ in range(25):
            g0 = I3.copy()
            for _ in range(8):
                i_r, j_r = rng.choice(3, size=2, replace=False)
                g0[i_r] += int(rng.choice([-2, -1, 1, 2])) * g0[j_r]
            val0 = eval_F(g0)
            if not np.any(val0):
                continue
            direct_sum = np.zeros(d, dtype=np.int64)
            for eta_a, alpha in alphas:
                for H_leaf in subdivide_balanced(alpha @ g0):
                    direct_sum += eta_a * eval_F(H_leaf)
            assert np.array_equal(direct_sum * den_t, val0 @ C_t)
            cnt += 1
        assert cnt >= 10
        tested_counts[f"T_{t}_1"] = cnt
        eta_vals[f"eta_{t}"] = 1 if pow(t, (q - 1) // 2, q) == 1 else -1

    if verbose:
        print(
            f"Verified direct Gamma-preserving mixed-level Hecke at ({q},{ell}): "
            f"eta(2)={eta_vals['eta_2']} ({tested_counts['T_2_1']} frames), "
            f"eta(3)={eta_vals['eta_3']} ({tested_counts['T_3_1']} frames).",
            flush=True,
        )
    return {"q": q, "ell": ell, "eta_values": eta_vals, "frames_verified": tested_counts}


def main() -> None:
    q, ell = map(int, sys.argv[1:3])
    aux_prime = int(sys.argv[3]) if len(sys.argv) > 3 else 1000003
    levels = sys.argv[4] if len(sys.argv) > 4 else "KPQI"
    for lvl in levels:
        res = certify_level(q, ell, lvl, aux_prime=aux_prime, verbose=True)
        if res["h3_dim"] > 0:
            print(f"  T2:    {res['T2_factors']}")
            print(f"  T3:    {res['T3_factors']}")
            print(f"  T2+T3: {res['T2_plus_T3_factors']}")


if __name__ == "__main__":
    main()
