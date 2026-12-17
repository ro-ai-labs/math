#!/usr/bin/env python3
"""
Paper 18 — Exact Finite Certificate Builder & CPU/GPU Witness Exporter.

Combines:
  1. Independent 8,178-dim mod-3 + M=5 lifting-obstruction CPU certificate,
  2. Small-cutoff exact Smith exponents (M in {2, 3, 4}, composed and streamed),
  3. Three-coordinate degree-1 boundary certificate J mod 9 (boosting M=12 precision to 9),
  4. Full M=12 certificate checks (residuals, 1,719 bdy4 orbits, level-105 regularization SNF,
     inter-cutoff M=8,9,10,12 differences), and
  5. Exact 10x10 GPU Schur-complement SNF & unimodular witness matrices U_tr, V_tr mod 729.

No files in Papers 00-17 are modified; deterministic outputs go strictly to Paper 18's results/.
"""
import argparse
import ctypes
import hashlib
import itertools
import json
import math
import os
import pickle
import sys
from collections import defaultdict

import flint
import numpy as np


EXPECTED_PREP_SHA256 = "26cf6ab64886c0d3885f87a31a9b57377a9b41124e06b5dee6ef35d36024e2d1"
EXPECTED_PREP_FP = "3c4bf64b432eb8a3661ae8cd607976c93d11d60b767e0609799f1a37ecb8ca6d"
EXPECTED_PHI_M12_SHA256 = "de49f3bb623cad8da9f47711dcc66b9171a5d9d61250ea20b2c596bba31134ef"
EXPECTED_CACHE_SHA256 = {
    "sl4_p3_112_prep_v1.pkl": EXPECTED_PREP_SHA256,
    "sl4_p3_112_exact_rational_seed.pkl": "017abe0329adba036cc55b59dfa7ba2684fa2d54540f6d668d783a2b09a9b4e6",
    "w4_engine_data_v2.pkl": "09d1227781baa88338cdc2ef46ddbd0662a67f24724263e9a2d491263c572c44",
    "w4_ryshkov_morse.pkl": "8b61418dedd806d7c7a190c0dedef4339ca9528aa19757509fcfeb0e47d5b138",
    "Phi_sl4_112_p3_v1_M8.pkl": "0a9e08f0c59b9cc04b11d23c7711442b70e3811fec31b5f76020f0d886edd375",
    "Phi_sl4_112_p3_v1_M9.pkl": "ed9b4b4d26f4579a3a379d58abfee034c8399e0914c9a8355eb909f5ba1435f4",
    "Phi_sl4_112_p3_v1_M10.pkl": "c571c34b691433490d3f467a57730e2cfaafdb4d71f35c08d89571507524712a",
    "Phi_sl4_112_p3_v1_M12.pkl": "bbf952b674ed6c225dd785150dc3cef75aeb11c7400c0147cc0cf025a0da6281",
}
MOD = 3 ** 24


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def verify_cache_file_sha256(path):
    base = os.path.basename(path)
    require(base in EXPECTED_CACHE_SHA256, f"No expected SHA-256 entry for {base}")
    require(os.path.exists(path), f"Missing required cache file {path}")
    got = sha256_file(path)
    require(
        got == EXPECTED_CACHE_SHA256[base],
        f"SHA-256 mismatch for {base}: got {got}, expected {EXPECTED_CACHE_SHA256[base]}",
    )


def resolve_cache_paths(cache_dir, p17_dir, lib_path=None):
    """Support both nested (<dir>/cache/sl4_p3_112_prep_v1.pkl) and flat (<dir>/sl4_p3_112_prep_v1.pkl) unpacks."""
    flat_prep = os.path.join(cache_dir, "sl4_p3_112_prep_v1.pkl")
    nested_prep = os.path.join(cache_dir, "cache", "sl4_p3_112_prep_v1.pkl")
    if os.path.exists(flat_prep):
        cache_sub = cache_dir
        prep_path = flat_prep
    elif os.path.exists(nested_prep):
        cache_sub = os.path.join(cache_dir, "cache")
        prep_path = nested_prep
    else:
        raise FileNotFoundError(
            f"Could not find sl4_p3_112_prep_v1.pkl in {cache_dir} or {os.path.join(cache_dir, 'cache')}"
        )

    if lib_path is not None:
        resolved_lib = lib_path
    else:
        candidates = [
            os.path.join(cache_dir, "lib", "libsl4_fast_mod3k.so"),
            os.path.join(cache_dir, "libsl4_fast_mod3k.so"),
            os.path.join(p17_dir, "src", "libsl4_fast_mod3k.so"),
        ]
        resolved_lib = next((c for c in candidates if os.path.exists(c)), candidates[0])
    require(
        os.path.exists(resolved_lib),
        f"Missing libsl4_fast_mod3k.so (checked {resolved_lib}; build with Paper 17 src/sl4_fast_mod3k.c or pass --lib-path)",
    )
    return cache_sub, prep_path, resolved_lib


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def v3_int(x):
    x = int(x)
    if x == 0:
        return 999
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    return v


def v3_arr(arr, cap=24):
    a = np.asarray(arr)
    for i in range(cap):
        if np.any(a % (3 ** (i + 1))):
            return i
    return cap


def deg_profile(arr, deg, M_deg, cap=24):
    return [v3_arr(arr[:, deg == d], cap=cap) for d in range(M_deg)]


class CPUOperatorContext:
    """Thin ctypes wrapper around libsl4_fast_mod3k.so for arbitrary cutoff M."""

    def __init__(self, prep, lib_path):
        self.p = prep
        self.n = int(prep["n_orb3"])
        self.n_slots = int(prep["n_slots"])
        self.cpu = ctypes.CDLL(lib_path)
        self.cp = lambda a: a.ctypes.data_as(ctypes.c_void_p)
        self._csr_keys = (
            "slot_oid_ptr slot_oids slot_outer_m16 slot_gr_r0 slot_gr_r1 "
            "slot_orb_scale tau_ptr tau_delta_m16 tau_gt_rows tau_wt tau_oit "
            "tau_cmod u_lut_idx u_lut_lam"
        ).split()
        self.setup(2)

    def setup(self, M_deg):
        self.M = M_deg
        self.tri = [
            (i, j, d - i - j)
            for d in range(M_deg)
            for i in range(d + 1)
            for j in range(d - i + 1)
        ]
        self.D = len(self.tri)
        self.pgrid = np.full((M_deg, M_deg, M_deg), -1, dtype=np.int32)
        for k, x in enumerate(self.tri):
            self.pgrid[x] = k
        self.deg = np.array([sum(x) for x in self.tri], dtype=np.int32)
        self.pi, self.pj, self.pk = (
            np.array(col, dtype=np.int32) for col in zip(*self.tri)
        )
        self.args = [
            self.n,
            self.n_slots,
            self.M,
            self.D,
            self.cp(self.pi),
            self.cp(self.pj),
            self.cp(self.pk),
            self.cp(self.pgrid),
            *[self.cp(self.p[k]) for k in self._csr_keys],
        ]

    def build_deg1_mod3(self):
        self.setup(2)
        N = self.n * 3
        require(N == 8178, f"Expected deg-1 dimension 8178, got {N}")
        st = np.zeros((16800, 4, 4), dtype=np.uint64)
        self.cpu.build_A_3d_batch_mod3k(
            16800, self.cp(self.p["st_mats16"]), *self.args[2:8], self.cp(st)
        )
        mask = self.p["st_sgn"] == -1
        st[mask] = (MOD - st[mask]) % MOD
        low = np.zeros((N, N), dtype=np.uint64)
        cols = np.array([1, 2, 3], dtype=np.int32)
        rc = self.cpu.build_subblock_U3_mod3k(
            *self.args[:4],
            3,
            self.cp(cols),
            ctypes.c_uint64(3),
            *self.args[4:],
            self.cp(self.p["st_col_oid"]),
            self.cp(st),
            self.cp(low),
        )
        require(rc == 0, f"build_subblock_U3_mod3k returned {rc}")
        require(not (low % 3).any(), "3*(I - U_deg1) not divisible by 3")
        return (low // 3 % 3).astype(np.int32)

    def apply_stream_residual(self, X):
        """Returns 3 * (I - U_streamed) * X mod 3^24."""
        X_c = np.ascontiguousarray(X, dtype=np.uint64)
        W = np.zeros((16800, self.D), dtype=np.uint64)
        self.cpu.apply_vec_batch_mod3k(
            16800,
            self.cp(self.p["st_mats16"]),
            self.cp(self.p["st_col_oid"]),
            *self.args[2:8],
            self.cp(X_c),
            self.cp(W),
        )
        ix = self.p["st_sgn"] == -1
        W[ix] = (MOD - W[ix]) % MOD
        out = np.zeros_like(X_c)
        rc = self.cpu.apply_streamed_U3_mod3k(*self.args, self.cp(W), self.cp(out))
        require(rc == 0, f"apply_streamed_U3_mod3k returned {rc}")
        return (MOD + 3 * X_c - out) % MOD

    def apply_composed_residual(self, X, oids):
        """Returns 3 * (I - U_composed) * X on selected orbits mod 3^24."""
        X_c = np.ascontiguousarray(X, dtype=np.uint64)
        oid = np.array(oids, dtype=np.int32)
        out = np.zeros((len(oid), self.D), dtype=np.uint64)
        rc = self.cpu.apply_composed_U3_orbits_mod3k(
            len(oid),
            self.cp(oid),
            self.n,
            self.n_slots,
            16800,
            *self.args[2:],
            self.cp(self.p["st_col_oid"]),
            self.cp(self.p["st_sgn"]),
            self.cp(self.p["st_mats16"]),
            self.cp(X_c),
            self.cp(out),
        )
        require(rc == 0, f"apply_composed_U3_orbits_mod3k returned {rc}")
        return (MOD + 3 * X_c[oid] - out) % MOD

    def apply_A_div3(self, X, mod_out):
        """For positive-degree X (col 0 zero), compute (I - U_streamed) * X mod mod_out."""
        require(not X[:, 0].any(), "Nonzero degree-0 mass in apply_A_div3")
        R = self.apply_stream_residual(np.ascontiguousarray(X % mod_out, dtype=np.uint64))
        require(not (R % 3).any(), "Positive-degree residual not divisible by 3")
        return ((R // 3) % mod_out).astype(np.int64)


# Bitplane F_3 Gaussian elimination over augmented [Y | I_N]
def _f3_add(x, y):
    a, b = x
    c, d = y
    u = a | b
    v = c | d
    return ((a & ~v) | (c & ~u) | (b & d), (b & ~v) | (d & ~u) | (a & c))


def _f3_neg(x):
    return (x[1], x[0])


def eliminate_f3_bitplanes(Y):
    N = Y.shape[0]
    require(Y.shape == (N, N), f"Expected square matrix, got {Y.shape}")
    R = [
        (int.from_bytes(a, "little") | (1 << (i + N)), int.from_bytes(b, "little"))
        for i, (a, b) in enumerate(
            zip(
                np.packbits(Y == 1, axis=1, bitorder="little"),
                np.packbits(Y == 2, axis=1, bitorder="little"),
            )
        )
    ]
    piv = []
    k = 0
    while k < N:
        first = len(piv)
        c0 = k
        while k < min(c0 + 5, N):
            bit = 1 << k
            for h in range(len(piv), N):
                x = R[h]
                for i in range(first, len(piv)):
                    q = 1 << piv[i]
                    if x[0] & q:
                        x = _f3_add(x, _f3_neg(R[i]))
                    elif x[1] & q:
                        x = _f3_add(x, R[i])
                if (x[0] | x[1]) & bit:
                    break
            else:
                k += 1
                continue
            if x[1] & bit:
                x = _f3_neg(x)
            R[h] = R[len(piv)]
            R[len(piv)] = x
            for i in range(first, len(piv)):
                a, b = R[i]
                if a & bit:
                    R[i] = _f3_add(R[i], _f3_neg(x))
                if b & bit:
                    R[i] = _f3_add(R[i], x)
            piv.append(k)
            k += 1
        tab = {0: (0, 0)}
        for i in range(first, len(piv)):
            h = piv[i] - c0
            for z, y in list(tab.items()):
                tab[z + (1 << h)] = _f3_add(y, _f3_neg(R[i]))
                tab[z + (32 << h)] = _f3_add(y, R[i])
        mask = sum(1 << (a - c0) for a in piv[first:])
        for i in range(len(piv), N):
            a, b = R[i]
            key = ((a >> c0) & mask) + (((b >> c0) & mask) << 5)
            if key:
                R[i] = _f3_add((a, b), tab[key])

    free = sorted(set(range(N)) - set(piv))

    def unpack(x):
        return np.unpackbits(
            np.frombuffer(x.to_bytes((2 * N + 7) // 8, "little"), dtype=np.uint8),
            bitorder="little",
            count=2 * N,
        ).astype(np.int32)

    E = np.array([unpack(a) - unpack(b) for a, b in R], dtype=np.int32)
    H = (E[len(piv):, N:] % 3).copy()
    require(
        len(piv) == N - 3 and free == [8161, 8176, 8177],
        f"Unexpected F3 rank or free columns: rank={len(piv)}, free={free}",
    )
    require(not E[len(piv):, :N].any() and not (H @ Y % 3).any(), "Invalid F3 cokernel elimination")

    def solve(b, z=(0, 0, 0)):
        w = E[:, N:] @ b % 3
        x = np.zeros(N, dtype=np.int32)
        x[free] = z
        require(not w[len(piv):].any(), "Inconsistent linear system in F3 solve")
        for i in reversed(range(len(piv))):
            x[piv[i]] = (w[i] - E[i, :N] @ x) % 3
        require(not ((Y @ x - b) % 3).any(), "F3 solve residual nonzero")
        return x

    return free, H, solve


def eval_bdy_deg1_mod9(g, x_low9):
    """Exact mod-9 action of chart D3^{-1} g D3 on degree-1 (z3, z2, z1) moments from degrees 1..2."""
    a = pow(int(g[0][0]), -1, 9)
    ga = np.array(g, dtype=object)
    b = np.array([int(t) * 3 * a % 9 for t in ga[0, :0:-1]], dtype=int)
    L_mat = np.array(ga[:0:-1, :0:-1] * a % 9, dtype=int) - np.outer(
        np.array(ga[:0:-1, 0] // 3 * a % 9, dtype=int), b
    )
    return (
        L_mat @ (
            x_low9[:3]
            - np.array([b @ x_low9[[3, 4, 6]], b @ x_low9[[4, 5, 7]], b @ x_low9[[6, 7, 8]]])
        )
    ) % 9


def compute_bdy_J_from_vectors(bdy4_terms, x_deg12_vecs_mod9):
    """Evaluate 3 degree-1 boundary rows [(0,z3), (0,z1), (1,z1)] mod 9 on stacked vectors [n_orb, 9, 3]."""
    U = np.stack([x[:, 1:10] % 9 for x in x_deg12_vecs_mod9], axis=-1)
    B9 = np.array(
        [sum(c * eval_bdy_deg1_mod9(g, U[oid]) for c, g, oid in f) % 9 for f in bdy4_terms],
        dtype=int,
    ).reshape(-1, len(x_deg12_vecs_mod9))
    J = B9[[0, 2, 5]].copy()
    require(not (J[:, 1] % 3).any(), "Middle column of boundary J not divisible by 3")
    J_red = J.copy()
    J_red[:, 1] //= 3
    J_red %= 3
    require(int(flint.nmod_mat(J_red.tolist(), 3).det()) != 0, "J_reduced_mod3 singular")
    return J, J_red


def small_cutoff_smith_table(ctx, H, solve):
    """Verify successive F_3 lifting obstruction valuations for M in {2, 3, 4}."""
    results = {}
    for size in (2, 3, 4):
        for streamed in (True, False):
            ctx.setup(size if streamed else 5)
            l_dim = math.comb(size + 2, 3)

            def A_op(x):
                require(not x[:, 0].any() and not x[:, l_dim:].any(), "Support mismatch in A_op")
                r = ctx.apply_A_div3(x, 729)
                r[:, l_dim:] = 0
                return r

            basis = []
            for j in range(3):
                x = np.zeros((ctx.n, ctx.D), dtype=np.int64)
                x[:, 1:4] = solve(
                    np.zeros(ctx.n * 3, dtype=np.int32), np.eye(3, dtype=np.int32)[j]
                ).reshape(ctx.n, 3)
                r = A_op(x)
                x[:, 4:] = (x[:, 4:] - r[:, 4:]) % 729
                r = A_op(x)
                require(not (r % 3).any(), "A_op initial mod-3 check failed")
                basis.append((x, r))

            done = []
            for k in range(1, 5 if streamed else 4):
                rest = []
                for x, r in basis:
                    require(not (r % (3 ** k)).any(), "Residual divisibility check failed")
                    z = (H @ (r[:, 1:4].reshape(-1) // (3 ** k))) % 3
                    for co in itertools.product(range(3), repeat=len(done)):
                        if not ((z - sum(a * q[0] for a, q in zip(co, done))) % 3).any():
                            for a, (_, kk, y, s) in zip(co, done):
                                x = (x - a * (3 ** (k - kk)) * y) % 729
                                r = (r - a * (3 ** (k - kk)) * s) % 729
                            b = (-(r[:, 1:4] // (3 ** k)).reshape(-1) % 3).astype(np.int32)
                            x[:, 1:4] = (x[:, 1:4] + (3 ** k) * solve(b).reshape(ctx.n, 3)) % 729
                            r = A_op(x)
                            x[:, 4:] = (x[:, 4:] - r[:, 4:]) % 729
                            r = A_op(x)
                            require(not (r % (3 ** (k + 1))).any(), "Lifted step residual check failed")
                            rest.append((x, r))
                            break
                    else:
                        done.append((z, k, x, r))
                basis = rest
                if not basis:
                    break
            exps = [int(y[1]) for y in done]
            expected = {
                (2, False): [1, 1, 1],
                (2, True): [1, 1, 2],
                (3, False): [1, 2, 2],
                (3, True): [1, 2, 3],
                (4, False): [1, 2, 3],
                (4, True): [1, 2, 3],
            }[(size, streamed)]
            require(not basis and exps == expected, f"Mismatch at ({size}, {streamed}): {exps}")
            results[f"M{size}_{'streamed' if streamed else 'composed'}"] = exps
    return results


def verify_m12_certificate(ctx, P_m12):
    ctx.setup(12)
    P_c = np.ascontiguousarray(P_m12, dtype=np.uint64)
    require(P_c.shape == (ctx.n, ctx.D), f"Unexpected Phi_M12 shape: {P_c.shape}")
    moment_v = deg_profile(P_c, ctx.deg, 12, cap=24)
    require(moment_v == [4] + [3] * 11, f"Unexpected Phi_M12 moment valuations: {moment_v}")
    require(
        not ((P_c[:, 0] + MOD - (81 * ctx.p["Phi0_full"]) % MOD) % MOD).any(),
        "Phi_M12 deg-0 mass mismatch vs 81*Phi0_full",
    )

    res_stream = deg_profile(ctx.apply_stream_residual(P_c), ctx.deg, 12, cap=24)
    require(res_stream == [24] + [22] * 11, f"Unexpected streamed residual: {res_stream}")
    res_comp_1379 = deg_profile(ctx.apply_composed_residual(P_c, [1379]), ctx.deg, 12, cap=24)
    require(res_comp_1379 == [24] + [15] * 11, f"Unexpected orbit-1379 composed residual: {res_comp_1379}")

    def conj_mat(g):
        a = np.array(g, dtype=object)
        a[1:, 0] //= 3
        a[0, 1:] *= 3
        return a % MOD

    tt = ctx.p["bdy4_terms"]
    co, G_list, I_list = zip(*[x for f in tt for x in f])
    mats = np.ascontiguousarray(list(map(conj_mat, G_list)), dtype=np.uint64)
    src = np.ascontiguousarray(I_list, dtype=np.int32)
    R_out = np.zeros((len(mats), ctx.D), dtype=np.uint64)
    ctx.cpu.apply_vec_batch_mod3k(
        len(mats), ctx.cp(mats), ctx.cp(src), *ctx.args[2:8], ctx.cp(P_c), ctx.cp(R_out)
    )
    offsets = np.cumsum([0] + [len(f) for f in tt])[:-1]
    AA = np.add.reduceat(
        R_out.astype(np.int64) * np.array(co, dtype=np.int64)[:, None],
        offsets,
        axis=0,
    ) % MOD
    bdy_scaled = deg_profile(AA, ctx.deg, 12, cap=24)
    require(
        bdy_scaled == [24, 14, 13, 12, 12, 11, 10, 9, 8, 7, 5, 4],
        f"Unexpected bdy4 scaled profile: {bdy_scaled}",
    )
    bdy_unscaled = [v - 4 for v in bdy_scaled]
    j_vals = [int(AA[0, 1]), int(AA[0, 3]), int(AA[1, 3])]
    j_v3_scaled = [min(v3_int(x), 24) for x in j_vals]
    require(min(j_v3_scaled) >= 14, f"Unexpected J-selected scaled boundary v3: {j_v3_scaled}")
    return {
        "moment_v3_scaled": moment_v,
        "streamed_res_v3_scaled": res_stream,
        "orbit1379_composed_res_v3_scaled": res_comp_1379,
        "bdy4_v3_scaled": bdy_scaled,
        "bdy4_v3_unscaled": bdy_unscaled,
        "J_selected_bdy_v3_scaled": j_v3_scaled,
        "J_selected_bdy_v3_unscaled": [v - 4 for v in j_v3_scaled],
    }


def compute_level105_regularization_snf(prep, p17_src_dir, cache_sub):
    """Independently compute level-105 D2_N SNF, exact trace solvability, period mod 3^24, and w_0^* defect."""
    w4_engine = os.path.join(cache_sub, "w4_engine_data_v2.pkl")
    w4_morse = os.path.join(cache_sub, "w4_ryshkov_morse.pkl")
    seed_pkl = os.path.join(cache_sub, "sl4_p3_112_exact_rational_seed.pkl")
    verify_cache_file_sha256(w4_engine)
    verify_cache_file_sha256(w4_morse)
    verify_cache_file_sha256(seed_pkl)

    old_env = os.environ.get("SL4_CACHE_DIR")
    os.environ["SL4_CACHE_DIR"] = cache_sub
    if p17_src_dir not in sys.path:
        sys.path.insert(0, p17_src_dir)
    import sl4_u3_spectrum_112 as sp3
    import sl4_w4_engine as w4

    w4.build_or_load_engine_data()
    h_u_map, _ = sp3.build_crt_cosets_112_p3()
    u_list = prep["u_list"]
    u_idx = prep["u_idx"]
    unique_mats = {G for i in range(len(w4.ORBITS[3])) for _, G, _, _, _ in w4.BDY[(3, i)]}
    u_act = {}
    for M in unique_mats:
        ur = []
        for ui in range(105):
            h0 = h_u_map[u_list[ui]]
            _, s0 = sp3.coset_112_2(h0)
            u2, s2 = sp3.coset_112_2(w4.mat_mul(h0, M))
            ur.append((u_idx[u2], s0 * s2))
        u_act[M] = ur
    if old_env is None:
        os.environ.pop("SL4_CACHE_DIR", None)
    else:
        os.environ["SL4_CACHE_DIR"] = old_env

    n2_N, bm2_N, _ = prep["bN"][2]
    n3_N, _, reps3_N = prep["bN"][3]
    D2_N = flint.fmpz_mat(n3_N, n2_N)
    for r, (ui, i) in enumerate(reps3_N):
        acc = defaultdict(int)
        for j, G, sgn, _, _ in w4.BDY[(3, i)]:
            nu, cs = u_act[G][ui]
            ent = bm2_N.get((nu, j))
            if ent is not None:
                col, cm = ent
                acc[col] += sgn * cs * cm
        for c, v in acc.items():
            if v:
                D2_N[r, c] = int(v)
    snf_nz = [int(x) for x in D2_N.snf().entries() if int(x) > 0]
    require(snf_nz == [1] * 40 + [4, 48], f"Unexpected D2_N SNF: {snf_nz}")

    # Recompute M0_N = Tr_3''(Phi_0^*) directly from Phi0_full and verify w0_star defect directly
    lam_h_u = [sp3.coset_112_2(h_u_map[u_list[ui]])[1] for ui in range(105)]
    Phi0_full = prep["Phi0_full"]
    M0_N_recomp = []
    for ui, j in reps3_N:
        lhu = lam_h_u[ui]
        acc = 0
        for wi in range(40):
            oid, _, ori_s, eps_tr = prep["map_G3"][(ui, wi, j)]
            acc = (acc + lhu * ori_s * eps_tr * int(Phi0_full[oid])) % MOD
        M0_N_recomp.append(acc)
    require(M0_N_recomp == [int(x) for x in prep["M0_N"]], "Recomputed M0_N mismatch vs prep['M0_N']")

    w0_star = [int(x) for x in prep["w0_star"]]
    min_v3_wdef_direct = min(
        v3_int((sum(int(D2_N[r, c]) * w0_star[c] for c in range(n2_N)) - M0_N_recomp[r]) % MOD)
        for r in range(n3_N)
    )
    require(min_v3_wdef_direct == 23, f"Unexpected direct w0_star defect: {min_v3_wdef_direct}")
    require(min_v3_wdef_direct == int(prep["min_v3_wdef"]), "w0_star defect mismatch vs prep['min_v3_wdef']")

    # Exact rational seed trace & rank consistency: rank([D2_N | Tr_num_Q]) == 42
    with open(seed_pkl, "rb") as f:
        seed_data = pickle.load(f)
    den_Q = int(seed_data["den_Q"])
    require(math.gcd(den_Q, 3) == 1, "Exact rational seed denominator divisible by 3")
    num_Q_full = [0] * int(prep["n_orb3"])
    for k, oid in enumerate(prep["alive3"]):
        num_Q_full[int(oid)] = int(seed_data["num_Q_alive"][k])
    inv_den = pow(den_Q, -1, MOD)
    require(
        all((num_Q_full[i] * inv_den) % MOD == int(Phi0_full[i]) for i in range(int(prep["n_orb3"]))),
        "Exact rational seed disagrees with Phi0_full mod 3^24",
    )
    tr_num_Q = []
    for ui, j in reps3_N:
        lhu = lam_h_u[ui]
        acc = 0
        for wi in range(40):
            oid, _, ori_s, eps_tr = prep["map_G3"][(ui, wi, j)]
            acc += lhu * ori_s * eps_tr * num_Q_full[oid]
        tr_num_Q.append(acc)
    require(
        [(x * inv_den) % MOD for x in tr_num_Q] == M0_N_recomp,
        "Exact rational trace disagrees with M0_N mod 3^24",
    )
    D2_aug = flint.fmpz_mat(n3_N, n2_N + 1)
    for r in range(n3_N):
        for c in range(n2_N):
            D2_aug[r, c] = D2_N[r, c]
        D2_aug[r, n2_N] = int(tr_num_Q[r])
    aug_rank = int(D2_aug.rank())
    require(aug_rank == len(snf_nz), f"Exact trace outside Q-image of D2_N: rank {aug_rank} != {len(snf_nz)}")

    omega_num = int(seed_data["omega_Q_num"])
    omega_den = int(seed_data["omega_Q_den"])
    require(math.gcd(omega_den, 3) == 1, "Exact rational period denominator divisible by 3")
    omega_recomp = (omega_num * pow(omega_den, -1, MOD)) % MOD
    require(
        omega_recomp == int(seed_data["omega_mod3_24"]),
        "Recomputed omega_mod3_24 disagrees with stored seed field",
    )
    require(omega_recomp == 269510577936, f"Unexpected recomputed omega_mod3_24: {omega_recomp}")

    return {
        "shape": [n3_N, n2_N],
        "snf_rank": len(snf_nz),
        "snf_gt1": [int(x) for x in snf_nz if x > 1],
        "min_v3_wdef_direct": min_v3_wdef_direct,
        "min_v3_wdef_stored": int(prep["min_v3_wdef"]),
        "augmented_exact_trace_rank": aug_rank,
        "seed_den_coprime_to_3": True,
        "omega_mod3_24": omega_recomp,
    }


def compute_inter_cutoff_diffs(cache_sub, P_m12=None):
    phis = {}
    for M in (8, 9, 10, 12):
        fpath = os.path.join(cache_sub, f"Phi_sl4_112_p3_v1_M{M}.pkl")
        verify_cache_file_sha256(fpath)
        with open(fpath, "rb") as f:
            phis[M] = pickle.load(f)
    if P_m12 is not None:
        require(
            np.array_equal(phis[12]["Phi"], P_m12),
            "Cached M=12 array differs from authenticated Phi_M12_cert.npz",
        )
    diffs = {}
    for M1, M2 in ((8, 9), (9, 10), (10, 12)):
        p1, p2 = phis[M1], phis[M2]
        require(p1["sh_tot"] == 4 and p2["sh_tot"] == 4, f"Unexpected sh_tot in cutoffs {M1}, {M2}")
        idx2 = {t: r for r, t in enumerate(p2["triples"])}
        degs1 = np.array([sum(t) for t in p1["triples"]], dtype=np.int32)
        cols2 = [idx2[t] for t in p1["triples"]]
        diff_sc = ((p2["Phi"][:, cols2].astype(object) - p1["Phi"].astype(object)) % MOD).astype(np.uint64)
        diffs[f"M{M1}_to_M{M2}_unscaled"] = [
            v3_arr(diff_sc[:, degs1 == dd], cap=24) - 4 for dd in range(M1)
        ]
    return diffs


def smith_with_transforms_mod3k(M_in, mod_exp=6):
    """Exact unimodular SNF over Z/3^mod_exp Z: U_tr * M_in * V_tr == diag(3^e_i) mod 3^mod_exp."""
    mod_k = 3 ** mod_exp
    K = len(M_in)
    M = [[int(x) % mod_k for x in row] for row in M_in]
    U = [[1 if i == j else 0 for j in range(K)] for i in range(K)]
    V = [[1 if i == j else 0 for j in range(K)] for i in range(K)]
    divs = []
    for k in range(K):
        best_v = mod_exp + 1
        bi = bj = -1
        for i in range(k, K):
            for j in range(k, K):
                x = M[i][j] % mod_k
                if x != 0:
                    v = v3_int(x)
                    if v < best_v:
                        best_v = v
                        bi, bj = i, j
        if best_v >= mod_exp:
            divs.extend([mod_exp] * (K - k))
            break
        if bi != k:
            M[k], M[bi] = M[bi], M[k]
            U[k], U[bi] = U[bi], U[k]
        if bj != k:
            for r in range(K):
                M[r][k], M[r][bj] = M[r][bj], M[r][k]
                V[r][k], V[r][bj] = V[r][bj], V[r][k]
        pv = 3 ** best_v
        unit = (M[k][k] // pv) % mod_k
        inv_u = pow(unit, -1, mod_k)
        for r in range(K):
            M[r][k] = (M[r][k] * inv_u) % mod_k
            V[r][k] = (V[r][k] * inv_u) % mod_k
        divs.append(best_v)
        for j in range(k + 1, K):
            if M[k][j] % mod_k != 0:
                fac = (M[k][j] // pv) % mod_k
                for r in range(K):
                    M[r][j] = (M[r][j] - fac * M[r][k]) % mod_k
                    V[r][j] = (V[r][j] - fac * V[r][k]) % mod_k
        for i in range(k + 1, K):
            if M[i][k] % mod_k != 0:
                fac = (M[i][k] // pv) % mod_k
                for c in range(K):
                    M[i][c] = (M[i][c] - fac * M[k][c]) % mod_k
                    U[i][c] = (U[i][c] - fac * U[k][c]) % mod_k
    return (
        divs,
        np.array(U, dtype=np.int64),
        np.array(V, dtype=np.int64),
        np.array(M, dtype=np.int64),
    )


def compute_gpu_schur_certificate(schur_npz_path):
    if not os.path.exists(schur_npz_path):
        raise FileNotFoundError(f"Missing GPU Schur snapshot: {schur_npz_path}")
    d = np.load(schur_npz_path)
    U22 = d["U22"]
    S_deg3 = ((U22.astype(object) - d["E22_deg3"].astype(object)) % MOD).astype(np.uint64)
    S_no_cross = ((U22.astype(object) - d["E22_full"].astype(object)) % MOD).astype(np.uint64)
    S_full = d["S_full"]
    require(
        np.array_equal(
            S_full % MOD,
            (S_no_cross.astype(object) - d["E21_X12"].astype(object)) % MOD,
        ),
        "Snapshot identity S_full == U22 - E22_full - E21_X12 (mod 3^24) failed",
    )

    snf_info = {}
    for name, mat in (("U22", U22), ("S_deg3", S_deg3), ("S_no_cross", S_no_cross), ("S_full", S_full)):
        M_z = flint.fmpz_mat([[int(x) % (3 ** 12) for x in row] for row in mat])
        S = M_z.snf()
        vals = [v3_int(int(S[i, i])) if int(S[i, i]) != 0 else 12 for i in range(10)]
        u10 = (int(S[9, 9]) // (3 ** vals[9])) % 27
        snf_info[name] = {"snf_v3": vals, "unit10_mod27": u10}

    S_full_729 = (S_full.astype(object) % 729).astype(np.int64)
    divs, U_tr, V_tr, D_chk = smith_with_transforms_mod3k(S_full_729, mod_exp=6)
    diag_exp = np.diag([1] * 7 + [3, 9, 27]).astype(np.int64)
    require(divs == [0] * 7 + [1, 2, 3], f"Unexpected mod-729 SNF divs: {divs}")
    require(np.array_equal((U_tr @ S_full_729 @ V_tr) % 729, diag_exp), "U_tr * S_full * V_tr != diag mod 729")
    require(np.array_equal(D_chk % 729, diag_exp), "D_chk != diag mod 729")
    det_u = int(flint.nmod_mat((U_tr % 3).tolist(), 3).det())
    det_v = int(flint.nmod_mat((V_tr % 3).tolist(), 3).det())
    require(det_u != 0 and det_v != 0, "U_tr or V_tr not unimodular mod 3")
    U_tr_inv_mod3 = np.array(
        [[int(x) for x in row] for row in flint.nmod_mat((U_tr % 3).tolist(), 3).inv().tolist()],
        dtype=np.int64,
    )
    V_tr_inv_mod3 = np.array(
        [[int(x) for x in row] for row in flint.nmod_mat((V_tr % 3).tolist(), 3).inv().tolist()],
        dtype=np.int64,
    )
    require(np.array_equal(((U_tr % 3) @ U_tr_inv_mod3) % 3, np.eye(10, dtype=np.int64)), "U_tr inverse check failed")
    require(np.array_equal(((V_tr % 3) @ V_tr_inv_mod3) % 3, np.eye(10, dtype=np.int64)), "V_tr inverse check failed")

    meta = {
        "schur_npz_sha256": sha256_file(schur_npz_path),
        "snf_mod_3_12": snf_info,
        "S_full_mod729_snf_v3": divs,
        "U_tr_det_mod3": det_u,
        "V_tr_det_mod3": det_v,
        "S_full_mod729": S_full_729.tolist(),
        "U_tr_mod729": U_tr.tolist(),
        "V_tr_mod729": V_tr.tolist(),
        "U_tr_inv_mod3": U_tr_inv_mod3.tolist(),
        "V_tr_inv_mod3": V_tr_inv_mod3.tolist(),
    }
    arrays = {
        "S_full_mod729": S_full_729.astype(np.uint16),
        "U_tr_mod729": U_tr.astype(np.uint16),
        "V_tr_mod729": V_tr.astype(np.uint16),
        "U_tr_inv_mod3": U_tr_inv_mod3.astype(np.uint8),
        "V_tr_inv_mod3": V_tr_inv_mod3.astype(np.uint8),
    }
    return meta, arrays


def main():
    p18_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    default_p17 = os.path.join(
        os.path.dirname(p18_root), "17-sl4-overconvergent-quartic-class-fields"
    )
    ap = argparse.ArgumentParser()
    ap.add_argument("--cache-dir", default="/tmp/p17_cold_v3")
    ap.add_argument("--lib-path", default=None)
    ap.add_argument("--p17-dir", default=default_p17)
    ap.add_argument("--schur-npz", default="/tmp/p17_schur_diag.npz")
    ap.add_argument("--out-dir", default=os.path.join(p18_root, "results"))
    args = ap.parse_args()

    cache_sub, prep_path, lib_path = resolve_cache_paths(
        args.cache_dir, args.p17_dir, args.lib_path
    )
    phi12_path = os.path.join(args.p17_dir, "results", "Phi_M12_cert.npz")

    require(sha256_file(prep_path) == EXPECTED_PREP_SHA256, "prep_v1 sha256 mismatch")
    require(sha256_file(phi12_path) == EXPECTED_PHI_M12_SHA256, "Phi_M12_cert sha256 mismatch")

    with open(prep_path, "rb") as f:
        prep = pickle.load(f)
    require(prep["prep_v1_fp"] == EXPECTED_PREP_FP, "prep_v1_fp mismatch")
    P_m12 = np.load(phi12_path)["Phi"]

    ctx = CPUOperatorContext(prep, lib_path)
    Y = ctx.build_deg1_mod3()
    free_cols, H, solve = eliminate_f3_bitplanes(Y)

    # M = 5 lifting of 3 independent kernel vectors modulo 81
    ctx.setup(5)
    coords = np.array([[1, 7, 7], [0, 5, 0], [0, 5, 5]], dtype=np.int32)
    require(int(flint.nmod_mat(coords.tolist(), 3).det()) != 0, "coords matrix singular mod 3")
    z_cols = []
    xs_M5 = []
    res_vals = []
    for j in range(3):
        x = np.zeros((ctx.n, ctx.D), dtype=np.int64)
        r = x.copy()
        for k in range(j + 1):
            y = solve(
                (-(r[:, 1:4] // (3 ** k)).reshape(-1) % 3).astype(np.int32),
                coords[:, j] // (3 ** k) % 3,
            )
            x[:, 1:4] = (x[:, 1:4] + (3 ** k) * y.reshape(ctx.n, 3)) % 81
            r = ctx.apply_A_div3(x, 81)
            x[:, 4:] = (x[:, 4:] - r[:, 4:]) % 81
            r = ctx.apply_A_div3(x, 81)
            require(not (r % (3 ** (k + 1))).any(), "Step divisibility failed in M=5 lift")
        require(v3_arr(r) == j + 1, f"Unexpected residual valuation for x_{j+1}")
        res_vals.append(j + 1)
        z = (H @ (r[:, 1:4].reshape(-1) // (3 ** (j + 1)))) % 3
        z_cols.append([int(t) for t in z])
        xs_M5.append(x % 81)
    # Column j of Zs is H(r_{j+1}) mod 3: [[0,0,2],[0,1,0],[1,0,0]]
    Zs = np.array(z_cols, dtype=np.int32).T.tolist()
    require(int(flint.nmod_mat(Zs, 3).det()) != 0, "Obstruction matrix Zs singular mod 3")

    J_mod9, J_red = compute_bdy_J_from_vectors(prep["bdy4_terms"], xs_M5)
    small_cutoffs = small_cutoff_smith_table(ctx, H, solve)
    m12_cert = verify_m12_certificate(ctx, P_m12)
    reg_snf = compute_level105_regularization_snf(
        prep, os.path.join(args.p17_dir, "src"), cache_sub
    )
    inter_diffs = compute_inter_cutoff_diffs(cache_sub, P_m12=P_m12)
    schur_meta, schur_arrays = compute_gpu_schur_certificate(args.schur_npz)

    os.makedirs(args.out_dir, exist_ok=True)
    cert_json = {
        "inputs": {
            "prep_v1_sha256": EXPECTED_PREP_SHA256,
            "prep_v1_fp": EXPECTED_PREP_FP,
            "phi_M12_cert_sha256": EXPECTED_PHI_M12_SHA256,
        },
        "cpu_deg1_mod3": {
            "dimension": 8178,
            "rank_F3": 8175,
            "free_columns": free_cols,
        },
        "cpu_M5_lift": {
            "coords": coords.tolist(),
            "residual_valuations": res_vals,
            "obstruction_Zs_mod3": Zs,
            "obstruction_det_mod3": int(flint.nmod_mat(Zs, 3).det()),
        },
        "boundary_J_certificate": {
            "rows_description": ["orbit_0_z3", "orbit_0_z1", "orbit_1_z1"],
            "J_mod9": J_mod9.tolist(),
            "J_reduced_mod3": J_red.tolist(),
            "J_reduced_det_mod3": int(flint.nmod_mat(J_red.tolist(), 3).det()),
        },
        "small_cutoff_smith_exponents": small_cutoffs,
        "M12_certificate": m12_cert,
        "level105_regularization": reg_snf,
        "inter_cutoff_unscaled_diffs": inter_diffs,
        "gpu_schur_certificate": schur_meta,
    }

    json_path = os.path.join(args.out_dir, "paper18_certificates.json")
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(cert_json, f, indent=2, sort_keys=True)
        f.write("\n")

    npz_path = os.path.join(args.out_dir, "paper18_cpu_witness.npz")
    npz_payload = {
        "H": H.astype(np.uint8),
        "xs_M5": np.stack(xs_M5, axis=0).astype(np.uint8),
        "free_cols": np.array(free_cols, dtype=np.int32),
        "coords": coords.astype(np.int32),
        "Zs": np.array(Zs, dtype=np.int32),
        "J_mod9": J_mod9.astype(np.int32),
    }
    npz_payload.update(schur_arrays)
    np.savez_compressed(npz_path, **npz_payload)
    print(f"Wrote {json_path} and {npz_path}")


if __name__ == "__main__":
    main()
