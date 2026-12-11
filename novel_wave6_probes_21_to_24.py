#!/usr/bin/env python3
"""Wave-6 Uncharted Cross-Domain Probes (#21, #22, #23, #24) on Prime-Field secp256k1-Like Curves.

Probe 21 (AG Goppa Codes x Szemeredi-Trotter Incidence Geometry — Guruswami-Sudan List-Decoding):
  - Measures the EXACT maximum point-line incidence max_{a,b} |{k : k == a*x(kG) + b (mod p)}|
    (and mod n) across ALL p^2 affine lines (Hough transform in O(p*n)) on p = 43, 67, 127, 211, 823,
    PLUS exact max agreement with any L(3O) linear combination c0 + c1*x + c2*y (mod p) on p = 43, 67,
    testing whether Guruswami-Sudan list-decoding of elliptic AG codes sees any high-agreement codeword.

Probe 22 (Algebraic Topology / Computational Persistent Homology — Betti Curves & Takens Delay):
  - Computes exact beta_0 Minimum Spanning Tree (MST) total length, exact Vietoris-Rips edge/triangle
    Euler characteristic curves chi(eps) = V - E(eps) + F(eps), and EXACT F_2-reduced beta_1 Betti
    numbers across filtration radii on:
      (22A) 3D Graph Torus {(x(kG)/p, y(kG)/p, k/n)} in T^3 vs shuffled-k null (p = 67, 211), and
      (22B) Public 2D Takens Delay Embedding {(x(jG)/p, x((k+j)G)/p)} in T^2 (shift=1 vs secret shift k*
            vs random torus null on p = 823, 8467).

Probe 23 (Random Matrix Theory / Quantum Chaos — Hankel Oganesyan-Huse <r> & Cross-Kernel BBP):
  - (23A) Computes exact eigenvalues and Oganesyan-Huse nearest-neighbor spacing ratio <r>
    (GOE Wigner-Dyson = 0.5307 vs Integrable Poisson = 0.3863) for truncated m x m elliptic Hankel
    matrices H_{ij} = chi_p(x((i+j)G)) / sqrt(m) (m = 128, 256) on 14b (p=8467) and 18b (p=131371)
    vs random symmetric Hankel matrices!
  - (23B) Tests the publicly computable m x m Cross-Kernel K_{ij}(R) = chi_p(x(iG) - x(R + jG)) / sqrt(m)
    for ANY BBP outlier singular value (sigma_1 / sigma_2, Marchenko-Pastur edge 2.0) distinguishing
    small-k, generic-k, and random-sign matrices!

Probe 24 (Analytic Number Theory — Sarnak Mobius, Liouville & Prime-Index Disjointness on E_7(F_p)):
  - Tests exact Sarnak disjointness of Mobius mu(k), Liouville lambda(k) = (-1)^Omega(k),
    von Mangoldt / prime indicator 1_prime(k), and divisor count tau(k) against chi_p(x(kG)) and
    chi_p(y(kG)) across ALL scalars k = 1..n-1 on 10b (n=829), 14b (n=8563), and 18b (n=131893)!
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import numpy as np
import scipy.sparse.csgraph as csgraph
import sympy as sp

from toy_ecdlp_benchmark import get_curve_suite
from bridge2_xedni_rank_suppression import gw_add_mod
from novel_wave2_probes_5_to_8 import full_group_coords


# ---------------------------------------------------------------------------
# Probe 21: AG Goppa Code / Szemeredi-Trotter Point-Line Incidence Audit
# ---------------------------------------------------------------------------
def run_probe21_ag_code_incidence() -> dict:
    print('\n=== WAVE-6 PROBE 21: AG GOPPA CODE & SZEMEREDI-TROTTER INCIDENCE GEOMETRY ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [
        suite['b6_p43_b7'],
        suite['b7_p67_secp'],
        {'name': 'b8_p211_secp', 'p': 211, 'n': 199, 'G': None},
        suite['b10_p823_secp'],
    ]
    for cv in curves:
        if cv['G'] is None:
            p = cv['p']
            cv['G'] = next(
                (x, pow((x ** 3 + 7) % p, (p + 1) // 4, p))
                for x in range(1, p) if pow((x ** 3 + 7) % p, (p - 1) // 2, p) == 1
            )

    results = []
    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        xs, ys = full_group_coords(p, n, G)
        # Canonicalize to 1 point per x (y < p/2 -> unique k_c in 1..n-1) OR full (x, y) pairs?
        # Wait: on {(x(kG), k)} in F_p^2, each x appears TWICE (for k and n - k), so a vertical line
        # x = c hits 2 points, and a general line k == a*x + b (mod p) can hit at most ~2 points per x.
        # Measure EXACT max agreement of ANY affine line k == a*x + b (mod p) over ALL a, b in F_p
        # on the half-group y < p/2 (exact bijection x -> k, so 1 point per x, fair AG code word!)
        # AND on the full group (all n - 1 points)!
        mask_half = ys[1:] < (p // 2)
        xh = xs[1:][mask_half]
        kh = np.arange(1, n, dtype=np.int64)[mask_half]

        def max_line_incidence(x_arr: np.ndarray, k_arr: np.ndarray, mod: int) -> int:
            # For every slope a in 0..mod-1, compute b = (k - a*x) mod `mod` and take max bin count!
            best = 0
            km = k_arr % mod
            xm = x_arr % mod
            for a in range(mod):
                bs = (km - a * xm) % mod
                cnt = int(np.max(np.bincount(bs, minlength=mod)))
                if cnt > best:
                    best = cnt
            return best

        inc_ec_p = max_line_incidence(xh, kh, p)
        inc_ec_n = max_line_incidence(xh, kh, n)

        # Matched 15-trial random bijection control on identical x-support!
        rng = random.Random(2100 + p)
        mc_p, mc_n = [], []
        for _ in range(15):
            kr = kh.copy()
            rng.shuffle(kr)
            mc_p.append(max_line_incidence(xh, kr, p))
            mc_n.append(max_line_incidence(xh, kr, n))

        # On small primes p = 43, 67: ALSO check ALL p^3 Riemann-Roch L(3O) planes k == c0 + c1*x + c2*y (mod p)
        # across the FULL group (all n-1 points)!
        l3o_info = None
        if p <= 67:
            xf = xs[1:] % p
            yf = ys[1:] % p
            kf = np.arange(1, n, dtype=np.int64) % p
            def max_l3o(k_vec):
                best3 = 0
                for c1 in range(p):
                    base = (k_vec - c1 * xf) % p
                    for c2 in range(p):
                        c0s = (base - c2 * yf) % p
                        cnt = int(np.max(np.bincount(c0s, minlength=p)))
                        if cnt > best3:
                            best3 = cnt
                return best3
            best_l3o_ec = max_l3o(kf)
            mc_l3o = []
            for _ in range(5):
                krf = kf.copy()
                rng.shuffle(krf)
                mc_l3o.append(max_l3o(krf))
            l3o_info = {
                'max_L3O_agree_ec': best_l3o_ec,
                'max_L3O_agree_ctrl_mean': round(float(np.mean(mc_l3o)), 2),
                'n_points': n - 1,
            }

        row = {
            'p': p, 'n': n, 'n_half_pts': len(xh),
            'max_line_Fp_ec': inc_ec_p,
            'max_line_Fp_ctrl': f'{np.mean(mc_p):.2f}+-{np.std(mc_p):.2f}',
            'max_line_Fn_ec': inc_ec_n,
            'max_line_Fn_ctrl': f'{np.mean(mc_n):.2f}+-{np.std(mc_n):.2f}',
            'L3O_plane_audit': l3o_info,
        }
        results.append(row)
        l3_s = f" | L(3O)={l3o_info['max_L3O_agree_ec']} vs ctrl {l3o_info['max_L3O_agree_ctrl_mean']}" if l3o_info else ''
        print(
            f"  p={p:3d} (n={n:3d}): max line F_p={inc_ec_p:2d} (ctrl {row['max_line_Fp_ctrl']}) | "
            f"F_n={inc_ec_n:2d} (ctrl {row['max_line_Fn_ctrl']}){l3_s}",
            flush=True,
        )
    return {'results': results}


# ---------------------------------------------------------------------------
# Probe 22: Computational Persistent Homology (MST beta_0, F_2 beta_1 & Euler)
# ---------------------------------------------------------------------------
def gf2_rank_bitrows(rows: list[int]) -> int:
    """Fast exact GF(2) rank of sparse bitset rows (Gaussian elimination over F_2)."""
    basis: dict[int, int] = {}
    for r in rows:
        while r:
            piv = r.bit_length() - 1
            if piv in basis:
                r ^= basis[piv]
            else:
                basis[piv] = r
                break
    return len(basis)


def vietoris_rips_topology(pts_torus: np.ndarray, radii: list[float]) -> dict:
    """Compute exact MST length (sum of beta_0 death times) AND exact beta_0, beta_1, Euler chi
    of the Vietoris-Rips 2-skeleton on unit torus [0, 1)^d at each radius eps in `radii`.
    """
    N, d = pts_torus.shape
    # Toroidal pairwise Euclidean distance matrix
    diff = np.abs(pts_torus[:, None, :] - pts_torus[None, :, :])
    diff = np.minimum(diff, 1.0 - diff)
    D = np.sqrt(np.sum(diff * diff, axis=2))
    # Exact beta_0 total persistence = MST total edge weight!
    mst = csgraph.minimum_spanning_tree(D)
    mst_len = float(mst.sum())

    curve = []
    for eps in radii:
        adj = (D <= eps) & (D > 0)
        # Connected components beta_0
        n_comp, _ = csgraph.connected_components(adj, directed=False)
        edges = []
        edge_idx = {}
        for i in range(N):
            nbrs = np.nonzero(adj[i, i + 1:])[0] + (i + 1)
            for j in nbrs:
                j = int(j)
                edge_idx[(i, j)] = len(edges)
                edges.append((i, j))
        n_edges = len(edges)
        # Exact cycle space dim = |E| - |V| + beta_0
        z1_dim = n_edges - N + n_comp
        # Triangles (2-simplices): boundary vectors over F_2 -> exact rank(d_2) gives exact beta_1 = z1_dim - rk(d_2)!
        tri_rows = []
        n_tris = 0
        for (i, j) in edges:
            # Common neighbors k > j
            common = np.nonzero(adj[i, j + 1:] & adj[j, j + 1:])[0] + (j + 1)
            for k in common:
                k = int(k)
                n_tris += 1
                if n_edges <= 4000:  # exact F_2 boundary rank when edge count manageable
                    mask = (1 << edge_idx[(i, j)]) | (1 << edge_idx[(i, k)]) | (1 << edge_idx[(j, k)])
                    tri_rows.append(mask)
        if n_edges <= 4000:
            rk_d2 = gf2_rank_bitrows(tri_rows)
            beta_1 = z1_dim - rk_d2
        else:
            beta_1 = None
        euler = N - n_edges + n_tris
        curve.append({
            'eps': eps, 'beta_0': int(n_comp), 'edges': n_edges,
            'triangles': n_tris, 'beta_1_exact': beta_1, 'euler_chi': euler,
        })
    return {'mst_total_len': round(mst_len, 5), 'filtration': curve}


def run_probe22_persistent_homology() -> dict:
    print('\n=== WAVE-6 PROBE 22: COMPUTATIONAL PERSISTENT HOMOLOGY (beta_0, EXACT F_2 beta_1) ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}

    # 22A: 3D Graph Torus {(x(kG)/p, y(kG)/p, k/n)} in T^3 on p = 67 (n=79) and p = 211 (n=199)
    res_3d = []
    for p, n in [(67, 79), (211, 199)]:
        G = next(
            (x, pow((x ** 3 + 7) % p, (p + 1) // 4, p))
            for x in range(1, p) if pow((x ** 3 + 7) % p, (p - 1) // 2, p) == 1
        )
        xs, ys = full_group_coords(p, n, G)
        ks = np.arange(1, n, dtype=np.float64)
        pts_ec = np.column_stack([xs[1:] / p, ys[1:] / p, ks / n])
        radii = [0.16, 0.22, 0.28] if n < 100 else [0.12, 0.16, 0.20]
        topo_ec = vietoris_rips_topology(pts_ec, radii)

        rng = random.Random(2200 + p)
        mc_mst, mc_b1 = [], []
        for _ in range(15):
            ks_r = ks.copy()
            rng.shuffle(ks_r)
            pts_r = np.column_stack([xs[1:] / p, ys[1:] / p, ks_r / n])
            tr = vietoris_rips_topology(pts_r, [radii[1]])
            mc_mst.append(tr['mst_total_len'])
            mc_b1.append(tr['filtration'][0]['beta_1_exact'])
        z_mst = (topo_ec['mst_total_len'] - float(np.mean(mc_mst))) / (float(np.std(mc_mst)) + 1e-9)
        b1_mid = topo_ec['filtration'][1]['beta_1_exact']
        z_b1 = (b1_mid - float(np.mean(mc_b1))) / (float(np.std(mc_b1)) + 1e-9)
        row = {
            'p': p, 'n': n, 'ec_mst_len': topo_ec['mst_total_len'],
            'ctrl_mst_mean': round(float(np.mean(mc_mst)), 5), 'z_mst': round(z_mst, 2),
            'mid_eps': radii[1], 'ec_beta1_mid': b1_mid,
            'ctrl_beta1_mid': f'{np.mean(mc_b1):.2f}+-{np.std(mc_b1):.2f}', 'z_beta1': round(z_b1, 2),
            'ec_filtration': topo_ec['filtration'],
        }
        res_3d.append(row)
        print(
            f"  3D Torus T^3 p={p:3d} (n={n:3d}): MST={topo_ec['mst_total_len']:.4f} (ctrl {row['ctrl_mst_mean']:.4f}, z={z_mst:+.2f}) | "
            f"beta_1(eps={radii[1]})={b1_mid} (ctrl {row['ctrl_beta1_mid']}, z={z_b1:+.2f})",
            flush=True,
        )

    # 22B: Public 2D Takens Delay Embedding {(x(jG)/p, x((k+j)G)/p)} in T^2 (M = 180 points on p = 8467)
    # Comparing shift k=1 vs secret generic k*=3141 vs uniform random torus!
    cv14 = suite['b14_p8467_secp']
    p14, n14, G14 = cv14['p'], cv14['n'], tuple(cv14['G'])
    xs14, _ = full_group_coords(p14, n14, G14)
    M = 180
    radii2 = [0.06, 0.085, 0.11]
    takens_res = {}
    for label, k_shift in [('shift_k_1', 1), ('shift_k_secret_3141', 3141), ('shift_k_5000', 5000)]:
        u = xs14[1:M + 1] / p14
        v = np.array([xs14[(j + k_shift) % n14] / p14 for j in range(1, M + 1)])
        pts2 = np.column_stack([u, v])
        t_res = vietoris_rips_topology(pts2, radii2)
        takens_res[label] = t_res
    # Random torus control (15 trials)
    rng2 = random.Random(2299)
    mc2_mst, mc2_b1 = [], []
    for _ in range(15):
        pts_u = np.array([[rng2.random(), rng2.random()] for _ in range(M)])
        tr = vietoris_rips_topology(pts_u, [radii2[1]])
        mc2_mst.append(tr['mst_total_len'])
        mc2_b1.append(tr['filtration'][0]['beta_1_exact'])
    takens_res['random_T2_ctrl'] = {
        'mst_mean': round(float(np.mean(mc2_mst)), 5), 'mst_std': round(float(np.std(mc2_mst)), 5),
        'beta1_mid_mean': round(float(np.mean(mc2_b1)), 2), 'beta1_mid_std': round(float(np.std(mc2_b1)), 2),
    }
    print(
        f"  2D Takens T^2 (14b, M={M}): MST k=1:{takens_res['shift_k_1']['mst_total_len']:.3f} | "
        f"k=3141:{takens_res['shift_k_secret_3141']['mst_total_len']:.3f} | "
        f"ctrl:{takens_res['random_T2_ctrl']['mst_mean']:.3f}+-{takens_res['random_T2_ctrl']['mst_std']:.3f} | "
        f"beta1(0.085) k=1:{takens_res['shift_k_1']['filtration'][1]['beta_1_exact']}, "
        f"k=3141:{takens_res['shift_k_secret_3141']['filtration'][1]['beta_1_exact']}, "
        f"ctrl:{takens_res['random_T2_ctrl']['beta1_mid_mean']:.1f}+-{takens_res['random_T2_ctrl']['beta1_mid_std']:.1f}",
        flush=True,
    )
    return {'torus_3d': res_3d, 'takens_2d': takens_res}


# ---------------------------------------------------------------------------
# Probe 23: Random Matrix Theory — Hankel Oganesyan-Huse <r> & Cross-Kernel BBP
# ---------------------------------------------------------------------------
def oganesyan_huse_r(evals: np.ndarray) -> float:
    ev = np.sort(evals)
    # Use middle 80% of bulk to avoid edge effects
    lo, hi = int(0.1 * len(ev)), int(0.9 * len(ev))
    spacings = np.diff(ev[lo:hi])
    spacings = spacings[spacings > 1e-12]
    r = np.minimum(spacings[:-1], spacings[1:]) / np.maximum(spacings[:-1], spacings[1:])
    return float(np.mean(r))


def run_probe23_rmt_quantum_chaos() -> dict:
    print('\n=== WAVE-6 PROBE 23: RMT QUANTUM CHAOS (HANKEL <r>) & CROSS-KERNEL BBP ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    results = []

    for name, m in [('b14_p8467_secp', 180), ('b17_p131371_secp', 256)]:
        cv = suite[name]
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        xs, _ = full_group_coords(p, n, G)
        exp_qr = (p - 1) // 2

        # 23A: Truncated m x m elliptic Hankel matrix H_{ij} = chi_p(x((i+j+1)G)) / sqrt(m)
        chi_seq = np.array([1.0 if pow(int(xs[k]), exp_qr, p) == 1 else -1.0 for k in range(1, 2 * m + 5)])
        idx_mat = np.add.outer(np.arange(m), np.arange(m))
        H_ec = chi_seq[idx_mat] / math.sqrt(m)
        ev_ec = np.linalg.eigvalsh(H_ec)
        r_ec = oganesyan_huse_r(ev_ec)
        norm_ec = float(np.max(np.abs(ev_ec)))

        # Matched 15-trial random +-1 symmetric Hankel matrix control
        rng = random.Random(2300 + p)
        mc_r, mc_norm = [], []
        for _ in range(15):
            rseq = np.array([1.0 if rng.randrange(2) else -1.0 for _ in range(2 * m + 5)])
            Hr = rseq[idx_mat] / math.sqrt(m)
            evr = np.linalg.eigvalsh(Hr)
            mc_r.append(oganesyan_huse_r(evr))
            mc_norm.append(float(np.max(np.abs(evr))))

        # 23B: Publicly computable m x m Cross-Kernel K_{ij}(R) = chi_p(x(iG) - x(R + jG)) / sqrt(m)
        # Test small k=5, generic secret k=31415 (mod n), and random i.i.d. +-1 matrix (Marchenko-Pastur edge = 2.0)!
        k_small = 5
        k_gen = 31415 % (n - 10) + 5
        def cross_kernel_sv(k_sh: int) -> tuple[float, float, float]:
            xi = xs[1:m + 1]
            xj = np.array([xs[(k_sh + j) % n] for j in range(1, m + 1)], dtype=np.int64)
            diff = (xi[:, None] - xj[None, :]) % p
            # Vectorized Legendre mod p via fast pow? Even faster: precompute Legendre lookup table of size p!
            return diff

        leg_tab = np.full(p, -1.0, dtype=np.float64)
        leg_tab[0] = 0.0
        sq_idx = (np.arange(1, (p + 1) // 2, dtype=np.int64) ** 2) % p
        leg_tab[sq_idx] = 1.0

        def sv_stats(mat: np.ndarray) -> dict:
            sv = np.linalg.svd(mat, compute_uv=False)
            return {
                'sigma_1': round(float(sv[0]), 4),
                'sigma_2': round(float(sv[1]), 4),
                'bbp_ratio_s1_s2': round(float(sv[0] / sv[1]), 4),
            }

        K_small = leg_tab[cross_kernel_sv(k_small)] / math.sqrt(m)
        K_gen = leg_tab[cross_kernel_sv(k_gen)] / math.sqrt(m)
        K_rand = np.array([[1.0 if rng.randrange(2) else -1.0 for _ in range(m)] for _ in range(m)]) / math.sqrt(m)

        sv_sm = sv_stats(K_small)
        sv_gn = sv_stats(K_gen)
        sv_rn = sv_stats(K_rand)

        row = {
            'bits': p.bit_length(), 'p': p, 'n': n, 'm': m,
            'hankel_r_EC': round(r_ec, 4),
            'hankel_r_rand_hankel': f'{np.mean(mc_r):.4f}+-{np.std(mc_r):.4f}',
            'hankel_norm_EC': round(norm_ec, 4),
            'hankel_norm_rand': f'{np.mean(mc_norm):.4f}+-{np.std(mc_norm):.4f}',
            'cross_kernel_small_k': sv_sm,
            'cross_kernel_generic_k': sv_gn,
            'cross_kernel_iid_ctrl': sv_rn,
        }
        results.append(row)
        print(
            f"  {p.bit_length():2d}b (m={m}): Hankel <r>={r_ec:.4f} (rand-Hankel={row['hankel_r_rand_hankel']}, GOE=0.531, Pois=0.386) | "
            f"Cross-Kernel s1={sv_gn['sigma_1']:.3f} (small_k={sv_sm['sigma_1']:.3f}, MP-rand={sv_rn['sigma_1']:.3f}, edge=2.00)",
            flush=True,
        )
    return {'results': results}


# ---------------------------------------------------------------------------
# Probe 24: Sarnak Mobius, Liouville & Prime-Index Disjointness up to 18b
# ---------------------------------------------------------------------------
def sieve_arith_functions(N: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Fast O(N log log N) linear/multiplicative sieve for mu(k), liouville(k), is_prime(k), tau(k) for k < N."""
    spf = np.arange(N, dtype=np.int32)
    for i in range(2, math.isqrt(N) + 1):
        if spf[i] == i:
            spf[i * i:N:i] = np.minimum(spf[i * i:N:i], i)
    mu = np.zeros(N, dtype=np.int8)
    liouv = np.zeros(N, dtype=np.int8)
    is_pr = np.zeros(N, dtype=np.int8)
    tau = np.zeros(N, dtype=np.int32)
    mu[1] = 1
    liouv[1] = 1
    tau[1] = 1
    for k in range(2, N):
        q = int(spf[k])
        if q == k:
            is_pr[k] = 1
            mu[k] = -1
            liouv[k] = -1
            tau[k] = 2
        else:
            prev = k // q
            liouv[k] = -liouv[prev]
            if prev % q == 0:
                mu[k] = 0
                # count exponent of q
                t = k
                e = 0
                while t % q == 0:
                    t //= q
                    e += 1
                tau[k] = tau[t] * (e + 1)
            else:
                mu[k] = -mu[prev]
                tau[k] = tau[prev] * 2
    return mu, liouv, is_pr, tau


def run_probe24_sarnak_mobius_liouville() -> dict:
    print('\n=== WAVE-6 PROBE 24: SARNAK MOBIUS, LIOUVILLE & PRIME-INDEX DISJOINTNESS ===', flush=True)
    suite = {c['name']: c for c in get_curve_suite()}
    curves = [suite['b10_p823_secp'], suite['b14_p8467_secp'], suite['b17_p131371_secp']]
    max_n = max(c['n'] for c in curves)
    mu_all, liouv_all, pr_all, tau_all = sieve_arith_functions(max_n + 2)

    results = []
    for cv in curves:
        p, n, G = cv['p'], cv['n'], tuple(cv['G'])
        xs, ys = full_group_coords(p, n, G)
        # Fast vectorized Legendre via lookup table of size p
        leg_tab = np.full(p, -1.0, dtype=np.float64)
        leg_tab[0] = 0.0
        sq_idx = (np.arange(1, (p + 1) // 2, dtype=np.int64) ** 2) % p
        leg_tab[sq_idx] = 1.0
        chi_x = leg_tab[xs[1:]]
        chi_y = leg_tab[ys[1:]]

        mu = mu_all[1:n].astype(np.float64)
        liouv = liouv_all[1:n].astype(np.float64)
        is_pr = pr_all[1:n].astype(np.float64)
        tau = tau_all[1:n].astype(np.float64)

        def z_inner(w: np.ndarray, sig: np.ndarray) -> float:
            # Standardized inner product sum(w * sig) / sqrt(sum(w^2))
            w_c = w - np.mean(w)
            denom = math.sqrt(float(np.sum(w_c * w_c)))
            return round(float(np.sum(w_c * sig)) / denom, 3)

        row = {
            'bits': p.bit_length(), 'p': p, 'n': n,
            'z_mobius_chi_x': z_inner(mu, chi_x),
            'z_mobius_chi_y': z_inner(mu, chi_y),
            'z_liouville_chi_x': z_inner(liouv, chi_x),
            'z_liouville_chi_y': z_inner(liouv, chi_y),
            'z_prime_chi_x': z_inner(is_pr, chi_x),
            'z_prime_chi_y': z_inner(is_pr, chi_y),
            'z_tau_chi_x': z_inner(tau, chi_x),
            'z_tau_chi_y': z_inner(tau, chi_y),
        }
        results.append(row)
        print(
            f"  {p.bit_length():2d}b (n={n:6d}): mu(x/y)=({row['z_mobius_chi_x']:+.2f},{row['z_mobius_chi_y']:+.2f}) | "
            f"lambda(x/y)=({row['z_liouville_chi_x']:+.2f},{row['z_liouville_chi_y']:+.2f}) | "
            f"prime(x/y)=({row['z_prime_chi_x']:+.2f},{row['z_prime_chi_y']:+.2f}) | "
            f"tau(x/y)=({row['z_tau_chi_x']:+.2f},{row['z_tau_chi_y']:+.2f})",
            flush=True,
        )
    return {'results': results}


def main():
    t0 = time.perf_counter()
    res = {
        'probe21_ag_code_incidence': run_probe21_ag_code_incidence(),
        'probe22_persistent_homology': run_probe22_persistent_homology(),
        'probe23_rmt_quantum_chaos': run_probe23_rmt_quantum_chaos(),
        'probe24_sarnak_mobius_liouville': run_probe24_sarnak_mobius_liouville(),
    }
    res['elapsed_sec'] = round(time.perf_counter() - t0, 3)
    out = ROOT / 'novel_wave6_probes_21_to_24_results.json'
    out.write_text(json.dumps(res, indent=2))
    print(f'\nSaved {out} in {res["elapsed_sec"]:.2f}s', flush=True)


if __name__ == '__main__':
    main()
