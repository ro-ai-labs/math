#!/usr/bin/env python3
"""P2: Box-Constrained GLV Lattice CVP, Coset-Sheared C Kangaroo, R3 CF Census,
and Constructive 1-Step Etale Split-Section Verification.
"""

from __future__ import annotations

import ctypes
import json
import math
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import flint
import numpy as np

from toy_ecdlp_benchmark import CountingCurve
from triage_phase1_rig_survey_padic_hnp import hensel_lift_min_y, j_add_mod, j_mul_mod

LIB_KG = ctypes.CDLL(str(ROOT / 'libec_glv_kangaroo.so'))
_u64 = ctypes.c_uint64
_pu64 = ctypes.POINTER(_u64)
LIB_KG.kangaroo_coset_c.argtypes = [
    _u64, _u64, _u64, _u64, _u64, _u64, _u64, _u64,
    _u64, _u64, _u64, _u64, ctypes.c_int, _u64, ctypes.c_int, _u64, _pu64,
]
LIB_KG.kangaroo_coset_c.restype = _u64

SECP_P = 2**256 - 2**32 - 977
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
# secp256k1 GLV endomorphism scalar lambda (lambda^2 + lambda + 1 == 0 mod SECP_N)
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

RIG60 = {'name': 'secp_matched_60b', 'p': 1152921504606833551, 'n': 1152921503554028179, 'G': (1, 156362640898907650)}
RIG40 = {'name': 'secp_matched_40b', 'p': 1099511620447, 'n': 1099509876919, 'G': (1, 32067223062)}


def find_glv_lambda(p: int, n: int, G: tuple[int, int]) -> int:
    c = CountingCurve(p, 0, 7)
    g = 2
    while pow(g, (p - 1) // 3, p) == 1:
        g += 1
    omega = pow(g, (p - 1) // 3, p)
    phi_G = ((omega * G[0]) % p, G[1])
    gn = 2
    while pow(gn, (n - 1) // 3, n) == 1:
        gn += 1
    lam = pow(gn, (n - 1) // 3, n)
    if c.mul(lam, G) != phi_G:
        lam = (-1 - lam) % n
        assert c.mul(lam, G) == phi_G
    return lam


def glv_decompose(k: int, lam: int, n: int) -> tuple[int, int, list[list[int]]]:
    """Babai balanced 2D Eisenstein decomposition k = k1 + k2*lam (mod n)."""
    M = flint.fmpz_mat([[n, 0], [(-lam) % n, 1]]).lll()
    v1 = [int(M[0, 0]), int(M[0, 1])]
    v2 = [int(M[1, 0]), int(M[1, 1])]
    det = v1[0] * v2[1] - v1[1] * v2[0]
    # Express (k, 0) in basis [v1, v2]: (k, 0) = c1*v1 + c2*v2
    c1 = round(Fraction(k * v2[1], det))
    c2 = round(Fraction(-k * v1[1], det))
    k1 = k - c1 * v1[0] - c2 * v2[0]
    k2 = -c1 * v1[1] - c2 * v2[1]
    assert (k1 + k2 * lam) % n == k % n
    return k1, k2, [v1, v2]


# ---------------------------------------------------------------------------
# P2A: Heterogeneous Box-Constrained CVP on the 3D Mixed GLV-Coset Lattice L_mix
# ---------------------------------------------------------------------------
def box_glv_coset_lll_solve(
    n: int, lam: int, lo1: int, hi1: int, lo2: int, hi2: int, M_mod: int, r_mod: int, target_checker
) -> tuple[int | None, int, float]:
    """Solve k = r_mod + M_mod * t == k1 + k2 * lam (mod n) with heterogeneous leaks:
      k1 in [lo1, hi1], k2 in [lo2, hi2], t in [0, n // M_mod] (width B3 = n // M_mod)
    via 4x4 Kannan LLL on L_mix = {(u1, u2, u3): u1 + u2*lam - M*u3 == 0 mod n}.
    Solves directly in O(1) LLL when B1 * B2 / M < ~2 (even if B1, B2, n/M are all >= 80 bits!).
    When B1*B2/M is slightly >= 1, enumerates small integer combinations around shortest basis vectors.
    """
    t0 = time.perf_counter()
    mid1 = (lo1 + hi1) // 2
    mid2 = (lo2 + hi2) // 2
    t_max = n // M_mod
    mid3 = t_max // 2
    W1 = max(1, (hi1 - lo1) // 2)
    W2 = max(1, (hi2 - lo2) // 2)
    W3 = max(1, t_max // 2)

    # Target rhs: u1 + u2*lam - M_mod*u3 == rhs (mod n)
    rhs = (r_mod + M_mod * mid3 - mid1 - mid2 * lam) % n
    Ks = max(W1, W2, W3)
    # Integer column scale multipliers S_i so each u_i * S_i has max ~ Ks (use LCM scale if needed)
    S1 = max(1, Ks // W1)
    S2 = max(1, Ks // W2)
    S3 = max(1, Ks // W3)

    # 4x4 Kannan matrix for (u1*S1, u2*S2, u3*S3, c*Ks)
    rows = [
        [n * S1,         0,      0,  0],
        [((-lam) % n) * S1, S2,  0,  0],
        [(M_mod % n) * S1,  0,  S3,  0],
        [rhs * S1,       0,      0,  Ks],
    ]
    L = flint.fmpz_mat(rows).lll()

    def try_vec(vec):
        u1s, u2s, u3s, ck = [int(x) for x in vec]
        if ck < 0:
            u1s, u2s, u3s, ck = -u1s, -u2s, -u3s, -ck
        if ck != Ks:
            return None
        if u1s % S1 != 0 or u2s % S2 != 0 or u3s % S3 != 0:
            return None
        k1 = mid1 + u1s // S1
        k2 = mid2 + u2s // S2
        t = mid3 + u3s // S3
        if not (lo1 <= k1 <= hi1 and lo2 <= k2 <= hi2 and 0 <= t <= t_max):
            return None
        kc = (r_mod + M_mod * t) % n
        if (k1 + k2 * lam) % n != kc:
            return None
        return kc

    checked = 0
    for r in range(4):
        checked += 1
        cand = try_vec([L[r, c] for c in range(4)])
        if cand is not None and target_checker(cand):
            return cand, checked, time.perf_counter() - t0

    # Enumerate tiny linear combinations v_target + c0*h0 + c1*h1 around the target row if B1*B2/M > 1
    tgt_idx = None
    hom_rows = []
    for r in range(4):
        row = [int(L[r, c]) for c in range(4)]
        if abs(row[3]) == Ks:
            tgt_idx = r
            tgt_row = row if row[3] == Ks else [-x for x in row]
        elif row[3] == 0:
            hom_rows.append(row)
    if tgt_idx is not None and len(hom_rows) >= 2:
        for c0 in range(-6, 7):
            for c1 in range(-6, 7):
                comb = [tgt_row[j] + c0 * hom_rows[0][j] + c1 * hom_rows[1][j] for j in range(4)]
                checked += 1
                cand = try_vec(comb)
                if cand is not None and target_checker(cand):
                    return cand, checked, time.perf_counter() - t0
    return None, checked, time.perf_counter() - t0


def run_p2a_box_cvp() -> dict:
    print('=== P2A: HETEROGENEOUS 3D GLV-COSET BOX LLL-CVP (60b CURVE & 256b SYNTHETIC SCOPE) ===', flush=True)
    assert (SECP_LAM * SECP_LAM + SECP_LAM + 1) % SECP_N == 0
    rows = []

    # 1. Real 60b EC check (3 independent weak leaks: k1 in 20b box, k2 in 20b box, k mod M ~ 2^41 => each unknown still >= 19b!)
    p60, n60, G60 = RIG60['p'], RIG60['n'], RIG60['G']
    c60 = CountingCurve(p60, 0, 7)
    lam60 = find_glv_lambda(p60, n60, G60)
    rng = random.Random(2026)
    for b1_bits, b2_bits, m_bits in [(18, 18, 38), (22, 22, 46)]:
        B1, B2 = 1 << b1_bits, 1 << b2_bits
        M = (1 << (m_bits - 1)) * 3 + 1
        sk = rng.randrange(1, n60)
        R = c60.mul(sk, G60)
        k1, k2, _ = glv_decompose(sk, lam60, n60)
        off1, off2 = rng.randrange(0, B1), rng.randrange(0, B2)
        lo1, hi1 = k1 - off1, k1 - off1 + B1
        lo2, hi2 = k2 - off2, k2 - off2 + B2
        r_mod = sk % M

        rec, checked, dt = box_glv_coset_lll_solve(n60, lam60, lo1, hi1, lo2, hi2, M, r_mod, lambda kc: c60.mul(kc, G60) == R)
        ok = (rec == sk)
        print(
            f"  60b EC Box-CVP (B1=2^{b1_bits} x B2=2^{b2_bits}, t~2^{60-m_bits}, M~2^{m_bits} -> B1*B2/M=2^{b1_bits+b2_bits-m_bits}): "
            f"ok={ok} checks={checked} ({dt*1000:.2f}ms)",
            flush=True,
        )
        rows.append({'bits': 60, 'b1_bits': b1_bits, 'b2_bits': b2_bits, 'm_bits': m_bits, 't_rem_bits': 60 - m_bits, 'ok': ok, 'checks': checked, 'dt_ms': round(dt * 1000, 3)})

    # 2. 256-bit secp256k1 scalar-scope test: heterogeneous leaks where B1=2^80, B2=2^80, t~2^94 (NO single coordinate < 2^80!)
    for b1_bits, b2_bits, m_bits in [(80, 80, 162), (96, 96, 194), (112, 112, 226)]:
        B1, B2 = 1 << b1_bits, 1 << b2_bits
        M_lsb = 1 << (m_bits // 2)
        M_odd = (1 << (m_bits - m_bits // 2)) + 3
        M_tot = M_lsb * M_odd
        sk = rng.randrange(1, SECP_N)
        k1, k2, _ = glv_decompose(sk, SECP_LAM, SECP_N)
        off1, off2 = rng.randrange(0, B1), rng.randrange(0, B2)
        lo1, hi1 = k1 - off1, k1 - off1 + B1
        lo2, hi2 = k2 - off2, k2 - off2 + B2
        r_lsb, r_odd = sk % M_lsb, sk % M_odd
        r_mod = (r_lsb + M_lsb * (((r_odd - r_lsb) * pow(M_lsb, -1, M_odd)) % M_odd)) % M_tot

        rec, checked, dt = box_glv_coset_lll_solve(
            SECP_N, SECP_LAM, lo1, hi1, lo2, hi2, M_tot, r_mod, lambda kc: kc == sk
        )
        ok = (rec == sk)
        mb = M_tot.bit_length() - 1
        print(
            f"  256b Scope Box-CVP (B1=2^{b1_bits} x B2=2^{b2_bits}, t~2^{256-mb}, M~2^{mb} -> B1*B2/M=2^{b1_bits+b2_bits-mb}): "
            f"ok={ok} checks={checked} ({dt*1000:.2f}ms)",
            flush=True,
        )
        rows.append({'bits': 256, 'b1_bits': b1_bits, 'b2_bits': b2_bits, 'm_bits': mb, 't_rem_bits': 256 - mb, 'ok': ok, 'checks': checked, 'dt_ms': round(dt * 1000, 3)})
    return {'box_cvp_runs': rows}


# ---------------------------------------------------------------------------
# P2B: Coset-Sheared C Kangaroo Benchmark on 60b (verifying sqrt(M) speedup)
# ---------------------------------------------------------------------------
def run_p2b_coset_kangaroo() -> dict:
    print('\n=== P2B: COSET-SHEARED MONTGOMERY KANGAROO (60b, 5 TRIALS/CFG, 8 THREADS) ===', flush=True)
    p, n, G = RIG60['p'], RIG60['n'], RIG60['G']
    c = CountingCurve(p, 0, 7)
    rng = random.Random(303)
    rows = []
    base_ops = None
    # Compare fixed W=2^46 across M = 1, 64, 4096, 65536 (plus W=2^54 M=65536 -> Weff=2^38!)
    configs = [
        (42, 1),      # naive 1D Kangaroo on W=2^42
        (46, 1),      # naive 1D Kangaroo on W=2^46
        (46, 64),     # coset M=64 -> Weff=2^40 (expect 8x fewer ops than (46, 1)!)
        (46, 4096),   # coset M=4096 -> Weff=2^34 (expect 64x fewer ops!)
        (54, 65536),  # huge 54b window + M=2^16 -> Weff=2^38!
    ]
    for w_bits, M in configs:
        W = 1 << w_bits
        ok_cnt = 0
        ops_l, dt_l = [], []
        for idx in range(5):
            k_lo = rng.randrange(1, n - W - 1)
            sk = rng.randrange(k_lo, k_lo + W)
            R = c.mul(sk, G)
            ops = _u64(0)
            t0 = time.perf_counter()
            rec = LIB_KG.kangaroo_coset_c(p, 0, 7, n, G[0], G[1], R[0], R[1], k_lo, W, M, sk % M, 0, 700 + w_bits * 10 + idx, 8, 0, ctypes.byref(ops))
            dt = time.perf_counter() - t0
            if rec == sk:
                ok_cnt += 1
            ops_l.append(int(ops.value))
            dt_l.append(dt)
        m_ops = sum(ops_l) / len(ops_l)
        m_dt = sum(dt_l) / len(dt_l)
        rate = (m_ops / m_dt) / 1e6
        if w_bits == 46 and M == 1:
            base_ops = m_ops
        sp_str = f'{base_ops/m_ops:6.2f}x' if (w_bits == 46 and base_ops) else '   —  '
        weff_b = w_bits - (M.bit_length() - 1)
        print(
            f"  60b W=2^{w_bits} M={M:5d} (Weff=2^{weff_b}) | {ok_cnt}/5 | ops={m_ops:12.1f} ({sp_str} vs W=2^46 M=1) | {m_dt:.4f}s ({rate:5.1f} Mops/s)",
            flush=True,
        )
        rows.append({
            'w_bits': w_bits, 'M': M, 'weff_bits': weff_b,
            'solved': f'{ok_cnt}/5', 'mean_ops': m_ops, 'mean_s': round(m_dt, 5),
            'Mops_s': round(rate, 2),
            'speedup_vs_46b_M1': round(base_ops / m_ops, 2) if (w_bits == 46 and base_ops) else None,
        })
    return {'runs': rows}


# ---------------------------------------------------------------------------
# P2C: R3 Continued-Fraction Vulnerability Census (10k keys on 40b & 256b)
# ---------------------------------------------------------------------------
def cf_max_pq_and_short(k: int, n: int) -> tuple[int, int]:
    """Return (max_partial_quotient, min_{q>=1} max(q, |q*k mod n|)) via Euclid/Gauss."""
    a, b = k, n
    max_pq = 0
    # Convergent denominators q_{i}
    q0, q1 = 0, 1
    best_norm = min(k, n - k)
    while b != 0:
        q_div, rem = divmod(a, b)
        if q_div > max_pq and a != k:  # skip initial 0
            max_pq = q_div
        a, b = b, rem
        q_next = q_div * q1 + q0
        q0, q1 = q1, q_next
        if q1 > 0 and q1 < n:
            # exact Gauss check: rem = (-1)^{step} * (q_next * k - p_next * n)
            cur_norm = max(q1, rem)
            if cur_norm < best_norm:
                best_norm = cur_norm
    return max_pq, best_norm


def run_p2c_r3_cf_census() -> dict:
    print('\n=== P2C: R3 CONTINUED-FRACTION VULNERABILITY CENSUS (10,000 KEYS EACH) ===', flush=True)
    rng = random.Random(2026)
    res = []
    for lbl, n in [('40b_rig', RIG40['n']), ('256b_secp256k1', SECP_N)]:
        N_KEYS = 10000
        nb = n.bit_length()
        max_pqs = []
        min_norms_bits = []
        cnt_gt_1e4 = 0
        cnt_gt_1e5 = 0
        for _ in range(N_KEYS):
            k = rng.randrange(1, n)
            mpq, bnorm = cf_max_pq_and_short(k, n)
            max_pqs.append(mpq)
            min_norms_bits.append(math.log2(max(1, bnorm)))
            if mpq >= 10000:
                cnt_gt_1e4 += 1
            if mpq >= 100000:
                cnt_gt_1e5 += 1
        arr = np.array(max_pqs, dtype=np.float64)
        pcts = [float(np.percentile(arr, q)) for q in [50, 90, 99, 99.9]]
        # Gauss-Kuzmin theoretical median max pq over L terms (~ 1.44 * L)
        row = {
            'curve': lbl, 'n_bits': nb, 'samples': N_KEYS,
            'max_pq_pcts_50_90_99_999': [round(x, 1) for x in pcts],
            'max_pq_observed': int(np.max(arr)),
            'frac_a_ge_1e4': cnt_gt_1e4 / N_KEYS,
            'frac_a_ge_1e5': cnt_gt_1e5 / N_KEYS,
            'min_gauss_norm_bits_mean': round(float(np.mean(min_norms_bits)), 2),
            'min_gauss_norm_bits_min': round(float(np.min(min_norms_bits)), 2),
        }
        print(
            f"  {lbl:16s} | max_pq [50%,90%,99%,99.9%,max]={row['max_pq_pcts_50_90_99_999'] + [row['max_pq_observed']]} "
            f"| P(a>=1e4)={row['frac_a_ge_1e4']:.4f}, P(a>=1e5)={row['frac_a_ge_1e5']:.4f} | mean shortest ||(q, qk-pn)|| = 2^{row['min_gauss_norm_bits_mean']}",
            flush=True,
        )
        res.append(row)
    return {'census': res}


# ---------------------------------------------------------------------------
# P2D: Constructive 1-Step Etale Split-Section Primitive (mod p^2)
# ---------------------------------------------------------------------------
def run_p2d_constructive_split() -> dict:
    print('\n=== P2D: CONSTRUCTIVE 1-STEP ETALE SPLIT-SECTION (xi = -log(n*P0)/n mod p^2) ===', flush=True)
    # Compare 1-step formal-group Newton section against 2-step projection (p^{-1} mod n)*(p*P0) on 40b & 60b!
    rows = []
    for spec in [RIG40, RIG60]:
        p, n, G = spec['p'], spec['n'], spec['G']
        p2 = p * p
        inv_p_n = pow(p, -1, n)
        c = CountingCurve(p, 0, 7)
        rng = random.Random(404 + p % 100)
        matched = 0
        exact_n_torsion = 0
        for _ in range(10):
            P = c.mul(rng.randrange(1, n), G)
            P0_aff = hensel_lift_min_y(P, p, 7)
            P0_j = (P0_aff[0], P0_aff[1], 1)

            # Method A (2-step projection): (p^{-1} mod n) * (p * P0)
            canon_A = j_mul_mod(inv_p_n, j_mul_mod(p, P0_j, 0, p2), 0, p2)

            # Method B (1-step constructive tangent splitting):
            # Q = n * P0 \in E_1, z(Q) = -X*Z/Y mod p^2, xi = -z(Q)/n mod p^2
            # Tangent shift: (x0 + 2*y0*xi, y0 + 3*x0^2*xi) mod p^2 == P0 + E_1(xi) cleanly!
            Q = j_mul_mod(n, P0_j, 0, p2)
            assert Q[2] % p == 0 and Q[1] % p != 0
            z_Q = ((-(Q[0] * Q[2]) * pow(Q[1], -1, p2)) % p2)
            assert z_Q % p == 0
            xi = ((-(z_Q // p) * pow(n, -1, p)) % p) * p
            canon_B = ((P0_aff[0] + 2 * P0_aff[1] * xi) % p2, (P0_aff[1] + 3 * P0_aff[0] * P0_aff[0] * xi) % p2)

            def j_aff(pt):
                invZ = pow(pt[2], -1, p2)
                return ((pt[0] * invZ * invZ) % p2, (pt[1] * invZ * invZ * invZ) % p2)

            if j_aff(canon_A) == canon_B:
                matched += 1
            if j_mul_mod(n, (canon_B[0], canon_B[1], 1), 0, p2)[2] % p2 == 0:
                exact_n_torsion += 1
        print(
            f"  {spec['name']:16s}: 1-step Newton section == 2-step projection: {matched}/10 | exact n*P_canon=O mod p^2: {exact_n_torsion}/10",
            flush=True,
        )
        rows.append({'curve': spec['name'], 'p': p, 'n': n, 'matched_1step_vs_2step': f'{matched}/10', 'exact_n_torsion_mod_p2': f'{exact_n_torsion}/10'})
    return {'curves': rows}


def main():
    out = {
        'p2a_box_cvp': run_p2a_box_cvp(),
        'p2b_coset_kangaroo': run_p2b_coset_kangaroo(),
        'p2c_r3_cf_census': run_p2c_r3_cf_census(),
        'p2d_constructive_split': run_p2d_constructive_split(),
    }
    out_path = ROOT / 'p2_results.json'
    out_path.write_text(json.dumps(out, indent=2))
    print(f'\nSaved P2 results to {out_path}', flush=True)


if __name__ == '__main__':
    main()
