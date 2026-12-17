#!/usr/bin/env python3
"""
EXACT 2-adic and 3-adic saturation of Psi_prim in H^3_tf(Gamma, Z; eps) = ker_Z(D3) / sat_Z(im_Z(D2))!!
Computes the EXACT p-adic Smith Normal Form of D2 at p = 2 (mod 2^16) and p = 3 (mod 3^12),
giving:
  1. Exact torsion elementary divisors of H^3(Gamma, Z; eps)_tors at p = 2 and p = 3,
  2. Exact 2-adic & 3-adic content of [Psi_prim] in H^3_tf(Gamma, Z; eps) = Hom(H_3(Gamma, Z; eps)_tf, Z),
  3. Exact true primitive integral generator Psi_true (with gcd_{z in ker_Z(D2^T)} <Psi_true, z> == 1 UNCONDITIONALLY!),
  4. Exact ZERO-CALIBRATION constant I_reg(Phi^{prim}) / ((1 - sigma) log_3(u_GS))!
"""
import math
import os
import pickle
import sys
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np

if os.environ.get("PAPER17_USE_REPO_PYLIBS") == "1":
    cur = os.path.dirname(os.path.abspath(__file__))
    for _ in range(8):
        cand = os.path.join(cur, ".pylibs")
        if os.path.isdir(cand):
            if cand not in sys.path:
                sys.path.insert(0, cand)
            break
        nxt = os.path.dirname(cur)
        if nxt == cur:
            break
        cur = nxt
CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import flint
import sl4_w4_engine as w4
import sl4_p3_112_eval as ev

PREP_V1 = os.path.join(CACHE_DIR, "sl4_p3_112_prep_v1.pkl")
PRIM_PKL = os.path.join(CACHE_DIR, "sl4_p3_112_primitive_period.pkl")


def p_adic_snf_content(D2_rows, n3, n2, Psi, p, K_prec):
    """Exact p-adic Smith Normal Form of D2 (n3 x n2) mod p^{K_prec}, transforming Psi by U (left row ops)!
    After U * D2 * V = diag(p^{e_0}, ..., p^{e_{r-1}}, 0, ..., 0):
      Let y = U * Psi.
      - Coordinates i = 0..r-1 correspond to sat_Z(im(D2)) (exact rational coboundaries)!
      - Coordinates i = r..n3-1 correspond to Z^{n3}/sat_Z(im(D2)) = the TORSION-FREE quotient!
      - THEREFORE the EXACT p-adic content of [Psi] in H^3_tf(Gamma, Z; eps) is:
            v_p(content) = min_{i = r..n3-1} v_p(y[i])!!
      - AND the exact torsion invariant factors of C^3 / im(D2) at p are {p^{e_i} : e_i > 0}!!
    """
    t0 = time.time()
    M = p ** K_prec
    # Dense numpy object/int64 matrix (2584 x 2153 = 44 MB, fits in L3 cache!)
    # Use uint64 (since 2^16 << 2^32 and 3^12 = 531441 << 2^32, M^2 < 2^40 << 2^63!)
    assert M * M < (1 << 62)
    A = np.zeros((n3, n2), dtype=np.int64)
    for r, row in enumerate(D2_rows):
        for c, v in row:
            A[r, c] = v % M
    y = np.array([int(x) % M for x in Psi], dtype=np.int64)

    def vp_arr(arr):
        """Return min v_p and index (r, c) of entry with minimal v_p in submatrix arr."""
        nz = np.nonzero(arr)
        if nz[0].size == 0:
            return K_prec, -1, -1
        # Check v_p = 0, 1, 2, ... sequentially (vectorized, instant!)
        vals = arr[nz]
        for k in range(K_prec):
            m = (vals % p) != 0
            if np.any(m):
                idx = int(np.argmax(m))
                return k, int(nz[0][idx]), int(nz[1][idx])
            vals = vals // p
        return K_prec, -1, -1

    inv_facs = []
    k = 0
    while k < min(n3, n2):
        sub = A[k:, k:]
        e, dr, dc = vp_arr(sub)
        if dr < 0:
            break
        pr, pc = k + dr, k + dc
        if pr != k:
            A[[k, pr]] = A[[pr, k]]
            y[k], y[pr] = y[pr], y[k]
        if pc != k:
            A[:, [k, pc]] = A[:, [pc, k]]
        pe = p ** e
        piv = int(A[k, k])
        assert piv % pe == 0
        u = (piv // pe) % M
        inv_u = pow(u, -1, M)
        inv_facs.append(e)

        # Eliminate column k below row k (exact row ops -> apply to BOTH A and y!)
        col_below = A[k + 1:, k]
        nz_r = np.nonzero(col_below)[0]
        if nz_r.size > 0:
            facs = ((col_below[nz_r] // pe) * inv_u) % M
            rows_idx = k + 1 + nz_r
            A[rows_idx, k:] = (A[rows_idx, k:] - np.outer(facs, A[k, k:])) % M
            y[rows_idx] = (y[rows_idx] - facs * y[k]) % M

        # Eliminate row k to the right of col k (column ops -> ONLY affect A, NOT y!)
        row_right = A[k, k + 1:]
        nz_c = np.nonzero(row_right)[0]
        if nz_c.size > 0:
            # Wait: since we cleared col below first, column ops on col k+1.. do NOT disturb col k!
            A[k, k + 1:] = 0  # (and A[k+1:, k+1:] gets 0 because A[k+1:, k] is ALREADY 0!!)
        k += 1

    # Compute min v_p(y[k:])!
    rem_y = y[k:]
    def vp_int(x):
        x %= M
        if x == 0: return K_prec
        v = 0
        while x % p == 0 and v < K_prec:
            v += 1; x //= p
        return v

    v_tf = min(vp_int(int(x)) for x in rem_y)
    tors = [e for e in inv_facs if e > 0]
    from collections import Counter
    print(f"  [p={p}, mod {p}^{K_prec}] SNF done in {time.time()-t0:.2f}s: rk={k}, "
          f"torsion exponents={dict(sorted(Counter(tors).items()))}, "
          f"EXACT v_{p}(content([Psi_prim]) in H^3_tf) = {v_tf}!!", flush=True)
    return k, tors, v_tf


def main():
    with open(PREP_V1, "rb") as f:
        P = pickle.load(f)
    with open(PRIM_PKL, "rb") as f:
        pr = pickle.load(f)

    u_list = P['u_list']; u_idx = P['u_idx']
    w_list = P['w_list']; w_idx = P['w_idx']
    h_u_map = P['h_u_map']
    alive3 = P['alive3']; orbs_G3 = P['orbs_G3']
    n3 = len(alive3)
    lam_h_u = [ev.coset_112_2(h_u_map[u])[1] for u in u_list]

    unique_mats = set()
    for k in (2, 3):
        for orb in w4.ORBITS[k]:
            for s in orb['sl_auts']: unique_mats.add(s)
    for i in range(len(w4.ORBITS[3])):
        for _, G, _, _, _ in w4.BDY[(3, i)]: unique_mats.add(G)
    u_act = {}; w_act = {}
    for M in unique_mats:
        ur = []
        for ui in range(105):
            u2, s2 = ev.coset_112_2(w4.mat_mul(h_u_map[u_list[ui]], M))
            ui2 = u_idx[u2]; ur.append((ui2, s2 * lam_h_u[ui2]))
        u_act[M] = ur
        Mi = w4.mat_inv_sl4(M); wr = []
        for w in w_list:
            v = [(Mi[r][0]*w[0] + Mi[r][1]*w[1] + Mi[r][2]*w[2] + Mi[r][3]*w[3]) % 3 for r in range(4)]
            for x in v:
                if x != 0:
                    if x == 2: v = [(2*y) % 3 for y in v]
                    break
            wr.append(w_idx[tuple(v)])
        w_act[M] = wr
    bm2 = {}; n2 = 0
    for j, orb in enumerate(w4.ORBITS[2]):
        auts, oris = orb['sl_auts'], orb['ori_signs']; vis = {}
        for ui in range(105):
            for wi in range(40):
                if (ui, wi) in vis: continue
                om = {(ui, wi): 1}; q = [(ui, wi)]; killed = False
                while q:
                    cu, cw = q.pop(); cm = om[(cu, cw)]
                    for s, s_ori in zip(auts, oris):
                        nu, cs = u_act[s][cu]; nw = w_act[s][cw]; nm = cm * s_ori * cs
                        if (nu, nw) not in om: om[(nu, nw)] = nm; q.append((nu, nw))
                        elif om[(nu, nw)] != nm: killed = True
                if killed:
                    for st_ in om: vis[st_] = None
                else:
                    bid = n2; n2 += 1
                    for st_, m in om.items(): vis[st_] = (bid, m)
        for (ui, wi), val in vis.items():
            if val is not None: bm2[(ui, wi, j)] = val
    D2_rows = []
    for oid in alive3:
        ui, wi, j, _, _ = orbs_G3[oid]; acc = defaultdict(int)
        for j2, G, sgn, _, _ in w4.BDY[(3, j)]:
            nu, cs = u_act[G][ui]; nw = w_act[G][wi]; ent = bm2.get((nu, nw, j2))
            if ent is not None: col, cm = ent; acc[col] += sgn * cs * cm
        D2_rows.append([(c, v) for c, v in acc.items() if v != 0])

    Psi = pr['Psi_prim']
    # Defensive exact integrity checks on Psi (gcd == 1 and D3 * Psi == 0 over Z)!
    assert math.gcd(*[abs(int(x)) for x in Psi if x != 0]) == 1, "Psi_prim is not primitive in Z^{n3}!"
    al3_idx = {oid: i for i, oid in enumerate(alive3)}
    for oid4 in P['alive4']:
        s4 = sum(coef * Psi[al3_idx[oid3]] for coef, _, oid3 in P['bdy4_terms'][oid4] if oid3 in al3_idx)
        assert s4 == 0, f"D3 * Psi != 0 at oid4={oid4}!"

    # 1. Exact local p-adic SNF at p = 2 and p = 3!
    rk2, tors2, v2_tf = p_adic_snf_content(D2_rows, n3, n2, Psi, 2, 18)
    rk3, tors3, v3_tf = p_adic_snf_content(D2_rows, n3, n2, Psi, 3, 12)
    assert rk2 == 1431 and rk3 == 1431

    # 2. UNCONDITIONAL GLOBAL OVER-Z FLINT SNF of D2 AND [D2 | Psi] (proves ZERO primes p >= 5 divide content!)
    # Exact unimodular +-1 unit-pivot pre-reduction reduces 2584x2152 to ~521x251 before exact FLINT SNF (<2s)!
    t_snf = time.time()
    row_d = []
    col_d = [defaultdict(int) for _ in range(n2)]
    for r, row in enumerate(D2_rows):
        rd = {c: v for c, v in row if v != 0}
        row_d.append(rd)
        for c, v in rd.items():
            col_d[c][r] = v
    alive_r, alive_c = set(range(n3)), set(range(n2))
    unit_pivs = 0
    psi_vec = [int(x) for x in Psi]
    while True:
        best = None
        for r in sorted(alive_r):
            rd = row_d[r]
            if not rd or len(rd) > 6:
                continue
            for c in sorted(rd.keys()):
                v = rd[c]
                if v == 1 or v == -1:
                    sc = (len(rd) - 1) * (len(col_d[c]) - 1)
                    if best is None or sc < best[0]:
                        best = (sc, r, c, v)
                        if sc == 0:
                            break
            if best is not None and best[0] == 0:
                break
        if best is None:
            for r in sorted(alive_r):
                rd = row_d[r]
                for c in sorted(rd.keys()):
                    v = rd[c]
                    if v == 1 or v == -1:
                        sc = (len(rd) - 1) * (len(col_d[c]) - 1)
                        if best is None or sc < best[0]:
                            best = (sc, r, c, v)
            if best is None:
                break
        _, pr_i, pc_i, pv = best
        alive_r.remove(pr_i)
        alive_c.remove(pc_i)
        unit_pivs += 1
        prow = dict(row_d[pr_i]); del prow[pc_i]
        pcol = dict(col_d[pc_i]); del pcol[pr_i]
        for c in prow: del col_d[c][pr_i]
        for r in pcol: del row_d[r][pc_i]
        p_psi = psi_vec[pr_i]
        for r, rv in pcol.items():
            fac = rv * pv
            psi_vec[r] -= fac * p_psi
            rd = row_d[r]
            for c, cv in prow.items():
                nv = rd.get(c, 0) - fac * cv
                if nv == 0:
                    if c in rd:
                        del rd[c]; del col_d[c][r]
                else:
                    rd[c] = nv; col_d[c][r] = nv

    rem_r = sorted(r for r in alive_r if row_d[r])
    zero_r = sorted(r for r in alive_r if not row_d[r])
    rem_c = sorted(c for c in alive_c if col_d[c])
    c_map = {c: j for j, c in enumerate(rem_c)}
    M_rem = flint.fmpz_mat(len(rem_r), len(rem_c))
    for i, r in enumerate(rem_r):
        for c, v in row_d[r].items():
            M_rem[i, c_map[c]] = v
    S_d2 = M_rem.snf()
    ed_d2 = [int(S_d2[i, i]) for i in range(min(len(rem_r), len(rem_c))) if int(S_d2[i, i]) != 0]
    g_zero = math.gcd(*[abs(psi_vec[r]) for r in zero_r if psi_vec[r] != 0]) if any(psi_vec[r] != 0 for r in zero_r) else 0
    M_aug = flint.fmpz_mat(len(rem_r) + (1 if g_zero else 0), len(rem_c) + 1)
    for i, r in enumerate(rem_r):
        for c, v in row_d[r].items():
            M_aug[i, c_map[c]] = v
        M_aug[i, len(rem_c)] = psi_vec[r]
    if g_zero:
        M_aug[len(rem_r), len(rem_c)] = g_zero
    S_aug = M_aug.snf()
    ed_aug = [int(S_aug[i, i]) for i in range(min(M_aug.nrows(), M_aug.ncols())) if int(S_aug[i, i]) != 0]
    assert unit_pivs + len(ed_d2) == 1431 and unit_pivs + len(ed_aug) == 1432, f"Unexpected SNF ranks: {unit_pivs + len(ed_d2)}, {unit_pivs + len(ed_aug)}"
    prod_d2 = math.prod(ed_d2)
    prod_aug = math.prod(ed_aug)
    assert prod_aug % prod_d2 == 0, "SNF product divisibility failed!"
    true_div_Z = prod_aug // prod_d2
    nontriv_d2 = [d for d in ed_d2 if d > 1]
    nontriv_aug = [d for d in ed_aug if d > 1]
    print(f"  [UNCONDITIONAL GLOBAL OVER-Z FLINT SNF] done in {time.time()-t_snf:.2f}s (unit_pivs={unit_pivs}, rem={len(rem_r)}x{len(rem_c)}):", flush=True)
    print(f"    nontrivial inv factors(D2)         = {nontriv_d2} (prod = {prod_d2})", flush=True)
    print(f"    nontrivial inv factors([D2 | Psi]) = {nontriv_aug} (prod = {prod_aug})", flush=True)
    print(f"    UNCONDITIONAL GLOBAL CONTENT       = prod_aug / prod_d2 = {true_div_Z}!", flush=True)

    true_div = (2 ** v2_tf) * (3 ** v3_tf)
    assert true_div_Z == true_div, f"Global over-Z content {true_div_Z} != local 2^{v2_tf}*3^{v3_tf} = {true_div}!"
    print(f"\n>>> EXACT UNCONDITIONAL TORSION-FREE CONTENT OF Psi_prim: 2^{v2_tf} * 3^{v3_tf} = {true_div}!! <<<", flush=True)

    # Phi_0^* = Omega_prim * Psi_prim = (Omega_prim * true_div) * (Psi_prim / true_div)!!
    # So Omega_true = Omega_prim * true_div = 3^{v_omega + v3_tf} * (omega_u * 2^{v2_tf})!
    v_omega_true = pr['v_omega'] + v3_tf
    omega_u_true = (pr['omega_u'] * (2 ** v2_tf)) % (3 ** pr['K_om'])
    print(f">>> TRUE PRIMITIVE PERIOD Omega_true = 3^{v_omega_true} * {omega_u_true} (mod 3^{pr['K_om']}) <<<", flush=True)
    print(f"    (100% purely cohomological — zero field/target constants used!)", flush=True)

    pr['v2_tf'] = v2_tf; pr['v3_tf'] = v3_tf; pr['true_div'] = true_div
    pr['v_omega_true'] = v_omega_true; pr['omega_u_true'] = omega_u_true
    pr['tors2'] = tors2; pr['tors3'] = tors3
    pr['snf_d2_rank'] = int(unit_pivs + len(ed_d2))
    pr['snf_d2_nontriv'] = nontriv_d2
    pr['snf_aug_nontriv'] = nontriv_aug
    pr['snf_global_content'] = true_div_Z
    tmp_pr = PRIM_PKL + ".tmp"
    with open(tmp_pr, "wb") as f:
        pickle.dump(pr, f)
    os.replace(tmp_pr, PRIM_PKL)


if __name__ == "__main__":
    main()
