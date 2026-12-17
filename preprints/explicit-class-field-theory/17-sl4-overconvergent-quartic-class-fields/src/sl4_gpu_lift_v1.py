#!/usr/bin/env python3
"""
RTX 4090 CUDA 12.6 FINITE-PRECISION WEIGHTED-FILTRATION 3-ADIC DISTRIBUTION LIFTER (v1: 1/9-FREE)
Uses `sl4_p3_112_prep_v1.pkl` with max_v3(den(tau_0..tau_3)) = (1, 1, 1, 1) and scale_den = 3.

Because scale_den = 3:
  - 3 * U_3'' is 3-adically integral across all 2,726 Gamma-orbits.
  - v_3(U_{d,j}) >= j - 1 >= +1 for all input moment degrees j >= 2.
  - Supports exact single-matrix GPU LU on d_L = 1 (8,178 x 8,178) or d_L = 2 (24,534 x 24,534)
    with Defect-Correction BGS + Restarted 3-Adic Krylov iterative refinement mod 3^24.
  - Measures scaled/unscaled fixed-point residuals, all 1,719 filtered delta^3(Phi) defects,
    and all 4,338 non-identity stabilizer defects.
"""
import ctypes
import json
import os
import pickle
import sys
import time
import numpy as np

CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

PREP_V1 = os.path.join(CACHE_DIR, "sl4_p3_112_prep_v1.pkl")
CPU_LIB = os.path.join(os.environ.get("SL4_LIB_DIR", os.path.dirname(os.path.abspath(__file__))), "libsl4_fast_mod3k.so")
GPU_LIB = os.path.join(os.environ.get("SL4_LIB_DIR", os.path.dirname(os.path.abspath(__file__))), "libsl4_cuda_mod3k.so")

MOD = 3 ** 24
POW3 = [3 ** k for k in range(25)]
SD = 3  # scale_den = 3!!


def v3_int(x, cap=24):
    x %= MOD
    if x == 0:
        return cap
    v = 0
    while x % 3 == 0 and v < cap:
        v += 1
        x //= 3
    return v


def min_v3_arr(arr, cap=24):
    if arr.size == 0:
        return cap
    a = arr.reshape(-1)
    nz = a[a != 0]
    if nz.size == 0:
        return cap
    cur = nz
    for k in range(cap):
        if np.any((cur % 3) != 0):
            return k
        cur = cur // 3
    return cap


def conj_D3_mod3k(g):
    return [
        g[0][0] % MOD, (3 * g[0][1]) % MOD, (3 * g[0][2]) % MOD, (3 * g[0][3]) % MOD,
        (g[1][0] // 3) % MOD, g[1][1] % MOD, g[1][2] % MOD, g[1][3] % MOD,
        (g[2][0] // 3) % MOD, g[2][1] % MOD, g[2][2] % MOD, g[2][3] % MOD,
        (g[3][0] // 3) % MOD, g[3][1] % MOD, g[3][2] % MOD, g[3][3] % MOD,
    ]


def triple_index_map(M_deg):
    triples = []
    for d in range(M_deg):
        for i in range(d + 1):
            for j in range(d - i + 1):
                k = d - i - j
                triples.append((i, j, k))
    idx = {t: r for r, t in enumerate(triples)}
    D = len(triples)
    pi = np.array([t[0] for t in triples], dtype=np.int32)
    pj = np.array([t[1] for t in triples], dtype=np.int32)
    pk = np.array([t[2] for t in triples], dtype=np.int32)
    prev_i = np.full(D, -1, dtype=np.int32)
    prev_j = np.full(D, -1, dtype=np.int32)
    prev_k = np.full(D, -1, dtype=np.int32)
    for r, (i, j, k) in enumerate(triples):
        if i > 0: prev_i[r] = idx[(i - 1, j, k)]
        if j > 0: prev_j[r] = idx[(i, j - 1, k)]
        if k > 0: prev_k[r] = idx[(i, j, k - 1)]
    pgrid = np.full(M_deg * M_deg * M_deg, -1, dtype=np.int32)
    for r, (i, j, k) in enumerate(triples):
        pgrid[(i * M_deg + j) * M_deg + k] = r
    degs = [i + j + k for (i, j, k) in triples]
    return triples, idx, pi, pj, pk, prev_i, prev_j, prev_k, pgrid, degs


def build_or_load_lu_v1(P, gpu, d_L):
    cp = lambda a: a.ctypes.data_as(ctypes.c_void_p)
    n_orb = P['n_orb3']
    M_sub = d_L + 1
    tr_s, _, _, _, _, pr_s, ps_s, pt_s, pg_s, degs_s = triple_index_map(M_sub)
    D_sub = len(tr_s)
    L_sub = [r for r, d in enumerate(degs_s) if 1 <= d <= d_L]
    nL = len(L_sub)
    NL = n_orb * nL

    from sl4_p3_112_prep_v1 import compute_prep_v1_fp, validate_lu_metadata
    recomp_fp = compute_prep_v1_fp(P)
    assert P.get('prep_v1_fp', '') == recomp_fp, (
        f"Stale or corrupted prep_v1_fp in P: stored={P.get('prep_v1_fp', '')} != recomputed={recomp_fp}"
    )
    fp_tag = recomp_fp[:16]
    lu_npy = os.path.join(CACHE_DIR, f"lu_sl4_112_p3_v1_dL{d_L}_{fp_tag}.npy")
    lu_meta = os.path.join(CACHE_DIR, f"lu_sl4_112_p3_v1_dL{d_L}_{fp_tag}_meta.npz")

    if os.path.exists(lu_npy) and os.path.exists(lu_meta):
        t0 = time.time()
        lu_info = validate_lu_metadata(lu_meta, d_L, recomp_fp, expected_n_orb=n_orb, expected_mod=MOD)
        assert lu_info['NL'] == NL and lu_info['nL'] == nL
        piv_row = lu_info['piv_row']
        piv_v = lu_info['piv_v']
        inv_diag = lu_info['inv_diag']
        row_v3 = lu_info['row_v3']
        max_pv = lu_info['max_pv']
        LU_host = np.load(lu_npy, allow_pickle=False)
        assert LU_host.shape == (NL, NL) and LU_host.dtype == np.uint64 and LU_host.flags.c_contiguous, (
            f"Bad cached LU shape/dtype/contig: {LU_host.shape}/{LU_host.dtype}"
        )
        rc = gpu.gpu_load_cached_LU(NL, cp(LU_host), cp(piv_row), cp(piv_v), cp(inv_diag))
        assert rc == 0
        del LU_host
        print(f"Loaded cached v1 d_L={d_L} ({NL}x{NL}) LU onto RTX 4090 in {time.time()-t0:.2f}s (max_pv={max_pv}, sum_pv={lu_info['sum_pv']})!", flush=True)
        return NL, nL, piv_row, piv_v, inv_diag, row_v3, max_pv

    t0 = time.time()
    print(f"=== Building & factoring EXACT v1 d_L={d_L} ({NL}x{NL}, scale_den={SD}) LU on RTX 4090 ===", flush=True)
    sel_map = np.full((n_orb, D_sub), -1, dtype=np.int32)
    idx_cur = 0
    for oi in range(n_orb):
        for r in L_sub:
            sel_map[oi, r] = idx_cur
            idx_cur += 1
    assert idx_cur == NL
    oid_max_deg = np.full(n_orb, d_L, dtype=np.int32)

    row_v3 = np.zeros(NL, dtype=np.int32)
    piv_row = np.zeros(NL, dtype=np.int32)
    piv_v = np.zeros(NL, dtype=np.int32)
    inv_diag = np.zeros(NL, dtype=np.uint64)
    LU_host = np.zeros((NL, NL), dtype=np.uint64)

    max_pv = gpu.gpu_build_and_factor_exact_sel_sd(
        M_sub, D_sub, NL, ctypes.c_uint64(SD),
        cp(sel_map), cp(oid_max_deg),
        cp(pr_s), cp(ps_s), cp(pt_s), cp(pg_s),
        cp(row_v3), cp(piv_row), cp(piv_v), cp(inv_diag),
        cp(LU_host),
    )
    dt = time.time() - t0
    print(f">>> FACTORED v1 d_L={d_L} ({NL}x{NL}) ON RTX 4090 IN {dt:.2f}s!! (max_pv={max_pv}, sum_pv={int(np.sum(piv_v))}) <<<", flush=True)
    print(f"    row_v3 hist = {dict(zip(*np.unique(row_v3, return_counts=True)))}", flush=True)
    print(f"    piv_v  hist = {dict(zip(*np.unique(piv_v, return_counts=True)))}", flush=True)
    assert max_pv >= 0, f"LU failed with rc={max_pv}!"

    # Always save compact LU metadata (even when SL4_NO_SAVE_LU=1 skips the large .npy matrix!)
    os.makedirs(CACHE_DIR, exist_ok=True)
    tmp_meta = lu_meta + ".tmp.npz"
    np.savez(
        tmp_meta,
        piv_row=piv_row, piv_v=piv_v, inv_diag=inv_diag, row_v3=row_v3,
        max_pv=np.array(max_pv, dtype=np.int64),
        d_L=np.array(d_L, dtype=np.int64),
        NL=np.array(NL, dtype=np.int64),
        nL=np.array(nL, dtype=np.int64),
        scale_den=np.array(SD, dtype=np.int64),
        MOD=np.array(MOD, dtype=np.int64),
        prep_v1_fp=np.array(recomp_fp),
    )
    os.replace(tmp_meta, lu_meta)
    if os.environ.get("SL4_NO_SAVE_LU") != "1":
        tmp_npy = lu_npy + ".tmp.npy"
        np.save(tmp_npy, LU_host)
        os.replace(tmp_npy, lu_npy)
    del LU_host
    return NL, nL, piv_row, piv_v, inv_diag, row_v3, max_pv


def lift_one_M(P, gpu, cpu, d_L, NL, nL, piv_row, row_div, max_pv, M_deg, max_bgs_iters=28, target_vE=21):
    t0 = time.time()
    cp = lambda a: a.ctypes.data_as(ctypes.c_void_p)
    n_orb = P['n_orb3']
    Phi0_full = P['Phi0_full']
    bdy4_terms = P['bdy4_terms']

    tr, _, pi, pj, pk, _, _, _, pg, degs = triple_index_map(M_deg)
    D = len(tr)
    L_r = [r for r, d in enumerate(degs) if 1 <= d <= d_L]
    H_r = [r for r, d in enumerate(degs) if d > d_L]
    assert len(L_r) == nL

    print(f"\n===========================================================================", flush=True)
    print(f"=== RTX 4090 v1 (1/9-FREE!) OVERCONVERGENT LIFT: M_deg={M_deg} (D={D}, d_L={d_L}) ===", flush=True)
    print(f"===========================================================================", flush=True)

    def apply_3U(Phi_u64):
        V_out = np.zeros((n_orb, D), dtype=np.uint64)
        rc = gpu.gpu_apply_9U_mod3k(M_deg, D, cp(pi), cp(pj), cp(pk), cp(pg), cp(Phi_u64), cp(V_out))
        assert rc == 0, f"gpu_apply_9U_mod3k failed: {rc}"
        return V_out

    def solve_L(R_L_u64):
        rhs = np.ascontiguousarray(R_L_u64.reshape(-1))
        if not np.all(rhs % row_div == 0):
            return -99, None
        rhs = np.ascontiguousarray(rhs // row_div)
        dL = np.zeros(NL, dtype=np.uint64)
        bad = gpu.gpu_lu_solve_mod3k(cp(piv_row), cp(rhs), cp(dL))
        return bad, dL.reshape(n_orb, nL)

    # Start Phi = 3^{sh_tot} * Phi_0^*
    sh_tot = max(3, max_pv + 2)
    Phi = np.zeros((n_orb, D), dtype=np.uint64)
    Phi[:, 0] = ((Phi0_full.astype(object) * POW3[sh_tot]) % MOD).astype(np.uint64)

    # Phase 1: Pure Exact Defect-Correction Block-Gauss-Seidel!
    stalled = 0
    prev_vE = -1
    U_cur = apply_3U(Phi)
    for it in range(max_bgs_iters):
        E = ((Phi.astype(object) * SD - U_cur.astype(object)) % MOD).astype(np.uint64)
        E[:, 0] = 0
        vE = min_v3_arr(E)
        vd = [min_v3_arr(E[:, [r for r, d in enumerate(degs) if d == dd]]) for dd in range(1, min(M_deg, 8))]
        print(f"  [M={M_deg}] BGS iter {it:2d}: min v_3(3*Phi - 3*U) = {vE:2d}/24 (unscaled={vE - 1 - sh_tot:2d}), deg1..={vd}", flush=True)
        if vE >= target_vE:
            print(f"  >>> CONVERGED DIRECTLY IN {it} PURE BGS ITERATIONS ({time.time()-t0:.1f}s)!! <<<", flush=True)
            break
        if vE <= prev_vE:
            stalled += 1
        else:
            stalled = 0
        prev_vE = vE
        if stalled >= 2:
            print(f"  [M={M_deg}] Plain BGS plateaued at vE={vE} -> engaging Restarted 3-Adic Krylov!", flush=True)
            break

        # Step 1: Update L_r using exact LU^{-1}(-E_L)!
        neg_EL = ((-E[:, L_r].astype(object)) % MOD).astype(np.uint64)
        bad, dL = solve_L(neg_EL)
        if bad != 0:
            print(f"    LU solve hit bad={bad} -> bumping sh_tot += 2!", flush=True)
            sh_tot += 2
            Phi = ((Phi.astype(object) * 9) % MOD).astype(np.uint64)
            U_cur = ((U_cur.astype(object) * 9) % MOD).astype(np.uint64)
            stalled = 0
            continue
        Phi[:, L_r] = ((Phi[:, L_r].astype(object) + dL.astype(object)) % MOD).astype(np.uint64)
        # Step 2: Update H_r via U(Phi_mid) // 3!
        U_mid = apply_3U(Phi)
        if not np.all(U_mid[:, H_r] % SD == 0):
            print(f"    H not div by {SD} (min={min_v3_arr(U_mid[:, H_r])}) -> bumping sh_tot += 1!", flush=True)
            sh_tot += 1
            Phi = ((Phi.astype(object) * 3) % MOD).astype(np.uint64)
            U_cur = apply_3U(Phi)
            stalled = 0
            continue
        Phi[:, H_r] = U_mid[:, H_r] // np.uint64(SD)
        U_cur = apply_3U(Phi)

    # Phase 2 (fallback if plain BGS didn't reach target_vE): Restarted 3-Adic Krylov!
    E_chk = ((Phi.astype(object) * SD - U_cur.astype(object)) % MOD).astype(np.uint64)
    E_chk[:, 0] = 0
    if min_v3_arr(E_chk) < target_vE:
        deg_reps = [next(r for r, d_ in enumerate(degs) if d_ == d) for d in range(1, M_deg)]
        base_samples = []
        for oi in range(0, n_orb, max(1, n_orb // 50)):
            for r in deg_reps:
                base_samples.append((oi, r))
                if len(base_samples) >= 200: break
            if len(base_samples) >= 200: break

        def pick_active_samples(rs_list):
            chosen = set(base_samples)
            for R_arr in (rs_list[-1], rs_list[0]):
                v_est = np.full(R_arr.shape, 24, dtype=np.int32)
                tmp = R_arr.copy()
                nz = (tmp != 0)
                v_est[nz] = 0
                for k_ in range(1, 20):
                    div = nz & (tmp % 3 == 0)
                    if not np.any(div): break
                    tmp[div] //= 3
                    v_est[div] = k_
                v_est[:, 0] = 24
                flat_order = np.argsort(v_est.reshape(-1))[:400]
                for idx_f in flat_order:
                    oi_, r_ = divmod(int(idx_f), D)
                    if v_est[oi_, r_] < 24:
                        chosen.add((oi_, r_))
            return sorted(chosen)

        def solve_krylov_combo(xs_sub, rs_sub, K_s, samp_idx):
            m_use = len(xs_sub)
            M_s = POW3[K_s]; m_v = m_use - 1; n_rows = len(samp_idx)
            r0_v = [int(rs_sub[0][oi, r]) % M_s for oi, r in samp_idx]
            Aug = [[(int(rs_sub[j][oi, r]) - r0_v[i]) % M_s for j in range(1, m_use)] + [(-r0_v[i]) % M_s] for i, (oi, r) in enumerate(samp_idx)]
            col_perm = list(range(m_v))
            pivs = []; rp = 0
            for step in range(m_v):
                bv = K_s + 1; pr = -1; pc = -1
                for c in range(step, m_v):
                    for r in range(rp, n_rows):
                        u = Aug[r][c]
                        if u:
                            v = v3_int(u, bv)
                            if v < bv: bv = v; pr = r; pc = c
                            if bv == 0: break
                    if bv == 0: break
                if pr == -1 or bv >= K_s - 2: break
                if pr != rp: Aug[rp], Aug[pr] = Aug[pr], Aug[rp]
                if pc != step:
                    col_perm[step], col_perm[pc] = col_perm[pc], col_perm[step]
                    for r in range(n_rows): Aug[r][step], Aug[r][pc] = Aug[r][pc], Aug[r][step]
                pv = POW3[bv]; inv_u = pow(Aug[rp][step] // pv, -1, M_s)
                for r in range(rp + 1, n_rows):
                    u = Aug[r][step]
                    if u:
                        fac = ((u // pv) * inv_u) % M_s
                        Aug[r] = [(Aug[r][c] - fac * Aug[rp][c]) % M_s for c in range(m_v + 1)]
                pivs.append((rp, step, bv, inv_u)); rp += 1
            rem_v = min((v3_int(Aug[r][m_v], K_s) for r in range(rp, n_rows)), default=K_s)
            al_p = [0] * m_v; rhs_k = [Aug[r][m_v] for r in range(n_rows)]; sh_k = 0
            for r, pc, bv, inv_u in reversed(pivs):
                val = rhs_k[r]
                for c in range(pc + 1, m_v):
                    if Aug[r][c] and al_p[c]: val = (val - Aug[r][c] * al_p[c]) % M_s
                if bv > 0:
                    vc = v3_int(val, K_s)
                    if vc < bv:
                        add_s = bv - vc; sh_k += add_s; mul = POW3[add_s]
                        al_p = [(z * mul) % M_s for z in al_p]; rhs_k = [(z * mul) % M_s for z in rhs_k]; val = (val * mul) % M_s
                    al_p[pc] = ((val // POW3[bv]) * inv_u) % M_s
                else:
                    al_p[pc] = (val * inv_u) % M_s
            al = [0] * m_v
            for idx_p, orig_c in enumerate(col_perm):
                al[orig_c] = al_p[idx_p]
            c_coeffs = [(POW3[sh_k] - sum(al)) % MOD] + [z % MOD for z in al]
            return c_coeffs, sh_k, rem_v, [v for _, _, v, _ in pivs]

        m_k = 7
        for restart in range(6):
            E = ((Phi.astype(object) * SD - U_cur.astype(object)) % MOD).astype(np.uint64)
            E[:, 0] = 0
            vE = min_v3_arr(E)
            print(f"\n  [M={M_deg}] Krylov Restart {restart}: min v_3(3*Phi - 3*U) = {vE:2d}/24 (unscaled={vE - 1 - sh_tot:2d})", flush=True)
            if vE >= target_vE:
                break
            # Always normalize B to v_3(B) = 8 so Krylov has full headroom up to valid precision!
            target_B_v = 8
            shift_up = target_B_v - vE  # >0 shifts up, <0 divides out 3^{-shift_up}!
            if shift_up >= 0:
                B = (((-E.astype(object)) * POW3[shift_up]) % MOD).astype(np.uint64)
                K_valid = 24
            else:
                div_s = -shift_up
                B = ((((-E.astype(object)) % MOD) // POW3[div_s]) % MOD).astype(np.uint64)
                K_valid = 24 - div_s
            B[:, 0] = 0
            C = np.zeros((n_orb, D), dtype=np.uint64)
            xs = []; rs = []
            Uc_prev = np.zeros((n_orb, D), dtype=np.uint64)
            for k in range(m_k):
                R1_L = ((B[:, L_r].astype(object) + Uc_prev[:, L_r].astype(object) - C[:, L_r].astype(object) * SD) % MOD).astype(np.uint64)
                bad, dL = solve_L(R1_L)
                if bad != 0:
                    print(f"    Krylov step {k}: stopping early (LU bad={bad})!", flush=True)
                    break
                C_mid = C.copy()
                C_mid[:, L_r] = ((C[:, L_r].astype(object) + dL.astype(object)) % MOD).astype(np.uint64)
                U2 = apply_3U(C_mid)
                num_H = ((U2[:, H_r].astype(object) + B[:, H_r].astype(object)) % MOD).astype(np.uint64)
                if not np.all(num_H % SD == 0):
                    print(f"    Krylov step {k}: stopping early (H not div by {SD})!", flush=True)
                    break
                Nx = C_mid.copy()
                Nx[:, H_r] = num_H // np.uint64(SD)
                R = ((Nx.astype(np.int64) - C.astype(np.int64)) % MOD).astype(np.uint64)
                mvR = min_v3_arr(R)
                xs.append(C.copy()); rs.append(R)
                C = Nx
                print(f"    Krylov step {k}: min_v3(R) = {mvR:2d}", flush=True)
                if mvR <= 2:
                    break
                if k < m_k - 1:
                    Uc_prev = apply_3U(C)

            samp_idx = pick_active_samples(rs)
            best = None
            K_hi = min(22, K_valid - 1)
            for m_use in range(4, len(xs) + 1):
                for K_s in sorted({max(12, K_hi - 1), K_hi}):
                    c_coeffs, sh_k, samp_rem, pv_list = solve_krylov_combo(xs[:m_use], rs[:m_use], K_s, samp_idx)
                    R_comb = np.zeros((n_orb, D), dtype=object)
                    for kk in range(m_use):
                        ck = c_coeffs[kk]
                        if ck: R_comb = (R_comb + ck * rs[kk].astype(object)) % MOD
                    glob_rem = min_v3_arr(R_comb.astype(np.uint64))
                    gain = glob_rem - sh_k - target_B_v
                    print(f"      cand m={m_use}, K_s={K_s}: samp_rem={samp_rem}, GLOBAL_rem={glob_rem}, sh_k={sh_k}, gain={gain:+d}, pivs={pv_list}", flush=True)
                    if best is None or (gain, glob_rem, -sh_k) > (best[0], best[1], -best[2]):
                        best = (gain, glob_rem, sh_k, m_use, c_coeffs)
            gain, glob_rem, sh_k, m_use, c_coeffs = best
            if gain <= 0:
                print(f"    Krylov gain={gain} <= 0 -> stopping!", flush=True)
                break
            D_arr = np.zeros((n_orb, D), dtype=object)
            for k in range(m_use):
                ck = c_coeffs[k]
                if ck: D_arr = (D_arr + ck * xs[k].astype(object)) % MOD
            tot_sh = sh_k + shift_up
            mv_D = min_v3_arr(D_arr.astype(np.uint64))
            print(f"    >>> SELECTED m={m_use}: GLOBAL_rem={glob_rem}, sh_k={sh_k}, tot_sh={tot_sh}, mv_D={mv_D}, gain={gain:+d} <<<", flush=True)
            if tot_sh >= 0:
                if mv_D >= tot_sh: Delta = (D_arr // POW3[tot_sh]) % MOD
                else:
                    bump = tot_sh - mv_D; sh_tot += bump
                    Phi = ((Phi.astype(object) * POW3[bump]) % MOD).astype(np.uint64)
                    Delta = (D_arr // POW3[mv_D]) % MOD
            else:
                Delta = (D_arr * POW3[-tot_sh]) % MOD
            Phi = ((Phi.astype(object) + Delta) % MOD).astype(np.uint64)
            U_cur = apply_3U(Phi)

    # Final U_3'' residual check (report BOTH scaled and unscaled valuations honestly)!
    E_fin = ((Phi.astype(object) * SD - U_cur.astype(object)) % MOD).astype(np.uint64)
    min_res = min_v3_arr(E_fin)
    K_eff = min_res - 1
    K_unsc = K_eff - sh_tot
    print(f"\n>>> [M={M_deg}] FINAL RESIDUAL: min v_3(3*Phi - 3*U_3''(Phi)) = {min_res}/24 -> K_eff={K_eff} (UNSCALED = {K_unsc} TERNARY DIGITS!!) <<<", flush=True)
    assert K_unsc >= M_deg + 1, f"Lift failed acceptance threshold: min_res={min_res}, K_unsc={K_unsc} < {M_deg + 1}"
    mv_by_deg = [min((v3_int(int(Phi[oi, r])) for oi in range(n_orb) for r, d_ in enumerate(degs) if d_ == d), default=24) - sh_tot for d in range(M_deg)]
    print(f">>> [M={M_deg}] min v_3(Phi) unscaled by deg d=0..{M_deg-1}: {mv_by_deg} <<<", flush=True)

    # Exact delta^3(Phi) check across ALL 1,719 4-cell orbits (filtered-quotient valuation) via batched C+OpenMP!
    tb4 = time.time()
    Phi_u = np.ascontiguousarray(Phi, dtype=np.uint64)
    b_mats_l = []; b_src_l = []; b_coef_l = []; b_ptr = [0]
    for terms in bdy4_terms:
        for coef, gf, oid3 in terms:
            b_mats_l.append(conj_D3_mod3k(gf))
            b_src_l.append(oid3)
            b_coef_l.append(coef)
        b_ptr.append(len(b_src_l))
    b_mats_a = np.ascontiguousarray(b_mats_l, dtype=np.uint64)
    b_src_a = np.ascontiguousarray(b_src_l, dtype=np.int32)
    b_coef_a = np.array(b_coef_l, dtype=object)
    out_b4 = np.zeros((len(b_src_l), D), dtype=np.uint64)
    cpu.apply_vec_batch_mod3k(
        len(b_src_l), cp(b_mats_a), cp(b_src_a),
        M_deg, D, cp(pi), cp(pj), cp(pk), cp(pg),
        cp(Phi_u), cp(out_b4),
    )
    weighted_b4 = (b_coef_a[:, None] * out_b4.astype(object)) % MOD
    acc_b4 = np.add.reduceat(weighted_b4, b_ptr[:-1], axis=0) % MOD
    deg_cols = [[r for r, d in enumerate(degs) if d == dd] for dd in range(M_deg)]
    min_b4_v = [min_v3_arr(acc_b4[:, cols]) for cols in deg_cols]
    b4_unsc = [v - sh_tot for v in min_b4_v]
    print(f">>> [M={M_deg}] VERIFIED delta^3(Phi) across ALL {len(bdy4_terms)} 4-cell orbits ({time.time()-tb4:.2f}s)!! <<<", flush=True)
    print(f">>> [M={M_deg}] delta^3(Phi) UNSCALED min v_3 by deg d=0..{M_deg-1}: {b4_unsc} <<<", flush=True)
    for d_i in range(M_deg):
        req = M_deg - d_i - 2 - (max_pv if d_i <= d_L else 0)
        assert b4_unsc[d_i] >= req, f"delta^3 filtered defect too small at d={d_i}: {b4_unsc[d_i]} < {req}"

    # Exact stabilizer equivariance check across ALL 4,338 non-identity stabilizer elements via batched C+OpenMP!
    I4 = ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
    assert 'orbs_G3_stabs' in P, "Preparation missing required orbs_G3_stabs inventory!"
    assert len(bdy4_terms) == 1719, f"Expected 1719 4-cell orbits, got {len(bdy4_terms)}"
    tsb = time.time()
    orbs_stabs = P['orbs_G3_stabs']
    st_mats_l = []; st_src_l = []; st_sgn_l = []
    for oid3, st_list in enumerate(orbs_stabs):
        for g_st, s_ori, e_st in st_list:
            if g_st == I4:
                continue
            st_mats_l.append(conj_D3_mod3k(g_st))
            st_src_l.append(oid3)
            st_sgn_l.append(s_ori * e_st)
    n_stab_checked = len(st_src_l)
    assert n_stab_checked == 4338, f"Expected 4338 non-identity stabilizers, got {n_stab_checked}"
    st_mats_a = np.ascontiguousarray(st_mats_l, dtype=np.uint64)
    st_src_a = np.ascontiguousarray(st_src_l, dtype=np.int32)
    st_sgn_a = np.array(st_sgn_l, dtype=object)
    out_st = np.zeros((n_stab_checked, D), dtype=np.uint64)
    cpu.apply_vec_batch_mod3k(
        n_stab_checked, cp(st_mats_a), cp(st_src_a),
        M_deg, D, cp(pi), cp(pj), cp(pk), cp(pg),
        cp(Phi_u), cp(out_st),
    )
    diff_st = (out_st.astype(object) - st_sgn_a[:, None] * Phi_u[st_src_a].astype(object)) % MOD
    min_st_v = [min_v3_arr(diff_st[:, cols]) for cols in deg_cols]
    stab_unsc = [v - sh_tot for v in min_st_v]
    print(f">>> [M={M_deg}] VERIFIED stabilizer equivariance across ALL {n_stab_checked} non-identity stabilizers ({time.time()-tsb:.2f}s)!! <<<", flush=True)
    print(f">>> [M={M_deg}] stab defect UNSCALED min v_3 by deg d=0..{M_deg-1}: {stab_unsc} <<<", flush=True)
    for d_i in range(M_deg):
        req = M_deg - d_i - 2 - (max_pv if d_i <= d_L else 0)
        assert stab_unsc[d_i] >= req, f"stab filtered defect too small at d={d_i}: {stab_unsc[d_i]} < {req}"

    # Build deterministic mathematical payload BEFORE opening file (no wall-clock timer inside hashed pickle!)
    elapsed_s = float(time.time() - t0)
    payload = {
        'Phi': Phi, 'M_deg': M_deg, 'D': D, 'sh_tot': sh_tot,
        'min_res_scaled': min_res, 'K_eff': K_eff, 'K_unscaled': K_unsc,
        'min_phi_unscaled_by_deg': mv_by_deg,
        'min_b4_unscaled': b4_unsc, 'min_stab_unscaled': stab_unsc,
        'n_stab_checked': n_stab_checked, 'prep_v1_fp': P.get('prep_v1_fp', ''),
        'triples': tr, 'scale_den': SD,
    }
    phi_out = os.path.join(CACHE_DIR, f"Phi_sl4_112_p3_v1_M{M_deg}.pkl")
    tmp_out = phi_out + ".tmp"
    with open(tmp_out, "wb") as f:
        pickle.dump(payload, f)
    os.replace(tmp_out, phi_out)
    # Record non-hashed wall-clock run log separately (R2.2)
    timing_log = os.path.join(CACHE_DIR, f"Phi_sl4_112_p3_v1_M{M_deg}.timing.json")
    tmp_timing = timing_log + ".tmp"
    with open(tmp_timing, "w", encoding="utf-8") as f:
        json.dump({'M_deg': M_deg, 'D': D, 'd_L': d_L, 'elapsed_ms': int(round(elapsed_s * 1000.0))}, f, indent=2)
    os.replace(tmp_timing, timing_log)
    print(f"SAVED {phi_out} in {elapsed_s:.1f}s!!", flush=True)
    return phi_out


def main():
    args = sys.argv[1:]
    d_L = 1
    lu_only = False
    M_list = []
    i = 0
    while i < len(args):
        if args[i] == "--dL":
            d_L = int(args[i + 1])
            i += 2
        elif args[i] == "--lu-only":
            lu_only = True
            i += 1
        else:
            M_list.append(int(args[i]))
            i += 1
    if not M_list and not lu_only:
        M_list = [8]

    with open(PREP_V1, "rb") as f:
        P = pickle.load(f)
    assert P['scale_den'] == SD
    from sl4_p3_112_prep_v1 import validate_hecke_csr_arrays
    csr = validate_hecke_csr_arrays(P)

    cpu = ctypes.CDLL(CPU_LIB)
    gpu = ctypes.CDLL(GPU_LIB)
    cp = lambda a: a.ctypes.data_as(ctypes.c_void_p)

    n_orb = csr['n_orb']; n_slots = csr['n_slots']
    tot_pairs = csr['n_br']; n_tau = csr['n_tau']
    n_states = csr['n_states']
    rc = gpu.gpu_init_prep(
        n_orb, n_slots, tot_pairs, n_tau, n_states,
        cp(csr['slot_oid_ptr']), cp(csr['slot_oids']),
        cp(csr['slot_outer_m16']), cp(csr['slot_gr_r0']), cp(csr['slot_gr_r1']), cp(csr['slot_orb_scale']),
        cp(csr['tau_ptr']), cp(csr['tau_delta_m16']), cp(csr['tau_gt_rows']),
        cp(csr['tau_wt']), cp(csr['tau_oit']), cp(csr['tau_cmod']),
        cp(csr['u_lut_idx']), cp(csr['u_lut_lam']),
        cp(csr['st_col_oid']), cp(csr['st_sgn']), cp(csr['st_mats16']),
    )
    assert rc == 0

    NL, nL, piv_row, piv_v, inv_diag, row_v3, max_pv = build_or_load_lu_v1(P, gpu, d_L)
    if lu_only:
        print(f"LU-only benchmark complete for d_L={d_L} (NL={NL}, max_pv={max_pv}).", flush=True)
        return
    row_div = np.array([POW3[int(v)] for v in row_v3], dtype=np.uint64)

    for M_deg in M_list:
        lift_one_M(P, gpu, cpu, d_L, NL, nL, piv_row, row_div, max_pv, M_deg)


if __name__ == "__main__":
    main()
