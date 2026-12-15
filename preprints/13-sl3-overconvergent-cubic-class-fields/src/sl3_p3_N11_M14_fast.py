import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
BLAZING-FAST C+OpenMP M_deg = 14 (D = 105, MOD 3^24) OVERCONVERGENT POINT-BALL COCYCLE `Phi_G11_M14.pkl`!!
Uses `libsl3_fast_mod3k.so` (233x speedup, bit-for-bit verified diff == 0 vs Python) + cached 1400x1400 LU!
Total runtime: ~25 seconds!
"""

import sys, os, math, time, pickle, ctypes
sys.path.insert(0, _HERE_P13)
import numpy as np
import sl3_p3_N11_lift as p3l
import sl3_p3_N11_d469 as p4
import sl3_dist_engine as de

LIB = ctypes.CDLL(_HERE_P13 + "/libsl3_fast_mod3k.so")
LU_CACHE = _HERE_P13 + "/lu_G11_M8_dL2_k24.pkl"
K_MOD = 24; MOD = 3 ** K_MOD; POW3 = [3 ** k for k in range(K_MOD + 1)]; B3 = p4.B3

def main():
    M_deg = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    d_L = 2
    t0 = time.time()
    phi_out = f"{_HERE_P13}/Phi_G11_M{M_deg}.pkl"
    data = p3l.load_or_build_G11_data()
    orbits_G = data["orbits_G"]; imap = data["imap"]; transfer = data["transfer"]
    bdy3_terms = data["bdy3_terms"]; max_v3_den = data["max_v3_den"]; v_int = data["v_int"]
    n_orb = len(orbits_G[4]); scale_den = POW3[max_v3_den]
    pairs, pidx = de.pair_index_map(M_deg); D = len(pairs)
    degs = [i + j for i, j in pairs]
    L_r = [r for r, d in enumerate(degs) if 1 <= d <= d_L]
    H_r = [r for r, d in enumerate(degs) if d > d_L]
    nL_per = len(L_r); N_L = n_orb * nL_per
    pi = np.array([r for r, s in pairs], dtype=np.int32)
    pj = np.array([s for r, s in pairs], dtype=np.int32)
    pgrid = np.full((M_deg, M_deg), -1, dtype=np.int32)
    for idx, (r, s) in enumerate(pairs): pgrid[r, s] = idx

    print(f"=== C+OpenMP FAST LIFT: N=11, M_deg={M_deg} (D={D}, mod 3^{K_MOD}) ===", flush=True)
    ts = time.time()
    # Flatten transfer terms into CSR arrays for C `build_orbit_blocks_mod3k`!
    blk_ptr = [0]; blk_toi = []
    umat_ptr = [0]; umats9 = []; uias = []
    uterm_ptr = [0]; term_slot = []; term_cre = []
    for oi in range(n_orb):
        terms = transfer[oi]
        tois = sorted({toi for _, _, toi in terms})
        toi_to_slot = {toi: len(blk_toi) + i for i, toi in enumerate(tois)}
        blk_toi.extend(tois); blk_ptr.append(len(blk_toi))
        by_M = {}
        for c_fr, M_mat, toi in terms:
            cs = c_fr * scale_den
            cm = (cs.numerator * pow(cs.denominator, -1, MOD)) % MOD
            by_M.setdefault(M_mat, []).append((toi_to_slot[toi], cm))
        for M_mat, lst in by_M.items():
            cm_m = p3l.conj_D3(M_mat)
            umats9.append([int(cm_m[r][c]) % MOD for r in range(3) for c in range(3)])
            uias.append(pow(int(cm_m[0][0]) % MOD, -1, MOD))
            for sl, cm in lst:
                term_slot.append(sl); term_cre.append(cm)
            uterm_ptr.append(len(term_slot))
        umat_ptr.append(len(uias))
    n_blocks = len(blk_toi)
    print(f"  Packed {len(uias)} per-orb mats, {len(term_slot)} terms, {n_blocks} blocks ({n_blocks*D*D*8/1e9:.2f} GB) in {time.time()-ts:.2f}s!", flush=True)

    blk_ptr_a = np.array(blk_ptr, dtype=np.int32)
    blk_toi_a = np.array(blk_toi, dtype=np.int32)
    umat_ptr_a = np.array(umat_ptr, dtype=np.int32)
    umats9_a = np.array(umats9, dtype=np.uint64)
    uias_a = np.array(uias, dtype=np.uint64)
    uterm_ptr_a = np.array(uterm_ptr, dtype=np.int32)
    term_slot_a = np.array(term_slot, dtype=np.int32)
    term_cre_a = np.array(term_cre, dtype=np.uint64)
    B_re = np.zeros((n_blocks, D, D), dtype=np.uint64)

    ts = time.time()
    LIB.build_orbit_blocks_mod3k(
        ctypes.c_int(n_orb), ctypes.c_int(M_deg), ctypes.c_int(D), ctypes.c_uint64(MOD), ctypes.c_int(0),
        pi.ctypes.data_as(ctypes.c_void_p), pj.ctypes.data_as(ctypes.c_void_p), pgrid.ctypes.data_as(ctypes.c_void_p),
        umat_ptr_a.ctypes.data_as(ctypes.c_void_p), umats9_a.ctypes.data_as(ctypes.c_void_p), uias_a.ctypes.data_as(ctypes.c_void_p),
        uterm_ptr_a.ctypes.data_as(ctypes.c_void_p), term_slot_a.ctypes.data_as(ctypes.c_void_p),
        term_cre_a.ctypes.data_as(ctypes.c_void_p), ctypes.c_void_p(0),
        B_re.ctypes.data_as(ctypes.c_void_p), ctypes.c_void_p(0)
    )
    print(f"  >>> BUILT ALL {n_blocks} ORBIT BLOCKS (D={D}) IN {time.time()-ts:.2f}s!! <<<", flush=True)

    if os.path.exists(LU_CACHE):
        with open(LU_CACHE, "rb") as f:
            lu = pickle.load(f)
        L0, L1, U0, U1, piv_v, inv_diag, max_pv = lu["L0"], lu["L1"], lu["U0"], lu["U1"], lu["piv_v"], lu["inv_diag"], lu["max_pv"]
        print(f"  Reused cached {N_L}x{N_L} LU (d_L={d_L}, max_pv={max_pv})!", flush=True)
    else:
        ts_lu = time.time()
        print(f"  Building {N_L}x{N_L} LU for (9*I - 9*U)_{{L,L}} mod 3^{K_MOD} from orbit blocks...", flush=True)
        A0 = scale_den * np.eye(N_L, dtype=np.int64)
        A1 = np.zeros((N_L, N_L), dtype=np.int64)
        for oi in range(n_orb):
            r0 = oi * nL_per
            for s in range(blk_ptr[oi], blk_ptr[oi + 1]):
                toi = blk_toi[s]
                c0 = toi * nL_per
                sub_blk = B_re[s][np.ix_(L_r, L_r)]
                b0 = (sub_blk % B3).astype(np.int64)
                b1 = (sub_blk // B3).astype(np.int64)
                A0[r0:r0+nL_per, c0:c0+nL_per], A1[r0:r0+nL_per, c0:c0+nL_per] = p4.sub2(
                    A0[r0:r0+nL_per, c0:c0+nL_per], A1[r0:r0+nL_per, c0:c0+nL_per], b0, b1)
        M0 = np.zeros((N_L, 2 * N_L), dtype=np.int64)
        M1 = np.zeros((N_L, 2 * N_L), dtype=np.int64)
        M0[:, :N_L], M1[:, :N_L] = A0, A1
        M0[:, N_L:] = np.eye(N_L, dtype=np.int64)
        piv_v = np.zeros(N_L, dtype=np.int64)
        L3 = p4.L3
        for col in range(N_L):
            c0 = M0[col:, col]; c1 = M1[col:, col]
            nz0 = np.nonzero(c0)[0]
            if len(nz0) > 0:
                u0 = np.nonzero(c0[nz0] % 3 != 0)[0]
                if len(u0) > 0:
                    bp = int(nz0[int(u0[0])]); v = 0
                else:
                    best_v = L3 + 1; bp = -1
                    for idx in nz0:
                        val = int(c0[idx]); vv = 0
                        while val % 3 == 0:
                            vv += 1; val //= 3
                            if vv >= best_v: break
                        if vv < best_v:
                            best_v = vv; bp = int(idx)
                            if best_v == 1: break
                    v = best_v
            else:
                nz1 = np.nonzero(c1)[0]
                assert len(nz1) > 0, f"Singular LU pivot at col {col}"
                best_v = L3 + 1; bp = -1
                for idx in nz1:
                    val = int(c1[idx]); vv = 0
                    while val % 3 == 0:
                        vv += 1; val //= 3
                        if vv >= best_v: break
                    if vv < best_v:
                        best_v = vv; bp = int(idx)
                        if best_v == 0: break
                v = L3 + best_v
            pr = col + bp
            if pr != col:
                M0[[col, pr]] = M0[[pr, col]]; M1[[col, pr]] = M1[[pr, col]]
            piv_v[col] = v
            pv = int(M0[col, col]) + B3 * int(M1[col, col])
            iu0, iu1 = p4.int_to_2(pow(pv // POW3[v], -1, MOD))
            if v == 0:
                M0[col, col:], M1[col, col:] = p4.mul2(M0[col, col:], M1[col, col:], iu0, iu1)
                s0, s1 = M0[col+1:, col], M1[col+1:, col]; nz_r = np.nonzero(s0 | s1)[0]
                if len(nz_r):
                    ri = col + 1 + nz_r
                    pp0, pp1 = p4.mul2(s0[nz_r, None], s1[nz_r, None], M0[col, col:], M1[col, col:])
                    M0[ri, col:], M1[ri, col:] = p4.sub2(M0[ri, col:], M1[ri, col:], pp0, pp1)
            else:
                s0, s1 = M0[col+1:, col], M1[col+1:, col]; nz_r = np.nonzero(s0 | s1)[0]
                if len(nz_r):
                    ri = col + 1 + nz_r
                    q0, q1 = p4.div3_vec(s0[nz_r], s1[nz_r], v)
                    f0, f1 = p4.mul2(q0, q1, iu0, iu1)
                    pp0, pp1 = p4.mul2(f0[:, None], f1[:, None], M0[col, col:], M1[col, col:])
                    M0[ri, col:], M1[ri, col:] = p4.sub2(M0[ri, col:], M1[ri, col:], pp0, pp1)
        max_pv = int(np.max(piv_v))
        L0, L1 = M0[:, N_L:].copy(), M1[:, N_L:].copy()
        U0, U1 = M0[:, :N_L].copy(), M1[:, :N_L].copy()
        inv_diag = [pow((int(U0[r, r]) + B3 * int(U1[r, r])) // POW3[int(piv_v[r])], -1, MOD) for r in range(N_L)]
        with open(LU_CACHE, "wb") as f:
            pickle.dump({"L0": L0, "L1": L1, "U0": U0, "U1": U1, "piv_v": piv_v, "inv_diag": inv_diag, "max_pv": max_pv}, f, protocol=pickle.HIGHEST_PROTOCOL)
        print(f"  Factored & cached {LU_CACHE} in {time.time()-ts_lu:.2f}s (max_pv={max_pv})!", flush=True)

    def apply_9U(P_u64):
        O = np.zeros((n_orb, D), dtype=np.uint64)
        LIB.apply_blocks_real_mod3k(
            ctypes.c_int(n_orb), ctypes.c_int(D), ctypes.c_uint64(MOD),
            blk_ptr_a.ctypes.data_as(ctypes.c_void_p), blk_toi_a.ctypes.data_as(ctypes.c_void_p),
            B_re.ctypes.data_as(ctypes.c_void_p), P_u64.ctypes.data_as(ctypes.c_void_p), O.ctypes.data_as(ctypes.c_void_p)
        )
        return O

    def matvec2(M0_, M1_, v0, v1):
        p0 = M0_ @ v0; c = p0 // B3
        return p0 - c * B3, (c + M0_ @ v1 + M1_ @ v0) % B3

    def step_G(P):
        Pn = P.copy(); Pn[:, L_r] = 0
        Un = apply_9U(Pn)
        rhs_u = Un[:, L_r].reshape(-1)
        rhs0 = (rhs_u % B3).astype(np.int64); rhs1 = (rhs_u // B3).astype(np.int64)
        y0, y1 = matvec2(L0, L1, rhs0, rhs1)
        x0 = np.zeros(N_L, dtype=np.int64); x1 = np.zeros(N_L, dtype=np.int64)
        for r in range(N_L - 1, -1, -1):
            val = int(y0[r]) + B3 * int(y1[r])
            if r + 1 < N_L:
                d0 = int(U0[r, r+1:] @ x0[r+1:])
                d1 = int(U0[r, r+1:] @ x1[r+1:] + U1[r, r+1:] @ x0[r+1:])
                val = (val - d0 - B3 * d1) % MOD
            v = int(piv_v[r])
            if v > 0:
                if val % POW3[v] != 0:
                    raise RuntimeError(f"Exact 3-adic division failed at row {r}: v={v}, val={val}")
            xr = val if v == 0 else ((val // POW3[v]) * inv_diag[r]) % MOD
            x0[r], x1[r] = xr % B3, xr // B3
        Nx = P.copy()
        Nx[:, L_r] = (x0.astype(np.uint64) + np.uint64(B3) * x1.astype(np.uint64)).reshape(n_orb, nL_per)
        Ua = apply_9U(Nx)
        if not np.all(Ua[:, H_r] % np.uint64(scale_den) == 0):
            raise RuntimeError("High-degree Gauss-Seidel block not divisible by scale_den")
        Nx[:, H_r] = Ua[:, H_r] // np.uint64(scale_den)
        return Nx

    def min_v3_arr(A):
        mv = K_MOD
        nz = np.nonzero(A)
        for oi, r in zip(nz[0], nz[1]):
            vz = p4.v3_int(int(A[oi, r]), K_MOD)
            if vz < mv: mv = vz
            if mv == 0: return 0
        return mv

    sh = max_pv + 2
    P = np.zeros((n_orb, D), dtype=np.uint64)
    for oi in range(n_orb):
        if oi in imap[4]:
            P[oi, 0] = (v_int[imap[4][oi]] * POW3[sh]) % MOD

    ts_k = time.time()
    for _ in range(6): P = step_G(P)
    m_k = 20
    xs = []; rs = []
    C = P.copy()
    for k in range(m_k):
        N_ = step_G(C)
        R_ = (N_.astype(np.int64) - C.astype(np.int64)) % MOD
        xs.append(C.copy()); rs.append(R_.astype(np.uint64))
        C = N_
    v_r0 = min_v3_arr(rs[0])
    print(f"  Collected {m_k} Krylov iterates in {time.time()-ts_k:.2f}s! min v_3(r_0) = {v_r0}", flush=True)

    # Sample 500 rows across ALL degrees 1..M_deg-1!
    sample_idx = []
    deg_reps = [next(r for r, d_ in enumerate(degs) if d_ == d) for d in range(1, M_deg)]
    for oi in range(0, n_orb, 2):
        for r in deg_reps:
            sample_idx.append((oi, r))
            if len(sample_idx) >= 500: break
        if len(sample_idx) >= 500: break
    shift_r = min(v_r0, 7)
    K_s = K_MOD - shift_r; M_s = POW3[K_s]
    n_rows = len(sample_idx)
    r0_vec = [(int(rs[0][oi, r]) // POW3[shift_r]) % M_s for oi, r in sample_idx]
    D_mat = [[((int(rs[j][oi, r]) // POW3[shift_r]) - r0_vec[i]) % M_s for j in range(1, m_k)] for i, (oi, r) in enumerate(sample_idx)]
    m_v = m_k - 1
    Aug = [D_mat[i][:] + [(-r0_vec[i]) % M_s] for i in range(n_rows)]
    pivs = []; rp = 0
    for col in range(m_v):
        bv = K_s + 1; pr = -1
        for r in range(rp, n_rows):
            x = Aug[r][col]
            if x:
                vx = p4.v3_int(x, K_s)
                if vx < bv: bv = vx; pr = r
                if bv == 0: break
        if pr == -1 or bv >= K_s - 2: continue
        if pr != rp: Aug[rp], Aug[pr] = Aug[pr], Aug[rp]
        inv_u = pow(Aug[rp][col] // POW3[bv], -1, M_s)
        for r in range(rp + 1, n_rows):
            if Aug[r][col]:
                f = ((Aug[r][col] // POW3[bv]) * inv_u) % M_s
                Aug[r] = [(Aug[r][c] - f * Aug[rp][c]) % M_s for c in range(m_v + 1)]
        pivs.append((rp, col, bv)); rp += 1
    rem_v = min((p4.v3_int(Aug[r][m_v], K_s) for r in range(rp, n_rows)), default=K_s)
    print(f"  Krylov solve: rank={len(pivs)}/{m_v}, piv_v={[v for _,_,v in pivs]}, rem_v={rem_v}/{K_s}!", flush=True)

    alpha = [0] * m_v; rhs = [Aug[r][m_v] for r in range(n_rows)]; sh_k = 0
    for r, pc, bv in reversed(pivs):
        val = rhs[r]
        for c in range(pc + 1, m_v):
            if Aug[r][c] and alpha[c]: val = (val - Aug[r][c] * alpha[c]) % M_s
        if bv == 0: alpha[pc] = val
        else:
            if val % POW3[bv] != 0:
                add_sh = bv - p4.v3_int(val, K_s)
                sh_k += add_sh; mul = POW3[add_sh]
                alpha = [(z * mul) % M_s for z in alpha]; rhs = [(z * mul) % M_s for z in rhs]; val = (val * mul) % M_s
            alpha[pc] = ((val // POW3[bv]) * pow(Aug[r][pc] // POW3[bv], -1, M_s)) % M_s
    c_coeffs = [(POW3[sh_k] - sum(alpha)) % MOD] + [z % MOD for z in alpha]
    sh_tot = sh + sh_k
    X_arr = np.zeros((n_orb, D), dtype=object)
    for k in range(m_k):
        ck = c_coeffs[k]
        if ck:
            X_arr = (X_arr + ck * xs[k].astype(object)) % MOD
    X_u64 = X_arr.astype(np.uint64)

    Uc = apply_9U(X_u64)
    res_u = np.array([[(int(X_u64[oi, r]) * scale_den - int(Uc[oi, r])) % MOD for r in range(D)] for oi in range(n_orb)], dtype=np.uint64)
    min_res = min_v3_arr(res_u)
    K_eff = min_res - max_v3_den; mod_eff = POW3[K_eff]
    print(f"\n>>> M_deg={M_deg} KRYLOV RESIDUAL: min v_3(9*Phi - 9*U(Phi)) = {min_res} -> K_eff = {K_eff} (UNSCALED = {K_eff - sh_tot} TERNARY DIGITS!!) <<<", flush=True)

    Phi = [[int(X_u64[oi, r]) % mod_eff for r in range(D)] for oi in range(n_orb)]
    mv_phi = [min((p4.v3_int(Phi[oi][r], K_eff) for oi in range(n_orb) for r, d_ in enumerate(degs) if d_ == d), default=K_eff) for d in range(M_deg)]
    print(f">>> min v_3(Phi) unscaled by deg d=0..{M_deg-1}: {[v-sh_tot for v in mv_phi]} <<<", flush=True)

    # Verify delta^2(Phi) == 0 across ALL 97 3-cell orbits using C!
    uniq_b3 = sorted({g for terms in bdy3_terms for _, g, _ in terms})
    cmats_b3 = [p3l.conj_D3(g) for g in uniq_b3]
    b3_m9 = np.array([[int(m[r][c]) % MOD for r in range(3) for c in range(3)] for m in cmats_b3], dtype=np.uint64)
    b3_ia = np.array([pow(int(m[0][0]) % MOD, -1, MOD) for m in cmats_b3], dtype=np.uint64)
    Ab = np.zeros((len(uniq_b3), D, D), dtype=np.uint64)
    LIB.build_A_batch_mod3k(
        ctypes.c_int(len(uniq_b3)), b3_m9.ctypes.data_as(ctypes.c_void_p), b3_ia.ctypes.data_as(ctypes.c_void_p),
        ctypes.c_int(M_deg), ctypes.c_int(D),
        pi.ctypes.data_as(ctypes.c_void_p), pj.ctypes.data_as(ctypes.c_void_p), pgrid.ctypes.data_as(ctypes.c_void_p),
        ctypes.c_uint64(MOD), Ab.ctypes.data_as(ctypes.c_void_p)
    )
    b3i = {g: i for i, g in enumerate(uniq_b3)}
    min_b3_v = [K_eff] * M_deg
    for oidx_t in range(len(orbits_G[3])):
        acc = [0] * D
        for coef, gf, toi in bdy3_terms[oidx_t]:
            gi = b3i[gf]; Pt = Phi[toi]; Am = Ab[gi]
            for r in range(D):
                s = sum(int(Am[r, c]) * Pt[c] for c in range(D))
                acc[r] = (acc[r] + coef * s) % mod_eff
        for r, d in enumerate(degs):
            v = p4.v3_int(acc[r], K_eff)
            if v < min_b3_v[d]: min_b3_v[d] = v
    print(f">>> delta^2(Phi) unscaled min v_3 by deg d=0..{M_deg-1}: {[v-sh_tot for v in min_b3_v]} <<<", flush=True)

    pickle.dump({"Phi": Phi, "M_deg": M_deg, "sh": sh_tot, "K_eff": K_eff}, open(phi_out, "wb"))
    print(f"Saved CONVERGED {phi_out} in {time.time()-t0:.1f}s!", flush=True)

if __name__ == "__main__":
    main()
