import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
EXPERIMENT A BREAKTHROUGH ENGINE (p = 3, N = 11, 2-LIMB MOD 3^24 = 38 BITS, ZERO-OVERLAP 13 POINT-BALLS)!!

Upgrades:
1. 2-limb exact Z/3^24Z arithmetic (BASE = 3^12 = 531441 -> zero overflow in int64, 17+ exact ternary digits after elim!).
2. Caches aggregated orbit blocks `blocks_G11_M{M_deg}_k24.npz` on disk for instant reruns!
3. Solves low block L = {1, 2} (N_L = 1400) + exact block Gauss-Seidel on H = {3..M_deg-1} to full 3^24 precision!
4. Verifies exact residual, delta^2(Phi) == 0 across ALL 97 3-cell orbits, stabilizer equivariance across ALL 280 orbits!
5. Saves verified Phi to `Phi_G11_M{M_deg}.pkl` (ready for Experiment B: complex cubic D = -367!).
6. Evaluates ALL 13 DISJOINT point-balls of P^2(Q_3) on D = 469 (x^3 - 2x^2 - 4x + 1 = 0, 3 inert, K_3 = Q_27),
   verifies T' = 2*T and T'' = T, AND compares ALL THREE Q_27 coordinates against
   log_3(u_GS / sigma(u_GS)) = (6021, 58311, 52746) mod 3^10!!
"""

import sys, os, math, time, pickle
sys.path.insert(0, _HERE_P13)
import numpy as np
from fractions import Fraction
import sl3_ultrafast_up as su
import sl3_g0dbl_u3_probe as gp3
import sl3_p3_N11_lift as p3l
import sl3_dist_engine as de

L3 = 12
B3 = 3 ** L3           # 531,441
K_MOD = 24
MOD24 = 3 ** K_MOD     # 282,429,536,481 (38 bits!)
POW3 = [3 ** k for k in range(K_MOD + 1)]

def int_to_2(x):
    x %= MOD24
    return x % B3, x // B3

def add2(a0, a1, b0, b1):
    s0 = a0 + b0
    c = s0 // B3
    return s0 - c * B3, (a1 + b1 + c) % B3

def sub2(a0, a1, b0, b1):
    d0 = a0 - b0
    bw = (d0 < 0).astype(np.int64)
    return d0 + bw * B3, (a1 - b1 - bw) % B3

def mul2(a0, a1, b0, b1):
    p0 = a0 * b0
    c = p0 // B3
    r0 = p0 - c * B3
    r1 = (c + a0 * b1 + a1 * b0) % B3
    return r0, r1

def div3_vec(a0, a1, v):
    """Exact division of (a0 + B3*a1) by 3^v (assuming divisible, 0 <= v < L3)!"""
    if v == 0: return a0, a1
    pv = POW3[v]; p_rem = POW3[L3 - v]
    rem1 = a1 % pv
    q1 = a1 // pv
    q0 = (a0 // pv) + rem1 * p_rem
    return q0, q1

def v3_int(x, max_v=K_MOD):
    if x == 0: return max_v
    v = 0
    while x % 3 == 0: v += 1; x //= 3
    return v

def build_A_p3_24(mats_list, M_deg):
    """Exact A(M) mod 3^24 in 2-limb (a0, a1) for M in Sigma_0''(3) conjugated by D_3!"""
    N_m = len(mats_list)
    cmats = [p3l.conj_D3(m) for m in mats_list]
    pairs, _ = de.pair_index_map(M_deg); D = len(pairs)
    ia_i = [pow(int(m[0][0]) % MOD24, -1, MOD24) for m in cmats]
    ia0 = np.array([x % B3 for x in ia_i], dtype=np.int64)
    ia1 = np.array([x // B3 for x in ia_i], dtype=np.int64)
    u10_i = [(-ia_i[k] * int(cmats[k][0][1])) % MOD24 for k in range(N_m)]
    u01_i = [(-ia_i[k] * int(cmats[k][0][2])) % MOD24 for k in range(N_m)]
    u10 = (np.array([x % B3 for x in u10_i], dtype=np.int64), np.array([x // B3 for x in u10_i], dtype=np.int64))
    u01 = (np.array([x % B3 for x in u01_i], dtype=np.int64), np.array([x // B3 for x in u01_i], dtype=np.int64))

    def pmul(A, B):
        o0 = np.zeros((N_m, M_deg, M_deg), dtype=np.int64)
        o1 = np.zeros((N_m, M_deg, M_deg), dtype=np.int64)
        for i1 in range(M_deg):
            for j1 in range(M_deg - i1):
                a0, a1 = A[0][:, i1, j1], A[1][:, i1, j1]
                if not (np.any(a0) or np.any(a1)): continue
                m2 = M_deg - i1 - j1
                for i2 in range(m2):
                    lj = m2 - i2
                    p0, p1 = mul2(a0[:, None], a1[:, None], B[0][:, i2, :lj], B[1][:, i2, :lj])
                    o0[:, i1+i2, j1:j1+lj], o1[:, i1+i2, j1:j1+lj] = add2(
                        o0[:, i1+i2, j1:j1+lj], o1[:, i1+i2, j1:j1+lj], p0, p1)
        return (o0, o1)

    id0 = np.zeros((N_m, M_deg, M_deg), dtype=np.int64)
    id1 = np.zeros((N_m, M_deg, M_deg), dtype=np.int64)
    id0[:, 0, 0], id1[:, 0, 0] = ia0, ia1
    p10 = [(np.ones(N_m, dtype=np.int64), np.zeros(N_m, dtype=np.int64))]
    p01 = [(np.ones(N_m, dtype=np.int64), np.zeros(N_m, dtype=np.int64))]
    for k in range(1, M_deg):
        p10.append(mul2(*p10[-1], *u10))
        p01.append(mul2(*p01[-1], *u01))
    for k in range(1, M_deg):
        for r in range(k + 1):
            ck0, ck1 = int_to_2(math.comb(k, r))
            t0, t1 = mul2(ia0, ia1, np.full(N_m, ck0, dtype=np.int64), np.full(N_m, ck1, dtype=np.int64))
            pr0, pr1 = mul2(*p10[r], *p01[k - r])
            res0, res1 = mul2(t0, t1, pr0, pr1)
            id0[:, r, k - r], id1[:, r, k - r] = res0, res1

    def make_lin(row_i):
        o0 = np.zeros((N_m, M_deg, M_deg), dtype=np.int64)
        o1 = np.zeros((N_m, M_deg, M_deg), dtype=np.int64)
        for ci, (ri, ji) in [(0,(0,0)), (1,(1,0)), (2,(0,1))]:
            if ri + ji < M_deg:
                vals = [int(m[row_i][ci]) % MOD24 for m in cmats]
                o0[:, ri, ji] = [x % B3 for x in vals]
                o1[:, ri, ji] = [x // B3 for x in vals]
        return (o0, o1)

    X = pmul(make_lin(1), (id0, id1)); Y = pmul(make_lin(2), (id0, id1))
    one = (np.zeros((N_m, M_deg, M_deg), dtype=np.int64), np.zeros((N_m, M_deg, M_deg), dtype=np.int64))
    one[0][:, 0, 0] = 1
    Xp = [one]; Yp = [one]
    for i in range(1, M_deg):
        Xp.append(pmul(Xp[-1], X)); Yp.append(pmul(Yp[-1], Y))
    A0 = np.zeros((N_m, D, D), dtype=np.int64)
    A1 = np.zeros((N_m, D, D), dtype=np.int64)
    ri = np.array([r for r, s in pairs]); rj = np.array([s for r, s in pairs])
    for row, (i, j) in enumerate(pairs):
        P_ = Xp[i] if j == 0 else (Yp[j] if i == 0 else pmul(Xp[i], Yp[j]))
        A0[:, row, :] = P_[0][:, ri, rj]
        A1[:, row, :] = P_[1][:, ri, rj]
    return A0, A1

def main():
    M_deg = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    d_L   = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    t0 = time.time()
    data = p3l.load_or_build_G11_data()
    orbits_G = data["orbits_G"]; imap = data["imap"]
    bdy3_terms = data["bdy3_terms"]; transfer = data["transfer"]
    max_v3_den = data["max_v3_den"]; v_int = data["v_int"]
    g_tr_inv = data["g_tr_inv"]
    n_orb = len(orbits_G[4]); scale_den = POW3[max_v3_den]

    pairs, pidx = de.pair_index_map(M_deg); D = len(pairs)
    degs = [i + j for i, j in pairs]
    print(f"=== p=3, N=11 (2-LIMB MOD 3^24): M_deg={M_deg} (D={D}), d_L={d_L}, max_v3_den={max_v3_den} ===", flush=True)

    # Load or build aggregated orbit blocks (stored as dense (n_orb, n_orb, D, D) int32? Wait:
    # 280*280*36*36*4 = 406 MB per limb -> 812 MB total; or list of (toi, B0_int32, B1_int32) = 660 MB)!
    blk_cache = f"{_HERE_P13}/blocks_G11_M{M_deg}_k24.pkl"
    if os.path.exists(blk_cache):
        ts = time.time()
        with open(blk_cache, "rb") as f: blocks = pickle.load(f)
        print(f"  Loaded cached {blk_cache} in {time.time()-ts:.2f}s!", flush=True)
    else:
        ts = time.time()
        blocks = []
        for oi in range(n_orb):
            terms = transfer[oi]
            u_m = sorted({M for _, M, _ in terms})
            mi = {m: i for i, m in enumerate(u_m)}
            A0_l, A1_l = build_A_p3_24(u_m, M_deg)
            by_toi0 = {}; by_toi1 = {}
            for c, M, toi in terms:
                sc = c * scale_den
                cm = (sc.numerator * pow(sc.denominator, -1, MOD24)) % MOD24
                c0, c1 = int_to_2(cm)
                im = mi[M]
                p0, p1 = mul2(c0, c1, A0_l[im], A1_l[im])
                if toi not in by_toi0:
                    by_toi0[toi] = p0.copy(); by_toi1[toi] = p1.copy()
                else:
                    by_toi0[toi], by_toi1[toi] = add2(by_toi0[toi], by_toi1[toi], p0, p1)
            blocks.append([(toi, by_toi0[toi].astype(np.int32), by_toi1[toi].astype(np.int32)) for toi in sorted(by_toi0.keys())])
            if (oi + 1) % 70 == 0 or oi + 1 == n_orb:
                print(f"  Aggregated {oi+1}/{n_orb} orbit blocks ({time.time()-ts:.1f}s)", flush=True)
        with open(blk_cache, "wb") as f: pickle.dump(blocks, f, protocol=pickle.HIGHEST_PROTOCOL)
        print(f"  Cached {blk_cache}!", flush=True)

    L_r = [r for r, d in enumerate(degs) if 1 <= d <= d_L]
    H_r = [r for r, d in enumerate(degs) if d > d_L]
    nL_per = len(L_r); N_L = n_orb * nL_per
    print(f"  Low block L (1..{d_L}): N_L = {N_L}; High block H ({d_L+1}..{M_deg-1}): {len(H_r)} moments/orb", flush=True)

    # Assemble A_LL = 9*I - 9*U_LL in 2-limb mod 3^24!
    A0 = (scale_den * np.eye(N_L, dtype=np.int64))
    A1 = np.zeros((N_L, N_L), dtype=np.int64)
    for oi in range(n_orb):
        r0 = oi * nL_per
        for toi, B0, B1 in blocks[oi]:
            c0 = toi * nL_per
            b0 = B0[np.ix_(L_r, L_r)].astype(np.int64)
            b1 = B1[np.ix_(L_r, L_r)].astype(np.int64)
            A0[r0:r0+nL_per, c0:c0+nL_per], A1[r0:r0+nL_per, c0:c0+nL_per] = sub2(
                A0[r0:r0+nL_per, c0:c0+nL_per], A1[r0:r0+nL_per, c0:c0+nL_per], b0, b1)

    # Forward elimination on [A_LL | I] in 2-limb mod 3^24 (vectorized pivot search!)
    ts = time.time()
    print(f"  Factoring {N_L}x{N_L} low block mod 3^24 (2-limb)...", flush=True)
    M0 = np.zeros((N_L, 2 * N_L), dtype=np.int64)
    M1 = np.zeros((N_L, 2 * N_L), dtype=np.int64)
    M0[:, :N_L], M1[:, :N_L] = A0, A1
    M0[:, N_L:] = np.eye(N_L, dtype=np.int64)
    piv_v = np.zeros(N_L, dtype=np.int64)

    for col in range(N_L):
        c0 = M0[col:, col]; c1 = M1[col:, col]
        # Fast vectorized search for minimum v_3!
        nz0 = np.nonzero(c0)[0]
        if len(nz0) > 0:
            # Check v=0 first (almost always hits immediately!)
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
            assert len(nz1) > 0, f"Singular mod 3^24 at col {col}!"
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
        inv_u = pow(pv // POW3[v], -1, MOD24)
        iu0, iu1 = int_to_2(inv_u)
        if v == 0:
            M0[col, col:], M1[col, col:] = mul2(M0[col, col:], M1[col, col:], iu0, iu1)
            s0, s1 = M0[col+1:, col], M1[col+1:, col]
            nz_r = np.nonzero(s0 | s1)[0]
            if len(nz_r) > 0:
                ri = col + 1 + nz_r
                p0, p1 = mul2(s0[nz_r, None], s1[nz_r, None], M0[col, col:], M1[col, col:])
                M0[ri, col:], M1[ri, col:] = sub2(M0[ri, col:], M1[ri, col:], p0, p1)
        else:
            s0, s1 = M0[col+1:, col], M1[col+1:, col]
            nz_r = np.nonzero(s0 | s1)[0]
            if len(nz_r) > 0:
                ri = col + 1 + nz_r
                q0, q1 = div3_vec(s0[nz_r], s1[nz_r], v)
                f0, f1 = mul2(q0, q1, iu0, iu1)
                p0, p1 = mul2(f0[:, None], f1[:, None], M0[col, col:], M1[col, col:])
                M0[ri, col:], M1[ri, col:] = sub2(M0[ri, col:], M1[ri, col:], p0, p1)

    max_pv = int(np.max(piv_v))
    print(f"  Factored in {time.time()-ts:.2f}s! max_pv = {max_pv}, sum_pv = {int(np.sum(piv_v))}", flush=True)

    L0, L1 = M0[:, N_L:].copy(), M1[:, N_L:].copy()
    U0, U1 = M0[:, :N_L].copy(), M1[:, :N_L].copy()
    inv_diag = [pow((int(U0[r, r]) + B3 * int(U1[r, r])) // POW3[int(piv_v[r])], -1, MOD24) for r in range(N_L)]

    def apply_9U(P0, P1):
        O0 = np.zeros((n_orb, D), dtype=np.int64)
        O1 = np.zeros((n_orb, D), dtype=np.int64)
        for oi in range(n_orb):
            acc0 = np.zeros(D, dtype=np.int64)
            acc1 = np.zeros(D, dtype=np.int64)
            for toi, B0, B1 in blocks[oi]:
                b0 = B0.astype(np.int64); b1 = B1.astype(np.int64)
                p0 = b0 @ P0[toi]
                c = p0 // B3
                r0 = p0 - c * B3
                r1 = (c + b0 @ P1[toi] + b1 @ P0[toi]) % B3
                acc0, acc1 = add2(acc0, acc1, r0, r1)
            O0[oi], O1[oi] = acc0, acc1
        return O0, O1

    def matvec2(M0_, M1_, v0, v1):
        p0 = M0_ @ v0
        c = p0 // B3
        r0 = p0 - c * B3
        r1 = (c + M0_ @ v1 + M1_ @ v0) % B3
        return r0, r1

    # Block Gauss-Seidel with total scale 3^sh!
    sh = max_pv + 2
    P0 = np.zeros((n_orb, D), dtype=np.int64)
    P1 = np.zeros((n_orb, D), dtype=np.int64)
    for oi in range(n_orb):
        if oi in imap[4]:
            z = (v_int[imap[4][oi]] * POW3[sh]) % MOD24
            P0[oi, 0], P1[oi, 0] = int_to_2(z)

    print(f"  Running exact 2-limb block Gauss-Seidel (scale = 3^{sh}, mod 3^{K_MOD})...", flush=True)
    for it in range(1, 22):
        # 1. Solve L given (Phi_0, Phi_H):
        Pn0, Pn1 = P0.copy(), P1.copy()
        Pn0[:, L_r] = 0; Pn1[:, L_r] = 0
        Un0, Un1 = apply_9U(Pn0, Pn1)
        rhs0 = np.concatenate([Un0[oi, L_r] for oi in range(n_orb)])
        rhs1 = np.concatenate([Un1[oi, L_r] for oi in range(n_orb)])
        y0, y1 = matvec2(L0, L1, rhs0, rhs1)
        x0 = np.zeros(N_L, dtype=np.int64); x1 = np.zeros(N_L, dtype=np.int64)
        for r in range(N_L - 1, -1, -1):
            val = int(y0[r]) + B3 * int(y1[r])
            if r + 1 < N_L:
                d0 = int(U0[r, r+1:] @ x0[r+1:])
                d1 = int(U0[r, r+1:] @ x1[r+1:] + U1[r, r+1:] @ x0[r+1:])
                val = (val - d0 - B3 * d1) % MOD24
            v = int(piv_v[r])
            if v == 0:
                xr = val
            else:
                assert val % POW3[v] == 0, f"iter {it} row {r}: v={v}, v3(val)={v3_int(val)}"
                xr = ((val // POW3[v]) * inv_diag[r]) % MOD24
            x0[r], x1[r] = int_to_2(xr)
        Nx0, Nx1 = P0.copy(), P1.copy()
        for oi in range(n_orb):
            Nx0[oi, L_r] = x0[oi*nL_per:(oi+1)*nL_per]
            Nx1[oi, L_r] = x1[oi*nL_per:(oi+1)*nL_per]
        # 2. Update H: divide (9*U(Nx))_H by 9!
        Ua0, Ua1 = apply_9U(Nx0, Nx1)
        assert int(np.max(Ua0[:, H_r] % scale_den)) == 0, f"iter {it}: H not div by {scale_den}!"
        Nx0[:, H_r], Nx1[:, H_r] = div3_vec(Ua0[:, H_r], Ua1[:, H_r], max_v3_den)

        # Measure min v_3(Nx - P)!
        df0, df1 = sub2(Nx0, Nx1, P0, P1)
        mv = K_MOD
        for oi in range(n_orb):
            for r in range(D):
                z = int(df0[oi, r]) + B3 * int(df1[oi, r])
                if z:
                    vz = v3_int(z, K_MOD)
                    if vz < mv: mv = vz
        P0, P1 = Nx0, Nx1
        print(f"  iter {it:2d}: min v_3(Phi_nxt - Phi_cur) = {mv:2d}  (unscaled = {mv - sh:+3d})", flush=True)
        if mv >= K_MOD - max_pv - 3:
            break

    # Exact residual check!
    Uc0, Uc1 = apply_9U(P0, P1)
    s0, s1 = mul2(P0, P1, np.int64(scale_den), np.int64(0))
    rs0, rs1 = sub2(s0, s1, Uc0, Uc1)
    min_res = K_MOD
    for oi in range(n_orb):
        for r in range(D):
            z = int(rs0[oi, r]) + B3 * int(rs1[oi, r])
            if z: min_res = min(min_res, v3_int(z, K_MOD))
    K_eff = min_res - max_v3_den
    mod_eff = POW3[K_eff]
    print(f"\n>>> RESIDUAL: min v_3(9*Phi - 9*U(Phi)) = {min_res} -> K_eff = {K_eff} (unscaled = {K_eff - sh} ternary digits!!) <<<", flush=True)

    # Assemble Python-int Phi mod 3^{K_eff}
    Phi = [[(int(P0[oi, r]) + B3 * int(P1[oi, r])) % mod_eff for r in range(D)] for oi in range(n_orb)]

    # Check delta^2(Phi) across ALL 97 3-cell orbits!
    uniq_b3 = sorted({g for terms in bdy3_terms for _, g, _ in terms})
    Ab0, Ab1 = build_A_p3_24(uniq_b3, M_deg); b3i = {g: i for i, g in enumerate(uniq_b3)}
    min_b3_v = [K_eff] * M_deg
    for oidx_t in range(len(orbits_G[3])):
        acc = [0] * D
        for coef, gf, toi in bdy3_terms[oidx_t]:
            gi = b3i[gf]; Pt = Phi[toi]
            for r in range(D):
                s = sum((int(Ab0[gi, r, c]) + B3 * int(Ab1[gi, r, c])) * Pt[c] for c in range(D))
                acc[r] = (acc[r] + coef * s) % mod_eff
        for r, d in enumerate(degs):
            v = v3_int(acc[r], K_eff)
            if v < min_b3_v[d]: min_b3_v[d] = v
    print(f">>> delta^2(Phi) min v_3 by deg d=0..{M_deg-1}: {min_b3_v}  (unscaled: {[v-sh for v in min_b3_v]}) <<<", flush=True)

    # Check stabilizer equivariance across ALL 280 2-cell orbits!
    min_st_v = [K_eff] * M_deg
    for oi in range(n_orb):
        stab_G = orbits_G[4][oi][3]
        As0, As1 = build_A_p3_24([s for s, _ in stab_G], M_deg); Pt = Phi[oi]
        for si, (s, sc_tot) in enumerate(stab_G):
            for r, d in enumerate(degs):
                sv = sum((int(As0[si, r, c]) + B3 * int(As1[si, r, c])) * Pt[c] for c in range(D))
                v = v3_int((sv - sc_tot * Pt[r]) % mod_eff, K_eff)
                if v < min_st_v[d]: min_st_v[d] = v
    print(f">>> Stabilizer equiv min v_3 by deg d=0..{M_deg-1}: {min_st_v}  (unscaled: {[v-sh for v in min_st_v]}) <<<", flush=True)

    # Save verified Phi!
    phi_path = f"{_HERE_P13}/Phi_G11_M{M_deg}.pkl"
    with open(phi_path, "wb") as f:
        pickle.dump({"Phi": Phi, "M_deg": M_deg, "sh": sh, "K_eff": K_eff}, f)
    print(f"Saved {phi_path}!", flush=True)

    # STEP 3: EVALUATE ON ALL 13 DISJOINT POINT-BALLS FOR D = 469 (x^3 - 2x^2 - 4x + 1, K_3 = Q_27)!!
    d469 = pickle.load(open(_HERE_P13 + "/D469_torus_chains.pkl", "rb"))
    C_mat = d469["C"]  # C = [[1, 5, -3], [0, 1, 0], [0, 0, 1]]!
    # Left eigenvector of G = C^{-1} M C is (1, x, x^2) * C!
    a_c, b_c, c_c = -2, -4, 1
    mod_q = 3 ** 18
    def qmul(u, v, m=mod_q):
        c0=u[0]*v[0]; c1=u[0]*v[1]+u[1]*v[0]; c2=u[0]*v[2]+u[1]*v[1]+u[2]*v[0]; c3=u[1]*v[2]+u[2]*v[1]; c4=u[2]*v[2]
        return ((c0 - c_c*c3 + a_c*c_c*c4)%m, (c1 - b_c*c3 + (a_c*b_c-c_c)*c4)%m, (c2 - a_c*c3 + (a_c*a_c-b_c)*c4)%m)
    def qadd(u, v, m=mod_q): return ((u[0]+v[0])%m, (u[1]+v[1])%m, (u[2]+v[2])%m)
    def qsub(u, v, m=mod_q): return ((u[0]-v[0])%m, (u[1]-v[1])%m, (u[2]-v[2])%m)
    def qscale(k, u, m=mod_q): return ((k*u[0])%m, (k*u[1])%m, (k*u[2])%m)
    def qpow(u, e, m=mod_q):
        r=(1,0,0); base=u
        while e:
            if e&1: r=qmul(r,base,m)
            base=qmul(base,base,m); e>>=1
        return r
    def qinv(u, m=mod_q):
        c0=u; c1=qmul(u,(0,1,0),m); c2=qmul(u,(0,0,1),m)
        Mat = [[c0[r], c1[r], c2[r]] for r in range(3)]
        det = (Mat[0][0]*(Mat[1][1]*Mat[2][2]-Mat[1][2]*Mat[2][1]) - Mat[0][1]*(Mat[1][0]*Mat[2][2]-Mat[1][2]*Mat[2][0]) + Mat[0][2]*(Mat[1][0]*Mat[2][1]-Mat[1][1]*Mat[2][0])) % m
        id_ = pow(det, -1, m)
        return (((Mat[1][1]*Mat[2][2]-Mat[1][2]*Mat[2][1])*id_)%m, ((Mat[1][2]*Mat[2][0]-Mat[1][0]*Mat[2][2])*id_)%m, ((Mat[1][0]*Mat[2][1]-Mat[1][1]*Mat[2][0])*id_)%m)
    sx = qpow((0,1,0), 3, 3)
    for k in range(1, 19):
        mk = 3**k
        s2 = qmul(sx, sx, mk); s3 = qmul(s2, sx, mk)
        fv = qadd(s3, qadd(qscale(a_c, s2, mk), qadd(qscale(b_c, sx, mk), (c_c%mk, 0, 0), mk), mk), mk)
        dfv = qadd(qscale(3, s2, mk), qadd(qscale(2*a_c, sx, mk), (b_c%mk, 0, 0), mk), mk)
        sx = qsub(sx, qmul(fv, qinv(dfv, mk), mk), mk)
    def sig(u, m=mod_q):
        sm = tuple(z%m for z in sx); s2m = qmul(sm, sm, m)
        return qadd((u[0]%m,0,0), qadd(qscale(u[1],sm,m), qscale(u[2],s2m,m), m), m)
    def log3_q27(u, m_out):
        mh = m_out * (3**4)
        w = qpow(u, 26, mh); t = qsub(w, (1,0,0), mh)
        acc = (0,0,0); tp = t
        for k in range(1, 30):
            vk = 0; kk = k
            while kk % 3 == 0: vk += 1; kk //= 3
            inv_kk = pow(kk, -1, mh)
            term = tuple(((z // (3**vk)) * inv_kk) % mh for z in tp)
            acc = qadd(acc, term, mh) if k%2==1 else qsub(acc, term, mh)
            tp = qmul(tp, t, mh)
        return tuple((z * pow(26, -1, m_out)) % m_out for z in acc)

    # tau_vec = (1, x, x^2) * C:
    std_e = [(1,0,0), (0,1,0), (0,0,1)]
    tau_vec = []
    for col in range(3):
        acc = (0,0,0)
        for row in range(3): acc = qadd(acc, qscale(C_mat[row][col], std_e[row], mod_q), mod_q)
        tau_vec.append(acc)
    sig_tau = [sig(w, mod_q) for w in tau_vec]
    D3_mat = ((1,0,0), (0,3,0), (0,0,3))

    def integrate_q27_ball(g_inv_i, mu_i, mod_out):
        mh = mod_out * (3**4)
        M_b = su.mat_mul(g_inv_i, D3_mat)
        def lin_form(tvec):
            cols = []
            for col in range(3):
                acc = (0,0,0)
                for row in range(3): acc = qadd(acc, qscale(M_b[row][col], tvec[row], mh), mh)
                cols.append(acc)
            return cols
        num_c = lin_form(tau_vec); den_c = lin_form(sig_tau)
        inv_n0 = qinv(num_c[0], mh); inv_d0 = qinv(den_c[0], mh)
        ratio0 = qmul(num_c[0], inv_d0, mh)
        n1 = qmul(num_c[1], inv_n0, mh); n2 = qmul(num_c[2], inv_n0, mh)
        d1 = qmul(den_c[1], inv_d0, mh); d2 = qmul(den_c[2], inv_d0, mh)
        total = qscale(mu_i[0], log3_q27(ratio0, mod_out), mod_out)
        n1p=[(1,0,0)]; n2p=[(1,0,0)]; d1p=[(1,0,0)]; d2p=[(1,0,0)]
        for k in range(1, M_deg):
            n1p.append(qmul(n1p[-1], n1, mh)); n2p.append(qmul(n2p[-1], n2, mh))
            d1p.append(qmul(d1p[-1], d1, mh)); d2p.append(qmul(d2p[-1], d2, mh))
        for k in range(1, M_deg):
            vk = 0; kk = k
            while kk % 3 == 0: vk += 1; kk //= 3
            inv_kk = pow(kk, -1, mh); sgn = 1 if k % 2 == 1 else -1
            for a_i in range(k + 1):
                b_i = k - a_i; ck = math.comb(k, a_i)
                diff = qscale(ck, qsub(qmul(n1p[a_i], n2p[b_i], mh), qmul(d1p[a_i], d2p[b_i], mh), mh), mh)
                assert all(x % (3**vk) == 0 for x in diff)
                coeff = tuple((sgn * (x // (3**vk)) * inv_kk) % mod_out for x in diff)
                total = qadd(total, qscale(mu_i[pidx[(a_i, b_i)]], coeff, mod_out), mod_out)
        return total

    def eval_ops(ops, label):
        uniq_p = sorted({gf for _, _, _, gf in ops})
        Ap0, Ap1 = build_A_p3_24(uniq_p, M_deg); pi_m = {g: i for i, g in enumerate(uniq_p)}
        mu_13 = [[0]*D for _ in range(13)]
        for i_cos, c, oi, gf in ops:
            cm = (c.numerator * pow(c.denominator, -1, mod_eff)) % mod_eff
            gi = pi_m[gf]; Pv = Phi[oi]; tgt = mu_13[i_cos]
            for r in range(D):
                s = sum((int(Ap0[gi, r, col]) + B3 * int(Ap1[gi, r, col])) * Pv[col] for col in range(D))
                tgt[r] = (tgt[r] + cm * s) % mod_eff
        tot_m0 = sum(mu_13[i][0] for i in range(13)) % mod_eff
        mod_out = POW3[min(K_eff, 14)]
        tot_I = (0,0,0)
        for i_cos in range(13):
            mu_i = [z % mod_out for z in mu_13[i_cos]]
            tot_I = qadd(tot_I, integrate_q27_ball(g_tr_inv[i_cos], mu_i, mod_out), mod_out)
        v_I = min(v3_int(x, min(K_eff, 14)) for x in tot_I)
        print(f"  [{label:5s}] tot_mass={tot_m0}, I_raw mod 3^{min(K_eff,14)} = {tot_I} (v_3={v_I}, sh={sh})", flush=True)
        return tot_I, mod_out

    print("\n================ EVALUATING D = 469 (3-INERT CUBIC, K_3 = Q_27) ================")
    r1, mod_out = eval_ops(d469["T"], "T")
    r2, _       = eval_ops(d469["T2"], "T'")
    r3, _       = eval_ops(d469["T12"], "T''")
    rr, _       = eval_ops(d469["T_raw"], "T_raw")
    k_o = min(K_eff, 14)
    d2 = qsub(r2, qscale(2, r1, mod_out), mod_out)
    d3 = qsub(r3, r1, mod_out)
    d4 = qsub(r1, qscale(4, rr, mod_out), mod_out)
    print(f"  T'   - 2*T    : v_3 = {min(v3_int(x, k_o) for x in d2)} (unscaled = {min(v3_int(x, k_o) for x in d2) - sh} ternary digits!)")
    print(f"  T''  -   T    : v_3 = {min(v3_int(x, k_o) for x in d3)} (unscaled = {min(v3_int(x, k_o) for x in d3) - sh} ternary digits!)")
    print(f"  T    - 4*T_raw: v_3 = {min(v3_int(x, k_o) for x in d4)} (unscaled = {min(v3_int(x, k_o) for x in d4) - sh} ternary digits!)")

    # Compare against log_3(u_GS / sig(u_GS)) = (6021, 58311, 52746) mod 3^10!!
    v_r1 = min(v3_int(x, k_o) for x in r1)
    if v_r1 >= sh:
        un_k = min(10, k_o - sh)
        m_u = 3 ** un_k
        u_an = tuple((x // POW3[sh]) % m_u for x in r1)
        alg  = (6021 % m_u, 58311 % m_u, 52746 % m_u)
        print(f"\n================ UNSCALED Q_27 COMPARISON ON D = 469 (mod 3^{un_k}) ================")
        print(f"  Algebraic log_3(u_GS / sig(u_GS)) = {alg}")
        print(f"  Analytic  I_noncyc(T)             = {u_an}")
        for b in range(un_k, 1, -1):
            mm = 3 ** b
            va = min(v3_int(x % mm, b) for x in alg)
            vv = min(v3_int(x % mm, b) for x in u_an)
            if va < b and vv >= va:
                ci = next(i for i in range(3) if v3_int(alg[i] % mm, b) == va)
                me = 3 ** (b - va)
                c_rat = (((u_an[ci] % mm) // (3**va)) * pow((alg[ci] % mm) // (3**va), -1, me)) % me
                if tuple((c_rat * alg[i]) % mm for i in range(3)) == tuple(u_an[i] % mm for i in range(3)):
                    sc = c_rat if c_rat <= me // 2 else c_rat - me
                    print(f"  *** EXACT 3-COORDINATE Q_27 MATCH MOD 3^{b}!! c = {c_rat} (signed: {sc}) ***")
                    break
    print(f"Total runtime: {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
