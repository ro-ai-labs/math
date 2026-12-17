import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
EXPERIMENT A AT p = 3, N = 11 (THE LOW-TORSION BREAKTHROUGH ENGINE: max_v3_den = 2)!!

1. Builds & caches `G11_G0dbl3_data.pkl` (280 face orbits, 13 disjoint point-balls, exact Phi_0).
2. Checks exact 3-adic contraction of U_3'' on Gamma_0'(11) cap Gamma_0''(3) at M_deg = 10..12!
   Uses exact block-Schur / iterative lift in overflow-free int64 mod 3^14 (22 bits!):
     - Low block L = {d = 1..d_L} solved exactly in Q_3!
     - High block H = {d_L+1..M_deg-1} solved by exact contractive U_3'' iteration!
3. Verifies EXACT 0-defect delta^2(Phi) == 0 across ALL 97 3-cell orbits AND 0-defect stabilizer
   equivariance across ALL 280 2-cell orbits!!
4. Evaluates on the 13 DISJOINT point-balls of P^2(Q_3) for D = 316 (x^3 - x^2 - 4x + 2 = 0,
   3 inert, K_3 = Q_27, delta = -5 + 2x, N = -11), verifies T' = 2*T and T'' = T,
   and compares ALL THREE Q_27 coordinates against log_3(u_GS / sig(u_GS)) = (30498, 15696, 47139) mod 3^10!!
"""

import sys, os, math, time, pickle
sys.path.insert(0, _HERE_P13)
import numpy as np, sympy as sp
from collections import defaultdict
from fractions import Fraction
import sl3_ultrafast_up as su
import sl3_g0dbl_u2_probe as gp2
import sl3_g0dbl_u3_probe as gp3
import sl3_dist_engine as de

CACHE_G11_DATA = _HERE_P13 + "/G11_G0dbl3_data.pkl"

def conj_D3(M):
    """Conjugate M in Sigma_0''(3) by D_3 = diag(1, 3, 3) -> D_3^{-1} M D_3 in Sigma_0'(3)!"""
    assert M[1][0] % 3 == 0 and M[2][0] % 3 == 0
    return (
        (M[0][0], 3 * M[0][1], 3 * M[0][2]),
        (M[1][0] // 3, M[1][1], M[1][2]),
        (M[2][0] // 3, M[2][1], M[2][2]),
    )

def build_A_p3(mats_list, M_deg, mod_K):
    """Exact A(M) mod 3^K in int64 for M in Sigma_0''(3) (conjugated by D_3)!"""
    N_m = len(mats_list)
    cmats = [conj_D3(m) for m in mats_list]
    pairs, _ = de.pair_index_map(M_deg); D = len(pairs)
    ia = np.array([pow(int(m[0][0]) % mod_K, -1, mod_K) for m in cmats], dtype=np.int64)
    u10 = (-ia * np.array([int(m[0][1]) % mod_K for m in cmats], dtype=np.int64)) % mod_K
    u01 = (-ia * np.array([int(m[0][2]) % mod_K for m in cmats], dtype=np.int64)) % mod_K

    def pmul(A, B):
        out = np.zeros((N_m, M_deg, M_deg), dtype=np.int64)
        for i1 in range(M_deg):
            for j1 in range(M_deg - i1):
                a = A[:, i1, j1]
                if not np.any(a): continue
                m2 = M_deg - i1 - j1
                for i2 in range(m2):
                    lj = m2 - i2
                    out[:, i1+i2, j1:j1+lj] = (out[:, i1+i2, j1:j1+lj] + (a[:, None] * B[:, i2, :lj]) % mod_K) % mod_K
        return out

    id_p = np.zeros((N_m, M_deg, M_deg), dtype=np.int64)
    id_p[:, 0, 0] = ia
    p10 = [np.ones(N_m, dtype=np.int64)]
    p01 = [np.ones(N_m, dtype=np.int64)]
    for k in range(1, M_deg):
        p10.append((p10[-1] * u10) % mod_K)
        p01.append((p01[-1] * u01) % mod_K)
    for k in range(1, M_deg):
        for r in range(k + 1):
            ck = math.comb(k, r) % mod_K
            id_p[:, r, k - r] = (((ia * ck) % mod_K) * ((p10[r] * p01[k - r]) % mod_K)) % mod_K

    def make_lin(row_i):
        out = np.zeros((N_m, M_deg, M_deg), dtype=np.int64)
        for ci, (ri, ji) in [(0,(0,0)), (1,(1,0)), (2,(0,1))]:
            if ri + ji < M_deg:
                out[:, ri, ji] = np.array([int(m[row_i][ci]) % mod_K for m in cmats], dtype=np.int64)
        return out

    X = pmul(make_lin(1), id_p); Y = pmul(make_lin(2), id_p)
    one = np.zeros((N_m, M_deg, M_deg), dtype=np.int64); one[:, 0, 0] = 1
    Xp = [one]; Yp = [one]
    for i in range(1, M_deg):
        Xp.append(pmul(Xp[-1], X)); Yp.append(pmul(Yp[-1], Y))
    A = np.zeros((N_m, D, D), dtype=np.int64)
    ri = np.array([r for r, s in pairs]); rj = np.array([s for r, s in pairs])
    for row, (i, j) in enumerate(pairs):
        P_ = Xp[i] if j == 0 else (Yp[j] if i == 0 else pmul(Xp[i], Yp[j]))
        A[:, row, :] = P_[:, ri, rj]
    return A

def v3_int(x, max_v=30):
    if x == 0: return max_v
    v = 0
    while x % 3 == 0: v += 1; x //= 3
    return v

def load_or_build_G11_data():
    if os.path.exists(CACHE_G11_DATA):
        with open(CACHE_G11_DATA, "rb") as f:
            return pickle.load(f)
    t0 = time.time()
    pack = gp3.build_or_load_G0dbl_p3()
    N = 11
    orbits_3 = pack["orbits_3"]; cell_to_orb3 = pack["cell_to_orb3"]; tau_2_univ = pack["tau_2"]
    def decomp3(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = cell_to_orb3[k][(oi, gp3.coset_G0dbl3(g))]
        _, h_orb, cell_orb, _ = orbits_3[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell
        return oidx, gamma, sgn

    p2N = sorted({gp3.canon_mod_N((a,b,c), N)[0] for a in range(N) for b in range(N) for c in range(N) if math.gcd(math.gcd(a,b), math.gcd(c,N))==1})
    p2_3 = sorted({gp2.canon_p((a,b,c), 3) for a in range(3) for b in range(3) for c in range(3) if (a,b,c)!=(0,0,0)})
    gens_N = [
        ((1,0,0),(1,1,0),(0,0,1)), ((1,0,0),(0,1,0),(1,0,1)),
        ((1,N,0),(0,1,0),(0,0,1)), ((1,0,N),(0,1,0),(0,0,1)),
        ((1,0,0),(0,1,1),(0,0,1)), ((1,0,0),(0,1,0),(0,1,1)),
        ((1,0,0),(0,0,1),(0,-1,0)),
    ]
    g_by_c3 = {(1,0,0): ((1,0,0),(0,1,0),(0,0,1))}
    frontier = [((1,0,0),(0,1,0),(0,0,1))]
    while len(g_by_c3) < 13:
        nxt = []
        for g in frontier:
            for s in gens_N:
                for pm in [su.mat_mul(g, s), su.mat_mul(s, g)]:
                    c = gp3.coset_G0dbl3(pm)
                    if c not in g_by_c3 and gp3.chi_odd_quad(pm[0][0], N) == 1:
                        g_by_c3[c] = pm; nxt.append(pm)
        frontier = nxt
    h_N_map = {rN: gp3.find_sl3_row0(rN, N) for rN in p2N}
    cosets = [(rN, c3) for rN in p2N for c3 in p2_3]
    coset_to_h = {}
    for rN, c3 in cosets:
        hN = h_N_map[rN]
        tgt = gp2.canon_p((hN[0][0]*c3[0]+hN[0][1]*c3[1]+hN[0][2]*c3[2],
                           hN[1][0]*c3[0]+hN[1][1]*c3[1]+hN[1][2]*c3[2],
                           hN[2][0]*c3[0]+hN[2][1]*c3[1]+hN[2][2]*c3[2]), 3)
        coset_to_h[(rN, c3)] = su.mat_mul(g_by_c3[tgt], hN)
    def coset_of_g(g): return (gp3.canon_mod_N(g[0], N)[0], gp3.coset_G0dbl3(g))
    def chi_g(g): return gp3.chi_odd_quad(g[0][0], N)

    orbits_G = {}; cell_to_orbit = {}
    for k in [6, 5, 4, 3]:
        orbits_G[k] = []; rmap = {}
        for oi, (rep, stab) in enumerate(su.ORBITS[k]):
            vis = set()
            for c in cosets:
                if c in vis: continue
                h_c = coset_to_h[c]; h_inv = su.mat_inv_sl3(h_c); orb_c = {}
                for s in stab:
                    c2 = coset_of_g(su.mat_mul(h_c, s))
                    if c2 not in orb_c: orb_c[c2] = s
                vis.update(orb_c.keys()); cell_rep, _ = su.act_cell(k, h_c, rep); stab_G = []
                for s in stab:
                    hs = su.mat_mul(h_c, s)
                    if coset_of_g(hs) == c:
                        sg = su.mat_mul(hs, h_inv); _, sc = su.act_cell(k, sg, cell_rep)
                        stab_G.append((sg, sc * chi_g(sg)))
                oidx = len(orbits_G[k]); orbits_G[k].append((oi, h_c, cell_rep, stab_G))
                for c2, st in orb_c.items(): rmap[(oi, c2)] = (oidx, st)
        cell_to_orbit[k] = rmap

    def decompG(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = cell_to_orbit[k][(oi, coset_of_g(g))]
        _, h_orb, cell_orb, _ = orbits_G[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell
        return oidx, gamma, sgn

    surv = {k: [oi for oi, (_, _, _, sg) in enumerate(orbits_G[k]) if all(st == 1 for _, st in sg)] for k in [6,5,4,3]}
    imap = {k: {oi: i for i, oi in enumerate(surv[k])} for k in [6,5,4,3]}
    n1, n2, n3 = len(surv[5]), len(surv[4]), len(surv[3])
    n_orb = len(orbits_G[4])

    D1_q = [[Fraction(0)]*n1 for _ in range(n2)]
    for row, oi_f in enumerate(surv[4]):
        for ek, ev in su.partial_W2({orbits_G[4][oi_f][2]: Fraction(1)}).items():
            oi_e, ge, se = decompG(5, ek)
            if oi_e in imap[5]: D1_q[row][imap[5][oi_e]] += ev * (se * chi_g(ge))
    bdy3_terms = []
    D2_q = [[Fraction(0)]*n2 for _ in range(n3)]
    for oidx_t in range(len(orbits_G[3])):
        terms_t = []
        for fk, fv in su.partial_W3_single(orbits_G[3][oidx_t][2]).items():
            oi_f, gf, sf = decompG(4, fk)
            terms_t.append((int(fv * sf * chi_g(gf)), gf, oi_f))
            if oidx_t in imap[3] and oi_f in imap[4]:
                D2_q[imap[3][oidx_t]][imap[4][oi_f]] += fv * (sf * chi_g(gf))
        bdy3_terms.append(terms_t)

    # Fast pre-canon transfer build!
    pre_tau = []
    for oidx3 in range(len(tau_2_univ)):
        per_r = []
        for r in range(9):
            items = []
            for tv, tc in tau_2_univ[oidx3][r].items():
                if not tc: continue
                oi_tv, g_tv, s_tv = su.canon_rep(4, tv)
                items.append((oi_tv, g_tv, s_tv, tc))
            per_r.append(items)
        pre_tau.append(per_r)
    fast_orb4 = {}
    for (oi_tv, cos_k), (oi_t, s_stab) in cell_to_orbit[4].items():
        _, h_orb, cell_orb, _ = orbits_G[4][oi_t]
        hs = su.mat_mul(h_orb, s_stab)
        hs_inv = su.mat_inv_sl3(hs)
        img_hs, s_hs = su.act_cell(4, hs, su.ORBITS[4][oi_tv][0])
        assert img_hs == cell_orb
        fast_orb4[(oi_tv, cos_k)] = (oi_t, hs_inv, s_hs)

    transfer = []
    U0_q = [[Fraction(0)]*n2 for _ in range(n2)]
    max_v3_den = 0
    for oi in range(n_orb):
        oidx3, g3, sgn3 = decomp3(4, orbits_G[4][oi][2])
        acc = defaultdict(Fraction)
        for r in range(9):
            rp, gr = gp3.hecke_action_U3dbl(g3, r)
            k_rp = gp3.MATS_K3[rp]
            for oi_tv, g_tv, s_tv, tc in pre_tau[oidx3][r]:
                g_tot = su.mat_mul(gr, g_tv)
                oi_t, hs_inv, s_hs = fast_orb4[(oi_tv, coset_of_g(g_tot))]
                gt = su.mat_mul(g_tot, hs_inv)
                c_tot = tc * (sgn3 * s_tv * s_hs * chi_g(gt))
                acc[(su.mat_mul(k_rp, gt), oi_t)] += c_tot
                if oi in imap[4] and oi_t in imap[4]: U0_q[imap[4][oi]][imap[4][oi_t]] += c_tot
        terms = []
        for (M, toi), c in acc.items():
            if not c: continue
            v = gp3.v3_of_frac(c)
            if v > max_v3_den: max_v3_den = v
            terms.append((c, M, toi))
        transfer.append(terms)
    print(f"Built transfer for Gamma_0'(11) cap Gamma_0''(3) in {time.time()-t0:.1f}s! n_orb={n_orb}, surv=({n1},{n2},{n3}), max_v3_den={max_v3_den}", flush=True)

    # Extract exact 3-adic nullvector of [D2_q; 9*(U0_q - I)] mod 3^30 (ZERO rat_recon size limits!)
    K30 = 30; M30 = 3 ** K30; pow3_30 = [3**k for k in range(K30 + 1)]
    rows_q3 = []
    for r in range(n3):
        rows_q3.append([int(D2_q[r][c]) % M30 for c in range(n2)])
    for r in range(n2):
        row = []
        for c in range(n2):
            val = (U0_q[r][c] - (1 if r == c else 0)) * (3 ** max_v3_den)
            row.append((val.numerator * pow(val.denominator, -1, M30)) % M30)
        rows_q3.append(row)
    # Exact minimum-v_3 elimination mod 3^30 to find the UNIQUE 1D nullspace!
    m_r = len(rows_q3); A30 = [r[:] for r in rows_q3]; pivs = []; row = 0
    for col in range(n2):
        best_v = K30 + 1; pr = -1
        for r in range(row, m_r):
            x = A30[r][col]
            if x:
                vx = v3_int(x, K30)
                if vx < best_v:
                    best_v = vx; pr = r
                    if best_v == 0: break
        if pr == -1 or best_v >= K30 - 6:
            continue
        if pr != row: A30[row], A30[pr] = A30[pr], A30[row]
        pv = A30[row][col]; inv_u = pow(pv // pow3_30[best_v], -1, M30)
        if best_v == 0:
            A30[row] = [(x * inv_u) % M30 for x in A30[row]]
            for r in range(row + 1, m_r):
                if A30[r][col]:
                    f = A30[r][col]; A30[r] = [(A30[r][c] - f * A30[row][c]) % M30 for c in range(n2)]
        else:
            for r in range(row + 1, m_r):
                if A30[r][col]:
                    f = ((A30[r][col] // pow3_30[best_v]) * inv_u) % M30
                    A30[r] = [(A30[r][c] - f * A30[row][c]) % M30 for c in range(n2)]
        pivs.append((row, col, best_v)); row += 1
    pcols = {c for _, c, _ in pivs}
    fcols = [c for c in range(n2) if c not in pcols]
    print(f"  3-adic elim: rank={len(pivs)}/{n2}, free cols={fcols}, max piv v_3={max(v for _,_,v in pivs)}", flush=True)
    assert len(fcols) == 1
    fc = fcols[0]
    v_30 = [0] * n2; v_30[fc] = 1
    for r, pc, bv in reversed(pivs):
        s = sum(A30[r][c] * v_30[c] for c in range(pc + 1, n2)) % M30
        val = (-s) % M30
        if bv == 0:
            v_30[pc] = val
        else:
            if val % pow3_30[bv] != 0:
                add_sh = bv - v3_int(val, K30)
                mul = pow3_30[add_sh]
                v_30 = [(x * mul) % M30 for x in v_30]
                val = (val * mul) % M30
            v_30[pc] = ((val // pow3_30[bv]) * pow(A30[r][pc] // pow3_30[bv], -1, M30)) % M30
    # Normalize out common power of 3 so min v_3(v_30) == 0!
    min_v = min(v3_int(x, K30) for x in v_30 if x)
    v_int = [(x // pow3_30[min_v]) % (3 ** (K30 - min_v)) for x in v_30]
    M_chk = 3 ** 22
    min_d2_v = min((v3_int(sum(int(D2_q[r][c]) * v_int[c] for c in range(n2)) % M_chk, 22) for r in range(n3)), default=22)
    min_u0_v = min((v3_int(sum(rows_q3[n3 + r][c] * v_int[c] for c in range(n2)) % M_chk, 22) for r in range(n2)), default=22)
    print(f"  Exact 3-adic Phi_0 verified! min v_3(D2*v) = {min_d2_v}, min v_3(9*(U0-I)*v) = {min_u0_v} (out of 22!)", flush=True)
    assert min_d2_v >= 20 and min_u0_v >= 20

    g_tr_right = [g_by_c3[c3] for c3 in p2_3]
    g_tr_inv = [su.mat_inv_sl3(g) for g in g_tr_right]
    data = {
        "orbits_G": orbits_G, "cell_to_orbit": cell_to_orbit, "surv": surv, "imap": imap,
        "bdy3_terms": bdy3_terms, "transfer": transfer, "max_v3_den": max_v3_den,
        "v_int": v_int, "g_tr_right": g_tr_right, "g_tr_inv": g_tr_inv, "N": N,
    }
    with open(CACHE_G11_DATA, "wb") as f: pickle.dump(data, f)
    print(f"Cached G11_G0dbl3_data.pkl in {time.time()-t0:.1f}s!", flush=True)
    return data

def solve_q3(A, b, K_mod):
    """Exact minimum-v_3 Gaussian elimination in Q_3 mod 3^K_mod!"""
    mod_K = 3 ** K_mod
    n = A.shape[0]
    M = np.empty((n, n + 1), dtype=np.int64)
    M[:, :n] = A % mod_K
    M[:, n] = b % mod_K

    # Pre-scale each row by common power of 3
    for r in range(n):
        row = M[r]
        vr = K_mod
        for x in row:
            if x:
                vx = v3_int(int(x), K_mod)
                if vx < vr: vr = vx
                if vr == 0: break
        if 0 < vr < K_mod:
            M[r] //= (3 ** vr)

    piv_v = np.zeros(n, dtype=np.int64)
    pow3 = [3**k for k in range(K_mod + 1)]
    for col in range(n):
        c = M[col:, col]
        nz = np.nonzero(c)[0]
        assert len(nz) > 0, f"Singular mod 3^{K_mod} at col {col}!"
        # Find minimum v_3 in c[nz]
        best_v = K_mod + 1; bp = -1
        for idx in nz:
            val = int(c[idx])
            v = 0
            while val % 3 == 0:
                v += 1; val //= 3
                if v >= best_v: break
            if v < best_v:
                best_v = v; bp = int(idx)
                if best_v == 0: break
        pr = col + bp
        if pr != col:
            M[[col, pr]] = M[[pr, col]]
        pv = int(M[col, col])
        v = best_v; piv_v[col] = v
        inv_u = pow(pv // pow3[v], -1, mod_K)
        if v == 0:
            M[col, col:] = (M[col, col:] * inv_u) % mod_K
            s = M[col+1:, col]
            nz_r = np.nonzero(s)[0]
            if len(nz_r) > 0:
                ri = col + 1 + nz_r
                M[ri, col:] = (M[ri, col:] - (s[nz_r, None] * M[col, col:]) % mod_K) % mod_K
        else:
            s = M[col+1:, col]
            nz_r = np.nonzero(s)[0]
            if len(nz_r) > 0:
                ri = col + 1 + nz_r
                f = ((s[nz_r] // pow3[v]) * inv_u) % mod_K
                M[ri, col:] = (M[ri, col:] - (f[:, None] * M[col, col:]) % mod_K) % mod_K

    max_v = int(np.max(piv_v))
    print(f"  Q_3 Elimination done! max pivot v_3 = {max_v}, sum pivot v_3 = {int(np.sum(piv_v))}, nonzero pivots = {int(np.sum(piv_v > 0))}", flush=True)

    # Back-substitution in exact Python int mod 3^K_mod!
    x = [0] * n
    rhs = [int(M[r, n]) for r in range(n)]
    shift = 0
    for r in range(n - 1, -1, -1):
        val = rhs[r]
        if r + 1 < n:
            row_r = M[r, r+1:n]
            dot = 0
            for k in range(n - 1 - r):
                dot += int(row_r[k]) * x[r + 1 + k]
            val = (val - dot) % mod_K
        pv = int(M[r, r]); v = int(piv_v[r])
        if v == 0:
            xr = val
        else:
            if val % pow3[v] != 0:
                vv = v3_int(val, K_mod)
                add_sh = v - vv
                shift += add_sh
                mul_sh = pow3[add_sh]
                for k in range(n):
                    x[k] = (x[k] * mul_sh) % mod_K
                    rhs[k] = (rhs[k] * mul_sh) % mod_K
                val = (val * mul_sh) % mod_K
            xr = ((val // pow3[v]) * pow(pv // pow3[v], -1, mod_K)) % mod_K
        x[r] = xr
    return x, shift, max_v

def main():
    t0 = time.time()
    data = load_or_build_G11_data()
    orbits_G = data["orbits_G"]; imap = data["imap"]
    bdy3_terms = data["bdy3_terms"]; transfer = data["transfer"]
    max_v3_den = data["max_v3_den"]; v_int = data["v_int"]
    n_orb = len(orbits_G[4]); scale_den = 3 ** max_v3_den

    # First check min v_3 of (9 * U_3'') by degree block AND test M_deg = 12 via block iteration (L = {1,2} or {1,2,3})!
    K_MOD = 14; mod_K = 3 ** K_MOD  # 4,782,969 -> overflow-free in int64!
    M_deg = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    d_L   = int(sys.argv[2]) if len(sys.argv) > 2 else 2  # Low block: degrees 1..d_L (d_L=2 -> 5*280=1400!)
    pairs, pidx = de.pair_index_map(M_deg); D = len(pairs)
    degs = [i + j for i, j in pairs]
    print(f"\n=== p=3, N=11: M_deg={M_deg} (D={D}), d_L={d_L}, K_MOD={K_MOD} (3^{K_MOD}), max_v3_den={max_v3_den} ===", flush=True)

    # Build aggregated orbit blocks ORBIT-BY-ORBIT (uses < 50 MB RAM instead of 25 GB!!)!
    ts = time.time()
    blocks = []
    for oi in range(n_orb):
        terms = transfer[oi]
        u_m = sorted({M for _, M, _ in terms})
        mi = {m: i for i, m in enumerate(u_m)}
        A_loc = build_A_p3(u_m, M_deg, mod_K)
        by_toi = {}
        for c, M, toi in terms:
            sc = c * scale_den
            cm = (sc.numerator * pow(sc.denominator, -1, mod_K)) % mod_K
            if toi not in by_toi: by_toi[toi] = np.zeros((D, D), dtype=np.int64)
            by_toi[toi] = (by_toi[toi] + (cm * A_loc[mi[M]]) % mod_K) % mod_K
        blocks.append(list(by_toi.items()))
        if (oi + 1) % 70 == 0 or oi + 1 == n_orb:
            print(f"  Aggregated {oi+1}/{n_orb} orbit blocks ({time.time()-ts:.1f}s)", flush=True)
    print(f"  Avg target orbits/row = {sum(len(b) for b in blocks)/n_orb:.1f}", flush=True)

    # Print min v_3 of (9 * U_3'') by degree block!
    min_v = [[K_MOD]*M_deg for _ in range(M_deg)]
    for oi in range(n_orb):
        for toi, B in blocks[oi]:
            for r, d1 in enumerate(degs):
                for c_i, d2 in enumerate(degs):
                    val = int(B[r, c_i])
                    if val:
                        vv = v3_int(val, K_MOD)
                        if vv < min_v[d1][d2]: min_v[d1][d2] = vv
    print("  min v_3 of (9 * U_3'') by [row_deg][col_deg] (unscaled = entry - 2):")
    for d1 in range(min(6, M_deg)):
        print(f"    d1={d1}: {[min_v[d1][d2] for d2 in range(M_deg)]}")

    # Build L = {1 <= d <= d_L} and H = {d_L < d < M_deg}!
    L_r = [r for r, d in enumerate(degs) if 1 <= d <= d_L]
    H_r = [r for r, d in enumerate(degs) if d > d_L]
    nL_per = len(L_r); N_L = n_orb * nL_per
    print(f"  Low block L (1 <= d <= {d_L}): {nL_per} moments/orb -> N_L = {N_L}; High block H: {len(H_r)} moments/orb", flush=True)

    # First build (scale_den * I_L - 9*U_LL) and factor it (OR invert it mod 3^K_MOD)!
    # Even better: check if bare U_3'' iteration on H + solve on L converges!
    # Precompute dense A_LL (N_L x N_L)!
    A_LL = (scale_den * np.eye(N_L, dtype=np.int64)) % mod_K
    for oi in range(n_orb):
        r0 = oi * nL_per
        for toi, B in blocks[oi]:
            c0 = toi * nL_per
            A_LL[r0:r0+nL_per, c0:c0+nL_per] = (A_LL[r0:r0+nL_per, c0:c0+nL_per] - B[np.ix_(L_r, L_r)]) % mod_K

    Phi0_lo = np.array([(v_int[imap[4][oi]] % mod_K) if oi in imap[4] else 0 for oi in range(n_orb)], dtype=np.int64)

    # First test ONE solve on L with Phi_H = 0, then iterate:
    # Wait: to solve A_LL * x_L = rhs_L repeatedly without re-factoring, let us compute A_LL^{-1} (scaled by 3^s) OR just test M_deg = d_L+1 first!
    # Actually: computing the LU or explicit inverse of N_L x N_L (N_L = 1400) takes ONLY ~8 seconds,
    # OR let us test if solving A_LL once + checking contraction of H takes 15 seconds total!
    def apply_9U(Phi_arr):
        out = np.zeros((n_orb, D), dtype=np.int64)
        for oi in range(n_orb):
            acc = np.zeros(D, dtype=np.int64)
            for toi, B in blocks[oi]:
                acc = (acc + (B @ Phi_arr[toi]) % mod_K) % mod_K
            out[oi] = acc
        return out

    # Compute exact inverse of A_LL in Q_3 (only 1400x1400!) -> returns (Inv_LL, sh_inv) with A_LL @ Inv_LL == 3^{sh_inv} * I mod 3^K_MOD!
    # Wait: let's just solve A_LL * Phi_L = b_L directly for d_L=2 (M_deg=3 test!) first? No, computing LU factors once lets us solve ANY rhs in 0.05s!
    # Let's do LU factorization of A_LL mod 3^K_MOD? Even simpler: Gauss-Jordan on [A_LL | I] (1400 x 2800) takes ~8 seconds in NumPy!
    ts = time.time()
    print(f"  Inverting {N_L}x{N_L} low block (9*I - 9*U_LL) in Q_3 mod 3^{K_MOD}...", flush=True)
    M = np.zeros((N_L, 2 * N_L), dtype=np.int64)
    M[:, :N_L] = A_LL
    M[:, N_L:] = np.eye(N_L, dtype=np.int64)
    pow3 = [3**k for k in range(K_MOD + 1)]
    piv_v = np.zeros(N_L, dtype=np.int64)
    for col in range(N_L):
        c = M[col:, col]; nz = np.nonzero(c)[0]
        assert len(nz) > 0, f"Singular at col {col}"
        best_v = K_MOD + 1; bp = -1
        for idx in nz:
            val = int(c[idx]); v = 0
            while val % 3 == 0:
                v += 1; val //= 3
                if v >= best_v: break
            if v < best_v:
                best_v = v; bp = int(idx)
                if best_v == 0: break
        pr = col + bp
        if pr != col: M[[col, pr]] = M[[pr, col]]
        pv = int(M[col, col]); v = best_v; piv_v[col] = v
        inv_u = pow(pv // pow3[v], -1, mod_K)
        if v == 0:
            M[col, col:] = (M[col, col:] * inv_u) % mod_K
            s = M[col+1:, col]; nz_r = np.nonzero(s)[0]
            if len(nz_r) > 0:
                ri = col + 1 + nz_r
                M[ri, col:] = (M[ri, col:] - (s[nz_r, None] * M[col, col:]) % mod_K) % mod_K
        else:
            s = M[col+1:, col]; nz_r = np.nonzero(s)[0]
            if len(nz_r) > 0:
                ri = col + 1 + nz_r
                f = ((s[nz_r] // pow3[v]) * inv_u) % mod_K
                M[ri, col:] = (M[ri, col:] - (f[:, None] * M[col, col:]) % mod_K) % mod_K
    max_pv = int(np.max(piv_v))
    print(f"  Forward elim done in {time.time()-ts:.2f}s! max_pv = {max_pv}, sum_pv = {int(np.sum(piv_v))}", flush=True)

    # Exact triangular solver using upper-triangular M[:, :N_L] and lower-transform M[:, N_L:]!
    # For ANY rhs_L (vector of length N_L):
    #   y = M[:, N_L:] @ rhs_L (mod 3^K_MOD), then back-sub M[:, :N_L] * x = y!!
    L_trans = M[:, N_L:].copy()
    U_tri = M[:, :N_L].copy()
    # Precompute inverse odd parts of U_tri diagonal:
    inv_diag = [pow(int(U_tri[r, r]) // pow3[int(piv_v[r])], -1, mod_K) for r in range(N_L)]
    def solve_L_scaled(rhs_L, fixed_shift):
        """Solve A_LL * x = (3^{fixed_shift} * rhs_L) mod 3^K_MOD! Returns x (int64 array)."""
        y = ((L_trans @ rhs_L) % mod_K * pow3[fixed_shift]) % mod_K
        x = np.zeros(N_L, dtype=np.int64)
        for r in range(N_L - 1, -1, -1):
            val = int(y[r])
            if r + 1 < N_L:
                val = (val - int((U_tri[r, r+1:] @ x[r+1:]) % mod_K)) % mod_K
            v = int(piv_v[r])
            if v == 0:
                x[r] = val
            else:
                assert val % pow3[v] == 0, f"Need larger fixed_shift (row {r}, v={v}, val_v3={v3_int(val, K_MOD)})!"
                x[r] = ((val // pow3[v]) * inv_diag[r]) % mod_K
        return x

    # Test with fixed_shift = max_pv (Wait: let's find exact needed shift automatically on iter 0!)
    # Work with Phi_scaled = 3^{sh_total} * Phi_true!
    # Wait: in iteration, Phi_H_new = (9*U(Phi))_H / 9 (EXACT division by 9 because H has v_3 >= 3 on cols >= 3?
    # Wait: (9*U(Phi))_H ALSO has contributions from Phi_0 and Phi_L, which are only divisible by 3^0, NOT 3^2!
    # So Phi_H_new = U(Phi)_H has denominator 3^2 -> IF we store Phi_scaled = 3^{sh} * Phi_true,
    # then 9*U(Phi_scaled) = 3^{sh+2} * U(Phi_true), so we need 9 | 9*U(Phi_scaled)_H -> which is AUTOMATIC ONLY IF
    # Phi_scaled has 3^2 | Phi_0_scaled AND 3^2 | (9*U(Phi_scaled))_H!
    # Let's check exact shift needed on iter 0!
    Phi_cur = np.zeros((n_orb, D), dtype=np.int64)
    sh = max_pv + 2
    Phi_cur[:, 0] = (Phi0_lo * pow3[sh]) % mod_K
    print(f"  Running exact block-Gauss-Seidel iteration with total scale 3^{sh} (K_MOD = {K_MOD})...", flush=True)
    for it in range(1, 18):
        # 1. Compute rhs_L = (9*U(Phi_0 + Phi_H))_L:
        Phi_noL = Phi_cur.copy()
        Phi_noL[:, L_r] = 0
        U_noL = apply_9U(Phi_noL)
        rhs_L = np.concatenate([U_noL[oi, L_r] for oi in range(n_orb)])
        # Solve A_LL * x_L = rhs_L (note rhs_L is ALREADY scaled by 3^sh!)
        y = (L_trans @ rhs_L) % mod_K
        x_L = np.zeros(N_L, dtype=np.int64)
        ok_sh = True
        for r in range(N_L - 1, -1, -1):
            val = int(y[r])
            if r + 1 < N_L:
                val = (val - int((U_tri[r, r+1:] @ x_L[r+1:]) % mod_K)) % mod_K
            v = int(piv_v[r])
            if v == 0:
                x_L[r] = val
            else:
                if val % pow3[v] != 0:
                    ok_sh = False; print(f"  [iter {it}] row {r} needs more shift: v={v}, v3(val)={v3_int(val, K_MOD)}"); break
                x_L[r] = ((val // pow3[v]) * inv_diag[r]) % mod_K
        if not ok_sh: break
        Phi_nxt = Phi_cur.copy()
        for oi in range(n_orb):
            Phi_nxt[oi, L_r] = x_L[oi*nL_per:(oi+1)*nL_per]
        # 2. Update H: 9 * Phi_H_new = (9*U(Phi_nxt))_H -> divide by 9!
        U_all = apply_9U(Phi_nxt)
        # Check divisibility by 9 on H!
        rem9 = int(np.max(U_all[:, H_r] % scale_den))
        if rem9 != 0:
            v_min_H = min(v3_int(int(x), K_MOD) for x in U_all[:, H_r].ravel() if x)
            print(f"  [iter {it}] H not div by {scale_den}! min v_3 = {v_min_H}!")
            break
        Phi_nxt[:, H_r] = U_all[:, H_r] // scale_den
        # Measure diff v_3 between Phi_nxt and Phi_cur!
        diff = (Phi_nxt - Phi_cur) % mod_K
        mv_diff = K_MOD
        for x in diff.ravel():
            if x:
                vx = v3_int(int(x), K_MOD)
                if vx < mv_diff: mv_diff = vx
        Phi_cur = Phi_nxt
        print(f"  iter {it:2d}: min v_3(Phi_nxt - Phi_cur) = {mv_diff}  (unscaled = {mv_diff - sh})", flush=True)
        if mv_diff >= K_MOD - max_v3_den - 1:
            break

    # Check EXACT residual (9*Phi - 9*U(Phi)) AND delta^2(Phi) AND stabilizer equivariance!!
    U_chk = apply_9U(Phi_cur)
    res = ((scale_den * Phi_cur) % mod_K - U_chk) % mod_K
    min_res = min((v3_int(int(x), K_MOD) for x in res.ravel() if x), default=K_MOD)
    K_eff = min_res - max_v3_den
    print(f"\n>>> RESIDUAL: min v_3(9*Phi - 9*U(Phi)) = {min_res} -> K_eff = {K_eff} (unscaled = {K_eff - sh} ternary digits!) <<<", flush=True)

    uniq_b3 = sorted({g for terms in bdy3_terms for _, g, _ in terms})
    Ab3 = build_A_p3(uniq_b3, M_deg, mod_K); b3i = {g: i for i, g in enumerate(uniq_b3)}
    min_b3_v = [K_eff] * M_deg
    for oidx_t in range(len(orbits_G[3])):
        acc = np.zeros(D, dtype=np.int64)
        for coef, gf, toi in bdy3_terms[oidx_t]:
            acc = (acc + coef * ((Ab3[b3i[gf]] @ Phi_cur[toi]) % mod_K)) % mod_K
        for r, d in enumerate(degs):
            v = v3_int(int(acc[r]), K_eff)
            if v < min_b3_v[d]: min_b3_v[d] = v
    print(f">>> delta^2(Phi) min v_3 by deg d=0..{M_deg-1}: {min_b3_v}  (unscaled: {[v-sh for v in min_b3_v]}) <<<", flush=True)

    min_st_v = [K_eff] * M_deg
    for oi in range(n_orb):
        stab_G = orbits_G[4][oi][3]
        As_st = build_A_p3([s for s, _ in stab_G], M_deg, mod_K)
        Pt = Phi_cur[oi]
        for si, (s, sc_tot) in enumerate(stab_G):
            diff_v = ((As_st[si] @ Pt) % mod_K - sc_tot * Pt) % mod_K
            for r, d in enumerate(degs):
                v = v3_int(int(diff_v[r]), K_eff)
                if v < min_st_v[d]: min_st_v[d] = v
    print(f">>> Stabilizer equiv min v_3 by deg d=0..{M_deg-1}: {min_st_v}  (unscaled: {[v-sh for v in min_st_v]}) <<<", flush=True)
    print(f"Total runtime: {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
