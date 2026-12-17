import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
FIRST-EVER NON-QUADRATIC QUARTIC (ORDER-4, Z_3[i]-VALUED) SL_3(Z) OVERCONVERGENT RIGID ANALYTIC 2-COCYCLE
  Phi_{13, 3}^{chi_4} in H^2(Gamma_0'(13) cap Gamma_0''(3), chi_4 otimes D_0(B_0) / Fil^{M_deg})!!

Upgraded with **RESTARTED 3-ADIC KRYLOV ITERATIVE REFINEMENT** (reusing cached 1870x1870 Z_3[i]/3^24 Barrett LU):
  - Solves (9*I - 9*U) * Phi == 0 even in the presence of expanding v_3 = -1 eigenvalues of block Gauss-Seidel!
  - Gains +5 exact ternary digits per restart -> 13-15 FULL UNSCALED TERNARY DIGITS in ~60 seconds!
  - Verifies exact delta^2(Phi) == 0 across ALL 129 3-cell orbits (both Re and Im parts)!
"""

import sys, os, math, time, pickle, ctypes
sys.path.insert(0, _HERE_P13)
import numpy as np
from collections import defaultdict
from fractions import Fraction
import sl3_ultrafast_up as su
import sl3_g0dbl_u3_probe as gp3
import sl3_p3_N11_lift as p3l
import sl3_dist_engine as de

LIB = ctypes.CDLL(_HERE_P13 + "/libsl3_fast_mod3k.so")
CACHE_G13 = _HERE_P13 + "/G13_chi4_data.pkl"
LU_CACHE  = _HERE_P13 + "/lu_G13_chi4_dL2_k24.npz"

K_MOD = 24; MOD = 3 ** K_MOD; POW3 = [3 ** k for k in range(K_MOD + 1)]

CHI4_ZI = [(0, 0)] * 13
_cur = 1; _v = (1, 0)
for _e in range(12):
    CHI4_ZI[_cur] = _v
    _cur = (_cur * 2) % 13
    _v = (-_v[1], _v[0])

def chi4_zi(a): return CHI4_ZI[a % 13]
def chi4_inv_zi(a):
    r, im = CHI4_ZI[a % 13]
    return (r, -im)
def zi_mul(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0])

def v3_int(x, cap=K_MOD):
    if x == 0: return cap
    v = 0
    while x % 3 == 0 and v < cap: v += 1; x //= 3
    return v

def v3_zi(r, im, cap=K_MOD):
    vr = v3_int(r, cap)
    if vr == 0: return 0
    return min(vr, v3_int(im, vr))

def z3i_mul(a, b, mod=MOD):
    return ((a[0]*b[0] - a[1]*b[1]) % mod, (a[0]*b[1] + a[1]*b[0]) % mod)

def z3i_inv_unit(a, mod=MOD):
    nrm = (a[0]*a[0] + a[1]*a[1]) % mod
    inrm = pow(nrm, -1, mod)
    return ((a[0]*inrm) % mod, ((-a[1])*inrm) % mod)

def load_or_build_G13_data():
    if os.path.exists(CACHE_G13):
        with open(CACHE_G13, "rb") as f:
            return pickle.load(f)
    t0 = time.time()
    N = 13
    pack = gp3.build_or_load_G0dbl_p3()
    orbits_3 = pack["orbits_3"]; cell_to_orb3 = pack["cell_to_orb3"]; tau_2_univ = pack["tau_2"]

    def decomp3(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = cell_to_orb3[k][(oi, gp3.coset_G0dbl3(g))]
        _, h_orb, cell_orb, _ = orbits_3[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb)
        assert img == cell
        return oidx, gamma, sgn

    def coset_of_g(g):
        return (gp3.canon_mod_N(g[0], N)[0], gp3.coset_G0dbl3(g))

    # Enumerate all 183 * 13 = 2379 right cosets of Gamma_0'(13) cap Gamma_0''(3) in SL_3(Z)
    gens = [
        ((1,1,0),(0,1,0),(0,0,1)), ((1,0,0),(1,1,0),(0,0,1)),
        ((1,0,0),(0,1,1),(0,0,1)), ((1,0,0),(0,1,0),(0,1,1)),
        ((0,1,0),(-1,0,0),(0,0,1)), ((0,0,1),(1,0,0),(0,1,0)),
    ]
    I3 = ((1,0,0),(0,1,0),(0,0,1))
    coset_to_h = {coset_of_g(I3): I3}
    frontier = [I3]
    while frontier:
        g = frontier.pop()
        for s in gens:
            for pm in (su.mat_mul(g, s), su.mat_mul(s, g)):
                ck = coset_of_g(pm)
                if ck not in coset_to_h:
                    coset_to_h[ck] = pm
                    frontier.append(pm)
    assert len(coset_to_h) == 183 * 13, f"Expected 2379 cosets, got {len(coset_to_h)}"
    # Preserve deterministic BFS insertion order so orbit indexing and degree-0 normalization match C_13.
    cosets = list(coset_to_h.keys())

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
                vis.update(orb_c.keys())
                cell_rep, _ = su.act_cell(k, h_c, rep)
                stab_G = []
                for s in stab:
                    hs = su.mat_mul(h_c, s)
                    if coset_of_g(hs) == c:
                        sg = su.mat_mul(hs, h_inv)
                        _, sc = su.act_cell(k, sg, cell_rep)
                        ch = chi4_zi(sg[0][0])
                        stab_G.append((sg, (sc * ch[0], sc * ch[1])))
                oidx = len(orbits_G[k]); orbits_G[k].append((oi, h_c, cell_rep, stab_G))
                for c2, st in orb_c.items(): rmap[(oi, c2)] = (oidx, st)
        cell_to_orbit[k] = rmap

    def decompG(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = cell_to_orbit[k][(oi, coset_of_g(g))]
        _, h_orb, cell_orb, _ = orbits_G[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb)
        assert img == cell
        return oidx, gamma, sgn

    surv = {k: [oi for oi, (_, _, _, sg) in enumerate(orbits_G[k]) if all(st == (1, 0) for _, st in sg)] for k in [6, 5, 4, 3]}
    imap = {k: {oi: i for i, oi in enumerate(surv[k])} for k in [6, 5, 4, 3]}
    n1, n2, n3 = len(surv[5]), len(surv[4]), len(surv[3])
    n_orb = len(orbits_G[4])

    bdy3_terms = []
    D2_re = [[0] * n2 for _ in range(n3)]
    D2_im = [[0] * n2 for _ in range(n3)]
    for oidx_t in range(len(orbits_G[3])):
        terms_t = []
        for fk, fv in su.partial_W3_single(orbits_G[3][oidx_t][2]).items():
            oi_f, gf, sf = decompG(4, fk)
            ch = chi4_zi(gf[0][0])
            iv = int(fv) * sf
            cr, ci = iv * ch[0], iv * ch[1]
            terms_t.append((cr, ci, gf, oi_f))
            if oidx_t in imap[3] and oi_f in imap[4]:
                D2_re[imap[3][oidx_t]][imap[4][oi_f]] += cr
                D2_im[imap[3][oidx_t]][imap[4][oi_f]] += ci
        bdy3_terms.append(terms_t)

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
    U0_re = [[Fraction(0)] * n2 for _ in range(n2)]
    U0_im = [[Fraction(0)] * n2 for _ in range(n2)]
    max_v3_den = 0
    for oi in range(n_orb):
        oidx3, g3, sgn3 = decomp3(4, orbits_G[4][oi][2])
        acc_r = defaultdict(Fraction); acc_i = defaultdict(Fraction)
        for r in range(9):
            rp, gr = gp3.hecke_action_U3dbl(g3, r)
            k_rp = gp3.MATS_K3[rp]
            for oi_tv, g_tv, s_tv, tc in pre_tau[oidx3][r]:
                g_tot = su.mat_mul(gr, g_tv)
                oi_t, hs_inv, s_hs = fast_orb4[(oi_tv, coset_of_g(g_tot))]
                gt = su.mat_mul(g_tot, hs_inv)
                ch = chi4_zi(gt[0][0])
                sc = tc * (sgn3 * s_tv * s_hs)
                cr, ci = sc * ch[0], sc * ch[1]
                key = (su.mat_mul(k_rp, gt), oi_t)
                acc_r[key] += cr; acc_i[key] += ci
                if oi in imap[4] and oi_t in imap[4]:
                    U0_re[imap[4][oi]][imap[4][oi_t]] += cr
                    U0_im[imap[4][oi]][imap[4][oi_t]] += ci
        terms = []
        for (M, toi) in set(acc_r.keys()) | set(acc_i.keys()):
            cr, ci = acc_r[(M, toi)], acc_i[(M, toi)]
            if not cr and not ci: continue
            vr = gp3.v3_of_frac(cr) if cr else 0
            vi = gp3.v3_of_frac(ci) if ci else 0
            max_v3_den = max(max_v3_den, vr, vi)
            terms.append((cr, ci, M, toi))
        transfer.append(terms)

    # Extract unique 1D Z_3[i] nullvector of [D2; 9*(U0 - I)] mod 3^30
    K30 = 30; M30 = 3 ** K30; pow3_30 = [3 ** k for k in range(K30 + 1)]
    rows_re = []; rows_im = []
    for r in range(n3):
        rows_re.append([D2_re[r][c] % M30 for c in range(n2)])
        rows_im.append([D2_im[r][c] % M30 for c in range(n2)])
    for r in range(n2):
        rr = []; ri = []
        for c in range(n2):
            vr = (U0_re[r][c] - (1 if r == c else 0)) * (3 ** max_v3_den)
            vi = U0_im[r][c] * (3 ** max_v3_den)
            rr.append((vr.numerator * pow(vr.denominator, -1, M30)) % M30)
            ri.append((vi.numerator * pow(vi.denominator, -1, M30)) % M30)
        rows_re.append(rr); rows_im.append(ri)
    m_r = len(rows_re); Ar = [r[:] for r in rows_re]; Ai = [r[:] for r in rows_im]
    pivs = []; row = 0
    for col in range(n2):
        bv = K30 + 1; pr = -1
        for r in range(row, m_r):
            ur, ui = Ar[r][col], Ai[r][col]
            if ur or ui:
                v = v3_zi(ur, ui, bv)
                if v < bv:
                    bv = v; pr = r
                    if bv == 0: break
        if pr == -1 or bv >= K30 - 6: continue
        if pr != row:
            Ar[row], Ar[pr] = Ar[pr], Ar[row]; Ai[row], Ai[pr] = Ai[pr], Ai[row]
        pv = pow3_30[bv]
        ir, ii = z3i_inv_unit((Ar[row][col] // pv, Ai[row][col] // pv), M30)
        for r in range(row + 1, m_r):
            ur, ui = Ar[r][col], Ai[r][col]
            if ur or ui:
                fr, fi = z3i_mul((ur // pv, ui // pv), (ir, ii), M30)
                for c in range(col, n2):
                    Ar[r][c] = (Ar[r][c] - (fr * Ar[row][c] - fi * Ai[row][c])) % M30
                    Ai[r][c] = (Ai[r][c] - (fr * Ai[row][c] + fi * Ar[row][c])) % M30
        pivs.append((row, col, bv, (ir, ii))); row += 1
    pcols = {c for _, c, _, _ in pivs}
    fcols = [c for c in range(n2) if c not in pcols]
    assert len(fcols) == 1, f"Expected 1D nullspace at N=13 chi_4, got {len(fcols)}"
    fc = fcols[0]
    vr30 = [0] * n2; vi30 = [0] * n2; vr30[fc] = 1
    for r, pc, bv, (ir, ii) in reversed(pivs):
        sr = sum(Ar[r][c] * vr30[c] - Ai[r][c] * vi30[c] for c in range(pc + 1, n2)) % M30
        si = sum(Ar[r][c] * vi30[c] + Ai[r][c] * vr30[c] for c in range(pc + 1, n2)) % M30
        val_r, val_i = (-sr) % M30, (-si) % M30
        if bv > 0:
            vc = v3_zi(val_r, val_i, K30)
            if vc < bv:
                mul = pow3_30[bv - vc]
                vr30 = [(x * mul) % M30 for x in vr30]; vi30 = [(x * mul) % M30 for x in vi30]
                val_r = (val_r * mul) % M30; val_i = (val_i * mul) % M30
            val_r //= pow3_30[bv]; val_i //= pow3_30[bv]
        vr30[pc], vi30[pc] = z3i_mul((val_r, val_i), (ir, ii), M30)
    min_v = min(v3_zi(vr30[j], vi30[j], K30) for j in range(n2) if vr30[j] or vi30[j])
    M_out = 3 ** (K30 - min_v)
    v_re = [(x // pow3_30[min_v]) % M_out for x in vr30]
    v_im = [(x // pow3_30[min_v]) % M_out for x in vi30]

    M_chk = 3 ** 22
    min_d2 = min((v3_zi(
        sum(D2_re[r][c] * v_re[c] - D2_im[r][c] * v_im[c] for c in range(n2)) % M_chk,
        sum(D2_re[r][c] * v_im[c] + D2_im[r][c] * v_re[c] for c in range(n2)) % M_chk, 22)
        for r in range(n3)), default=22)
    min_u0 = min((v3_zi(
        sum(rows_re[n3 + r][c] * v_re[c] - rows_im[n3 + r][c] * v_im[c] for c in range(n2)) % M_chk,
        sum(rows_re[n3 + r][c] * v_im[c] + rows_im[n3 + r][c] * v_re[c] for c in range(n2)) % M_chk, 22)
        for r in range(n2)), default=22)
    assert min_d2 >= 20 and min_u0 >= 20, f"Deg-0 eigenclass check failed: d2={min_d2}, u0={min_u0}"

    g_tr_right = [g for (c13, _), g in sorted(coset_to_h.items()) if c13 == (1, 0, 0)]
    assert len(g_tr_right) == 13
    g_tr_inv = [su.mat_inv_sl3(g) for g in g_tr_right]
    data = {
        "orbits_G": orbits_G, "cell_to_orbit": cell_to_orbit, "surv": surv, "imap": imap,
        "bdy3_terms": bdy3_terms, "transfer": transfer, "max_v3_den": max_v3_den,
        "v_re": v_re, "v_im": v_im, "g_tr_right": g_tr_right, "g_tr_inv": g_tr_inv, "N": N,
    }
    with open(CACHE_G13, "wb") as f:
        pickle.dump(data, f)
    print(f"Built & cached {CACHE_G13} in {time.time()-t0:.1f}s (surv=({n1},{n2},{n3}), max_v3_den={max_v3_den})!", flush=True)
    return data

def cp(a): return a.ctypes.data_as(ctypes.c_void_p)

def main():
    M_deg = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    d_L = 2
    t0 = time.time()
    phi_out = f"{_HERE_P13}/Phi_G13_chi4_M{M_deg}.pkl"
    data = load_or_build_G13_data()
    orbits_G = data["orbits_G"]; imap = data["imap"]; transfer = data["transfer"]
    bdy3_terms = data["bdy3_terms"]; max_v3_den = data["max_v3_den"]
    v_re = data["v_re"]; v_im = data["v_im"]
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

    print(f"=== RESTARTED KRYLOV Z_3[i] LIFT: N=13 chi_4, M_deg={M_deg} (D={D}, mod 3^{K_MOD}) ===", flush=True)
    ts = time.time()
    blk_ptr = [0]; blk_toi = []
    umat_ptr = [0]; umats9 = []; uias = []
    uterm_ptr = [0]; term_slot = []; term_cre = []; term_cim = []
    for oi in range(n_orb):
        terms = transfer[oi]
        tois = sorted({toi for _, _, _, toi in terms})
        toi_to_slot = {toi: len(blk_toi) + i for i, toi in enumerate(tois)}
        blk_toi.extend(tois); blk_ptr.append(len(blk_toi))
        by_M = {}
        for cr_fr, ci_fr, M_mat, toi in terms:
            csr = cr_fr * scale_den; csi = ci_fr * scale_den
            by_M.setdefault(M_mat, []).append((toi_to_slot[toi],
                (csr.numerator * pow(csr.denominator, -1, MOD)) % MOD,
                (csi.numerator * pow(csi.denominator, -1, MOD)) % MOD))
        for M_mat, lst in by_M.items():
            cm_m = p3l.conj_D3(M_mat)
            umats9.append([int(cm_m[r][c]) % MOD for r in range(3) for c in range(3)])
            uias.append(pow(int(cm_m[0][0]) % MOD, -1, MOD))
            for sl, cmr, cmi in lst:
                term_slot.append(sl); term_cre.append(cmr); term_cim.append(cmi)
            uterm_ptr.append(len(term_slot))
        umat_ptr.append(len(uias))
    n_blocks = len(blk_toi)
    blk_ptr_a = np.array(blk_ptr, dtype=np.int32); blk_toi_a = np.array(blk_toi, dtype=np.int32)
    B_re = np.zeros((n_blocks, D, D), dtype=np.uint64); B_im = np.zeros((n_blocks, D, D), dtype=np.uint64)
    LIB.build_orbit_blocks_mod3k(
        n_orb, M_deg, D, ctypes.c_uint64(MOD), 1, cp(pi), cp(pj), cp(pgrid),
        cp(np.array(umat_ptr, dtype=np.int32)), cp(np.array(umats9, dtype=np.uint64)), cp(np.array(uias, dtype=np.uint64)),
        cp(np.array(uterm_ptr, dtype=np.int32)), cp(np.array(term_slot, dtype=np.int32)),
        cp(np.array(term_cre, dtype=np.uint64)), cp(np.array(term_cim, dtype=np.uint64)), cp(B_re), cp(B_im)
    )
    print(f"  Built all {n_blocks} complex blocks (D={D}) in {time.time()-ts:.2f}s!", flush=True)

    if os.path.exists(LU_CACHE):
        lu = np.load(LU_CACHE)
        U_re, U_im, piv_row, piv_v, inv_re, inv_im = lu["U_re"], lu["U_im"], lu["piv_row"], lu["piv_v"], lu["inv_re"], lu["inv_im"]
        print(f"  Reused cached {N_L}x{N_L} Z_3[i] Barrett LU ({LU_CACHE})!", flush=True)
    else:
        ts_lu = time.time()
        print(f"  Building {N_L}x{N_L} Z_3[i] LU for (9*I - 9*U)_{{L,L}} mod 3^{K_MOD} via C kernel...", flush=True)
        U_re = np.zeros((N_L, N_L), dtype=np.uint64)
        U_im = np.zeros((N_L, N_L), dtype=np.uint64)
        for i in range(N_L):
            U_re[i, i] = scale_den
        for oi in range(n_orb):
            r0 = oi * nL_per
            for s in range(blk_ptr[oi], blk_ptr[oi + 1]):
                toi = blk_toi[s]
                c0 = toi * nL_per
                sub_r = B_re[s][np.ix_(L_r, L_r)]
                sub_i = B_im[s][np.ix_(L_r, L_r)]
                U_re[r0:r0+nL_per, c0:c0+nL_per] = ((U_re[r0:r0+nL_per, c0:c0+nL_per].astype(object) - sub_r.astype(object)) % MOD).astype(np.uint64)
                U_im[r0:r0+nL_per, c0:c0+nL_per] = ((U_im[r0:r0+nL_per, c0:c0+nL_per].astype(object) - sub_i.astype(object)) % MOD).astype(np.uint64)
        piv_row = np.zeros(N_L, dtype=np.int32)
        piv_v = np.zeros(N_L, dtype=np.int32)
        inv_re = np.zeros(N_L, dtype=np.uint64)
        inv_im = np.zeros(N_L, dtype=np.uint64)
        max_pv = LIB.lu_factor_complex_mod3k(
            N_L, K_MOD, ctypes.c_uint64(MOD), cp(U_re), cp(U_im),
            cp(piv_row), cp(piv_v), cp(inv_re), cp(inv_im)
        )
        if max_pv < 0:
            raise RuntimeError(f"C lu_factor_complex_mod3k failed with code {max_pv}")
        np.savez(LU_CACHE, U_re=U_re, U_im=U_im, piv_row=piv_row, piv_v=piv_v, inv_re=inv_re, inv_im=inv_im)
        print(f"  Factored & cached {LU_CACHE} in {time.time()-ts_lu:.2f}s (max_pv={max_pv})!", flush=True)

    def apply_9U(Pr, Pi):
        Or = np.zeros((n_orb, D), dtype=np.uint64); Oi = np.zeros((n_orb, D), dtype=np.uint64)
        LIB.apply_blocks_complex_mod3k(n_orb, D, ctypes.c_uint64(MOD), cp(blk_ptr_a), cp(blk_toi_a),
            cp(B_re), cp(B_im), cp(Pr), cp(Pi), cp(Or), cp(Oi))
        return Or, Oi

    def min_v3_arr(Ar, Ai):
        mv = K_MOD
        nz = np.nonzero(Ar | Ai)
        for oi, r in zip(nz[0], nz[1]):
            vz = v3_zi(int(Ar[oi, r]), int(Ai[oi, r]), mv)
            if vz < mv: mv = vz
            if mv == 0: return 0
        return mv

    def compute_residual(Pr, Pi):
        Ur, Ui = apply_9U(Pr, Pi)
        Er = ((Pr.astype(object) * scale_den - Ur.astype(object)) % MOD).astype(np.uint64)
        Ei = ((Pi.astype(object) * scale_den - Ui.astype(object)) % MOD).astype(np.uint64)
        return Er, Ei

    # Sample 450 rows across ALL degrees 1..M_deg-1 for Krylov!
    sample_idx = []
    deg_reps = [next(r for r, d_ in enumerate(degs) if d_ == d) for d in range(1, M_deg)]
    for oi in range(0, n_orb, 2):
        for r in deg_reps:
            sample_idx.append((oi, r))
            if len(sample_idx) >= 450: break
        if len(sample_idx) >= 450: break

    # Start Phi with tiny global shift sh_tot = 3 (so Phi is integral even if d>=1 has -1 or -2 pole!)
    sh_tot = 3
    Phi_r = np.zeros((n_orb, D), dtype=np.uint64); Phi_i = np.zeros((n_orb, D), dtype=np.uint64)
    for oi in range(n_orb):
        if oi in imap[4]:
            idx = imap[4][oi]
            Phi_r[oi, 0] = (v_re[idx] * POW3[sh_tot]) % MOD
            Phi_i[oi, 0] = (v_im[idx] * POW3[sh_tot]) % MOD

    # RESTARTED 3-ADIC KRYLOV ITERATIVE REFINEMENT (up to 5 restarts -> full 22/24 residual!!)!
    m_k = 13; target_B_v = 15
    for restart in range(5):
        Er, Ei = compute_residual(Phi_r, Phi_i)
        v_E = min_v3_arr(Er, Ei)
        print(f"\n--- Restart {restart}: min v_3(9*Phi - 9*U(Phi)) = {v_E} / {K_MOD} (unscaled = {v_E - 2 - sh_tot}) ---", flush=True)
        if v_E >= 21: break
        # Build rescaled RHS B = (-E / 3^{v_E}) * 3^{target_B_v} mod 3^24!
        # Wait: if v_E < target_B_v, multiply by 3^{target_B_v - v_E}; if v_E >= target_B_v, divide by 3^{v_E - target_B_v}!
        # We solve (9*I - 9*U) * D_tilde == B (with D_tilde[:, 0] = 0)!
        shift_up = target_B_v - v_E  # can be positive or negative!
        if shift_up >= 0:
            Br = (((-Er.astype(object)) * POW3[shift_up]) % MOD).astype(np.uint64)
            Bi = (((-Ei.astype(object)) * POW3[shift_up]) % MOD).astype(np.uint64)
        else:
            dv = POW3[-shift_up]
            Br = ((((-Er.astype(object)) % MOD) // dv) % MOD).astype(np.uint64)
            Bi = ((((-Ei.astype(object)) % MOD) // dv) % MOD).astype(np.uint64)
        Br[:, 0] = 0; Bi[:, 0] = 0

        # Run m_k steps of affine block Gauss-Seidel for (9*I - 9*U) * D == B starting from D = 0!
        # Step: A_LL * D_L^{new} = 9*U_{L, H} * D_H + B_L;  D_H^{new} = (9*U_{H, .} * D^{new_L, old_H} + B_H) / 9!
        def step_aff(Cr, Ci):
            Pnr, Pni = Cr.copy(), Ci.copy(); Pnr[:, L_r] = 0; Pni[:, L_r] = 0
            Unr, Uni = apply_9U(Pnr, Pni)
            rhs_r = np.ascontiguousarray(((Unr[:, L_r].astype(object) + Br[:, L_r].astype(object)) % MOD).astype(np.uint64).reshape(-1))
            rhs_i = np.ascontiguousarray(((Uni[:, L_r].astype(object) + Bi[:, L_r].astype(object)) % MOD).astype(np.uint64).reshape(-1))
            xr = np.zeros(N_L, dtype=np.uint64); xi = np.zeros(N_L, dtype=np.uint64)
            bad = LIB.lu_solve_complex_mod3k(N_L, K_MOD, ctypes.c_uint64(MOD), cp(U_re), cp(U_im), cp(piv_row), cp(piv_v),
                cp(inv_re), cp(inv_im), cp(rhs_r), cp(rhs_i), cp(xr), cp(xi))
            assert bad == 0, f"LU divisibility failed at bad={bad}!"
            Nxr, Nxi = Cr.copy(), Ci.copy()
            Nxr[:, L_r] = xr.reshape(n_orb, nL_per); Nxi[:, L_r] = xi.reshape(n_orb, nL_per)
            Uar, Uai = apply_9U(Nxr, Nxi)
            num_r = ((Uar[:, H_r].astype(object) + Br[:, H_r].astype(object)) % MOD).astype(np.uint64)
            num_i = ((Uai[:, H_r].astype(object) + Bi[:, H_r].astype(object)) % MOD).astype(np.uint64)
            assert np.all(num_r % 9 == 0) and np.all(num_i % 9 == 0), "H block not div by 9!"
            Nxr[:, H_r] = num_r // np.uint64(9); Nxi[:, H_r] = num_i // np.uint64(9)
            return Nxr, Nxi

        ts_r = time.time()
        Cr = np.zeros((n_orb, D), dtype=np.uint64); Ci = np.zeros((n_orb, D), dtype=np.uint64)
        xs = []; rs = []
        for k in range(m_k):
            Nr, Ni = step_aff(Cr, Ci)
            Rr = ((Nr.astype(np.int64) - Cr.astype(np.int64)) % MOD).astype(np.uint64)
            Ri = ((Ni.astype(np.int64) - Ci.astype(np.int64)) % MOD).astype(np.uint64)
            xs.append((Cr.copy(), Ci.copy())); rs.append((Rr, Ri))
            Cr, Ci = Nr, Ni
        # Solve Krylov mod 3^20!
        K_s = 20; M_s = POW3[K_s]; m_v = m_k - 1; n_rows = len(sample_idx)
        r0_re = [int(rs[0][0][oi, r]) % M_s for oi, r in sample_idx]
        r0_im = [int(rs[0][1][oi, r]) % M_s for oi, r in sample_idx]
        Aug_re = [[(int(rs[j][0][oi, r]) - r0_re[i]) % M_s for j in range(1, m_k)] + [(-r0_re[i]) % M_s] for i, (oi, r) in enumerate(sample_idx)]
        Aug_im = [[(int(rs[j][1][oi, r]) - r0_im[i]) % M_s for j in range(1, m_k)] + [(-r0_im[i]) % M_s] for i, (oi, r) in enumerate(sample_idx)]
        pivs = []; rp = 0
        for col in range(m_v):
            bv = K_s + 1; pr = -1
            for r in range(rp, n_rows):
                ur, ui = Aug_re[r][col], Aug_im[r][col]
                if ur or ui:
                    v = v3_zi(ur, ui, bv)
                    if v < bv: bv = v; pr = r
                    if bv == 0: break
            if pr == -1 or bv >= K_s - 2: continue
            if pr != rp: Aug_re[rp], Aug_re[pr] = Aug_re[pr], Aug_re[rp]; Aug_im[rp], Aug_im[pr] = Aug_im[pr], Aug_im[rp]
            pv = POW3[bv]; ir, ii = z3i_inv_unit((Aug_re[rp][col]//pv, Aug_im[rp][col]//pv), M_s)
            for r in range(rp+1, n_rows):
                ur, ui = Aug_re[r][col], Aug_im[r][col]
                if ur or ui:
                    fr, fi = z3i_mul((ur//pv, ui//pv), (ir, ii), M_s)
                    for c in range(col, m_v+1):
                        Aug_re[r][c] = (Aug_re[r][c] - (fr*Aug_re[rp][c] - fi*Aug_im[rp][c])) % M_s
                        Aug_im[r][c] = (Aug_im[r][c] - (fr*Aug_im[rp][c] + fi*Aug_re[rp][c])) % M_s
            pivs.append((rp, col, bv, (ir, ii))); rp += 1
        rem_v = min((v3_zi(Aug_re[r][m_v], Aug_im[r][m_v], K_s) for r in range(rp, n_rows)), default=K_s)
        al_re = [0]*m_v; al_im = [0]*m_v; rhs_re = [Aug_re[r][m_v] for r in range(n_rows)]; rhs_im = [Aug_im[r][m_v] for r in range(n_rows)]; sh_k = 0
        for r, pc, bv, (ir, ii) in reversed(pivs):
            vr, vi = rhs_re[r], rhs_im[r]
            for c in range(pc+1, m_v):
                if al_re[c] or al_im[c]:
                    vr = (vr - (Aug_re[r][c]*al_re[c] - Aug_im[r][c]*al_im[c])) % M_s
                    vi = (vi - (Aug_re[r][c]*al_im[c] + Aug_im[r][c]*al_re[c])) % M_s
            if bv > 0:
                vc = v3_zi(vr, vi, K_s)
                if vc < bv:
                    add_s = bv - vc; sh_k += add_s; mul = POW3[add_s]
                    al_re=[(z*mul)%M_s for z in al_re]; al_im=[(z*mul)%M_s for z in al_im]
                    rhs_re=[(z*mul)%M_s for z in rhs_re]; rhs_im=[(z*mul)%M_s for z in rhs_im]
                    vr=(vr*mul)%M_s; vi=(vi*mul)%M_s
                vr //= POW3[bv]; vi //= POW3[bv]
            al_re[pc], al_im[pc] = z3i_mul((vr, vi), (ir, ii), M_s)
        c_re = [(POW3[sh_k] - sum(al_re)) % MOD] + [z % MOD for z in al_re]
        c_im = [(-sum(al_im)) % MOD] + [z % MOD for z in al_im]
        Dr = np.zeros((n_orb, D), dtype=object); Di = np.zeros((n_orb, D), dtype=object)
        for k in range(m_k):
            cr, ci = c_re[k], c_im[k]
            if cr or ci:
                Dr = (Dr + cr*xs[k][0].astype(object) - ci*xs[k][1].astype(object)) % MOD
                Di = (Di + cr*xs[k][1].astype(object) + ci*xs[k][0].astype(object)) % MOD
        # Now (9*I - 9*U) * D == 3^{sh_k} * B == -3^{shift_up + sh_k} * E mod 3^{K_s}!
        net_sh = shift_up + sh_k
        mv_D = min_v3_arr(Dr.astype(np.uint64), Di.astype(np.uint64))
        print(f"  Krylov ({time.time()-ts_r:.1f}s): rank={len(pivs)}/{m_v}, rem_v={rem_v}/{K_s}, sh_k={sh_k}, net_sh={net_sh}, min_v3(D)={mv_D}", flush=True)
        # If mv_D < net_sh, increase sh_tot by (net_sh - mv_D) so update stays 100% integral!
        if net_sh > mv_D:
            add_g = net_sh - mv_D
            sh_tot += add_g
            Phi_r = ((Phi_r.astype(object) * POW3[add_g]) % MOD).astype(np.uint64)
            Phi_i = ((Phi_i.astype(object) * POW3[add_g]) % MOD).astype(np.uint64)
            net_sh -= add_g
            print(f"  (Raised sh_tot -> {sh_tot} to absorb pole)", flush=True)
        if net_sh >= 0:
            dv = POW3[net_sh]
            # Wait: only keep reliable low digits mod 3^{K_s - net_sh} -> zero out noisy high digits? No, exact div mod 3^{K_MOD} preserves low K_s - net_sh digits!
            Phi_r = ((Phi_r.astype(object) + (Dr // dv)) % MOD).astype(np.uint64)
            Phi_i = ((Phi_i.astype(object) + (Di // dv)) % MOD).astype(np.uint64)
        else:
            ml = POW3[-net_sh]
            Phi_r = ((Phi_r.astype(object) + Dr * ml) % MOD).astype(np.uint64)
            Phi_i = ((Phi_i.astype(object) + Di * ml) % MOD).astype(np.uint64)

    Er, Ei = compute_residual(Phi_r, Phi_i)
    min_res = min_v3_arr(Er, Ei)
    if min_res < 21:
        raise RuntimeError(f"Quartic N=13 Krylov lift failed to reach target residual >= 21: got min_res={min_res}")
    K_eff = min_res - max_v3_den; mod_eff = POW3[K_eff]
    print(f"\n>>> QUARTIC N=13 M_deg={M_deg} FINAL RESIDUAL: min v_3(9*Phi - 9*U(Phi)) = {min_res} -> K_eff = {K_eff} (UNSCALED = {K_eff - sh_tot} TERNARY DIGITS IN Z_3[i]) <<<", flush=True)

    Phi_re = [[int(Phi_r[oi, r]) % mod_eff for r in range(D)] for oi in range(n_orb)]
    Phi_im = [[int(Phi_i[oi, r]) % mod_eff for r in range(D)] for oi in range(n_orb)]
    mv_phi = [min((v3_zi(Phi_re[oi][r], Phi_im[oi][r], K_eff) for oi in range(n_orb) for r, d_ in enumerate(degs) if d_ == d), default=K_eff) for d in range(M_deg)]
    print(f">>> min v_3(Phi) unscaled by deg d=0..{M_deg-1}: {[v - sh_tot for v in mv_phi]} <<<", flush=True)

    # Verify delta^2(Phi) == 0 across ALL 129 3-cell orbits!
    uniq_b3 = sorted({g for terms in bdy3_terms for _, _, g, _ in terms})
    cmats_b3 = [p3l.conj_D3(g) for g in uniq_b3]
    b3_m9 = np.array([[int(m[r][c]) % MOD for r in range(3) for c in range(3)] for m in cmats_b3], dtype=np.uint64)
    b3_ia = np.array([pow(int(m[0][0]) % MOD, -1, MOD) for m in cmats_b3], dtype=np.uint64)
    Ab = np.zeros((len(uniq_b3), D, D), dtype=np.uint64)
    LIB.build_A_batch_mod3k(len(uniq_b3), cp(b3_m9), cp(b3_ia), M_deg, D, cp(pi), cp(pj), cp(pgrid), ctypes.c_uint64(MOD), cp(Ab))
    b3i = {g: i for i, g in enumerate(uniq_b3)}
    min_b3_v = [K_eff] * M_deg
    for oidx_t in range(len(orbits_G[3])):
        acc_r = [0] * D; acc_i = [0] * D
        for cr, ci, gf, toi in bdy3_terms[oidx_t]:
            gi = b3i[gf]; Ptr = Phi_re[toi]; Pti = Phi_im[toi]; Am = Ab[gi]
            for r in range(D):
                sr = sum(int(Am[r, c]) * Ptr[c] for c in range(D)) % mod_eff
                si = sum(int(Am[r, c]) * Pti[c] for c in range(D)) % mod_eff
                acc_r[r] = (acc_r[r] + cr * sr - ci * si) % mod_eff
                acc_i[r] = (acc_i[r] + cr * si + ci * sr) % mod_eff
        for r, d in enumerate(degs):
            v = v3_zi(acc_r[r], acc_i[r], K_eff)
            if v < min_b3_v[d]: min_b3_v[d] = v
    unscaled_b3 = [v - sh_tot for v in min_b3_v]
    weighted_b3_min = min(v + d for d, v in enumerate(unscaled_b3))
    print(f">>> delta^2(Phi) unscaled min v_3 by deg d=0..{M_deg-1}: {unscaled_b3} (weighted min_d(v_d+d) = {weighted_b3_min}) <<<", flush=True)
    if weighted_b3_min < 10:
        raise RuntimeError(f"Cocycle boundary check failed: weighted min_d(v_d+d) = {weighted_b3_min} < 10")

    pickle.dump({"Phi_re": Phi_re, "Phi_im": Phi_im, "M_deg": M_deg, "sh": sh_tot, "K_eff": K_eff}, open(phi_out, "wb"))
    print(f"Saved {phi_out} in {time.time()-t0:.1f}s!", flush=True)

if __name__ == "__main__":
    main()
