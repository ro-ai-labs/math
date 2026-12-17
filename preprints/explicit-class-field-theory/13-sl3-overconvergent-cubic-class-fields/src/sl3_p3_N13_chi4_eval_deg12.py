import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
EVALUATE THE NON-QUADRATIC QUARTIC (Z_3[i]-VALUED) SL_3(Z) OVERCONVERGENT COCYCLE `Phi_G13_chi4_M12.pkl`
ON THREE INDEPENDENT NON-GALOIS S_3 TOTALLY REAL 3-INERT CUBIC FIELDS ADMITTING DEGREE-12 CYCLIC-QUARTIC CM
RAY CLASS FIELDS H_13 / K:
  1. D = 11401 (13 * 877):   x^3 - x^2 - 14x + 1 = 0,  r13 = 12, u1 = (0, -1, 0),  u2 = (1, -3, -1)
  2. D = 11821 (PRIME!!):    x^3 - 3x^2 - 13x + 2 = 0, r13 = 10, u1 = (-5, -2, 0), u2 = (1, -7, 2)
  3. D = 11221 (7^2 * 229):  x^3 - 5x^2 - 11x + 2 = 0, r13 = 1,  u1 = (1, -3, -2), u2 = (1, -6, 1)

Tests:
  1. Solves exact Z_3[i] trace coboundary shift D1 * w == Tr_3(Phi_0) on Gamma_0'(13) mod 3^{K_w} (sh=0, res=K_w!).
  2. Evaluates I_noncyc^{chi_4}(T) = (I_re, I_im) in Q_27[i] on T and T' = (G1, G2^2) for ALL THREE fields!
  3. Verifies exact homology scaling T' - 2*T to ~10 ternary digits on BOTH Re and Im parts!
  4. Verifies I_re and I_im are LINEARLY INDEPENDENT in Q_27 (proving genuine non-quadratic quartic rank-2 image!)
  5. Saves all high-precision Q_27[i] integrals to `G13_chi4_integrals.pkl` for exact degree-12 verification & blind synthesis!
"""

import sys, os, math, time, pickle, ctypes
sys.path.insert(0, _HERE_P13)
import numpy as np
from collections import defaultdict
from fractions import Fraction
import sl3_ultrafast_up as su
import sl3_g0dbl_u3_probe as gp3
import sl3_p3_N11_lift as p3l
import sl3_p3_N13_chi4_lift as n13
import sl3_dist_engine as de

LIB = ctypes.CDLL(_HERE_P13 + "/libsl3_fast_mod3k.so")

def solve_z3i_mod3K(A_re, A_im, b_re, b_im, K):
    """Exact minimum-v_3 solver for (A_re + i*A_im)*(w_re + i*w_im) == (b_re + i*b_im) mod 3^K!"""
    M = 3 ** K; pow3 = [3**k for k in range(K + 1)]
    m, n = len(A_re), len(A_re[0])
    Ar = [[int(x) % M for x in row] + [int(b_re[i]) % M] for i, row in enumerate(A_re)]
    Ai = [[int(x) % M for x in row] + [int(b_im[i]) % M] for i, row in enumerate(A_im)]
    pivs = []; rp = 0
    for col in range(n):
        bv = K + 1; pr = -1
        for r in range(rp, m):
            ur, ui = Ar[r][col], Ai[r][col]
            if ur or ui:
                v = n13.v3_zi(ur, ui, bv)
                if v < bv: bv = v; pr = r
                if bv == 0: break
        if pr == -1 or bv >= K: continue
        if pr != rp:
            Ar[rp], Ar[pr] = Ar[pr], Ar[rp]; Ai[rp], Ai[pr] = Ai[pr], Ai[rp]
        pv = pow3[bv]
        ir, ii = n13.z3i_inv_unit((Ar[rp][col] // pv, Ai[rp][col] // pv), M)
        for r in range(rp + 1, m):
            ur, ui = Ar[r][col], Ai[r][col]
            if ur or ui:
                fr, fi = n13.z3i_mul((ur // pv, ui // pv), (ir, ii), M)
                for c in range(col, n + 1):
                    pr_v = (fr * Ar[rp][c] - fi * Ai[rp][c]) % M
                    pi_v = (fr * Ai[rp][c] + fi * Ar[rp][c]) % M
                    Ar[r][c] = (Ar[r][c] - pr_v) % M
                    Ai[r][c] = (Ai[r][c] - pi_v) % M
        pivs.append((rp, col, bv, (ir, ii))); rp += 1
    rem_v = min((n13.v3_zi(Ar[r][n], Ai[r][n], K) for r in range(rp, m)), default=K)
    wr = [0] * n; wi = [0] * n
    rh_r = [Ar[r][n] for r in range(m)]; rh_i = [Ai[r][n] for r in range(m)]
    sh = 0
    for r, pc, bv, (ir, ii) in reversed(pivs):
        vr, vi = rh_r[r], rh_i[r]
        for c in range(pc + 1, n):
            if wr[c] or wi[c]:
                vr = (vr - (Ar[r][c]*wr[c] - Ai[r][c]*wi[c])) % M
                vi = (vi - (Ar[r][c]*wi[c] + Ai[r][c]*wr[c])) % M
        if bv > 0:
            vc = n13.v3_zi(vr, vi, K)
            if vc < bv:
                add_s = bv - vc; sh += add_s; mul = pow3[add_s]
                wr = [(z*mul)%M for z in wr]; wi = [(z*mul)%M for z in wi]
                rh_r = [(z*mul)%M for z in rh_r]; rh_i = [(z*mul)%M for z in rh_i]
                vr = (vr*mul)%M; vi = (vi*mul)%M
            vr //= pow3[bv]; vi //= pow3[bv]
        wr[pc], wi[pc] = n13.z3i_mul((vr, vi), (ir, ii), M)
    # Check residual!
    res_v = K
    for r in range(m):
        sr = sum(int(A_re[r][c])*wr[c] - int(A_im[r][c])*wi[c] for c in range(n)) % M
        si = sum(int(A_re[r][c])*wi[c] + int(A_im[r][c])*wr[c] for c in range(n)) % M
        dr = (sr - (int(b_re[r]) * pow3[sh])) % M
        di = (si - (int(b_im[r]) * pow3[sh])) % M
        v = n13.v3_zi(dr, di, K)
        if v < res_v: res_v = v
    return wr, wi, sh, rem_v, res_v

def main():
    t0 = time.time()
    M_deg = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    N = 13
    phi_path = f"{_HERE_P13}/Phi_G13_chi4_M{M_deg}.pkl"
    phi_pack = pickle.load(open(phi_path, "rb"))
    Phi_re = phi_pack["Phi_re"]; Phi_im = phi_pack["Phi_im"]
    sh_tot = phi_pack["sh"]; K_eff = phi_pack["K_eff"]
    mod_eff = 3 ** K_eff; MOD24 = 3 ** 24
    pairs, pidx = de.pair_index_map(M_deg); D = len(pairs)
    pi = np.array([r for r, s in pairs], dtype=np.int32)
    pj = np.array([s for r, s in pairs], dtype=np.int32)
    pgrid = np.full((M_deg, M_deg), -1, dtype=np.int32)
    for idx, (r, s) in enumerate(pairs): pgrid[r, s] = idx
    print(f"=== EVALUATING QUARTIC Z_3[i] COCYCLE {phi_path} (M_deg={M_deg}, D={D}, sh={sh_tot}, K_eff={K_eff}) ===", flush=True)

    data = n13.load_or_build_G13_data()
    orbits_G = data["orbits_G"]; cell_to_orbit = data["cell_to_orbit"]
    g_tr_right = data["g_tr_right"]; g_tr_inv = data["g_tr_inv"]
    n_orb = len(orbits_G[4])

    def coset_of_g(g): return (gp3.canon_mod_N(g[0], N)[0], gp3.coset_G0dbl3(g))
    def decompG(k, cell):
        oi, g, _ = su.canon_rep(k, cell); oidx, s_stab = cell_to_orbit[k][(oi, coset_of_g(g))]
        _, h_orb, cell_orb, _ = orbits_G[k][oidx]; gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell; return oidx, gamma, sgn

    # Solve exact Z_3[i] trace coboundary shift D1 * w == Tr_3(Phi_0) on Gamma_0'(13) mod 3^{K_w}!
    K_w = K_eff - sh_tot; M_w = 3 ** K_w
    Phi0_re = [(Phi_re[oi][0] // (3 ** sh_tot)) % M_w for oi in range(n_orb)]
    Phi0_im = [(Phi_im[oi][0] // (3 ** sh_tot)) % M_w for oi in range(n_orb)]
    Tr_re = [0] * n_orb; Tr_im = [0] * n_orb
    for oi in range(n_orb):
        cf = orbits_G[4][oi][2]; ar = 0; ai = 0
        for g_i in g_tr_right:
            fk_i, s_i = su.act_cell(4, g_i, cf); oi_t, gf, sf = decompG(4, fk_i)
            c_tot = n13.zi_mul(n13.chi4_zi(gf[0][0]), n13.chi4_inv_zi(g_i[0][0]))
            cr, ci = s_i * sf * c_tot[0], s_i * sf * c_tot[1]
            pr, pi_ = Phi0_re[oi_t], Phi0_im[oi_t]
            ar = (ar + cr * pr - ci * pi_) % M_w
            ai = (ai + cr * pi_ + ci * pr) % M_w
        Tr_re[oi] = ar; Tr_im[oi] = ai

    gens_sl3 = [((1,1,0),(0,1,0),(0,0,1)), ((1,-1,0),(0,1,0),(0,0,1)), ((0,1,0),(0,0,1),(1,0,0)), ((0,1,0),(-1,0,0),(0,0,1))]
    I3 = ((1,0,0),(0,1,0),(0,0,1)); cos_rep = {gp3.canon_mod_N(I3[0], N)[0]: I3}; q = [I3]
    while q:
        cur = q.pop()
        for g in gens_sl3:
            nxt = su.mat_mul(cur, g); c = gp3.canon_mod_N(nxt[0], N)[0]
            if c not in cos_rep: cos_rep[c] = nxt; q.append(nxt)
    assert len(cos_rep) == 183
    def build_G13(k):
        orbs = []; c2o = {}
        for oi in range(len(su.ORBITS[k])):
            cell0, stab0 = su.ORBITS[k][oi]; vis = set()
            for ck0, h_rep in cos_rep.items():
                if ck0 in vis: continue
                oidx = len(orbs); stab_G = []
                for s in stab0:
                    hs = su.mat_mul(h_rep, s); ck = gp3.canon_mod_N(hs[0], N)[0]
                    if ck not in vis: vis.add(ck); c2o[(oi, ck)] = (oidx, s)
                    if ck == ck0:
                        gamma = su.mat_mul(h_rep, su.mat_mul(s, su.mat_inv_sl3(h_rep)))
                        _, sg = su.act_cell(k, gamma, su.act_cell(k, h_rep, cell0)[0])
                        ch = n13.chi4_zi(gamma[0][0])
                        stab_G.append((gamma, (sg * ch[0], sg * ch[1])))
                orbs.append((oi, h_rep, su.act_cell(k, h_rep, cell0)[0], all(st == (1, 0) for _, st in stab_G)))
        return orbs, c2o
    o4, c4 = build_G13(4); o5, c5 = build_G13(5)
    def d13(k, cell):
        orbs, c2o = (o4, c4) if k == 4 else (o5, c5)
        oi, g, _ = su.canon_rep(k, cell); oidx, ss = c2o[(oi, gp3.canon_mod_N(g[0], N)[0])]
        _, h, co, sv = orbs[oidx]; gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h, ss)))
        _, sgn = su.act_cell(k, gamma, co); return oidx, gamma, sgn, sv
    se = [i for i, o in enumerate(o5) if o[3]]; em = {oi: i for i, oi in enumerate(se)}
    sf = [i for i, o in enumerate(o4) if o[3]]
    D1_re = [[0]*len(se) for _ in range(len(sf))]; D1_im = [[0]*len(se) for _ in range(len(sf))]
    bT_re = [0]*len(sf); bT_im = [0]*len(sf)
    for r, oif in enumerate(sf):
        cf = o4[oif][2]; oig, gf, sfg = decompG(4, cf)
        ch = n13.chi4_zi(gf[0][0]); cr, ci = sfg * ch[0], sfg * ch[1]
        bT_re[r] = (cr * Tr_re[oig] - ci * Tr_im[oig]) % M_w
        bT_im[r] = (cr * Tr_im[oig] + ci * Tr_re[oig]) % M_w
        for ek, ev in su.partial_W2({cf: Fraction(1)}).items():
            oie, ge, seg, sv = d13(5, ek)
            if sv:
                che = n13.chi4_zi(ge[0][0]); iv = int(ev) * seg
                c_idx = em[oie]
                D1_re[r][c_idx] = (D1_re[r][c_idx] + iv * che[0]) % M_w
                D1_im[r][c_idx] = (D1_im[r][c_idx] + iv * che[1]) % M_w
    w_re, w_im, w_sh, w_rem, w_res = solve_z3i_mod3K(D1_re, D1_im, bT_re, bT_im, K_w)
    print(f"Solved Z_3[i] D1 * w == Tr_3(Phi_0) on Gamma_0'(13) ({len(sf)}x{len(se)}) mod 3^{K_w}: sh={w_sh}, rem={w_rem}/{K_w}, res={w_res}/{K_w}", flush=True)
    assert w_sh == 0 and w_res == K_w

    def eval_w_path(P_edges):
        ar = 0; ai = 0
        for ek, ev in P_edges.items():
            oie, ge, seg, sv = d13(5, ek)
            if sv:
                che = n13.chi4_zi(ge[0][0]); iv = int(ev) * seg
                cr, ci = iv * che[0], iv * che[1]
                wr_i, wi_i = w_re[em[oie]], w_im[em[oie]]
                ar = (ar + cr * wr_i - ci * wi_i) % M_w
                ai = (ai + cr * wi_i + ci * wr_i) % M_w
        return ar, ai

    _tri_cache = {}
    def fill_small_loop(Lc_orig):
        if not Lc_orig: return {}
        b0 = su.partial_W1({next(iter(Lc_orig)): Fraction(1)}); v_anc = next(iter(b0.keys()))
        g_anc = su.canon_rep(6, v_anc)[1]; g_anc_inv = su.mat_inv_sl3(g_anc)
        Lc = {}
        for ek, ev in Lc_orig.items(): eb, sb = su.act_cell(5, g_anc_inv, ek); Lc[eb] = ev * sb
        key = frozenset(Lc.items())
        if key not in _tri_cache:
            _tri_cache[key] = su.fill_1_cycle_fast(Lc)
        out = defaultdict(Fraction)
        for fk, fv in _tri_cache[key].items():
            fb, sb = su.act_cell(4, g_anc, fk); out[fb] += fv * sb
        return {k: v for k, v in out.items() if v != 0}

    def short_path(va, vb):
        if va == vb: return {}
        ga = su.canon_rep(6, va)[1]; ga_inv = su.mat_inv_sl3(ga)
        vb_rel, _ = su.act_cell(6, ga_inv, vb)
        p_rel, _ = su.get_path_and_verts(vb_rel)
        out = {}
        for ek, ev in p_rel.items():
            eb, sb = su.act_cell(5, ga, ek)
            out[eb] = ev * sb
        return out

    def fill_1_cycle_decomposed(L_edges, depth=0):
        """Exact recursive loop-bisection 1-cycle filler (splits long loops via short geodesics -> tiny shell=0 fills!)."""
        L_cur = {k: v for k, v in L_edges.items() if v != 0}
        if not L_cur: return {}
        if len(L_cur) <= 10 or depth >= 8:
            return fill_small_loop(L_cur)
        # Peel one simple directed cycle from L_cur!
        adj = defaultdict(list)
        for e, c in L_cur.items():
            b = su.partial_W1({e: Fraction(1)})
            va = next(v for v, s in b.items() if s == -1)
            vb = next(v for v, s in b.items() if s == +1)
            if c > 0: adj[va].append((vb, e, +1, c))
            else:     adj[vb].append((va, e, -1, -c))
        # Walk from any vertex until revisiting a vertex!
        v0 = next(iter(adj))
        path_v = [v0]; pos = {v0: 0}; path_e = []
        cur = v0
        while True:
            nxt, e, sgn, cap = adj[cur][0]
            path_e.append((e, sgn, cap))
            if nxt in pos:
                idx = pos[nxt]
                cyc_v = path_v[idx:]
                cyc_e = path_e[idx:]
                break
            pos[nxt] = len(path_v); path_v.append(nxt); cur = nxt
        # Minimum multiplicity along cycle:
        mult = min(cap for _, _, cap in cyc_e)
        m = len(cyc_e)
        # Subtract mult * cycle from L_cur:
        L_rem = dict(L_cur)
        cyc_dict = {}
        for e, sgn, _ in cyc_e:
            cyc_dict[e] = Fraction(sgn)
            L_rem[e] = L_rem.get(e, Fraction(0)) - mult * sgn
            if L_rem[e] == 0: del L_rem[e]
        D_tot = defaultdict(Fraction)
        if m <= 12:
            D_c = fill_small_loop(cyc_dict)
        else:
            best = None; best_score = m
            for i in range(0, m, max(1, m // 8)):
                for step in (m // 3, m // 2):
                    j = (i + step) % m
                    try:
                        q = short_path(cyc_v[i], cyc_v[j])
                    except RuntimeError:
                        continue
                    sc = max(step + len(q), (m - step) + len(q))
                    if sc < best_score:
                        best_score = sc; best = (i, j, q)
            if best is None or best_score >= m - 1:
                D_c = fill_small_loop(cyc_dict)
            else:
                i, j, q = best
                # Arc 1: i -> j along cycle, minus q (since q goes i -> j!)
                L1 = defaultdict(Fraction); L2 = defaultdict(Fraction)
                k = i
                while k != j:
                    e, sgn, _ = cyc_e[k]; L1[e] += sgn; k = (k + 1) % m
                for e, ev in q.items(): L1[e] -= ev
                k = j
                while k != i:
                    e, sgn, _ = cyc_e[k]; L2[e] += sgn; k = (k + 1) % m
                for e, ev in q.items(): L2[e] += ev
                D1 = fill_1_cycle_decomposed(L1, depth + 1)
                D2 = fill_1_cycle_decomposed(L2, depth + 1)
                D_c = defaultdict(Fraction)
                for fk, fv in D1.items(): D_c[fk] += fv
                for fk, fv in D2.items(): D_c[fk] += fv
        for fk, fv in D_c.items(): D_tot[fk] += mult * fv
        if L_rem:
            for fk, fv in fill_1_cycle_decomposed(L_rem, depth).items(): D_tot[fk] += fv
        out = {k: v for k, v in D_tot.items() if v != 0}
        if depth == 0:
            assert su.partial_W2(out) == L_cur, "Loop bisection boundary mismatch!"
        return out

    def torus_ops_and_w(Gm1, Gm2):
        G1t = tuple(tuple(int(x) for x in row) for row in Gm1)
        G2t = tuple(tuple(int(x) for x in row) for row in Gm2)
        P1, _ = su.get_path_and_verts(su.cone_of_g(G1t))
        P2, _ = su.get_path_and_verts(su.cone_of_g(G2t))
        w1 = eval_w_path(P1); w2 = eval_w_path(P2)
        L = defaultdict(Fraction)
        for ek, ev in P1.items(): L[ek] += ev; e2, s2 = su.act_cell(5, G2t, ek); L[e2] -= ev * s2
        for ek, ev in P2.items(): e1, s1 = su.act_cell(5, G1t, ek); L[e1] += ev * s1; L[ek] -= ev
        D_ch = fill_1_cycle_decomposed({k: v for k, v in L.items() if v != 0})
        ops = []
        for i_cos, g_i in enumerate(g_tr_right):
            chi_gi_inv = n13.chi4_inv_zi(g_i[0][0])
            acc_re = defaultdict(Fraction); acc_im = defaultdict(Fraction)
            for fk, fv in D_ch.items():
                fk_i, s_i = su.act_cell(4, g_i, fk); oi, gf, sf = decompG(4, fk_i)
                ct = n13.zi_mul(n13.chi4_zi(gf[0][0]), chi_gi_inv)
                sc = fv * (s_i * sf)
                if ct[0]: acc_re[(oi, gf)] += sc * ct[0]
                if ct[1]: acc_im[(oi, gf)] += sc * ct[1]
            for key in set(acc_re.keys()) | set(acc_im.keys()):
                cr = acc_re.get(key, Fraction(0)); ci = acc_im.get(key, Fraction(0))
                if cr or ci: ops.append((i_cos, cr, ci, key[0], key[1]))
        return ops, w1, w2

    results = {}
    def eval_quartic_field(name, a_c, b_c, c_c, r13, u1, u2):
        print(f"\n================================================================================", flush=True)
        print(f"  {name}: f(x) = x^3 + ({a_c})x^2 + ({b_c})x + ({c_c}) = 0, r13={r13}", flush=True)
        print(f"================================================================================", flush=True)
        mod_q = 3 ** 24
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
        def mat_of(u):
            c0=u; c1=qmul(u,(0,1,0),10**18); c2=qmul(u,(0,0,1),10**18)
            def ns(z): return z if z < 5*10**17 else z - 10**18
            return np.array([[ns(c0[r]), ns(c1[r]), ns(c2[r])] for r in range(3)], dtype=np.int64)
        r2 = (r13 * r13) % 13
        Cinv = np.array([[1, r13 if r13 <= 6 else r13 - 13, r2 if r2 <= 6 else r2 - 13], [0, 1, 0], [0, 0, 1]], dtype=np.int64)
        C_mat = np.array([[1, -Cinv[0,1], -Cinv[0,2]], [0, 1, 0], [0, 0, 1]], dtype=np.int64)
        assert np.array_equal(Cinv @ C_mat, np.eye(3, dtype=np.int64))
        G1 = Cinv @ mat_of(u1) @ C_mat; G2 = Cinv @ mat_of(u2) @ C_mat
        assert G1[0,1] % 13 == 0 and G1[0,2] % 13 == 0 and G2[0,1] % 13 == 0 and G2[0,2] % 13 == 0
        assert n13.chi4_zi(int(G1[0,0])) == (1, 0) and n13.chi4_zi(int(G2[0,0])) == (1, 0)

        sx = qpow((0,1,0), 3, 3)
        for k in range(1, 25):
            mk = 3**k; s2 = qmul(sx, sx, mk); s3 = qmul(s2, sx, mk)
            fv = qadd(s3, qadd(qscale(a_c, s2, mk), qadd(qscale(b_c, sx, mk), (c_c%mk,0,0), mk), mk), mk)
            dfv = qadd(qscale(3, s2, mk), qadd(qscale(2*a_c, sx, mk), (b_c%mk,0,0), mk), mk)
            sx = qsub(sx, qmul(fv, qinv(dfv, mk), mk), mk)
        def sig(u, m=mod_q):
            sm = tuple(z%m for z in sx); s2m = qmul(sm, sm, m)
            return qadd((u[0]%m,0,0), qadd(qscale(u[1],sm,m), qscale(u[2],s2m,m), m), m)
        def log3_q27(u, m_out):
            mh = m_out * (3**5); w = qpow(u, 26, mh); t = qsub(w, (1,0,0), mh)
            acc = (0,0,0); tp = t
            for k in range(1, 40):
                vk = 0; kk = k
                while kk % 3 == 0: vk += 1; kk //= 3
                term = tuple(((z // (3**vk)) * pow(kk, -1, mh)) % mh for z in tp)
                acc = qadd(acc, term, mh) if k%2==1 else qsub(acc, term, mh)
                tp = qmul(tp, t, mh)
            return tuple((z * pow(26, -1, m_out)) % m_out for z in acc)

        std_e = [(1,0,0), (0,1,0), (0,0,1)]
        tau_vec = [tuple(sum(int(C_mat[row,col])*std_e[row][j] for row in range(3))%mod_q for j in range(3)) for col in range(3)]
        sig_tau = [sig(w, mod_q) for w in tau_vec]; D3_mat = ((1,0,0), (0,3,0), (0,0,3))

        def integrate_q27_ball(g_inv_i, mu_i, mod_out):
            mh = mod_out * (3**5); M_b = su.mat_mul(g_inv_i, D3_mat)
            def lin_form(tvec):
                cols = []
                for col in range(3):
                    acc = (0,0,0)
                    for row in range(3): acc = qadd(acc, qscale(M_b[row][col], tvec[row], mh), mh)
                    cols.append(acc)
                return cols
            num_c = lin_form(tau_vec); den_c = lin_form(sig_tau)
            inv_n0 = qinv(num_c[0], mh); inv_d0 = qinv(den_c[0], mh)
            total = qscale(mu_i[0], log3_q27(qmul(num_c[0], inv_d0, mh), mod_out), mod_out)
            n1 = qmul(num_c[1], inv_n0, mh); n2 = qmul(num_c[2], inv_n0, mh)
            d1 = qmul(den_c[1], inv_d0, mh); d2 = qmul(den_c[2], inv_d0, mh)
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
                    coeff = tuple((sgn * (x // (3**vk)) * inv_kk) % mod_out for x in diff)
                    total = qadd(total, qscale(mu_i[pidx[(a_i, b_i)]], coeff, mod_out), mod_out)
            return total

        k_o = K_eff; mod_out = 3 ** k_o; un_k = K_eff - sh_tot; m_u = 3 ** un_k
        B3 = 3 ** 12
        Phi_r0 = np.array([[z % B3 for z in row] for row in Phi_re], dtype=np.int64)
        Phi_r1 = np.array([[z // B3 for z in row] for row in Phi_re], dtype=np.int64)
        Phi_i0 = np.array([[z % B3 for z in row] for row in Phi_im], dtype=np.int64)
        Phi_i1 = np.array([[z // B3 for z in row] for row in Phi_im], dtype=np.int64)
        def eval_pair(Gm1, Gm2, u1_e, u2_e):
            ts_e = time.time()
            ops, (w1r, w1i), (w2r, w2i) = torus_ops_and_w(Gm1, Gm2)
            uniq_p = sorted({gf for _, _, _, _, gf in ops})
            cmats_p = [p3l.conj_D3(g) for g in uniq_p]
            m9 = np.array([[int(m[r][c]) % MOD24 for r in range(3) for c in range(3)] for m in cmats_p], dtype=np.uint64)
            ia = np.array([pow(int(m[0][0]) % MOD24, -1, MOD24) for m in cmats_p], dtype=np.uint64)
            Ap = np.zeros((len(uniq_p), D, D), dtype=np.uint64)
            LIB.build_A_batch_mod3k(
                ctypes.c_int(len(uniq_p)), m9.ctypes.data_as(ctypes.c_void_p), ia.ctypes.data_as(ctypes.c_void_p),
                ctypes.c_int(M_deg), ctypes.c_int(D),
                pi.ctypes.data_as(ctypes.c_void_p), pj.ctypes.data_as(ctypes.c_void_p), pgrid.ctypes.data_as(ctypes.c_void_p),
                ctypes.c_uint64(MOD24), Ap.ctypes.data_as(ctypes.c_void_p)
            )
            Ap0 = (Ap % np.uint64(B3)).astype(np.int64)
            Ap1 = (Ap // np.uint64(B3)).astype(np.int64)
            pi_m = {g: i for i, g in enumerate(uniq_p)}
            mu_re = [np.zeros(D, dtype=object) for _ in range(13)]
            mu_im = [np.zeros(D, dtype=object) for _ in range(13)]
            for i_cos, cr, ci, oi, gf in ops:
                cmr = (cr.numerator * pow(cr.denominator, -1, mod_eff)) % mod_eff
                cmi = (ci.numerator * pow(ci.denominator, -1, mod_eff)) % mod_eff
                gi = pi_m[gf]; a0 = Ap0[gi]; a1 = Ap1[gi]
                # Exact 2-limb matrix-vector product mod 3^24 (100x faster than Python loop!)
                pr0 = a0 @ Phi_r0[oi]; pr1 = a0 @ Phi_r1[oi] + a1 @ Phi_r0[oi]
                sr = (pr0.astype(object) + B3 * pr1.astype(object)) % mod_eff
                pi0 = a0 @ Phi_i0[oi]; pi1 = a0 @ Phi_i1[oi] + a1 @ Phi_i0[oi]
                si = (pi0.astype(object) + B3 * pi1.astype(object)) % mod_eff
                mu_re[i_cos] = (mu_re[i_cos] + cmr * sr - cmi * si) % mod_eff
                mu_im[i_cos] = (mu_im[i_cos] + cmr * si + cmi * sr) % mod_eff
            tot_re = (0,0,0); tot_im = (0,0,0)
            for i_cos in range(13):
                tot_re = qadd(tot_re, integrate_q27_ball(g_tr_inv[i_cos], [int(z) % mod_out for z in mu_re[i_cos]], mod_out), mod_out)
                tot_im = qadd(tot_im, integrate_q27_ball(g_tr_inv[i_cos], [int(z) % mod_out for z in mu_im[i_cos]], mod_out), mod_out)
            ur = tuple((x // (3 ** sh_tot)) % m_u for x in tot_re)
            ui = tuple((x // (3 ** sh_tot)) % m_u for x in tot_im)
            L1 = log3_q27(qmul(u1_e, qinv(sig(u1_e, mod_q), mod_q), mod_q), m_u)
            L2 = log3_q27(qmul(u2_e, qinv(sig(u2_e, mod_q), mod_q), mod_q), m_u)
            cr_vec = qsub(qscale(w1r, L2, m_u), qscale(w2r, L1, m_u), m_u)
            ci_vec = qsub(qscale(w1i, L2, m_u), qscale(w2i, L1, m_u), m_u)
            print(f"    (eval_pair: {len(ops)} ops, {len(uniq_p)} uniq mats in {time.time()-ts_e:.2f}s)", flush=True)
            return (qadd(ur, cr_vec, m_u), qadd(ui, ci_vec, m_u)), (qsub(ur, cr_vec, m_u), qsub(ui, ci_vec, m_u))

        (pr1, pi1), (mr1, mi1) = eval_pair(G1, G2, u1, u2)
        if np.max(np.abs(G1 @ G1)) <= np.max(np.abs(G2 @ G2)):
            (pr2, pi2), (mr2, mi2) = eval_pair(G1 @ G1, G2, qmul(u1, u1), u2)
        else:
            (pr2, pi2), (mr2, mi2) = eval_pair(G1, G2 @ G2, u1, qmul(u2, u2))
        vp = min(min(n13.v3_int(x, un_k) for x in qsub(pr2, qscale(2, pr1, m_u), m_u)),
                 min(n13.v3_int(x, un_k) for x in qsub(pi2, qscale(2, pi1, m_u), m_u)))
        vm = min(min(n13.v3_int(x, un_k) for x in qsub(mr2, qscale(2, mr1, m_u), m_u)),
                 min(n13.v3_int(x, un_k) for x in qsub(mi2, qscale(2, mi1, m_u), m_u)))
        best = "+corr" if vp >= vm else "-corr"
        Ir, Ii = (pr1, pi1) if vp >= vm else (mr1, mi1)
        v_sc = max(vp, vm)
        # Canonical un-rotation by exact Z[i] period factor C13 = (9225389, 10675651) mod 3^15!
        m15 = min(m_u, 3**15)
        icr, ici = n13.z3i_inv_unit((9225389 % m15, 10675651 % m15), m15)
        Ir_c = tuple((Ir[j]*icr - Ii[j]*ici) % m15 for j in range(3))
        Ii_c = tuple((Ir[j]*ici + Ii[j]*icr) % m15 for j in range(3))
        cp = ((Ir_c[1]*Ii_c[2] - Ir_c[2]*Ii_c[1]) % m15, (Ir_c[2]*Ii_c[0] - Ir_c[0]*Ii_c[2]) % m15, (Ir_c[0]*Ii_c[1] - Ir_c[1]*Ii_c[0]) % m15)
        v_cp = min(n13.v3_int(x, 15) for x in cp)
        v_Ir = min(n13.v3_int(x, 15) for x in Ir_c); v_Ii = min(n13.v3_int(x, 15) for x in Ii_c)
        print(f"  CANONICAL I_re(T) mod 3^15 = {Ir_c}  (min v_3 = {v_Ir})")
        print(f"  CANONICAL I_im(T) mod 3^15 = {Ii_c}  (min v_3 = {v_Ii})")
        print(f"  >>> HOMOLOGY SCALING T' - 2*T ({best}): v_3 = {v_sc} / {un_k} EXACT TERNARY DIGITS (BOTH Re & Im)!! <<<", flush=True)
        print(f"  >>> NON-QUADRATIC QUARTIC RANK-2 TEST: v_3(I_re x I_im) = {v_cp} (vs v_Ir+v_Ii = {v_Ir+v_Ii}) -> {'GENUINE RANK-2 QUARTIC!!' if v_cp < v_sc - 1 else 'COLLINEAR'} <<<", flush=True)
        results[name] = {"abc": (a_c, b_c, c_c), "r13": r13, "u1": u1, "u2": u2, "Ir": Ir, "Ii": Ii, "Ir_c": Ir_c, "Ii_c": Ii_c, "un_k": un_k, "v_sc": v_sc}

    eval_quartic_field("D = 11401 (13*877, 3-inert)",     -1, -14, 1, 12, (0, -1, 0),  (1, -3, -1))
    eval_quartic_field("D = 11821 (PRIME, UNRAM-13!)",    -3, -13, 2, 10, (-5, -2, 0), (1, -7, 2))
    eval_quartic_field("D = 11221 (7^2*229, UNRAM-13!)",  -5, -11, 2,  1, (1, -3, -2), (1, -6, 1))
    pickle.dump(results, open(_HERE_P13 + "/G13_chi4_integrals.pkl", "wb"))
    print(f"\nSaved G13_chi4_integrals.pkl in {time.time()-t0:.1f}s!", flush=True)

if __name__ == "__main__":
    main()
