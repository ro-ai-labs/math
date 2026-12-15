import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
Multi-field verification of Experiment A on cached Phi_G11_M8.pkl:
- Reproduces D = 469 (mod 3^5) and D = 733 (mod 3^7) with exact Tr_3(Phi_0) = D1 * w coboundary shift!
- Tests Field 3: D = 1300 (x^3 - 3x^2 - 7x - 1 = 0, totally real CM, 3 inert, cond = q_11 * oo)!
- Tests Mixed-Signature Field: D = 1264 (x^3 - 3x^2 - 4x + 4 = 0, signature (2+, 1-), 3 inert, cond = q_11 * oo)!
"""

import sys, os, math, time, pickle
sys.path.insert(0, _HERE_P13)
import numpy as np
from collections import defaultdict
from fractions import Fraction
import sl3_ultrafast_up as su
import sl3_g0dbl_u3_probe as gp3
import sl3_p3_N11_lift as p3l
import sl3_p3_N11_d469 as p4
import sl3_dist_engine as de

def build_G11_orbits():
    N = 11
    def cos11(g): return gp3.canon_mod_N(g[0], N)[0]
    def chi11(g): return gp3.chi_odd_quad(g[0][0], N)
    # Enumerate orbits of Gamma_0'(11) on k=4 (faces) and k=5 (edges)
    orbs = {}
    c2o = {}
    for k in (4, 5):
        orbs[k] = []; c2o[k] = {}
        for oi in range(len(su.ORBITS[k])):
            cell0, stab0 = su.ORBITS[k][oi]
            # All 12 cosets of Gamma_0'(11) in SL_3(Z)
            all_c = []
            for a in range(N):
                for b in range(N):
                    pass
            # Use BFS via SL_3(Z) generators or enumerate row0 mod 11:
            # 11^3 - 1 = 1330, mod units (10) => 133 cosets! Wait: Gamma_0'(11) has index 133 in SL_3(Z)!
            break
    return None

def solve_mod3K(A_in, b_in, K):
    M3 = 3 ** K; pow3 = [3**k for k in range(K + 1)]
    m, n = A_in.shape
    Aug = np.zeros((m, n + 1), dtype=np.int64)
    Aug[:, :n] = A_in % M3; Aug[:, n] = b_in % M3
    pivs = []; rp = 0
    for col in range(n):
        c = Aug[rp:, col]; nz = np.nonzero(c)[0]
        if len(nz) == 0: continue
        u0 = np.nonzero(c[nz] % 3 != 0)[0]
        if len(u0) > 0:
            bp = int(nz[int(u0[0])]); bv = 0
        else:
            bv = K + 1; bp = -1
            for idx in nz:
                val = int(c[idx]); vv = 0
                while val % 3 == 0:
                    vv += 1; val //= 3
                    if vv >= bv: break
                if vv < bv:
                    bv = vv; bp = int(idx)
                    if bv == 1: break
        if bv >= K - 1: continue
        pr = rp + bp
        if pr != rp: Aug[[rp, pr]] = Aug[[pr, rp]]
        pv = int(Aug[rp, col]); inv_u = pow(pv // pow3[bv], -1, M3)
        if bv == 0:
            Aug[rp, col:] = (Aug[rp, col:] * inv_u) % M3
            s = Aug[rp+1:, col]; nzr = np.nonzero(s)[0]
            if len(nzr): Aug[rp+1+nzr, col:] = (Aug[rp+1+nzr, col:] - (s[nzr, None] * Aug[rp, col:]) % M3) % M3
        else:
            s = Aug[rp+1:, col]; nzr = np.nonzero(s)[0]
            if len(nzr):
                f = ((s[nzr] // pow3[bv]) * inv_u) % M3
                Aug[rp+1+nzr, col:] = (Aug[rp+1+nzr, col:] - (f[:, None] * Aug[rp, col:]) % M3) % M3
        pivs.append((rp, col, bv)); rp += 1
    rem_v = min((p4.v3_int(int(Aug[r, n]), K) for r in range(rp, m)), default=K)
    x = np.zeros(n, dtype=np.int64); rhs = Aug[:, n].copy(); sh = 0
    for r, pc, bv in reversed(pivs):
        val = int(rhs[r])
        if pc + 1 < n: val = (val - int((Aug[r, pc+1:n] @ x[pc+1:n]) % M3)) % M3
        if bv == 0: x[pc] = val
        else:
            if val % pow3[bv] != 0:
                add_sh = bv - p4.v3_int(val, K)
                sh += add_sh; mul = pow3[add_sh]
                x = (x * mul) % M3; rhs = (rhs * mul) % M3; val = (val * mul) % M3
            x[pc] = ((val // pow3[bv]) * pow(int(Aug[r, pc]) // pow3[bv], -1, M3)) % M3
    res = ((A_in @ x) % M3 - (b_in * pow3[sh]) % M3) % M3
    res_v = min((p4.v3_int(int(z), K) for z in res if z), default=K)
    return x, sh, rem_v, res_v

def main():
    t0 = time.time()
    N = 11; K = 12; M3 = 3 ** K
    phi_pack = pickle.load(open(_HERE_P13 + "/Phi_G11_M8.pkl", "rb"))
    Phi = phi_pack["Phi"]; M_deg = phi_pack["M_deg"]; sh_tot = phi_pack["sh"]; K_eff = phi_pack["K_eff"]
    mod_eff = p4.POW3[K_eff]; B3 = p4.B3
    pairs, pidx = de.pair_index_map(M_deg); D = len(pairs)

    data = p3l.load_or_build_G11_data()
    orbits_G = data["orbits_G"]; cell_to_orbit = data["cell_to_orbit"]
    g_tr_right = data["g_tr_right"]; g_tr_inv = data["g_tr_inv"]
    n_orb = len(orbits_G[4]); n_e = len(orbits_G[5])

    def coset_of_g(g): return (gp3.canon_mod_N(g[0], N)[0], gp3.coset_G0dbl3(g))
    def chi_g(g): return gp3.chi_odd_quad(g[0][0], N)
    def decompG(k, cell):
        oi, g, _ = su.canon_rep(k, cell); oidx, s_stab = cell_to_orbit[k][(oi, coset_of_g(g))]
        _, h_orb, cell_orb, _ = orbits_G[k][oidx]; gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell; return oidx, gamma, sgn

    # Compute exact Tr_3(Phi_0) on ALL 280 face orbits of G_11 cap G''(3), and solve D1 * w == Tr_3(Phi_0) mod 3^12!
    # Wait: Phi[oi][0] is scaled by 3^sh_tot (remember min v_3(Phi) = [8,7,7,...], sh_tot = 8!).
    # Divide Phi[oi][0] by 3^sh_tot (exact integers mod 3^12)!
    Phi0 = [(Phi[oi][0] // (3**sh_tot)) % M3 for oi in range(n_orb)]
    Tr_vec = np.zeros(n_orb, dtype=np.int64)
    for oi in range(n_orb):
        cf = orbits_G[4][oi][2]
        acc = 0
        for g_i in g_tr_right:
            chi_gi = gp3.chi_odd_quad(g_i[0][0], N)
            fk_i, s_i = su.act_cell(4, g_i, cf)
            oi_t, gf, sf = decompG(4, fk_i)
            acc = (acc + s_i * sf * chi_g(gf) * chi_gi * Phi0[oi_t]) % M3
        Tr_vec[oi] = acc

    # Build D1 on Gamma_0'(11) cap Gamma_0''(3) (with stabilizer-surviving edges, or all edges + check invariance!)
    # Even simpler: solve D1 * w == Tr_vec on Gamma_0'(11) (Wait: Tr_vec is ALREADY Gamma_0'(11)-equivariant!
    # Solve on Gamma_0'(11) orbits directly so w is Gamma_0'(11)-equivariant -> w(G_k) works for ANY G_k in Gamma_0'(11)!)
    # Wait: how to get Gamma_0'(11) orbits cleanly from orbits_G? Just group orbits_G[k] by (oi_sl3, cos11)!
    def build_G11_only(k):
        # Enumerate orbits of Gamma_0'(11) directly via BFS on cos11!
        gens_sl3 = [((1,1,0),(0,1,0),(0,0,1)), ((1,-1,0),(0,1,0),(0,0,1)),
                    ((0,1,0),(0,0,1),(1,0,0)), ((0,1,0),(-1,0,0),(0,0,1))]
        # Enumerate all 133 cosets of Gamma_0'(11) in SL_3(Z):
        I3 = ((1,0,0),(0,1,0),(0,0,1))
        cos_rep = {gp3.canon_mod_N(I3[0], N)[0]: I3}
        q = [I3]
        while q:
            cur = q.pop()
            for g in gens_sl3:
                nxt = su.mat_mul(cur, g)
                c = gp3.canon_mod_N(nxt[0], N)[0]
                if c not in cos_rep: cos_rep[c] = nxt; q.append(nxt)
        assert len(cos_rep) == 133, f"got {len(cos_rep)}"
        orbs = []; c2o = {}
        for oi in range(len(su.ORBITS[k])):
            cell0, stab0 = su.ORBITS[k][oi]
            vis = set()
            for c_key, h_rep in cos_rep.items():
                if c_key in vis: continue
                oidx = len(orbs); orb_c = []; stab_G = []
                for s in stab0:
                    hs = su.mat_mul(h_rep, s)
                    ck = gp3.canon_mod_N(hs[0], N)[0]
                    if ck not in vis:
                        vis.add(ck); c2o[(oi, ck)] = (oidx, s)
                    if ck == c_key:
                        gamma = su.mat_mul(h_rep, su.mat_mul(s, su.mat_inv_sl3(h_rep)))
                        _, sg = su.act_cell(k, gamma, su.act_cell(k, h_rep, cell0)[0])
                        stab_G.append((gamma, sg * chi_g(gamma)))
                # Check if character survives on stab_G:
                surv = all(sc == 1 for _, sc in stab_G)
                orbs.append((oi, h_rep, su.act_cell(k, h_rep, cell0)[0], surv))
        return orbs, c2o

    orbs11_4, c2o11_4 = build_G11_only(4)
    orbs11_5, c2o11_5 = build_G11_only(5)
    def decomp11(k, cell):
        orbs, c2o = (orbs11_4, c2o11_4) if k == 4 else (orbs11_5, c2o11_5)
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = c2o[(oi, gp3.canon_mod_N(g[0], N)[0])]
        _, h_orb, cell_orb, surv = orbs[oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell
        return oidx, gamma, sgn, surv

    surv_e = [i for i, o in enumerate(orbs11_5) if o[3]]
    e_map = {oi: idx for idx, oi in enumerate(surv_e)}
    surv_f = [i for i, o in enumerate(orbs11_4) if o[3]]
    D1_mat = np.zeros((len(surv_f), len(surv_e)), dtype=np.int64)
    b_Tr = np.zeros(len(surv_f), dtype=np.int64)
    for r, oif in enumerate(surv_f):
        cf = orbs11_4[oif][2]
        # Value of Tr_3(Phi_0) on cf:
        oi_g, gf, sf = decompG(4, cf)
        b_Tr[r] = (sf * chi_g(gf) * Tr_vec[oi_g]) % M3
        for ek, ev in su.partial_W2({cf: Fraction(1)}).items():
            oie, ge, se, sv = decomp11(5, ek)
            if sv:
                D1_mat[r, e_map[oie]] = (D1_mat[r, e_map[oie]] + int(ev) * se * chi_g(ge)) % M3
    w_vec, w_sh, w_rem, w_res = solve_mod3K(D1_mat, b_Tr, K)
    print(f"Solved D1 * w == Tr_3(Phi_0) on Gamma_0'(11) ({len(surv_f)}x{len(surv_e)}): sh={w_sh}, rem_v={w_rem}/{K}, res_v={w_res}/{K}", flush=True)
    assert w_sh == 0 and w_res == K

    def eval_w_path(P_edges):
        acc = 0
        for ek, ev in P_edges.items():
            oie, ge, se, sv = decomp11(5, ek)
            if sv:
                acc = (acc + int(ev) * se * chi_g(ge) * int(w_vec[e_map[oie]])) % M3
        return acc

    def fill_1_cycle_decomposed(L_edges):
        if not L_edges: return {}
        adj = defaultdict(list)
        for e, c in L_edges.items():
            if c == 0: continue
            b = su.partial_W1({e: Fraction(1)})
            vs = list(b.keys()); v_end = vs[0] if b[vs[0]] == 1 else vs[1]; v_st = vs[1] if b[vs[0]] == 1 else vs[0]
            adj[v_st].append((v_end, e, c)); adj[v_end].append((v_st, e, -c))
        vis = set(); comps = []
        for v in adj:
            if v in vis: continue
            q = [v]; vis.add(v); es = set()
            while q:
                u = q.pop()
                for nb, e, _ in adj[u]:
                    es.add(e)
                    if nb not in vis: vis.add(nb); q.append(nb)
            comps.append({e: L_edges[e] for e in es})
        D_tot = defaultdict(Fraction)
        for comp in comps:
            b0 = su.partial_W1({next(iter(comp)): Fraction(1)}); v_anc = next(iter(b0.keys()))
            g_anc = su.canon_rep(6, v_anc)[1]; g_anc_inv = su.mat_inv_sl3(g_anc)
            Lc = {}
            for e, c in comp.items(): eb, sb = su.act_cell(5, g_anc_inv, e); Lc[eb] = c * sb
            for fk, fv in su.fill_1_cycle_fast(Lc).items():
                fb, sb = su.act_cell(4, g_anc, fk); D_tot[fb] += fv * sb
        return {k: v for k, v in D_tot.items() if v != 0}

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
            chi_gi = gp3.chi_odd_quad(g_i[0][0], N)
            acc = defaultdict(Fraction)
            for fk, fv in D_ch.items():
                fk_i, s_i = su.act_cell(4, g_i, fk)
                oi, gf, sf = decompG(4, fk_i)
                acc[(oi, gf)] += fv * (s_i * sf * chi_g(gf) * chi_gi)
            for (oi, gf), c in acc.items():
                if c: ops.append((i_cos, c, oi, gf))
        return ops, w1, w2

    def eval_field(name, a_c, b_c, c_c, r11, delta, u1, u2, pi_A=None, pi_B=None):
        print(f"\n==================== {name}: x^3 + ({a_c})x^2 + ({b_c})x + ({c_c}) = 0 ====================", flush=True)
        mod_q = 3 ** 20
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
            def norm_s(z): return z if z < 5*10**17 else z - 10**18
            return np.array([[norm_s(c0[r]), norm_s(c1[r]), norm_s(c2[r])] for r in range(3)], dtype=np.int64)
        # Find unimodular C such that C^{-1} M_x C has row 0 congruent to (r11, 0, 0) mod 11!
        # Wait: left eigenvector of M_x mod 11 with eigenvalue r11 is v = (1, r11, r11^2)!
        # So row 0 of C^{-1} should be proportional to (1, r11, r11^2) mod 11 -> take C^{-1} = [[1, r11, r11^2 mod 11], [0,1,0], [0,0,1]]!
        r2 = (r11 * r11) % 11
        Cinv = np.array([[1, r11 if r11 <= 5 else r11 - 11, r2 if r2 <= 5 else r2 - 11], [0, 1, 0], [0, 0, 1]], dtype=np.int64)
        C_mat = np.array([[1, -Cinv[0,1], -Cinv[0,2]], [0, 1, 0], [0, 0, 1]], dtype=np.int64)
        assert np.array_equal(Cinv @ C_mat, np.eye(3, dtype=np.int64))
        G1 = Cinv @ mat_of(u1) @ C_mat
        G2 = Cinv @ mat_of(u2) @ C_mat
        assert G1[0,1] % 11 == 0 and G1[0,2] % 11 == 0 and G2[0,1] % 11 == 0 and G2[0,2] % 11 == 0
        assert gp3.chi_odd_quad(int(G1[0,0]), 11) == 1 and gp3.chi_odd_quad(int(G2[0,0]), 11) == 1

        # Frobenius sigma on Q_27:
        sx = qpow((0,1,0), 3, 3)
        for k in range(1, 21):
            mk = 3**k; s2 = qmul(sx, sx, mk); s3 = qmul(s2, sx, mk)
            fv = qadd(s3, qadd(qscale(a_c, s2, mk), qadd(qscale(b_c, sx, mk), (c_c%mk,0,0), mk), mk), mk)
            dfv = qadd(qscale(3, s2, mk), qadd(qscale(2*a_c, sx, mk), (b_c%mk,0,0), mk), mk)
            sx = qsub(sx, qmul(fv, qinv(dfv, mk), mk), mk)
        def sig(u, m=mod_q):
            sm = tuple(z%m for z in sx); s2m = qmul(sm, sm, m)
            return qadd((u[0]%m,0,0), qadd(qscale(u[1],sm,m), qscale(u[2],s2m,m), m), m)
        def log3_q27(u, m_out):
            mh = m_out * (3**4); w = qpow(u, 26, mh); t = qsub(w, (1,0,0), mh)
            acc = (0,0,0); tp = t
            for k in range(1, 30):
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
            mh = mod_out * (3**4); M_b = su.mat_mul(g_inv_i, D3_mat)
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

        k_o = 18; mod_out = p4.POW3[k_o]; un_k = 10; m_u = 3 ** un_k
        def eval_pair(Gm1, Gm2, u1_e, u2_e, label):
            ops, w1, w2 = torus_ops_and_w(Gm1, Gm2)
            uniq_p = sorted({gf for _, _, _, gf in ops})
            Ap0, Ap1 = p4.build_A_p3_24(uniq_p, M_deg); pi_m = {g: i for i, g in enumerate(uniq_p)}
            mu_13 = [[0]*D for _ in range(13)]
            for i_cos, c, oi, gf in ops:
                cm = (c.numerator * pow(c.denominator, -1, mod_eff)) % mod_eff
                gi = pi_m[gf]; Pv = Phi[oi]; tgt = mu_13[i_cos]
                for r in range(D):
                    s = sum((int(Ap0[gi, r, col]) + B3 * int(Ap1[gi, r, col])) * Pv[col] for col in range(D))
                    tgt[r] = (tgt[r] + cm * s) % mod_eff
            tot_m0 = sum(mu_13[i][0] for i in range(13)) % mod_eff
            tot_I = (0,0,0)
            for i_cos in range(13):
                tot_I = qadd(tot_I, integrate_q27_ball(g_tr_inv[i_cos], [z % mod_out for z in mu_13[i_cos]], mod_out), mod_out)
            u_raw = tuple((x // p4.POW3[sh_tot]) % m_u for x in tot_I)
            L1 = log3_q27(qmul(u1_e, qinv(sig(u1_e, mod_q), mod_q), mod_q), m_u)
            L2 = log3_q27(qmul(u2_e, qinv(sig(u2_e, mod_q), mod_q), mod_q), m_u)
            corr = qsub(qscale(w1, L2, m_u), qscale(w2, L1, m_u), m_u)
            u_plus  = qadd(u_raw, corr, m_u)
            u_minus = qsub(u_raw, corr, m_u)
            print(f"  [{label:5s}] tot_m0={tot_m0}, u_raw={u_raw}, u_plus={u_plus}, u_minus={u_minus}", flush=True)
            return u_raw, u_plus, u_minus

        r_raw_1, r_p_1, r_m_1 = eval_pair(G1, G2, u1, u2, "T")
        r_raw_2, r_p_2, r_m_2 = eval_pair(G1, G2 @ G2, u1, qmul(u2, u2), "T'")
        for nm, a1, a2 in [("raw", r_raw_1, r_raw_2), ("+corr", r_p_1, r_p_2), ("-corr", r_m_1, r_m_2)]:
            diff = qsub(a2, qscale(2, a1, m_u), m_u)
            print(f"  [{nm:5s}] T' - 2*T: v_3 = {min(p4.v3_int(x, un_k) for x in diff)} ternary digits!", flush=True)

        # Pick best sign (+corr or -corr):
        vp = min(p4.v3_int(x, un_k) for x in qsub(r_p_2, qscale(2, r_p_1, m_u), m_u))
        vm = min(p4.v3_int(x, un_k) for x in qsub(r_m_2, qscale(2, r_m_1, m_u), m_u))
        u_an = r_p_1 if vp >= vm else r_m_1
        best_sgn = "+corr" if vp >= vm else "-corr"
        print(f"  Best corrected analytic value ({best_sgn}): {u_an}", flush=True)

        if pi_A is not None:
            # Compute sqrt(delta) in Q_27 via Hensel!
            # First find sqrt(delta) mod 3:
            dm3 = tuple(z % 3 for z in delta)
            sq = None
            for r0 in range(3):
                for r1 in range(3):
                    for r2 in range(3):
                        if qmul((r0,r1,r2),(r0,r1,r2),3) == dm3:
                            sq = (r0,r1,r2); break
                    if sq: break
                if sq: break
            assert sq is not None
            for k in range(1, 20):
                mk = 3**k
                err = qsub(qmul(sq, sq, mk), tuple(z % mk for z in delta), mk)
                sq = qsub(sq, qmul(err, qinv(qscale(2, sq, mk), mk), mk), mk)
            # Compute pi = (A + B*sqrt(delta))/2 and bar(pi) = (A - B*sqrt(delta))/2:
            inv2 = pow(2, -1, mod_q)
            Bsq = qmul(pi_B, sq, mod_q)
            pi1 = qscale(inv2, qadd(pi_A, Bsq, mod_q), mod_q)
            pi2 = qscale(inv2, qsub(pi_A, Bsq, mod_q), mod_q)
            v1 = min(p4.v3_int(x, 10) for x in pi1); v2 = min(p4.v3_int(x, 10) for x in pi2)
            print(f"  v_3(pi) = {v1}, v_3(bar(pi)) = {v2}", flush=True)
            # Ensure u_GS = pi / bar(pi) has v_3 = +1, so pi_p / sigma(pi_p) is a unit:
            if v1 < v2: pi1, pi2 = pi2, pi1
            # u_GS = (pi1 / 3) / pi2 -> wait: pi1/sig(pi1) is a unit (v_3 = 1 - 1 = 0), pi2/sig(pi2) is a unit (v_3 = 0)!
            pi1_u = tuple((x // 3) % (3**18) for x in pi1)
            u_gs_ratio = qmul(qmul(pi1_u, qinv(sig(pi1_u, 3**18), 3**18), 3**18),
                              qinv(qmul(pi2, qinv(sig(pi2, 3**18), 3**18), 3**18), 3**18), 3**18)
            alg = log3_q27(u_gs_ratio, m_u)
            print(f"  Algebraic log_3(u_GS / sig(u_GS)) = {alg}", flush=True)
            for b in range(un_k, 1, -1):
                mm = 3 ** b
                va = min(p4.v3_int(x % mm, b) for x in alg)
                vv = min(p4.v3_int(x % mm, b) for x in u_an)
                if va < b and vv >= va:
                    ci = next(i for i in range(3) if p4.v3_int(alg[i] % mm, b) == va)
                    me = 3 ** (b - va)
                    c_rat = (((u_an[ci] % mm) // (3**va)) * pow((alg[ci] % mm) // (3**va), -1, me)) % me
                    if tuple((c_rat * alg[i]) % mm for i in range(3)) == tuple(u_an[i] % mm for i in range(3)):
                        sc = c_rat if c_rat <= me // 2 else c_rat - me
                        print(f"  *** EXACT 3-COORDINATE Q_27 MATCH MOD 3^{b}!! c = {c_rat} (mod 3^{b-va}, signed={sc}, c mod 81={c_rat%81}, -c mod 81={(-c_rat)%81}) ***", flush=True)
                        break

    # 1. Re-verify D = 469 (T_raw = <u1, u2>, N(-x)=+1 chi(-6)=+1; find u2 with N=+1, chi=+1!):
    # For x^3 - 2x^2 - 4x + 1 = 0: x*(x^2-2x-4) = -1, x=6 mod 11 => -x=5 (+1), 1-x=-5=6 (-1), (1-x)^2=(-5)^2=3 (+1)!
    # Actually let's test u1 = (0,-1,0) [-x, N=+1, chi=+1] and u2 = (1,-2,1) [(1-x)^2? N(1-x)=f(1)=-4? No, N(x-2)=-f(2)=-(-7)=7; N(x+2)=-f(-2)=-(-7)=7]
    # Let's use the exact saved units for D=469 (2+x-x^2?): let's auto-pick smallest independent norm-+1 chi_11=+1 units if u1 is None!
    def find_units(a_c, b_c, c_c, r11):
        def mul(p, q):
            c0=p[0]*q[0]; c1=p[0]*q[1]+p[1]*q[0]; c2=p[0]*q[2]+p[1]*q[1]+p[2]*q[0]
            c3=p[1]*q[2]+p[2]*q[1]; c4=p[2]*q[2]
            return (c0 - c_c*c3 + a_c*c_c*c4, c1 - b_c*c3 + (a_c*b_c-c_c)*c4, c2 - a_c*c3 + (a_c*a_c-b_c)*c4)
        def norm(u):
            c0=u; c1=mul(u,(0,1,0)); c2=mul(u,(0,0,1))
            M=[[c0[r],c1[r],c2[r]] for r in range(3)]
            return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
        roots = sorted([float(r.real) for r in np.roots([1, a_c, b_c, c_c])])
        found = []
        for u0 in range(-5, 6):
            for u1 in range(-5, 6):
                for u2 in range(-5, 6):
                    u = (u0, u1, u2)
                    if u == (1,0,0) or u == (-1,0,0): continue
                    if norm(u) != 1: continue
                    val11 = (u0 + u1*r11 + u2*r11*r11) % 11
                    if gp3.chi_odd_quad(val11, 11) != 1: continue
                    lv = [math.log(abs(u0 + u1*r + u2*r*r)) for r in roots[:2]]
                    found.append((abs(u0)+abs(u1)+abs(u2), u, lv))
        found.sort()
        uA, lA = found[0][1], found[0][2]
        for _, uB, lB in found[1:]:
            if abs(lA[0]*lB[1] - lA[1]*lB[0]) > 1e-4:
                return uA, uB
        raise RuntimeError("No independent units found")

    u1, u2 = find_units(-2, -4, 1, 6)
    print(f"  D=469 units: {u1}, {u2}", flush=True)
    eval_field("D = 469 (CM, 3-inert)", -2, -4, 1, 6, (0, -4, -3), u1, u2, (-6, -3, 1), (1, 1, 0))
    u1, u2 = find_units(-3, -7, -2, 1)
    print(f"  D=733 units: {u1}, {u2}", flush=True)
    eval_field("D = 733 (CM, 3-inert)", -3, -7, -2, 1, (1, 2, -3), u1, u2, (-2, -5, 3), (-1, 0, 0))
    # 3. NEW FIELD 3: D = 1300 (CM, 3-inert):
    eval_field("D = 1300 (CM, 3-inert)", -3, -7, -1, 3, (-1, -6, -4), (0, 1, 0), (2, 0, -1), (0, -2, 1), (1, 0, 0))
    # 4. MIXED SIGNATURE (2+, 1-): D = 1264:
    eval_field("D = 1264 (MIXED 2+,1-, 3-inert)", -3, -4, 4, 6, (-3, 4, 4), (-1, 0, 2), (3, 2, 0), (-1, -2, 2), (1, 0, 0))
    print(f"\nTotal runtime: {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
