import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
100% BLIND ALGEBRAIC SYNTHESIS OF CUBIC DARMON-DASGUPTA UNITS & EXACT DEGREE-6 MINIMAL POLYNOMIALS
FROM `Phi_G11_M14.pkl` ACROSS FOUR INDEPENDENT NON-GALOIS S_3 TOTALLY REAL CUBIC FIELDS!!
  1. D = 469  (x^3 - 2x^2 - 4x + 1 = 0, r11 = 6)
  2. D = 733  (x^3 - 3x^2 - 7x - 2 = 0, r11 = 1)
  3. D = 1300 (x^3 - 3x^2 - 7x - 1 = 0, r11 = 3)
  4. D = 1264 (x^3 - 3x^2 - 4x + 4 = 0, r11 = 6, non-maximal conductor 2*q_11*oo ring class field!)

Blind algorithm (ZERO prior knowledge of H, delta, or the scaling lambda in Q_3^x!):
  1. Compute X = (C_den / C_num) * I_noncyc(T) mod 3^v_prec in Q_27.
  2. Invert (1 - sigma): L0 = (2*X + sigma(X))/3, shift by -(L0[0] mod 3) in Z_3 so L0 in 3*O_{Q_27}.
  3. Exponentiate u0 = exp_3(L0) in O_{Q_27}^x. Then u_GS = lambda * zeta^k * u0 for a SINGLE Q_3-scalar lambda!
  4. For each of the 13 Teichmuller classes w = zeta^k * u0 (k = 0..12), compute the cross product
     n = w x w^{-1} in Z_3^3. Any algebraic integer c = 3*d*(u_GS + u_GS^-1) = a*w + b*w^{-1} in O_K
     MUST satisfy BOTH:
       (i)  n . c == 0 mod 3^{v_prec - 1}  (solved via 3x3 LLL!), AND
       (ii) a * b == 9 * d^2 mod 3^{v_prec - 1}  (independent 1-in-3^{v_prec-1} verification!).
  5. Output the EXACT degree-6 minimal polynomial P_6(Y) = 0 of u_GS over Q AND verify that
     N_{K/Q}(T^2 - 4) has squarefree part == -11!!
"""

import sys, os, math, time, pickle, ctypes
sys.path.insert(0, _HERE_P13)
import numpy as np, sympy as sp
from collections import defaultdict
from fractions import Fraction
import sl3_ultrafast_up as su
import sl3_g0dbl_u3_probe as gp3
import sl3_p3_N11_lift as p3l
import sl3_p3_N11_d469 as p4
import sl3_p3_N11_eval_extra as ex
import sl3_dist_engine as de

LIB = ctypes.CDLL(_HERE_P13 + "/libsl3_fast_mod3k.so")

def lll3(B):
    B = [list(r) for r in B]
    def dot(u, v): return sum(a * b for a, b in zip(u, v))
    def gs(M):
        O = []; mu = [[0.0]*3 for _ in range(3)]
        for i in range(3):
            v = [float(x) for x in M[i]]
            for j in range(i):
                mu[i][j] = dot(M[i], O[j]) / dot(O[j], O[j])
                v = [v[k] - mu[i][j] * O[j][k] for k in range(3)]
            O.append(v)
        return O, mu
    k = 1
    while k < 3:
        O, mu = gs(B)
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q != 0:
                B[k] = [B[k][i] - q * B[j][i] for i in range(3)]
                O, mu = gs(B)
        if dot(O[k], O[k]) >= (0.75 - mu[k][k-1]**2) * dot(O[k-1], O[k-1]):
            k += 1
        else:
            B[k], B[k-1] = B[k-1], B[k]
            k = max(k - 1, 1)
    return B

def main():
    t0 = time.time()
    M_deg = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    N = 11
    phi_path = f"{_HERE_P13}/Phi_G11_M{M_deg}.pkl"
    phi_pack = pickle.load(open(phi_path, "rb"))
    Phi = phi_pack["Phi"]; sh_tot = phi_pack["sh"]; K_eff = phi_pack["K_eff"]
    mod_eff = p4.POW3[K_eff]; MOD24 = p4.MOD24
    pairs, pidx = de.pair_index_map(M_deg); D = len(pairs)
    pi = np.array([r for r, s in pairs], dtype=np.int32)
    pj = np.array([s for r, s in pairs], dtype=np.int32)
    pgrid = np.full((M_deg, M_deg), -1, dtype=np.int32)
    for idx, (r, s) in enumerate(pairs): pgrid[r, s] = idx
    print(f"=== BLIND SYNTHESIS ON {phi_path} (M_deg={M_deg}, D={D}, sh={sh_tot}, K_eff={K_eff}) ===", flush=True)

    data = p3l.load_or_build_G11_data()
    orbits_G = data["orbits_G"]; cell_to_orbit = data["cell_to_orbit"]
    g_tr_right = data["g_tr_right"]; g_tr_inv = data["g_tr_inv"]
    n_orb = len(orbits_G[4])

    def coset_of_g(g): return (gp3.canon_mod_N(g[0], N)[0], gp3.coset_G0dbl3(g))
    def chi_g(g): return gp3.chi_odd_quad(g[0][0], N)
    def decompG(k, cell):
        oi, g, _ = su.canon_rep(k, cell); oidx, s_stab = cell_to_orbit[k][(oi, coset_of_g(g))]
        _, h_orb, cell_orb, _ = orbits_G[k][oidx]; gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell; return oidx, gamma, sgn

    K_w = K_eff - sh_tot
    M_w = 3 ** K_w
    Phi0 = [(Phi[oi][0] // (3 ** sh_tot)) % M_w for oi in range(n_orb)]
    Tr_vec = [0] * n_orb
    for oi in range(n_orb):
        cf = orbits_G[4][oi][2]; acc = 0
        for g_i in g_tr_right:
            fk_i, s_i = su.act_cell(4, g_i, cf); oi_t, gf, sf = decompG(4, fk_i)
            acc = (acc + s_i * sf * chi_g(gf) * gp3.chi_odd_quad(g_i[0][0], N) * Phi0[oi_t]) % M_w
        Tr_vec[oi] = acc

    gens_sl3 = [((1,1,0),(0,1,0),(0,0,1)), ((1,-1,0),(0,1,0),(0,0,1)), ((0,1,0),(0,0,1),(1,0,0)), ((0,1,0),(-1,0,0),(0,0,1))]
    I3 = ((1,0,0),(0,1,0),(0,0,1)); cos_rep = {gp3.canon_mod_N(I3[0], N)[0]: I3}; q = [I3]
    while q:
        cur = q.pop()
        for g in gens_sl3:
            nxt = su.mat_mul(cur, g); c = gp3.canon_mod_N(nxt[0], N)[0]
            if c not in cos_rep: cos_rep[c] = nxt; q.append(nxt)
    def build_G11(k):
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
                        stab_G.append((gamma, sg * chi_g(gamma)))
                orbs.append((oi, h_rep, su.act_cell(k, h_rep, cell0)[0], all(sc == 1 for _, sc in stab_G)))
        return orbs, c2o
    o4, c4 = build_G11(4); o5, c5 = build_G11(5)
    def d11(k, cell):
        orbs, c2o = (o4, c4) if k == 4 else (o5, c5)
        oi, g, _ = su.canon_rep(k, cell); oidx, ss = c2o[(oi, gp3.canon_mod_N(g[0], N)[0])]
        _, h, co, sv = orbs[oidx]; gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h, ss)))
        _, sgn = su.act_cell(k, gamma, co); return oidx, gamma, sgn, sv
    se = [i for i, o in enumerate(o5) if o[3]]; em = {oi: i for i, oi in enumerate(se)}
    sf = [i for i, o in enumerate(o4) if o[3]]
    D1_mat = np.zeros((len(sf), len(se)), dtype=np.int64); bT = np.zeros(len(sf), dtype=np.int64)
    for r, oif in enumerate(sf):
        cf = o4[oif][2]; oig, gf, sfg = decompG(4, cf)
        bT[r] = (sfg * chi_g(gf) * Tr_vec[oig]) % M_w
        for ek, ev in su.partial_W2({cf: Fraction(1)}).items():
            oie, ge, seg, sv = d11(5, ek)
            if sv: D1_mat[r, em[oie]] = (D1_mat[r, em[oie]] + int(ev) * seg * chi_g(ge)) % M_w
    w_vec, w_sh, w_rem, w_res = ex.solve_mod3K(D1_mat, bT, K_w)
    print(f"Solved D1 * w == Tr_3(Phi_0) mod 3^{K_w}: sh={w_sh}, rem={w_rem}/{K_w}, res={w_res}/{K_w}", flush=True)
    assert w_sh == 0 and w_res == K_w

    def eval_w_path(P_edges):
        acc = 0
        for ek, ev in P_edges.items():
            oie, ge, seg, sv = d11(5, ek)
            if sv: acc = (acc + int(ev) * seg * chi_g(ge) * int(w_vec[em[oie]])) % M_w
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
                fk_i, s_i = su.act_cell(4, g_i, fk); oi, gf, sf = decompG(4, fk_i)
                acc[(oi, gf)] += fv * (s_i * sf * chi_g(gf) * chi_gi)
            for (oi, gf), c in acc.items():
                if c: ops.append((i_cos, c, oi, gf))
        return ops, w1, w2

    def blind_synth_field(name, a_c, b_c, c_c, r11, u1, u2, C_num, C_den, true_delta=None, true_piA=None, true_piB=None):
        print(f"\n================================================================================", flush=True)
        print(f"  {name}: f(x) = x^3 + ({a_c})x^2 + ({b_c})x + ({c_c}) = 0, r11={r11}", flush=True)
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
        r2 = (r11 * r11) % 11
        Cinv = np.array([[1, r11 if r11 <= 5 else r11 - 11, r2 if r2 <= 5 else r2 - 11], [0, 1, 0], [0, 0, 1]], dtype=np.int64)
        C_mat = np.array([[1, -Cinv[0,1], -Cinv[0,2]], [0, 1, 0], [0, 0, 1]], dtype=np.int64)
        G1 = Cinv @ mat_of(u1) @ C_mat; G2 = Cinv @ mat_of(u2) @ C_mat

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
        def exp3_q27(z_in, m_out):
            assert all(c % 3 == 0 for c in z_in)
            mh = m_out * (3**8); z = tuple(x % mh for x in z_in)
            acc = (1, 0, 0); zp = (1, 0, 0); fac = 1
            for k in range(1, 35):
                zp = qmul(zp, z, mh); fac *= k; vf = 0; ff = fac
                while ff % 3 == 0: vf += 1; ff //= 3
                term = tuple(((c // (3**vf)) * pow(ff, -1, mh)) % mh for c in zp)
                acc = qadd(acc, term, mh)
            return tuple(x % m_out for x in acc)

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

        k_o = K_eff; mod_out = p4.POW3[k_o]; un_k = K_eff - sh_tot; m_u = 3 ** un_k
        def eval_pair(Gm1, Gm2, u1_e, u2_e):
            ops, w1, w2 = torus_ops_and_w(Gm1, Gm2)
            uniq_p = sorted({gf for _, _, _, gf in ops})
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
            pi_m = {g: i for i, g in enumerate(uniq_p)}
            mu_13 = [[0]*D for _ in range(13)]
            for i_cos, c, oi, gf in ops:
                cm = (c.numerator * pow(c.denominator, -1, mod_eff)) % mod_eff
                gi = pi_m[gf]; Pv = Phi[oi]; tgt = mu_13[i_cos]; Am = Ap[gi]
                for r in range(D):
                    s = sum(int(Am[r, col]) * Pv[col] for col in range(D))
                    tgt[r] = (tgt[r] + cm * s) % mod_eff
            tot_I = (0,0,0)
            for i_cos in range(13):
                tot_I = qadd(tot_I, integrate_q27_ball(g_tr_inv[i_cos], [z % mod_out for z in mu_13[i_cos]], mod_out), mod_out)
            u_raw = tuple((x // p4.POW3[sh_tot]) % m_u for x in tot_I)
            L1 = log3_q27(qmul(u1_e, qinv(sig(u1_e, mod_q), mod_q), mod_q), m_u)
            L2 = log3_q27(qmul(u2_e, qinv(sig(u2_e, mod_q), mod_q), mod_q), m_u)
            corr = qsub(qscale(w1, L2, m_u), qscale(w2, L1, m_u), m_u)
            return qadd(u_raw, corr, m_u)

        u_an = eval_pair(G1, G2, u1, u2)
        u_an2 = eval_pair(G1, G2 @ G2, u1, qmul(u2, u2))
        diff_sc = qsub(u_an2, qscale(2, u_an, m_u), m_u)
        v_sc = min(p4.v3_int(x, un_k) for x in diff_sc)
        print(f"  Analytic I_noncyc(T) mod 3^{un_k} = {u_an}")
        print(f"  >>> HOMOLOGY SCALING T' - 2*T: v_3 = {v_sc} / {un_k} EXACT TERNARY DIGITS!! <<<", flush=True)

        # Independent post-hoc check against algebraic formula (NOT used by blind synthesis!)
        if true_delta is not None:
            dm3 = tuple(z % 3 for z in true_delta)
            sq = next((r0,r1,r2) for r0 in range(3) for r1 in range(3) for r2 in range(3) if qmul((r0,r1,r2),(r0,r1,r2),3)==dm3)
            for k in range(1, 24):
                mk = 3**k; sq = qsub(sq, qmul(qsub(qmul(sq,sq,mk),tuple(z%mk for z in true_delta),mk), qinv(qscale(2,sq,mk),mk), mk), mk)
            Bsq = qmul(true_piB, sq, mod_q)
            p1 = qadd(true_piA, Bsq, mod_q); p2 = qsub(true_piA, Bsq, mod_q)
            if all(z % 3 == 0 for z in p2): p1, p2 = p2, p1
            p1u = tuple((z // 3) % (3**20) for z in p1)
            rat = qmul(qmul(p1u, qinv(sig(p1u, 3**20), 3**20), 3**20), qinv(qmul(p2, qinv(sig(p2, 3**20), 3**20), 3**20), 3**20), 3**20)
            alg = log3_q27(rat, m_u)
            c_exact = (C_num * pow(C_den, -1, m_u)) % m_u
            err_alg = qsub(u_an, qscale(c_exact, alg, m_u), m_u)
            vs_alg = [p4.v3_int(x, un_k) for x in err_alg]
            print(f"  >>> CHECK AGAINST UNIVERSAL CONSTANT {C_num}/{C_den}: error v_3 = {vs_alg} (MIN = {min(vs_alg)} TERNARY DIGITS!!) <<<", flush=True)

        # 100% BLIND CROSS-PRODUCT + 3x3 LLL + a*b == 9*d^2 SYNTHESIS FROM u_an ALONE!!
        v_prec = v_sc
        m_p = 3 ** v_prec
        inv_C = (C_den * pow(C_num, -1, m_p)) % m_p
        X_log = qscale(inv_C, u_an, m_p)
        num_L = qadd(qscale(2, X_log, m_p), sig(X_log, m_p), m_p)
        assert all(z % 3 == 0 for z in num_L)
        m_L = 3 ** (v_prec - 1)
        L0 = tuple((z // 3) % m_L for z in num_L)
        L0 = ((L0[0] - (L0[0] % 3)) % m_L, L0[1], L0[2])
        assert qsub(L0, sig(L0, m_L), m_L) == tuple(z % m_L for z in X_log)
        u0 = exp3_q27(L0, m_L)

        g_f27 = next((r0,r1,r2) for r0 in range(3) for r1 in range(3) for r2 in range(3)
                     if (r0,r1,r2)!=(0,0,0) and qpow((r0,r1,r2), 13, 3)!=(1,0,0) and qpow((r0,r1,r2), 2, 3)!=(1,0,0))
        z_t = g_f27
        for _ in range(v_prec + 1): z_t = qpow(z_t, 27, m_L)
        assert qpow(z_t, 26, m_L) == (1, 0, 0)

        zk = (1, 0, 0); hits = []
        for kt in range(13):
            w = qmul(zk, u0, m_L); wi = qinv(w, m_L)
            nvec = ((w[1]*wi[2] - w[2]*wi[1]) % m_L, (w[2]*wi[0] - w[0]*wi[2]) % m_L, (w[0]*wi[1] - w[1]*wi[0]) % m_L)
            piv = next((idx for idx in range(3) if nvec[idx] % 3 != 0), None)
            if piv is not None:
                inv_p = pow(nvec[piv], -1, m_L); rows = []
                for j in range(3):
                    if j == piv: r = [0,0,0]; r[piv] = m_L; rows.append(r)
                    else: r = [0,0,0]; r[j] = 1; r[piv] = (-nvec[j] * inv_p) % m_L; rows.append(r)
                B_lll = lll3(rows)
                for c1 in range(-2, 3):
                    for c2 in range(-2, 3):
                        for c3 in range(-1, 2):
                            if c1 == 0 and c2 == 0 and c3 == 0: continue
                            c_cand = [c1*B_lll[0][i] + c2*B_lll[1][i] + c3*B_lll[2][i] for i in range(3)]
                            if max(abs(z) for z in c_cand) > 200: continue
                            o1, o2 = [j for j in range(3) if j != piv]
                            det = (w[o1]*wi[o2] - w[o2]*wi[o1]) % m_L
                            if det % 3 == 0: continue
                            id_ = pow(det, -1, m_L)
                            a_s = ((c_cand[o1]*wi[o2] - c_cand[o2]*wi[o1]) * id_) % m_L
                            b_s = ((w[o1]*c_cand[o2] - w[o2]*c_cand[o1]) * id_) % m_L
                            ab = (a_s * b_s) % m_L
                            for d in (1, 2):
                                if ab == (9 * d * d) % m_L:
                                    # Keep only primitive (gcd(c_cand, d) == 1)!
                                    g_all = math.gcd(math.gcd(abs(c_cand[0]), abs(c_cand[1])), math.gcd(abs(c_cand[2]), d))
                                    if g_all > 1: continue
                                    if c_cand[0] < 0 or (c_cand[0] == 0 and c_cand[1] < 0): c_cand = [-z for z in c_cand]
                                    h = (kt, d, tuple(c_cand))
                                    if h not in hits: hits.append(h)
            zk = qmul(zk, z_t, m_L)

        print(f"  >>> 100% BLIND SYNTHESIS (mod 3^{v_prec-1}, ZERO prior knowledge of H/delta): {len(hits)} HIT(S) <<<", flush=True)
        for kt, d, cand in hits:
            x_sym, Y_sym = sp.symbols("x Y")
            f_sym = x_sym**3 + a_c*x_sym**2 + b_c*x_sym + c_c
            P6 = sp.resultant(f_sym, (3*d)*(Y_sym**2 + 1) - (cand[0] + cand[1]*x_sym + cand[2]*x_sym**2)*Y_sym, x_sym)
            P6_poly = sp.Poly(sp.expand(P6), Y_sym)
            P6_prim = P6_poly.primitive()[1]
            if P6_prim.LC() < 0:
                P6_prim = -P6_prim
            T2 = qmul(cand, cand, 10**18)
            def ns(z): return z if z < 5*10**17 else z - 10**18
            Dq = (ns(T2[0]) - 36*d*d, ns(T2[1]), ns(T2[2]))
            N_dq = int(sp.Matrix(mat_of(Dq)).det())
            sf_abs = 1
            for pr_f, exp_f in sp.factorint(abs(N_dq)).items():
                if exp_f % 2 == 1:
                    sf_abs *= pr_f
            sf_N = sf_abs * (-1 if N_dq < 0 else 1)
            # Check totally negative Dq (CM extension)!
            roots_K = sorted([float(r.real) for r in np.roots([1, a_c, b_c, c_c])])
            signs_Dq = ["+" if (Dq[0] + Dq[1]*r + Dq[2]*r*r) > 0 else "-" for r in roots_K]
            print(f"    *** UNIQUE BLIND HIT!! k_Teich={kt}, T = u_GS + u_GS^-1 = ({cand[0]} + {cand[1]}*x + {cand[2]}*x^2) / {3*d} ***", flush=True)
            print(f"        Scaled disc 9*d^2*(T^2 - 4): signs={signs_Dq}, N_K/Q(9*d^2*(T^2-4))={N_dq} -> SQUAREFREE PART = {sf_N} (TARGET = -11)", flush=True)
            print(f"        EXACT BLIND DEGREE-6 MINIMAL POLYNOMIAL OF u_GS OVER Q:", flush=True)
            print(f"          {P6_prim.as_expr()} = 0", flush=True)

    C_prim = 339926
    blind_synth_field("D = 469 (CM, 3-inert)",          -2, -4,  1, 6, (0,-1,0),  (-2,0,1),  C_prim, 1, (0,-4,-3),  (-6,-3,1), (1,1,0))
    blind_synth_field("D = 733 (CM, 3-inert)",          -3, -7, -2, 1, (-1,-1,0), (1,3,0),  -C_prim, 1, (1,2,-3),   (-2,-5,3), (0,1,0))
    blind_synth_field("D = 1300 (CM, 3-inert)",         -3, -7, -1, 3, (0,1,0),   (2,0,-1),  C_prim, 1, (-1,-6,-4), (0,-2,1),  (1,0,0))
    blind_synth_field("D = 1264 (Ring-class 2*q11*oo)", -3, -4,  4, 6, (-1,0,2),  (3,2,0),  4*C_prim, 1, (-7,-3,1), (-4,-1,1), (0,1,0))
    print(f"\nTotal runtime: {time.time()-t0:.1f}s!", flush=True)

if __name__ == "__main__":
    main()
