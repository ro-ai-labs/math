import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
UNIVERSAL BRUHAT-TITS EDGE INTERTWINER sigma_k : Gamma_0''(3) -> Gamma_0'(3) (via D_3 = diag(1,3,3))!!

Constructs & caches `sigma_D3_p3.pkl` satisfying:
  sigma_k(gamma * c) = (D_3^{-1} gamma D_3) * sigma_k(c)   for ALL gamma in Gamma_0''(3),
  partial o sigma_k = sigma_{k-1} o partial!

Then TESTS THE FUNDAMENTAL S-ARITHMETIC EXTENSION THEOREM at d = 0 on Gamma_0'(11) cap Gamma_0''(3):
  1. On B_0: nu_{D_3 v_0}|_{B_0} - nu_{v_0}|_{B_0} is a coboundary (in fact = U_3''(Phi_0) - Phi_0 == 0 in H^2)!
  2. On EACH of the 4 outer balls U_l = B_{[0:a:b]} u B_{[1:a:b]} u B_{[1:2a:2b]} covering P^2(Q_3) \ B_0:
     Tests whether (nu_{D_3 v_0}(U_l) - nu_{v_0}(U_l)) lies in Im(D1) (coboundary delta^1(beta_{E_0})).
"""

import sys, os, math, time, pickle
sys.path.insert(0, _HERE_P13)
import numpy as np
from collections import defaultdict
from fractions import Fraction
import sl3_ultrafast_up as su
import sl3_g0dbl_u2_probe as gp2
import sl3_g0dbl_u3_probe as gp3
import sl3_p3_N11_lift as p3l

CACHE_SIGMA_D3 = _HERE_P13 + "/sigma_D3_p3.pkl"

def conj_D3(g):
    """D_3^{-1} g D_3 in Gamma_0'(3) for g in Gamma_0''(3)!"""
    assert g[1][0] % 3 == 0 and g[2][0] % 3 == 0
    return (
        (g[0][0], 3 * g[0][1], 3 * g[0][2]),
        (g[1][0] // 3, g[1][1], g[1][2]),
        (g[2][0] // 3, g[2][1], g[2][2]),
    )

def build_or_load_sigma_D3():
    if os.path.exists(CACHE_SIGMA_D3):
        with open(CACHE_SIGMA_D3, "rb") as f:
            return pickle.load(f)
    t0 = time.time()
    pack3 = gp3.build_or_load_G0dbl_p3()
    orbits_3 = pack3["orbits_3"]; cell_to_orb3 = pack3["cell_to_orb3"]

    def decomp3(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = cell_to_orb3[k][(oi, gp3.coset_G0dbl3(g))]
        _, h_orb, cell_orb, _ = orbits_3[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell
        return oidx, gamma, sgn

    def eval_sig(k, chain, sig_k):
        out = defaultdict(Fraction)
        for c, coef in chain.items():
            if not coef: continue
            oidx, gamma, sgn = decomp3(k, c)
            gp = conj_D3(gamma)
            for tv, tc in sig_k[oidx].items():
                if not tc: continue
                iv, si = su.act_cell(k, gp, tv)
                out[iv] += coef * sgn * tc * si
        return {kk: vv for kk, vv in out.items() if vv != 0}

    sig_0 = []
    for oidx, (_, _, cell_orb, stab_G) in enumerate(orbits_3[6]):
        avg = defaultdict(Fraction); m = len(stab_G)
        for s, _ in stab_G:
            avg[su.cone_of_g(conj_D3(s))] += Fraction(1, m)
        sig_0.append({kk: vv for kk, vv in avg.items() if vv != 0})

    sig_1 = []
    for oidx, (_, _, cell_orb, stab_G) in enumerate(orbits_3[5]):
        s0_b = eval_sig(6, su.partial_W1({cell_orb: Fraction(1)}), sig_0)
        raw_1 = su.fill_0_cycle(s0_b)
        avg = defaultdict(Fraction); m = len(stab_G)
        for s, _ in stab_G:
            _, sc = su.act_cell(5, s, cell_orb)
            sp_ = conj_D3(s)
            for ek, ev in raw_1.items():
                ei, se = su.act_cell(5, sp_, ek)
                avg[ei] += Fraction(sc, m) * ev * se
        t1 = {kk: vv for kk, vv in avg.items() if vv != 0}
        assert su.partial_W1(t1) == s0_b
        sig_1.append(t1)

    _tri_cache = {}
    def fill_dec(L):
        if not L: return {}
        e0 = next(iter(L)); v_anc = su.edge_bdy(e0)[0][0]; _, g_anc, _ = su.canon_rep(6, v_anc)
        g_inv = su.mat_inv_sl3(g_anc); Ls = defaultdict(Fraction)
        for e, c in L.items():
            if c: es, ss = su.act_cell(5, g_inv, e); Ls[es] += c * ss
        Ds = defaultdict(Fraction)
        for e, c in Ls.items():
            if not c: continue
            if e not in _tri_cache:
                b = su.edge_bdy(e); va = next(v for v, s in b if s == -1); vb = next(v for v, s in b if s == +1)
                pa, _ = su.get_path_and_verts(va); pb, _ = su.get_path_and_verts(vb)
                Le = defaultdict(Fraction)
                for ek, ev in pa.items(): Le[ek] += ev
                Le[e] += Fraction(1)
                for ek, ev in pb.items(): Le[ek] -= ev
                Le = {k: v for k, v in Le.items() if v != 0}
                _tri_cache[e] = su.fill_1_cycle_fast(Le) if Le else {}
            for fk, fv in _tri_cache[e].items(): Ds[fk] += c * fv
        Do = defaultdict(Fraction)
        for fk, fv in Ds.items():
            if fv: fb, sb = su.act_cell(4, g_anc, fk); Do[fb] += fv * sb
        return {k: v for k, v in Do.items() if v != 0}

    sig_2 = []
    for oidx, (_, _, cell_orb, stab_G) in enumerate(orbits_3[4]):
        s1_b = eval_sig(5, su.partial_W2({cell_orb: Fraction(1)}), sig_1)
        raw_2 = fill_dec(s1_b)
        avg = defaultdict(Fraction); m = len(stab_G)
        for s, _ in stab_G:
            _, sc = su.act_cell(4, s, cell_orb)
            sp_ = conj_D3(s)
            for fk, fv in raw_2.items():
                fi, sf = su.act_cell(4, sp_, fk)
                avg[fi] += Fraction(sc, m) * fv * sf
        t2 = {kk: vv for kk, vv in avg.items() if vv != 0}
        assert su.partial_W2(t2) == s1_b
        sig_2.append(t2)

    mv = max(gp3.v3_of_frac(c) for d in sig_2 for c in d.values())
    print(f"Built & cached sigma_D3_p3.pkl in {time.time()-t0:.2f}s! max_v3_den(sig_2) = {mv}", flush=True)
    out = {"sig_0": sig_0, "sig_1": sig_1, "sig_2": sig_2}
    with open(CACHE_SIGMA_D3, "wb") as f: pickle.dump(out, f)
    return out

def main():
    sig_pack = build_or_load_sigma_D3()
    sig_2 = sig_pack["sig_2"]
    pack3 = gp3.build_or_load_G0dbl_p3()
    orbits_3 = pack3["orbits_3"]; cell_to_orb3 = pack3["cell_to_orb3"]
    data = p3l.load_or_build_G11_data()
    N = 11; orbits_G = data["orbits_G"]; cell_to_orbit = data["cell_to_orbit"]
    surv = data["surv"]; imap = data["imap"]; v_int = data["v_int"]
    g_tr_right = data["g_tr_right"]; g_tr_inv = data["g_tr_inv"]
    n1, n2, n3 = len(surv[5]), len(surv[4]), len(surv[3])

    def decomp3(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = cell_to_orb3[k][(oi, gp3.coset_G0dbl3(g))]
        _, h_orb, cell_orb, _ = orbits_3[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell
        return oidx, gamma, sgn
    def coset_of_g(g): return (gp3.canon_mod_N(g[0], N)[0], gp3.coset_G0dbl3(g))
    def chi_g(g): return gp3.chi_odd_quad(g[0][0], N)
    def decompG(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = cell_to_orbit[k][(oi, coset_of_g(g))]
        _, h_orb, cell_orb, _ = orbits_G[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell
        return oidx, gamma, sgn

    # Work mod 3^12 (clean, fast!) to test whether (nu_{D3 v0} - nu_{v0}) lies in Im(D1) on ALL balls!
    # Wait: test mod P = 1000003? No, v_int is mod 3^22! So test mod 3^12 (using exact v_int mod 3^12)!
    # Even better: also check mod 3^10!
    K = 10; M3 = 3 ** K
    # Map each point pt in P^2(F_3) to its index i_cos in 0..12 (via col0(g_tr_inv[i_cos]) mod 3):
    pt_to_cos = {gp2.canon_p(gp2.col0(g_tr_inv[i]), 3): i for i in range(13)}
    assert len(pt_to_cos) == 13
    # Remember:
    #   B_0 = pt (1, 0, 0)
    #   9 sub-balls inside B_0 at D3 v0 come from pts (1, a, b) (a,b in 0,1,2)
    #   4 outer balls U_l at D3 v0 come from pts l in {(0,1,0), (0,0,1), (0,1,1), (0,1,2)},
    #     and U_{[0:a:b]} = B_{[0:a:b]} u B_{[1:a:b]} u B_{[1:2a:2b]}!
    outer_pts = [(0,1,0), (0,0,1), (0,1,1), (0,1,2)]
    outer_groups = {
        pt: [pt_to_cos[pt],
             pt_to_cos[gp2.canon_p((1, pt[1], pt[2]), 3)],
             pt_to_cos[gp2.canon_p((1, (2*pt[1])%3, (2*pt[2])%3), 3)]]
        for pt in outer_pts
    }
    inner_cos = [pt_to_cos[gp2.canon_p((1, a, b), 3)] for a in range(3) for b in range(3)]
    assert len(set(inner_cos)) == 9

    # Precompute Phi_0(g_i * cell_orb) for i = 0..12 on all surviving faces (mod 3^K), AND Phi_0(g_i * sig_2(cell_orb))!
    # Wait: we need Phi_0 evaluated on a 2-chain c:
    def eval_Phi0(chain):
        tot = 0
        for fk, fv in chain.items():
            if not fv: continue
            oi, gf, sf = decompG(4, fk)
            if oi in imap[4]:
                c_mod = (fv.numerator * pow(fv.denominator, -1, M3)) % M3
                tot = (tot + c_mod * sf * chi_g(gf) * v_int[imap[4][oi]]) % M3
        return tot

    # Build D1 mod 3^K AND compute:
    #   diff_B0[row] = (sum_{j in inner_cos} chi(g_j) Phi_0(g_j * sig_2(c_row))) - Phi_0(c_row)
    #   diff_U[l][row] = chi(g_l) Phi_0(g_l * sig_2(c_row)) - sum_{i in outer_groups[l]} chi(g_i) Phi_0(g_i * c_row)
    # WAIT A SECOND!! CHECK IF diff_U[l] IS EVEN A 2-COCYCLE ON Gamma''!
    # REMEMBER: Gamma'' PERMUTES the 4 outer balls U_l!! So the SINGLE-ball vector diff_U[l] is NOT Gamma''-invariant;
    # rather, the 4-VECTOR (diff_U[l])_{l=1..4} is a 2-cocycle in Z^2(Gamma'', chi_{-11} otimes Z^4)!!
    # Check: let us compute the SUM over all 4 outer balls (which IS Gamma''-invariant!!):
    #   sum_l nu_{D3 v0}(U_l) - sum_l nu_{v0}(U_l) = (Tr(nu_{D3 v0}) - nu_{D3 v0}(B_0)) - (Tr(nu_{v0}) - nu_{v0}(B_0))!
    # AND ALSO check on the stabilizer of a SINGLE outer ball U_{[0:1:0]} (index 4 in Gamma'', i.e. upper-triangular Iwahori!)
    # OR directly check the 4-component module Z^4 (Perm rep of Gamma'' on the 4 points of P^1(F_3)!)!!
    # Let's check BOTH:
    #  (a) Is diff_B0 in Im(D1) mod 3^K? (Tests nu_{D3 v0}|_{B_0} == nu_{v0}|_{B_0} in H^2!)
    #  (b) Is the 4-vector (diff_U[l])_{l=0..3} in Im(D1_{Z^4}) mod 3^K?! (TESTS THE FULL S-ARITHMETIC EXTENSION THEOREM!!)
    print("Evaluating nu_{v0} and nu_{D_3 v0} on all 247 surviving orbits of Gamma_0'(11) cap Gamma_0''(3)...", flush=True)
    # First check (a): diff_B0 and check D1!
    D1 = np.zeros((n2, n1), dtype=np.int64)
    for row, oi_f in enumerate(surv[4]):
        for ek, ev in su.partial_W2({orbits_G[4][oi_f][2]: Fraction(1)}).items():
            oi_e, ge, se = decompG(5, ek)
            if oi_e in imap[5]:
                D1[row, imap[5][oi_e]] = (D1[row, imap[5][oi_e]] + int(ev) * se * chi_g(ge)) % M3

    # Precompute sig_2(c_row) for all 247 surviving faces (and all 280 faces!)
    # Fast: act_cell(4, g_j, sig_2(c)) -> precompute canon_rep of sig_2 cells!
    pre_sig = []
    for oidx3 in range(len(sig_2)):
        items = []
        for tv, tc in sig_2[oidx3].items():
            if not tc: continue
            oi_tv, g_tv, s_tv = su.canon_rep(4, tv)
            items.append((oi_tv, g_tv, s_tv, tc))
        pre_sig.append(items)
    fast_orb4 = {}
    for (oi_tv, cos_k), (oi_t, s_stab) in cell_to_orbit[4].items():
        _, h_orb, cell_orb, _ = orbits_G[4][oi_t]
        hs = su.mat_mul(h_orb, s_stab); hs_inv = su.mat_inv_sl3(hs)
        _, s_hs = su.act_cell(4, hs, su.ORBITS[4][oi_tv][0])
        fast_orb4[(oi_tv, cos_k)] = (oi_t, hs_inv, s_hs)

    def eval_Phi0_shifted(g_left, oidx3, g3, sgn3):
        """Evaluate 9 * Phi_0(g_left * sig_2(g3 * cell_orb3)) mod M3 (scaled by 9 since max_v3_den(sig_2)=2)!"""
        gl_gp = su.mat_mul(g_left, conj_D3(g3))
        tot = 0
        for oi_tv, g_tv, s_tv, tc in pre_sig[oidx3]:
            g_tot = su.mat_mul(gl_gp, g_tv)
            oi_t, hs_inv, s_hs = fast_orb4[(oi_tv, coset_of_g(g_tot))]
            if oi_t in imap[4]:
                gt00 = g_tot[0][0]*hs_inv[0][0] + g_tot[0][1]*hs_inv[1][0] + g_tot[0][2]*hs_inv[2][0]
                sc = tc * 9
                cm = (sc.numerator * pow(sc.denominator, -1, M3)) % M3
                tot = (tot + cm * sgn3 * s_tv * s_hs * gp3.chi_odd_quad(gt00, N) * v_int[imap[4][oi_t]]) % M3
        return tot

    # Evaluate on ALL 280 face orbits! (Scaled by 9!)
    n_orb = len(orbits_G[4]); n_e = len(orbits_G[5])
    # First test (a) on surviving orbits:
    diff_B0 = np.zeros(n2, dtype=np.int64)
    for row, oi_f in enumerate(surv[4]):
        oidx3, g3, sgn3 = decomp3(4, orbits_G[4][oi_f][2])
        val_D3 = 0
        for j in inner_cos:
            gj = g_tr_right[j]
            val_D3 = (val_D3 + gp3.chi_odd_quad(gj[0][0], N) * eval_Phi0_shifted(gj, oidx3, g3, sgn3)) % M3
        diff_B0[row] = (val_D3 - 9 * v_int[row]) % M3

    # Check if diff_B0 is in Im(D1) mod 3^8 (remember sig_2 has max_v3_den = 2 so work mod 3^8 -> check mod 3^6)!
    # Check with exact mod 3^6!
    M6 = 3 ** 6
    # Actually check v_3 of diff_B0 first!
    print("min v_3(diff_B0) on raw cochains:", min(p3l.v3_int(int(x), K) for x in diff_B0))
    # Solve D1 * w == diff_B0 mod 3^6 via minimum-v_3 elimination on [D1 | diff_B0]!
    Aug = np.zeros((n2, n1 + 1), dtype=np.int64)
    Aug[:, :n1] = D1 % M3; Aug[:, n1] = diff_B0 % M3
    row_p = 0; pow3 = [3**k for k in range(K+1)]
    for col in range(n1):
        c = Aug[row_p:, col]; nz = np.nonzero(c)[0]
        if len(nz) == 0: continue
        best_v = K + 1; bp = -1
        for idx in nz:
            vv = p3l.v3_int(int(c[idx]), K)
            if vv < best_v:
                best_v = vv; bp = int(idx)
                if best_v == 0: break
        if best_v >= K - 2: continue
        pr = row_p + bp
        if pr != row_p: Aug[[row_p, pr]] = Aug[[pr, row_p]]
        pv = int(Aug[row_p, col]); inv_u = pow(pv // pow3[best_v], -1, M3)
        if best_v == 0:
            Aug[row_p, col:] = (Aug[row_p, col:] * inv_u) % M3
            s = Aug[row_p+1:, col]; nzr = np.nonzero(s)[0]
            if len(nzr): Aug[row_p+1+nzr, col:] = (Aug[row_p+1+nzr, col:] - (s[nzr, None]*Aug[row_p, col:])%M3) % M3
        else:
            s = Aug[row_p+1:, col]; nzr = np.nonzero(s)[0]
            if len(nzr):
                f = ((s[nzr] // pow3[best_v]) * inv_u) % M3
                Aug[row_p+1+nzr, col:] = (Aug[row_p+1+nzr, col:] - (f[:, None]*Aug[row_p, col:])%M3) % M3
        row_p += 1
    rem_v = min((p3l.v3_int(int(Aug[r, n1]), K) for r in range(row_p, n2)), default=K)
    print(f">>> TEST (a): diff_B0 = nu_{{D3 v0}}|_{{B_0}} - nu_{{v0}}|_{{B_0}} in Im(D1) -> residual min v_3 = {rem_v} / {K}!! <<<")

    # NOW TEST (b): Full 4-component module Z^4 for the 4 outer balls U_0..U_3!!
    # Action of g in Gamma'' on outer_pts = [(0,1,0), (0,0,1), (0,1,1), (0,1,2)]:
    # Wait: g acts on P^2(Q_3) on the LEFT -> g * U_l = U_{g' . l} where g' = conj_D3(g) in Gamma_0'(3) acts on P^1(F_3) = {x_0=0}!
    # Check! g * (D_3 * [0:a:b]^T) = D_3 * (D_3^{-1} g D_3) * [0:a:b]^T = D_3 * [0 : a' : b']^T (because row_0(conj_D3(g)) == (*, 0, 0) mod 3!!)!
    # YES!! So perm_U(g)[l] = index of canon_p(conj_D3(g) * outer_pts[l], 3) in outer_pts!!
    def perm_U(g):
        gp = conj_D3(g)
        res = []
        for pt in outer_pts:
            im = (gp[0][0]*pt[0]+gp[0][1]*pt[1]+gp[0][2]*pt[2],
                  gp[1][0]*pt[0]+gp[1][1]*pt[1]+gp[1][2]*pt[2],
                  gp[2][0]*pt[0]+gp[2][1]*pt[1]+gp[2][2]*pt[2])
            assert im[0] % 3 == 0
            res.append(outer_pts.index(gp2.canon_p(im, 3)))
        return res

    # Compute 4-vector diff_U[oi][l] for ALL 280 face orbits!
    diff_U = np.zeros((n_orb, 4), dtype=np.int64)
    for oi in range(n_orb):
        cell_f = orbits_G[4][oi][2]
        oidx3, g3, sgn3 = decomp3(4, cell_f)
        for l_idx, pt in enumerate(outer_pts):
            # nu_{D3 v0}(U_l) = chi(g_l) Phi_0(g_l * sig_2(cell_f)):
            j_l = pt_to_cos[pt]; gj = g_tr_right[j_l]
            v_D3 = (gp3.chi_odd_quad(gj[0][0], N) * eval_Phi0_shifted(gj, oidx3, g3, sgn3)) % M3
            # nu_{v0}(U_l) = sum_{i in outer_groups[pt]} chi(g_i) Phi_0(g_i * cell_f):
            v_v0 = 0
            for i_c in outer_groups[pt]:
                gi = g_tr_right[i_c]
                fk_i, s_i = su.act_cell(4, gi, cell_f)
                oi_t, gf, sf = decompG(4, fk_i)
                if oi_t in imap[4]:
                    v_v0 = (v_v0 + gp3.chi_odd_quad(gi[0][0], N) * s_i * sf * chi_g(gf) * v_int[imap[4][oi_t]]) % M3
            diff_U[oi, l_idx] = (v_D3 - 9 * v_v0) % M3

    # Verify diff_U is stabilizer-equivariant (Gamma''-cochain with Z^4 values) AND a 2-cocycle (delta^2 == 0)!!
    # Check stabilizer equivariance: for s in stab_G, diff_U[oi][perm_U(s)[l]] == sc_tot * diff_U[oi][l]!
    bad_st = 0
    for oi in range(n_orb):
        for s, sc_tot in orbits_G[4][oi][3]:
            pm = perm_U(s)
            for l in range(4):
                # Pushforward of (v_l) by s sends l -> pm[l], so (s_* v)_{pm[l]} = v_l!
                # Equivariance: s_* diff_U(c) = sc_tot * diff_U(c) -> diff_U[oi][l] == sc_tot * diff_U[oi][pm[l]]!
                if (diff_U[oi, l] - sc_tot * diff_U[oi, pm[l]]) % (3**8) != 0:
                    bad_st += 1
    print(f">>> TEST (b1): diff_U stabilizer equivariance defects mod 3^8 = {bad_st} (MUST BE 0!) <<<")

    # Check delta^2(diff_U) == 0 across ALL 97 3-cell orbits!
    bad_d2 = 0
    for oidx_t in range(len(orbits_G[3])):
        acc = [0, 0, 0, 0]
        for coef, gf, toi in data["bdy3_terms"][oidx_t]:
            pm = perm_U(gf)
            for l in range(4):
                acc[pm[l]] = (acc[pm[l]] + coef * int(diff_U[toi, l])) % M3
        if any(x % (3**8) != 0 for x in acc):
            bad_d2 += 1
    print(f">>> TEST (b2): delta^2(diff_U) defects mod 3^8 across 97 3-cells = {bad_d2} (MUST BE 0!) <<<")

    # Check if diff_U lies in Im(delta^1 : C^1(Gamma'', chi otimes Z^4) -> C^2(Gamma'', chi otimes Z^4))!!
    # Build basis of C^1(Gamma'', chi otimes Z^4) (only ~257 * 4 <= 1028 vars, wait: impose stab_G on edges!)
    edge_basis = []  # list of (oi_e, vec4)
    for oi_e in range(n_e):
        stab_e = orbits_G[5][oi_e][3]
        # Find vectors v in Q^4 with v[l] == sc * v[pm[l]] for all (s, sc) in stab_e!
        # Simple: average each standard basis e_k over stab_e!
        vecs = []
        for k4 in range(4):
            v = [0, 0, 0, 0]
            for s, sc in stab_e:
                v[perm_U(s)[k4]] += sc
            if any(v):
                g_ = 0
                for x in v: g_ = math.gcd(g_, abs(x))
                v = [x // g_ for x in v]
                # Check linear independence over Q (mod P)
                vecs.append(v)
        # Keep linearly independent subset
        indep = []
        for v in vecs:
            if not indep: indep.append(v)
            else:
                mat_chk = np.array(indep + [v], dtype=float)
                if np.linalg.matrix_rank(mat_chk) > len(indep): indep.append(v)
        for v in indep: edge_basis.append((oi_e, v))
    print(f"  dim C^1(Gamma'', chi otimes Z^4) = {len(edge_basis)}", flush=True)

    # Build D1_Z4 on ALL (280 * 4 = 1120) rows vs len(edge_basis) cols, mod P_chk = 3^8 (or solve mod 3^8!)
    # Even simpler: first check mod 3^8 with minimum-v_3 elimination -> wait, 1120 x ~700 takes 3 seconds!
    n_c1 = len(edge_basis)
    D1_4 = np.zeros((n_orb * 4, n_c1), dtype=np.int64)
    # Precompute boundary of all 280 faces!
    bdy2 = []
    for oi_f in range(n_orb):
        terms = []
        for ek, ev in su.partial_W2({orbits_G[4][oi_f][2]: Fraction(1)}).items():
            oi_e, ge, se = decompG(5, ek)
            terms.append((int(ev * se * chi_g(ge)), perm_U(ge), oi_e))
        bdy2.append(terms)
    edge_cols_by_oi = defaultdict(list)
    for col, (oi_e, vec4) in enumerate(edge_basis): edge_cols_by_oi[oi_e].append((col, vec4))
    for oi_f in range(n_orb):
        for coef, pm, oi_e in bdy2[oi_f]:
            for col, vec4 in edge_cols_by_oi[oi_e]:
                for l in range(4):
                    if vec4[l]:
                        D1_4[oi_f*4 + pm[l], col] = (D1_4[oi_f*4 + pm[l], col] + coef * vec4[l]) % M3

    rhs_4 = diff_U.ravel() % M3
    # Solve D1_4 * beta == rhs_4 mod 3^K!
    Aug4 = np.zeros((n_orb * 4, n_c1 + 1), dtype=np.int64)
    Aug4[:, :n_c1] = D1_4; Aug4[:, n_c1] = rhs_4
    rp = 0
    for col in range(n_c1):
        c = Aug4[rp:, col]; nz = np.nonzero(c)[0]
        if len(nz) == 0: continue
        u0 = np.nonzero(c[nz] % 3 != 0)[0]
        if len(u0): bp = int(nz[int(u0[0])]); bv = 0
        else:
            bv = K + 1; bp = -1
            for idx in nz:
                vv = p3l.v3_int(int(c[idx]), K)
                if vv < bv:
                    bv = vv; bp = int(idx)
                    if bv == 1: break
        if bv >= K - 2: continue
        pr = rp + bp
        if pr != rp: Aug4[[rp, pr]] = Aug4[[pr, rp]]
        pv = int(Aug4[rp, col]); inv_u = pow(pv // pow3[bv], -1, M3)
        if bv == 0:
            Aug4[rp, col:] = (Aug4[rp, col:] * inv_u) % M3
            s = Aug4[rp+1:, col]; nzr = np.nonzero(s)[0]
            if len(nzr): Aug4[rp+1+nzr, col:] = (Aug4[rp+1+nzr, col:] - (s[nzr, None]*Aug4[rp, col:])%M3) % M3
        else:
            s = Aug4[rp+1:, col]; nzr = np.nonzero(s)[0]
            if len(nzr):
                f = ((s[nzr] // pow3[bv]) * inv_u) % M3
                Aug4[rp+1+nzr, col:] = (Aug4[rp+1+nzr, col:] - (f[:, None]*Aug4[rp, col:])%M3) % M3
        rp += 1
    rem4 = min((p3l.v3_int(int(Aug4[r, n_c1]), K) for r in range(rp, n_orb * 4)), default=K)
    print(f">>> TEST (b3): FULL S-ARITHMETIC EXTENSION THEOREM: diff_U in Im(D1_Z4) -> residual min v_3 = {rem4} / {K}!! <<<")

if __name__ == "__main__":
    main()
