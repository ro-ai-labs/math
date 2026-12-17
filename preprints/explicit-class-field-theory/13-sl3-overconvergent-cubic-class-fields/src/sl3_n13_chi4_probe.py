import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
PROBE LEVEL N = 13 WITH QUARTIC (ORDER-4) ODD CHARACTER chi_4 (values in Z[i], chi_4(-1)=-1, chi_4(3)=+1)!!
Tests whether H^2(Gamma_0'(13) cap Gamma_0''(3), chi_4) has a UNIQUE U_3'' = +1 Eisenstein class in ker(Tr_3'')!
If YES -> we can lift Phi_{13, 3}^{chi_4} and blindly synthesize DEGREE-12 NON-QUADRATIC CYCLIC-QUARTIC
RAY CLASS FIELDS over non-Galois S_3 totally real cubic fields (D = 1300, D = 1573, ...)!!
"""

import sys, time
sys.path.insert(0, _HERE_P13)
import numpy as np
from collections import defaultdict
from fractions import Fraction
import sl3_ultrafast_up as su
import sl3_g0dbl_u3_probe as gp3

def main():
    t0 = time.time()
    N = 13
    # Prime P == 1 mod 4 with n2 * P^2 << 2^63 (ZERO int64 overflow in matmul!)
    P = 1000033  # prime == 1 mod 4, 335 * P^2 = 3.35e14 << 9.2e18!
    # Find I_P with I_P^2 == -1 mod P:
    I_P = next(pow(a, (P - 1) // 4, P) for a in range(2, 100) if pow(a, (P - 1) // 2, P) == P - 1)
    assert (I_P * I_P) % P == P - 1
    # Generator of (Z/13Z)^x is g = 2 (2^1=2, 2^2=4, 2^3=8, 2^4=3, 2^5=6, 2^6=12=-1, ...)!
    # Notice 3 = 2^4, so chi_4(2) = I_P gives:
    #   chi_4(3) = I_P^4 = +1!!
    #   chi_4(-1) = chi_4(2^6) = I_P^6 = -1!!
    #   chi_4 has EXACT ORDER 4!!
    chi_tab = [0] * 13
    cur = 1; cv = 1
    for e in range(12):
        chi_tab[cur] = cv
        cur = (cur * 2) % 13
        cv = (cv * I_P) % P
    assert chi_tab[1] == 1 and chi_tab[3] == 1 and chi_tab[9] == 1 and chi_tab[12] == P - 1
    assert chi_tab[2] == I_P and chi_tab[4] == P - 1
    print(f"=== PROBING N = 13, QUARTIC CHARACTER chi_4 (order 4, chi_4(-1)=-1, chi_4(3)=+1) mod P={P} ===", flush=True)

    def chi4(a): return chi_tab[a % 13]
    def coset_of_g(g): return (gp3.canon_mod_N(g[0], N)[0], gp3.coset_G0dbl3(g))

    pack3 = gp3.build_or_load_G0dbl_p3()
    orbits_3 = pack3["orbits_3"]; cell_to_orb3 = pack3["cell_to_orb3"]; tau_2 = pack3["tau_2"]

    # Enumerate ALL 183 * 13 = 2379 cosets of Gamma_0'(13) cap Gamma_0''(3) in SL_3(Z)!
    gens = [((1,1,0),(0,1,0),(0,0,1)), ((1,0,0),(1,1,0),(0,0,1)),
            ((1,0,0),(0,1,1),(0,0,1)), ((1,0,0),(0,1,0),(0,1,1)),
            ((0,1,0),(-1,0,0),(0,0,1)), ((0,0,1),(1,0,0),(0,1,0))]
    I3 = ((1,0,0),(0,1,0),(0,0,1))
    # Build 183 cosets of Gamma_0'(13) and 13 cosets of Gamma_0''(3) separately, then CRT?
    # Even simpler: BFS directly (2379 cosets takes 0.4s!)
    # Wait: canon_mod_N(g[0], 13) is RIGHT coset (row0 of g*h), whereas coset_G0dbl3(g) is LEFT/RIGHT?
    # Check sl3_g0dbl_u3_probe.py: it used `pm = mat_mul(g, s)` and `mat_mul(s, g)` -> takes 0.4s!
    reps = {coset_of_g(I3): I3}; q = [I3]
    while q:
        g = q.pop()
        for s in gens:
            for pm in (su.mat_mul(g, s), su.mat_mul(s, g)):
                c = coset_of_g(pm)
                if c not in reps: reps[c] = pm; q.append(pm)
    assert len(reps) == 183 * 13, f"got {len(reps)}"
    print(f"  Enumerated {len(reps)} cosets in {time.time()-t0:.2f}s!", flush=True)

    orbits_G = {}; cell_to_orbit = {}; surv = {}; imap = {}
    for k in (5, 4, 3):
        orbits_G[k] = []; rmap = {}; surv[k] = []
        for oi, (rep, stab) in enumerate(su.ORBITS[k]):
            vis = set()
            for ck0, h_c in reps.items():
                if ck0 in vis: continue
                h_inv = su.mat_inv_sl3(h_c); orb_c = {}
                for s in stab:
                    c2 = coset_of_g(su.mat_mul(h_c, s))
                    if c2 not in orb_c: orb_c[c2] = s
                vis.update(orb_c.keys())
                cell_rep, _ = su.act_cell(k, h_c, rep)
                ok = True
                for s in stab:
                    hs = su.mat_mul(h_c, s)
                    if coset_of_g(hs) == ck0:
                        sg = su.mat_mul(hs, h_inv)
                        _, sc = su.act_cell(k, sg, cell_rep)
                        # Must have sc * chi4(sg[0][0]) == 1 mod P!
                        val = (chi4(sg[0][0]) if sc == 1 else (P - chi4(sg[0][0]))) % P
                        if val != 1: ok = False
                oidx = len(orbits_G[k]); orbits_G[k].append((oi, h_c, cell_rep, ok))
                if ok: surv[k].append(oidx)
                for c2, st in orb_c.items(): rmap[(oi, c2)] = (oidx, st)
        cell_to_orbit[k] = rmap
        imap[k] = {oi: i for i, oi in enumerate(surv[k])}
    print(f"  Orbits: tot=({len(orbits_G[5])},{len(orbits_G[4])},{len(orbits_G[3])}), surv=({len(surv[5])},{len(surv[4])},{len(surv[3])}) ({time.time()-t0:.2f}s)", flush=True)

    def decompG(k, cell):
        oi, g, _ = su.canon_rep(k, cell); oidx, s_stab = cell_to_orbit[k][(oi, coset_of_g(g))]
        _, h_orb, cell_orb, _ = orbits_G[k][oidx]; gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell; return oidx, gamma, sgn
    def decomp3(k, cell):
        oi, g, _ = su.canon_rep(k, cell); oidx, s_stab = cell_to_orb3[k][(oi, gp3.coset_G0dbl3(g))]
        _, h_orb, cell_orb, _ = orbits_3[k][oidx]; gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell; return oidx, gamma, sgn

    n1, n2, n3 = len(surv[5]), len(surv[4]), len(surv[3])
    D1 = np.zeros((n2, n1), dtype=np.int64)
    for r, oif in enumerate(surv[4]):
        for ek, ev in su.partial_W2({orbits_G[4][oif][2]: Fraction(1)}).items():
            oie, ge, se = decompG(5, ek)
            if oie in imap[5]:
                c = (int(ev) * se * chi4(ge[0][0])) % P
                D1[r, imap[5][oie]] = (D1[r, imap[5][oie]] + c) % P
    D2 = np.zeros((n3, n2), dtype=np.int64)
    for r, oit in enumerate(surv[3]):
        for fk, fv in su.partial_W3_single(orbits_G[3][oit][2]).items():
            oif, gf, sf = decompG(4, fk)
            if oif in imap[4]:
                c = (int(fv) * sf * chi4(gf[0][0])) % P
                D2[r, imap[4][oif]] = (D2[r, imap[4][oif]] + c) % P
    assert np.all((D2 @ D1) % P == 0)

    def rref_modP(M_in):
        A = M_in.copy() % P; m, n = A.shape; pivs = []; r = 0
        for c in range(n):
            nz = np.nonzero(A[r:, c])[0]
            if not len(nz): continue
            pr = r + int(nz[0])
            if pr != r: A[[r, pr]] = A[[pr, r]]
            inv = pow(int(A[r, c]), -1, P); A[r, c:] = (A[r, c:] * inv) % P
            s = A[:, c]; nzr = np.nonzero(s)[0]
            for rr in nzr:
                if rr != r: A[rr, c:] = (A[rr, c:] - int(s[rr]) * A[r, c:]) % P
            pivs.append((r, c)); r += 1
        return A, pivs

    def nullspace_modP(M_in):
        A, pivs = rref_modP(M_in); n = M_in.shape[1]; pset = {c for _, c in pivs}
        free = [c for c in range(n) if c not in pset]
        B = np.zeros((len(free), n), dtype=np.int64)
        for fi, fc in enumerate(free):
            B[fi, fc] = 1
            for r, pc in pivs: B[fi, pc] = (P - A[r, fc]) % P
        return B

    _, p1 = rref_modP(D1); ker2 = nullspace_modP(D2)
    rk1 = len(p1); d_h2 = ker2.shape[0] - rk1
    print(f"  rank(D1)={rk1}, dim(ker D2)={ker2.shape[0]} => dim H^2(Gamma_0'(13) cap Gamma_0''(3), chi_4) = {d_h2}!! ({time.time()-t0:.2f}s)", flush=True)

    # Build U_3'' and Tr_3'' on H^2!
    def fr_mod(fr): return (fr.numerator * pow(fr.denominator, -1, P)) % P
    pre_tau = [[[(*su.canon_rep(4, tv), tc) for tv, tc in tau_2[oidx3][r].items() if tc] for r in range(9)] for oidx3 in range(len(tau_2))]
    fast_orb4 = {}
    for (oi_tv, cos_k), (oi_t, s_stab) in cell_to_orbit[4].items():
        _, h_orb, cell_orb, _ = orbits_G[4][oi_t]; hs = su.mat_mul(h_orb, s_stab)
        _, s_hs = su.act_cell(4, hs, su.ORBITS[4][oi_tv][0])
        fast_orb4[(oi_tv, cos_k)] = (oi_t, su.mat_inv_sl3(hs), s_hs)

    U_mat = np.zeros((n2, n2), dtype=np.int64)
    for row, oif in enumerate(surv[4]):
        oidx3, g3, sgn3 = decomp3(4, orbits_G[4][oif][2])
        for r in range(9):
            rp, gr = gp3.hecke_action_U3dbl(g3, r)
            for oi_tv, g_tv, s_tv, tc in pre_tau[oidx3][r]:
                g_tot = su.mat_mul(gr, g_tv); oi_t, hs_inv, s_hs = fast_orb4[(oi_tv, coset_of_g(g_tot))]
                if oi_t in imap[4]:
                    gt00 = g_tot[0][0]*hs_inv[0][0] + g_tot[0][1]*hs_inv[1][0] + g_tot[0][2]*hs_inv[2][0]
                    U_mat[row, imap[4][oi_t]] = (U_mat[row, imap[4][oi_t]] + fr_mod(tc) * sgn3 * s_tv * s_hs * chi4(gt00)) % P

    # 13 right cosets of Gamma_0'(13) cap Gamma_0''(3) inside Gamma_0'(13):
    g_by_c3 = {}
    for (c13, c3), g in reps.items():
        if c13 == (1, 0, 0) and c3 not in g_by_c3: g_by_c3[c3] = g
    assert len(g_by_c3) == 13
    Tr_mat = np.zeros((n2, n2), dtype=np.int64)
    for row, oif in enumerate(surv[4]):
        cf = orbits_G[4][oif][2]
        for g in g_by_c3.values():
            cg, sc = su.act_cell(4, g, cf); oi_t, gt, st = decompG(4, cg)
            if oi_t in imap[4]:
                Tr_mat[row, imap[4][oi_t]] = (Tr_mat[row, imap[4][oi_t]] + sc * st * chi4(gt[0][0]) * pow(chi4(g[0][0]), -1, P)) % P

    # Project U_mat and Tr_mat onto H^2 = ker(D2) / Im(D1)!
    # Find basis of H^2 inside ker2:
    # Build combined [D1 | ker2^T], pick the d_h2 pivot cols from ker2^T!
    Comb = np.hstack([D1, ker2.T])
    _, pivC = rref_modP(Comb)
    h2_cols = [c - n1 for _, c in pivC if c >= n1]
    assert len(h2_cols) == d_h2
    H2_basis = ker2[h2_cols].T  # n2 x d_h2
    assert np.all((D2 @ ((U_mat @ H2_basis) % P)) % P == 0), "U_mat fails ker(D2)!"
    assert np.all((D2 @ ((Tr_mat @ H2_basis) % P)) % P == 0), "Tr_mat fails ker(D2)!"
    print("  Verified BOTH U_mat and Tr_mat preserve ker(D2) mod P!", flush=True)
    # Express U_mat @ H2_basis and Tr_mat @ H2_basis in basis [D1 | H2_basis]:
    Basis_full = np.hstack([D1, H2_basis])
    def action_on_H2(Op):
        # Solve Basis_full * X == Op @ H2_basis mod P -> extract bottom d_h2 rows!
        RHS = (Op @ H2_basis) % P
        Aug = np.hstack([Basis_full, RHS])
        A, pivs = rref_modP(Aug)
        # Check consistent:
        assert all(c < Basis_full.shape[1] for _, c in pivs)
        # Map pivot col -> row:
        col_to_row = {c: r for r, c in pivs}
        M_h2 = np.zeros((d_h2, d_h2), dtype=np.int64)
        for i in range(d_h2):
            r = col_to_row[n1 + i]
            M_h2[i, :] = A[r, Basis_full.shape[1]:]
        return M_h2

    U_h2 = action_on_H2(U_mat)
    Tr_h2 = action_on_H2(Tr_mat)
    ker_Tr = nullspace_modP(Tr_h2)
    rk_Tr = d_h2 - ker_Tr.shape[0]
    print(f"  dim H^2 = {d_h2}, rank(Tr_3'') = {rk_Tr}, dim ker(Tr_3'') = {ker_Tr.shape[0]} ({time.time()-t0:.2f}s)", flush=True)

    # Check eigenvalues ev in {+1, -1, +I_P, -I_P, +3, -3, +9} of U_h2 on H^2 and on ker(Tr_3'')!
    for nm, ev in [("+1", 1), ("-1", P-1), ("+i", I_P), ("-i", P-I_P), ("+3", 3), ("-3", P-3), ("+9", 9)]:
        null_ev = nullspace_modP((U_h2 - ev * np.eye(d_h2, dtype=np.int64)) % P)
        if null_ev.shape[0] > 0:
            # Intersection with ker(Tr_3'')!
            M_int = np.vstack([(U_h2 - ev * np.eye(d_h2, dtype=np.int64)) % P, Tr_h2])
            inter = nullspace_modP(M_int)
            print(f"    *** EIGENVALUE U_3'' = {nm:>2s}: mult in H^2 = {null_ev.shape[0]}, mult in ker(Tr_3'') = {inter.shape[0]} ***", flush=True)
    # Also check characteristic polynomial of U_h2 restricted to ker_Tr!
    print(f"  Total runtime: {time.time()-t0:.1f}s!", flush=True)

if __name__ == "__main__":
    main()
