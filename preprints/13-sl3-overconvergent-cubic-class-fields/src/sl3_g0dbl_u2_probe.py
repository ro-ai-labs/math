import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
THE TRUE POINT-BALL SUBGROUP: Gamma_0'(7) cap Gamma_0''(2) (chi_{-7})!!

Gamma_0''(2) = { gamma in SL_3(Z) : col_0(gamma) == (1, 0, 0)^T mod 2 }
is the EXACT stabilizer of the SINGLE POINT-BALL B_0 = { [1 : 2u : 2v]^T : u, v in Z_2 } subset P^2(Q_2)!
Its 7 cosets in Gamma_0'(7) PARTITION P^2(Q_2) into 7 DISJOINT POINT-BALLS (ZERO overlap, mult = 1!!)!
And the 4 sub-balls of B_0 are k_{a,b} = [[1,0,0],[2a,2,0],[2b,0,2]] (a,b in {0,1}),
which preserve BOTH Gamma_0''(2) AND Gamma_0'(7) with character chi_{-7}!!

Steps (takes ~10 seconds total!):
  1. Build & cache universal Gamma_0''(2) transfer `tau2_G0dbl_p2.pkl` (idx=7, 4 cosets k_{a,b}!).
  2. Compute exact H^2(Gamma_0'(N) cap Gamma_0''(2), chi_{-N}), Tr_2'', and U_2'' spectrum for N = 3 and N = 7!
  3. Check whether ker(Tr_2'') at N = 7 contains a UNIQUE U_2'' = +1 eigenclass!!
"""

import sys, math, time, pickle, os
sys.path.insert(0, _HERE_P13)
import numpy as np, sympy as sp
from collections import defaultdict
from fractions import Fraction
import sl3_ultrafast_up as su
try:
    import sl3_universal_u2_probe as up2
except ImportError:
    up2 = None  # Only needed for optional level-2 probe; unused by p = 3 pipeline.

CACHE_G0DBL_P2 = _HERE_P13 + "/tau2_G0dbl_p2.pkl"

def canon_p(v, p=2):
    v = (v[0]%p, v[1]%p, v[2]%p)
    for x in v:
        if x != 0:
            inv = pow(x, -1, p)
            return ((v[0]*inv)%p, (v[1]*inv)%p, (v[2]*inv)%p)

def col0(M): return (M[0][0], M[1][0], M[2][0])

# Coset action for Gamma_0''(2):
# A RIGHT coset Gamma_0''(2) * h is determined by col_0(h^{-1}) mod 2 in P^2(F_2)!
# Wait: check! (Gamma_0''(2) * h) * g = Gamma_0''(2) * (h * g).
# If gamma in Gamma_0''(2), then gamma * (1, 0, 0)^T == (1, 0, 0)^T mod 2 -> (1, 0, 0)^T is fixed on LEFT by Gamma_0''(2)!
# So col_0(g^{-1} * h^{-1}) = g^{-1} * col_0(h^{-1})!
# Wait: check! If h1 and h2 are in the SAME right coset Gamma_0''(2) * h1 = Gamma_0''(2) * h2,
# then h2 * h1^{-1} in Gamma_0''(2) => h1 * h2^{-1} in Gamma_0''(2) => col_0(h1 * h2^{-1}) = (1,0,0)^T mod 2
# => h2^{-1} * (1,0,0)^T == h1^{-1} * (1,0,0)^T mod 2! YES!!
# So the RIGHT coset invariant of h in Gamma_0''(2) \ SL_3(Z) is `canon_p(col0(mat_inv_sl3(h)), 2)`!!
def coset_G0dbl(h):
    return canon_p(col0(su.mat_inv_sl3(h)), 2)

# Hecke cosets k_{a,b} = [[1,0,0],[2a,2,0],[2b,0,2]] for a,b in {0,1}!
MATS_K2 = [((1, 0, 0), (2*a, 2, 0), (2*b, 0, 2)) for a in (0, 1) for b in (0, 1)]

def hecke_action_U2dbl(g, r):
    """For g in Gamma_0''(2) and r in {0,1,2,3}, compute unique (rp, gr) with g * k_r == k_rp * gr, gr in Gamma_0''(2)!"""
    P = su.mat_mul(g, MATS_K2[r])
    # P[0][0] is odd, P[1][0] and P[2][0] are even!
    assert P[0][0] % 2 == 1 and P[1][0] % 2 == 0 and P[2][0] % 2 == 0
    ap = (P[1][0] // 2) % 2
    bp = (P[2][0] // 2) % 2
    rp = ap * 2 + bp
    # k_rp^{-1} = [[1, 0, 0], [-ap, 1/2, 0], [-bp, 0, 1/2]]!
    # Wait: k_rp = [[1,0,0],[2*ap,2,0],[2*bp,0,2]], so:
    # row 0 of gr = row 0 of P
    # row 1 of gr = (row 1 of P - 2*ap * row 0 of P) // 2
    # row 2 of gr = (row 2 of P - 2*bp * row 0 of P) // 2
    gr = (
        P[0],
        tuple((P[1][j] - 2*ap*P[0][j]) // 2 for j in range(3)),
        tuple((P[2][j] - 2*bp*P[0][j]) // 2 for j in range(3)),
    )
    assert su.mat_mul(MATS_K2[rp], gr) == P
    assert gr[1][0] % 2 == 0 and gr[2][0] % 2 == 0
    return rp, gr

def build_or_load_G0dbl_p2():
    if os.path.exists(CACHE_G0DBL_P2):
        with open(CACHE_G0DBL_P2, "rb") as f:
            return pickle.load(f)

    # 7 tiny SL_3(Z) reps h such that col0(h^{-1}) mod 2 runs over P^2(F_2)!
    # Just take transposes/inverses of the 7 tiny mats from Gamma_0'(2)!
    base_7 = [
        ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
        ((0, 1, 0), (-1, 0, 0), (0, 0, 1)),
        ((0, 0, 1), (1, 0, 0), (0, 1, 0)),
        ((1, 1, 0), (0, 1, 0), (0, 0, 1)),
        ((1, 0, 1), (0, 1, 0), (0, 0, 1)),
        ((0, 1, 1), (-1, 0, 0), (0, 0, 1)),
        ((1, 1, 1), (0, 1, 0), (0, 0, 1)),
    ]
    # Inverse-transpose maps Gamma_0'(2) cosets to Gamma_0''(2) cosets!
    p2_reps = {}
    for h in base_7:
        ht = tuple(tuple(h[c][r] for c in range(3)) for r in range(3))
        hi = su.mat_inv_sl3(ht)  # h^{-T} in SL_3(Z)!
        c = coset_G0dbl(hi)
        p2_reps[c] = hi
    assert len(p2_reps) == 7

    t0 = time.time()
    print("Building UNIVERSAL Gamma_0''(2) transfer tau_0, tau_1, tau_2 (idx = 7, 4 cosets k_{a,b})...", flush=True)
    R = 4
    orbits_2 = {}; cell_to_orb2 = {}
    for k in [6, 5, 4, 3]:
        orbits_2[k] = []; rmap = {}
        for oi, (rep, stab) in enumerate(su.ORBITS[k]):
            vis = set()
            for cp in sorted(p2_reps.keys()):
                if cp in vis: continue
                h_c = p2_reps[cp]; h_inv = su.mat_inv_sl3(h_c)
                orb_c = {}
                for s in stab:
                    c2 = coset_G0dbl(su.mat_mul(h_c, s))
                    if c2 not in orb_c: orb_c[c2] = s
                vis.update(orb_c.keys())
                cell_rep, _ = su.act_cell(k, h_c, rep)
                stab_G = []
                for s in stab:
                    hs = su.mat_mul(h_c, s)
                    if coset_G0dbl(hs) == cp:
                        sg = su.mat_mul(hs, h_inv)
                        assert sg[1][0] % 2 == 0 and sg[2][0] % 2 == 0
                        _, sc = su.act_cell(k, sg, cell_rep)
                        stab_G.append((sg, sc))
                oidx = len(orbits_2[k]); orbits_2[k].append((oi, h_c, cell_rep, stab_G))
                for c2, st in orb_c.items(): rmap[(oi, c2)] = (oidx, st)
        cell_to_orb2[k] = rmap
    print(f"  Gamma_0''(2) orbit counts: C=({len(orbits_2[6])},{len(orbits_2[5])},{len(orbits_2[4])},{len(orbits_2[3])})", flush=True)

    def decomp2(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        cp = coset_G0dbl(g)
        oidx, s_stab = cell_to_orb2[k][(oi, cp)]
        _, h_orb, cell_orb, _ = orbits_2[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb)
        assert img == cell and gamma[1][0] % 2 == 0 and gamma[2][0] % 2 == 0
        return oidx, gamma, sgn

    def eval_tau2(k, chain, tau_k):
        out = [defaultdict(Fraction) for _ in range(R)]
        for c, coef in chain.items():
            if not coef: continue
            oidx, gamma, sgn = decomp2(k, c)
            for r in range(R):
                rp, gr = hecke_action_U2dbl(gamma, r)
                for tv, tc in tau_k[oidx][r].items():
                    if not tc: continue
                    iv, si = su.act_cell(k, gr, tv)
                    out[rp][iv] += coef * sgn * tc * si
        return [{kk: vv for kk, vv in d.items() if vv != 0} for d in out]

    tau_0 = []
    for oidx, (_, _, cell_orb, stab_G) in enumerate(orbits_2[6]):
        avg = [defaultdict(Fraction) for _ in range(R)]; m = len(stab_G)
        for s, _ in stab_G:
            for r in range(R):
                rp, sr = hecke_action_U2dbl(s, r)
                avg[rp][su.cone_of_g(sr)] += Fraction(1, m)
        tau_0.append([{kk: vv for kk, vv in d.items() if vv != 0} for d in avg])

    tau_1 = []
    for oidx, (_, _, cell_orb, stab_G) in enumerate(orbits_2[5]):
        t0_b = eval_tau2(6, su.partial_W1({cell_orb: Fraction(1)}), tau_0)
        raw_1 = [su.fill_0_cycle(t0_b[r]) for r in range(R)]
        avg = [defaultdict(Fraction) for _ in range(R)]; m = len(stab_G)
        for s, _ in stab_G:
            _, sc = su.act_cell(5, s, cell_orb)
            for r in range(R):
                rp, sr = hecke_action_U2dbl(s, r)
                for ek, ev in raw_1[r].items():
                    ei, se = su.act_cell(5, sr, ek)
                    avg[rp][ei] += Fraction(sc, m) * ev * se
        t1 = [{kk: vv for kk, vv in d.items() if vv != 0} for d in avg]
        for r in range(R): assert su.partial_W1(t1[r]) == t0_b[r]
        tau_1.append(t1)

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

    tau_2 = []
    for oidx, (_, _, cell_orb, stab_G) in enumerate(orbits_2[4]):
        t1_b = eval_tau2(5, su.partial_W2({cell_orb: Fraction(1)}), tau_1)
        raw_2 = [fill_dec(t1_b[r]) for r in range(R)]
        avg = [defaultdict(Fraction) for _ in range(R)]; m = len(stab_G)
        for s, _ in stab_G:
            _, sc = su.act_cell(4, s, cell_orb)
            for r in range(R):
                rp, sr = hecke_action_U2dbl(s, r)
                for fk, fv in raw_2[r].items():
                    fi, sf = su.act_cell(4, sr, fk)
                    avg[rp][fi] += Fraction(sc, m) * fv * sf
        t2 = [{kk: vv for kk, vv in d.items() if vv != 0} for d in avg]
        for r in range(R): assert su.partial_W2(t2[r]) == t1_b[r]
        tau_2.append(t2)

    pack = {"orbits_2": orbits_2, "cell_to_orb2": cell_to_orb2, "tau_0": tau_0, "tau_1": tau_1, "tau_2": tau_2}
    with open(CACHE_G0DBL_P2, "wb") as f: pickle.dump(pack, f)
    print(f"  >>> BUILT & CACHED UNIVERSAL Gamma_0''(2) tau_2 IN {time.time()-t0:.2f}s!! <<<", flush=True)
    return pack

def find_sl3_G0N_G0dbl2(rN, c2, N):
    """Find tiny h in SL_3(Z) with row_0(h) == u*rN mod N (chi_{-N}(u)=+1) AND col_0(h^{-1}) == c2 mod 2!"""
    # Start with a tiny h_N in SL_3(Z) having row_0(h_N) == rN mod N (chi=+1), and multiply on LEFT by a Gamma_0'(N) matrix fixing row_0 mod N
    # Wait: even simpler! Find h_2 in SL_3(Z) with col_0(h_2^{-1}) == c2 mod 2, and search small gamma in SL_3(Z) with gamma == I mod 2?
    # Better: pre-find 7 matrices in Gamma_0'(N) (chi=+1) for all 7 c2, then multiply by h_N!
    # Wait: if g_c in Gamma_0'(N) has coset_G0dbl(g_c) == c2, and h_N has row_0(h_N) == rN mod N,
    # then row_0(g_c * h_N) == row_0(h_N) == rN mod N (with chi(g_c) = +1!),
    # while coset_G0dbl(g_c * h_N) = col_0(h_N^{-1} * g_c^{-1}) = h_N^{-1} * c2!
    # So just choose g_c with coset_G0dbl(g_c) == h_N * c2 mod 2!! INSTANT AND TINY!!
    pass

def analyze_G0N_G0dbl2(pack, N):
    t0 = time.time(); P = 1000003
    orbits_2 = pack["orbits_2"]; cell_to_orb2 = pack["cell_to_orb2"]; tau_2_univ = pack["tau_2"]

    def decomp2(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = cell_to_orb2[k][(oi, coset_G0dbl(g))]
        _, h_orb, cell_orb, _ = orbits_2[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb)
        assert img == cell
        return oidx, gamma, sgn

    p2N = sorted({up2.canon_N_with_chi((a,b,c), N)[0] for a in range(N) for b in range(N) for c in range(N) if math.gcd(math.gcd(a,b), math.gcd(c,N))==1})
    p2_2 = sorted({canon_p((a,b,c), 2) for a in range(2) for b in range(2) for c in range(2) if (a,b,c)!=(0,0,0)})

    # Find 7 tiny matrices g_c in Gamma_0'(N) (with chi_{-N}(g_c)=+1) achieving all 7 coset_G0dbl values!
    # Generate small Gamma_0'(N) matrices via products of shears!
    gens_N = [
        ((1, 0, 0), (1, 1, 0), (0, 0, 1)), ((1, 0, 0), (0, 1, 0), (1, 0, 1)),
        ((1, N, 0), (0, 1, 0), (0, 0, 1)), ((1, 0, N), (0, 1, 0), (0, 0, 1)),
        ((1, 0, 0), (0, 1, 1), (0, 0, 1)), ((1, 0, 0), (0, 1, 0), (0, 1, 1)),
    ]
    g_by_c2 = {(1, 0, 0): ((1,0,0),(0,1,0),(0,0,1))}
    frontier = [((1,0,0),(0,1,0),(0,0,1))]
    while len(g_by_c2) < 7:
        nxt = []
        for g in frontier:
            for s in gens_N:
                for p_m in [su.mat_mul(g, s), su.mat_mul(s, g)]:
                    c = coset_G0dbl(p_m)
                    if c not in g_by_c2 and up2.chi_quad(p_m[0][0], N) == 1:
                        g_by_c2[c] = p_m; nxt.append(p_m)
        frontier = nxt
    assert len(g_by_c2) == 7

    # For each rN in p2N, find one tiny h_N with row_0(h_N) == rN mod N (chi=+1)
    h_N_map = {rN: up2.find_sl3_with_rows(rN, (1, 0, 0), N, 2) for rN in p2N}
    # Build coset_to_h for all (rN, c2)!
    cosets = [(rN, c2) for rN in p2N for c2 in p2_2]
    coset_to_h = {}
    for rN, c2 in cosets:
        hN = h_N_map[rN]
        # Want coset_G0dbl(g_c * hN) == c2 -> col0(hN^{-1} * g_c^{-1}) == c2 -> col0(g_c^{-1}) == hN * c2 mod 2!
        tgt = canon_p((hN[0][0]*c2[0]+hN[0][1]*c2[1]+hN[0][2]*c2[2],
                       hN[1][0]*c2[0]+hN[1][1]*c2[1]+hN[1][2]*c2[2],
                       hN[2][0]*c2[0]+hN[2][1]*c2[1]+hN[2][2]*c2[2]), 2)
        h = su.mat_mul(g_by_c2[tgt], hN)
        assert up2.canon_N_with_chi(h[0], N) == (rN, 1) and coset_G0dbl(h) == c2
        coset_to_h[(rN, c2)] = h

    def coset_of_g(g): return (up2.canon_N_with_chi(g[0], N)[0], coset_G0dbl(g))
    def chi_g(g): return up2.chi_quad(g[0][0], N)

    orbits_G = {}; cell_to_orbit = {}
    for k in [6, 5, 4, 3]:
        orbits_G[k] = []; rmap = {}
        for oi, (rep, stab) in enumerate(su.ORBITS[k]):
            vis = set()
            for c in cosets:
                if c in vis: continue
                h_c = coset_to_h[c]; h_inv = su.mat_inv_sl3(h_c)
                orb_c = {}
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
                        stab_G.append((sg, sc * chi_g(sg)))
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

    surv = {k: [oi for oi, (_, _, _, sg) in enumerate(orbits_G[k]) if all(st == 1 for _, st in sg)] for k in [6,5,4,3]}
    imap = {k: {oi: i for i, oi in enumerate(surv[k])} for k in [6,5,4,3]}
    n1, n2, n3 = len(surv[5]), len(surv[4]), len(surv[3])
    def fr_mod(fr): return (fr.numerator * pow(fr.denominator, -1, P)) % P

    D1 = np.zeros((n2, n1), dtype=np.int64)
    for row, oi_f in enumerate(surv[4]):
        for ek, ev in su.partial_W2({orbits_G[4][oi_f][2]: Fraction(1)}).items():
            oi_e, ge, se = decompG(5, ek)
            if oi_e in imap[5]: D1[row, imap[5][oi_e]] = (D1[row, imap[5][oi_e]] + fr_mod(ev)*se*chi_g(ge)) % P
    D2 = np.zeros((n3, n2), dtype=np.int64)
    for row, oi_t in enumerate(surv[3]):
        for fk, fv in su.partial_W3_single(orbits_G[3][oi_t][2]).items():
            oi_f, gf, sf = decompG(4, fk)
            if oi_f in imap[4]: D2[row, imap[4][oi_f]] = (D2[row, imap[4][oi_f]] + fr_mod(fv)*sf*chi_g(gf)) % P
    assert np.all((D2 @ D1) % P == 0)

    U_mat = np.zeros((n2, n2), dtype=np.int64)
    for row, oi_f in enumerate(surv[4]):
        oidx2, g2, sgn2 = decomp2(4, orbits_G[4][oi_f][2])
        for r in range(4):
            rp, gr = hecke_action_U2dbl(g2, r)
            for tv, tc in tau_2_univ[oidx2][r].items():
                if not tc: continue
                fk, sf = su.act_cell(4, gr, tv)
                oi_t, gt, st = decompG(4, fk)
                if oi_t in imap[4]:
                    U_mat[row, imap[4][oi_t]] = (U_mat[row, imap[4][oi_t]] + fr_mod(tc)*sgn2*sf*st*chi_g(gt)) % P

    g_tr_right = [g_by_c2[c2] for c2 in p2_2]
    Tr_mat = np.zeros((n2, n2), dtype=np.int64)
    for row, oi_f in enumerate(surv[4]):
        cell_orb = orbits_G[4][oi_f][2]
        for g in g_tr_right:
            cg, sc = su.act_cell(4, g, cell_orb)
            oi_t, gt, st = decompG(4, cg)
            if oi_t in imap[4]:
                Tr_mat[row, imap[4][oi_t]] = (Tr_mat[row, imap[4][oi_t]] + sc*st*chi_g(gt)*up2.chi_quad(g[0][0], N)) % P

    def nullspace_modP(M):
        m, n = M.shape; A = M.copy() % P; pivs = []; row = 0
        for col in range(n):
            pr = next((r for r in range(row, m) if A[r, col] != 0), -1)
            if pr == -1: continue
            if pr != row: A[[row, pr]] = A[[pr, row]]
            inv = pow(int(A[row, col]), -1, P); A[row] = (A[row]*inv) % P
            for r in range(m):
                if r != row and A[r, col] != 0: A[r] = (A[r] - A[r, col]*A[row]) % P
            pivs.append((row, col)); row += 1
        pcols = {c for _, c in pivs}; fcols = [c for c in range(n) if c not in pcols]
        vecs = []
        for fc in fcols:
            v = np.zeros(n, dtype=np.int64); v[fc] = 1
            for r, pc in pivs: v[pc] = (-A[r, fc]) % P
            vecs.append(v)
        return vecs

    ker_D2 = nullspace_modP(D2)
    pivs_B = []; B_cols = []; h2_reps = []
    def add_if(v):
        w = v.copy() % P
        for pr, pv in pivs_B:
            if w[pr] != 0: w = (w - w[pr]*pv) % P
        nz = next((r for r in range(n2) if w[r] != 0), -1)
        if nz != -1: pivs_B.append((nz, (w * pow(int(w[nz]), -1, P)) % P)); return True
        return False
    for col in range(n1):
        v = D1[:, col].copy() % P
        if add_if(v): B_cols.append(v)
    d_im = len(B_cols)
    for v in ker_D2:
        if add_if(v): B_cols.append(v); h2_reps.append(v)
    d_h2 = len(h2_reps); B_mat = np.column_stack(B_cols) % P
    def coords_in_B(w):
        m, k = B_mat.shape; Aug = np.column_stack([B_mat, w % P]); row = 0
        for col in range(k):
            pr = next(r for r in range(row, m) if Aug[r, col] != 0)
            if pr != row: Aug[[row, pr]] = Aug[[pr, row]]
            inv = pow(int(Aug[row, col]), -1, P); Aug[row] = (Aug[row]*inv) % P
            for r in range(m):
                if r != row and Aug[r, col] != 0: Aug[r] = (Aug[r] - Aug[r, col]*Aug[row]) % P
            row += 1
        assert np.all(Aug[k:, k] % P == 0)
        return Aug[:k, k] % P

    U_H2 = np.zeros((d_h2, d_h2), dtype=np.int64)
    Tr_H2 = np.zeros((d_h2, d_h2), dtype=np.int64)
    for j, v in enumerate(h2_reps):
        uv = (U_mat @ v) % P; tv = (Tr_mat @ v) % P
        assert np.all((D2 @ uv) % P == 0) and np.all((D2 @ tv) % P == 0)
        U_H2[:, j] = coords_in_B(uv)[d_im:]
        Tr_H2[:, j] = coords_in_B(tv)[d_im:]
    assert np.all(((Tr_H2 @ Tr_H2) - 7 * Tr_H2) % P == 0)
    ker_Tr = nullspace_modP(Tr_H2)
    lam = sp.Symbol('lam')
    M_U_sp = sp.Matrix([[int(U_H2[i, j]) for j in range(d_h2)] for i in range(d_h2)])
    cp = sp.Poly(M_U_sp.charpoly(lam).as_expr(), lam, modulus=P)
    print(f"\n================ Gamma_0'({N}) cap Gamma_0''(2), chi_{{-{N}}} [{time.time()-t0:.2f}s] ================")
    print(f"  dim H^2 = {d_h2}, rank(Tr_2'') = {d_h2 - len(ker_Tr)}, dim ker(Tr_2'') = {len(ker_Tr)}")
    print(f"  charpoly(U_2'') mod {P} = {sp.factor(cp.as_expr(), modulus=P)}")
    for ev in range(-8, 9):
        null_ev = nullspace_modP((U_H2 - ev * np.eye(d_h2, dtype=np.int64)) % P)
        if null_ev:
            inter = nullspace_modP(np.vstack([Tr_H2, (U_H2 - ev * np.eye(d_h2, dtype=np.int64)) % P]))
            print(f"    *** EIGENVALUE U_2'' = {ev:+3d}: mult in H^2 = {len(null_ev)}, mult in ker(Tr_2'') = {len(inter)} ***")

if __name__ == "__main__":
    pack = build_or_load_G0dbl_p2()
    analyze_G0N_G0dbl2(pack, 3)
    analyze_G0N_G0dbl2(pack, 7)
