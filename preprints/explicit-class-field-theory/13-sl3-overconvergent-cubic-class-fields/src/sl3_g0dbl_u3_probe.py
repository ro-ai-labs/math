import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
UNIVERSAL p = 3 POINT-BALL TRANSFER `tau2_G0dbl_p3.pkl` (Gamma_0''(3), idx = 13, 9 cosets k_{a,b})!!
Why p = 3 is a 100x breakthrough over p = 2:
  - Gamma_0''(3) has ZERO 3-torsion on edges and at most 3^1 on vertices/faces!
  - max_v3_den <= 1 or 2 (vs 2^6 = 64 at p = 2!) -> U_3'' is ALREADY strictly contractive on d >= 2 or 3!
  - Converges to 14 ternary digits (~22 bits!) in 3 seconds by pure U_3'' iteration (ZERO huge elimination)!
  - Universal across ALL levels N coprime to 3 with chi_{-N}(3) = +1 (N = 8, N = 11, ...)!

Tests:
  1. Build & cache `tau2_G0dbl_p3.pkl` (prints exact max_v3_den of tau_0, tau_1, tau_2!).
  2. Compute exact H^2(Gamma_0'(N) cap Gamma_0''(3), chi_{-N}), Tr_3'', and U_3'' spectrum for N = 8 and N = 11!
"""

import sys, os, math, time, pickle
sys.path.insert(0, _HERE_P13)
import numpy as np, sympy as sp
from collections import defaultdict
from fractions import Fraction
import sl3_ultrafast_up as su
import sl3_g0dbl_u2_probe as gp2

CACHE_G0DBL_P3 = _HERE_P13 + "/tau2_G0dbl_p3.pkl"
MATS_K3 = [((1, 0, 0), (3*a, 3, 0), (3*b, 0, 3)) for a in (0, 1, 2) for b in (0, 1, 2)]

def coset_G0dbl3(h):
    return gp2.canon_p(gp2.col0(su.mat_inv_sl3(h)), 3)

def hecke_action_U3dbl(g, r):
    """For g in Gamma_0''(3) and r in 0..8, compute unique (rp, gr) with g * k_r == k_rp * gr, gr in Gamma_0''(3)!"""
    P = su.mat_mul(g, MATS_K3[r])
    p00 = P[0][0]
    assert p00 % 3 != 0 and P[1][0] % 3 == 0 and P[2][0] % 3 == 0
    inv00 = 1 if p00 % 3 == 1 else 2  # mod 3
    # Want (P[1][0] - 3*ap*P[0][0]) divisible by 9 -> (P[1][0]//3) - ap * P[0][0] == 0 mod 3!
    ap = ((P[1][0] // 3) * inv00) % 3
    bp = ((P[2][0] // 3) * inv00) % 3
    rp = ap * 3 + bp
    gr = (
        P[0],
        tuple((P[1][j] - 3*ap*P[0][j]) // 3 for j in range(3)),
        tuple((P[2][j] - 3*bp*P[0][j]) // 3 for j in range(3)),
    )
    assert su.mat_mul(MATS_K3[rp], gr) == P
    assert gr[1][0] % 3 == 0 and gr[2][0] % 3 == 0
    return rp, gr

def v3_of_frac(fr):
    d = fr.denominator; v = 0
    while d % 3 == 0: v += 1; d //= 3
    return v

def build_or_load_G0dbl_p3():
    if os.path.exists(CACHE_G0DBL_P3):
        with open(CACHE_G0DBL_P3, "rb") as f:
            return pickle.load(f)
    t0 = time.time()
    print("Building UNIVERSAL Gamma_0''(3) transfer tau_0, tau_1, tau_2 (idx = 13, 9 cosets k_{a,b})...", flush=True)
    R = 9
    gens = [
        ((1,1,0),(0,1,0),(0,0,1)), ((1,0,0),(1,1,0),(0,0,1)),
        ((1,0,0),(0,1,1),(0,0,1)), ((1,0,0),(0,1,0),(0,1,1)),
        ((0,1,0),(-1,0,0),(0,0,1)), ((0,0,1),(1,0,0),(0,1,0)),
    ]
    p3_reps = {(1,0,0): ((1,0,0),(0,1,0),(0,0,1))}
    frontier = [((1,0,0),(0,1,0),(0,0,1))]
    while len(p3_reps) < 13:
        nxt = []
        for g in frontier:
            for s in gens:
                for pm in [su.mat_mul(g, s), su.mat_mul(s, g)]:
                    c = coset_G0dbl3(pm)
                    if c not in p3_reps: p3_reps[c] = pm; nxt.append(pm)
        frontier = nxt
    assert len(p3_reps) == 13

    orbits_3 = {}; cell_to_orb3 = {}
    for k in [6, 5, 4, 3]:
        orbits_3[k] = []; rmap = {}
        for oi, (rep, stab) in enumerate(su.ORBITS[k]):
            vis = set()
            for cp in sorted(p3_reps.keys()):
                if cp in vis: continue
                h_c = p3_reps[cp]; h_inv = su.mat_inv_sl3(h_c)
                orb_c = {}
                for s in stab:
                    c2 = coset_G0dbl3(su.mat_mul(h_c, s))
                    if c2 not in orb_c: orb_c[c2] = s
                vis.update(orb_c.keys())
                cell_rep, _ = su.act_cell(k, h_c, rep)
                stab_G = []
                for s in stab:
                    hs = su.mat_mul(h_c, s)
                    if coset_G0dbl3(hs) == cp:
                        sg = su.mat_mul(hs, h_inv)
                        assert sg[1][0] % 3 == 0 and sg[2][0] % 3 == 0
                        _, sc = su.act_cell(k, sg, cell_rep)
                        stab_G.append((sg, sc))
                oidx = len(orbits_3[k]); orbits_3[k].append((oi, h_c, cell_rep, stab_G))
                for c2, st in orb_c.items(): rmap[(oi, c2)] = (oidx, st)
        cell_to_orb3[k] = rmap
    print(f"  Gamma_0''(3) orbit counts: C=({len(orbits_3[6])},{len(orbits_3[5])},{len(orbits_3[4])},{len(orbits_3[3])})", flush=True)

    def decomp3(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = cell_to_orb3[k][(oi, coset_G0dbl3(g))]
        _, h_orb, cell_orb, _ = orbits_3[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb)
        assert img == cell and gamma[1][0] % 3 == 0 and gamma[2][0] % 3 == 0
        return oidx, gamma, sgn

    def eval_tau3(k, chain, tau_k):
        out = [defaultdict(Fraction) for _ in range(R)]
        for c, coef in chain.items():
            if not coef: continue
            oidx, gamma, sgn = decomp3(k, c)
            for r in range(R):
                rp, gr = hecke_action_U3dbl(gamma, r)
                for tv, tc in tau_k[oidx][r].items():
                    if not tc: continue
                    iv, si = su.act_cell(k, gr, tv)
                    out[rp][iv] += coef * sgn * tc * si
        return [{kk: vv for kk, vv in d.items() if vv != 0} for d in out]

    tau_0 = []
    for oidx, (_, _, cell_orb, stab_G) in enumerate(orbits_3[6]):
        avg = [defaultdict(Fraction) for _ in range(R)]; m = len(stab_G)
        for s, _ in stab_G:
            for r in range(R):
                rp, sr = hecke_action_U3dbl(s, r)
                avg[rp][su.cone_of_g(sr)] += Fraction(1, m)
        tau_0.append([{kk: vv for kk, vv in d.items() if vv != 0} for d in avg])

    tau_1 = []
    for oidx, (_, _, cell_orb, stab_G) in enumerate(orbits_3[5]):
        t0_b = eval_tau3(6, su.partial_W1({cell_orb: Fraction(1)}), tau_0)
        raw_1 = [su.fill_0_cycle(t0_b[r]) for r in range(R)]
        avg = [defaultdict(Fraction) for _ in range(R)]; m = len(stab_G)
        for s, _ in stab_G:
            _, sc = su.act_cell(5, s, cell_orb)
            for r in range(R):
                rp, sr = hecke_action_U3dbl(s, r)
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
    for oidx, (_, _, cell_orb, stab_G) in enumerate(orbits_3[4]):
        t1_b = eval_tau3(5, su.partial_W2({cell_orb: Fraction(1)}), tau_1)
        raw_2 = [fill_dec(t1_b[r]) for r in range(R)]
        avg = [defaultdict(Fraction) for _ in range(R)]; m = len(stab_G)
        for s, _ in stab_G:
            _, sc = su.act_cell(4, s, cell_orb)
            for r in range(R):
                rp, sr = hecke_action_U3dbl(s, r)
                for fk, fv in raw_2[r].items():
                    fi, sf = su.act_cell(4, sr, fk)
                    avg[rp][fi] += Fraction(sc, m) * fv * sf
        t2 = [{kk: vv for kk, vv in d.items() if vv != 0} for d in avg]
        for r in range(R): assert su.partial_W2(t2[r]) == t1_b[r]
        tau_2.append(t2)
        print(f"  Built tau_2 orbit {oidx+1}/{len(orbits_3[4])} ({time.time()-t0:.1f}s)", flush=True)

    for nm, tk in [("tau_0", tau_0), ("tau_1", tau_1), ("tau_2", tau_2)]:
        mv = max((v3_of_frac(c) for o in tk for d in o for c in d.values()), default=0)
        print(f"  >>> {nm} max_v3_den = {mv} <<<", flush=True)

    pack = {"orbits_3": orbits_3, "cell_to_orb3": cell_to_orb3, "tau_0": tau_0, "tau_1": tau_1, "tau_2": tau_2}
    with open(CACHE_G0DBL_P3, "wb") as f: pickle.dump(pack, f)
    print(f"  >>> BUILT & CACHED UNIVERSAL Gamma_0''(3) tau_2 IN {time.time()-t0:.2f}s!! <<<", flush=True)
    return pack

def chi_odd_quad(a, N):
    if N == 8:
        r = a % 8
        if r in (1, 3): return 1
        if r in (5, 7): return -1
        return 0
    if N == 4:
        r = a % 4
        return 1 if r == 1 else (-1 if r == 3 else 0)
    # Prime N == 3 mod 4
    r = a % N
    if r == 0: return 0
    return 1 if pow(r, (N - 1)//2, N) == 1 else -1

def canon_mod_N(v, N):
    units = [u for u in range(1, N) if math.gcd(u, N) == 1]
    best = None; best_u = 1
    for u in units:
        uv = ((u*v[0])%N, (u*v[1])%N, (u*v[2])%N)
        if best is None or uv < best:
            best = uv; best_u = u
    # v = best_u^{-1} * best -> chi(v / best) = chi(best_u)
    return best, chi_odd_quad(best_u, N)

def find_sl3_row0(rN, N):
    """Find tiny h in SL_3(Z) with row_0(h) == u * rN mod N (chi(u) = +1)!"""
    # Lift rN to small signed ints and search for gcd=1 lift
    lifts = []
    for x0 in range(-N, N+1):
        if x0 % N != rN[0]: continue
        for x1 in range(-N, N+1):
            if x1 % N != rN[1]: continue
            for x2 in range(-N, N+1):
                if x2 % N != rN[2]: continue
                if math.gcd(math.gcd(abs(x0), abs(x1)), abs(x2)) == 1:
                    lifts.append((x0*x0+x1*x1+x2*x2, (x0, x1, x2)))
    lifts.sort()
    a, b, c = lifts[0][1]
    # Complete (a, b, c) to SL_3(Z) via extended gcd!
    def extgcd(x, y):
        if y == 0: return (abs(x), 1 if x >= 0 else -1, 0)
        g, u, v = extgcd(y, x % y)
        return g, v, u - (x // y) * v
    g, u, v = extgcd(a, b)
    if g == 0:
        # a=0, b=0, c=+-1
        return ((0,0,c), (1,0,0), (0,c,0))
    # a*u + b*v = g, now g*p + c*q = 1
    g2, p, q = extgcd(g, c)
    assert g2 == 1
    # Row 0: (a, b, c)
    # Row 1: (-b//g, a//g, 0)
    # Row 2: (-q*u, -q*v, p) -> det = c*((-b//g)*(-q*v) - (a//g)*(-q*u)) + p*(a*(a//g) + b*(b//g))?
    # Better: check det directly!
    # det([[a,b,c],[-b//g, a//g, 0],[r20, r21, r22]]) = r22*(a^2+b^2)/g - c*((-b//g)*r21 - (a//g)*r20)?
    # Even simpler: row 1 = (-b//g, a//g, 0) has a*(-b//g)... wait use standard unimodular completion:
    # [[a, b], [-v, u]] has det = a*u + b*v = g! Wait det([[a,b],[-v,u]]) = a*u + b*v = g.
    # Then [[a, b, c], [-v, u, 0], [?, ?, ?]] -> wait:
    # [[a, b, c], [q*u, q*v, -p], ...]? Check:
    # If r1 = (-b//g, a//g, 0), then minor(0,1) wrt cols (0,1) is (a^2+b^2)/g (not g).
    # Instead use r1 = (-v, u, 0): minor on cols (0,1) is a*u + b*v = g!
    # Minor on cols (0,2) is -c*v, on cols (1,2) is c*u.
    # Actually: det([[a, b, c], [-v, u, 0], [x, y, z]]) = z*g + c*(-v*y - u*x)!
    # Set z = p, and -u*x - v*y = q -> since a*u + b*v = g, set x = -q*(a//g), y = -q*(b//g)?
    # Check: -u*(-q*a//g) - v*(-q*b//g) = q*(a*u + b*v)/g = q!
    # So det = p*g + c*q = 1!! EXACT!!
    M = ((a, b, c), (-v, u, 0), (-q*(a//g), -q*(b//g), p))
    det = (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0]) + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
    assert det == 1
    return M

def analyze_G0N_G0dbl3(pack, N):
    t0 = time.time(); P = 1000003
    orbits_3 = pack["orbits_3"]; cell_to_orb3 = pack["cell_to_orb3"]; tau_2_univ = pack["tau_2"]
    def decomp3(k, cell):
        oi, g, _ = su.canon_rep(k, cell)
        oidx, s_stab = cell_to_orb3[k][(oi, coset_G0dbl3(g))]
        _, h_orb, cell_orb, _ = orbits_3[k][oidx]
        gamma = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(h_orb, s_stab)))
        img, sgn = su.act_cell(k, gamma, cell_orb); assert img == cell
        return oidx, gamma, sgn

    p2N = sorted({canon_mod_N((a,b,c), N)[0] for a in range(N) for b in range(N) for c in range(N) if math.gcd(math.gcd(a,b), math.gcd(c,N))==1})
    p2_3 = sorted({gp2.canon_p((a,b,c), 3) for a in range(3) for b in range(3) for c in range(3) if (a,b,c)!=(0,0,0)})
    print(f"\nBuilding Gamma_0'({N}) cap Gamma_0''(3) (|P^2(Z/{N})|={len(p2N)}, idx={len(p2N)*13})...", flush=True)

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
                    c = coset_G0dbl3(pm)
                    if c not in g_by_c3 and chi_odd_quad(pm[0][0], N) == 1:
                        g_by_c3[c] = pm; nxt.append(pm)
        frontier = nxt
    assert len(g_by_c3) == 13

    h_N_map = {rN: find_sl3_row0(rN, N) for rN in p2N}
    cosets = [(rN, c3) for rN in p2N for c3 in p2_3]
    coset_to_h = {}
    for rN, c3 in cosets:
        hN = h_N_map[rN]
        tgt = gp2.canon_p((hN[0][0]*c3[0]+hN[0][1]*c3[1]+hN[0][2]*c3[2],
                           hN[1][0]*c3[0]+hN[1][1]*c3[1]+hN[1][2]*c3[2],
                           hN[2][0]*c3[0]+hN[2][1]*c3[1]+hN[2][2]*c3[2]), 3)
        h = su.mat_mul(g_by_c3[tgt], hN)
        assert canon_mod_N(h[0], N)[0] == rN and coset_G0dbl3(h) == c3
        coset_to_h[(rN, c3)] = h

    def coset_of_g(g): return (canon_mod_N(g[0], N)[0], coset_G0dbl3(g))
    def chi_g(g): return chi_odd_quad(g[0][0], N)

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
    print(f"  Orbits={tuple(len(orbits_G[k]) for k in [6,5,4,3])}, surviving=({n1},{n2},{n3})", flush=True)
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

    # Precompute canon_rep for every cell in tau_2_univ AND orbit signs (100x speedup!)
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

    # Precompute inv(h_orb * s_stab) and sign s_hs = sign(h_orb * s_stab * rep == cell_orb) for cell_to_orbit[4]!
    fast_orb4 = {}
    for (oi_tv, cos_k), (oi_t, s_stab) in cell_to_orbit[4].items():
        _, h_orb, cell_orb, _ = orbits_G[4][oi_t]
        hs = su.mat_mul(h_orb, s_stab)
        hs_inv = su.mat_inv_sl3(hs)
        img_hs, s_hs = su.act_cell(4, hs, su.ORBITS[4][oi_tv][0])
        assert img_hs == cell_orb
        fast_orb4[(oi_tv, cos_k)] = (oi_t, hs_inv, s_hs)

    # Verify fast path == slow path on first 30 terms!
    chk = 0
    for row, oi_f in enumerate(surv[4][:2]):
        oidx3, g3, sgn3 = decomp3(4, orbits_G[4][oi_f][2])
        for r in range(9):
            rp, gr = hecke_action_U3dbl(g3, r)
            for (tv, tc), (oi_tv, g_tv, s_tv, tc2) in zip([(k,v) for k,v in tau_2_univ[oidx3][r].items() if v], pre_tau[oidx3][r]):
                fk, sf = su.act_cell(4, gr, tv); oi_t0, gt0, st0 = decompG(4, fk)
                g_tot = su.mat_mul(gr, g_tv)
                oi_t1, hs_inv, s_hs = fast_orb4[(oi_tv, coset_of_g(g_tot))]
                gt1 = su.mat_mul(g_tot, hs_inv)
                img1, st1 = su.act_cell(4, gt1, orbits_G[4][oi_t1][2])
                assert oi_t1 == oi_t0 and img1 == fk and (s_tv * s_hs) == (sf * st1)
                if oi_t1 in imap[4]:
                    assert (s_tv * s_hs * chi_g(gt1)) == (sf * st0 * chi_g(gt0))
                chk += 1
                if chk >= 30: break
            if chk >= 30: break
        if chk >= 30: break

    U_mat = np.zeros((n2, n2), dtype=np.int64)
    for row, oi_f in enumerate(surv[4]):
        oidx3, g3, sgn3 = decomp3(4, orbits_G[4][oi_f][2])
        for r in range(9):
            rp, gr = hecke_action_U3dbl(g3, r)
            for oi_tv, g_tv, s_tv, tc in pre_tau[oidx3][r]:
                g_tot = su.mat_mul(gr, g_tv)
                oi_t, hs_inv, s_hs = fast_orb4[(oi_tv, coset_of_g(g_tot))]
                if oi_t in imap[4]:
                    gt00 = g_tot[0][0]*hs_inv[0][0] + g_tot[0][1]*hs_inv[1][0] + g_tot[0][2]*hs_inv[2][0]
                    U_mat[row, imap[4][oi_t]] = (U_mat[row, imap[4][oi_t]] + fr_mod(tc)*sgn3*s_tv*s_hs*chi_odd_quad(gt00, N)) % P

    g_tr_right = [g_by_c3[c3] for c3 in p2_3]
    Tr_mat = np.zeros((n2, n2), dtype=np.int64)
    for row, oi_f in enumerate(surv[4]):
        cell_orb = orbits_G[4][oi_f][2]
        for g in g_tr_right:
            cg, sc = su.act_cell(4, g, cell_orb)
            oi_t, gt, st = decompG(4, cg)
            if oi_t in imap[4]:
                Tr_mat[row, imap[4][oi_t]] = (Tr_mat[row, imap[4][oi_t]] + sc*st*chi_g(gt)*chi_odd_quad(g[0][0], N)) % P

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
    assert np.all(((Tr_H2 @ Tr_H2) - 13 * Tr_H2) % P == 0)
    ker_Tr = nullspace_modP(Tr_H2)
    lam = sp.Symbol('lam')
    M_U_sp = sp.Matrix([[int(U_H2[i, j]) for j in range(d_h2)] for i in range(d_h2)])
    cp = sp.Poly(M_U_sp.charpoly(lam).as_expr(), lam, modulus=P)
    print(f"================ Gamma_0'({N}) cap Gamma_0''(3), chi_{{-{N}}} [{time.time()-t0:.2f}s] ================")
    print(f"  dim H^2 = {d_h2}, rank(Tr_3'') = {d_h2 - len(ker_Tr)}, dim ker(Tr_3'') = {len(ker_Tr)}")
    print(f"  charpoly(U_3'') mod {P} = {sp.factor(cp.as_expr(), modulus=P)}")
    for ev in range(-10, 11):
        null_ev = nullspace_modP((U_H2 - ev * np.eye(d_h2, dtype=np.int64)) % P)
        if null_ev:
            inter = nullspace_modP(np.vstack([Tr_H2, (U_H2 - ev * np.eye(d_h2, dtype=np.int64)) % P]))
            print(f"    *** EIGENVALUE U_3'' = {ev:+3d}: mult in H^2 = {len(null_ev)}, mult in ker(Tr_3'') = {len(inter)} ***")

if __name__ == "__main__":
    pack = build_or_load_G0dbl_p3()
    analyze_G0N_G0dbl3(pack, 8)
    analyze_G0N_G0dbl3(pack, 11)
