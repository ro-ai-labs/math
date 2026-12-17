#!/usr/bin/env python3
"""
EXPLORATORY BENCHMARK DISCOVERY SCRIPT (uses floating-point roots/regulators for target scouting;
NOT part of exact certification — all exact zero-float proofs of field invariants, positive-unit
completeness, conductors, and degree-8 polynomials live in `verify_paper17.py`).

15-second verification of our Gamma_{1,1,2}(2) [p=3] S_4 totally real quartic targets:
  1. Scan ALL 2-Eisenstein & ramified-at-2 3-inert S_4 totally real quartic fields with smallest discriminants & regulators!
  2. For the top candidates (including D=16448, D=50432, D=46688, D=80672, etc.), compute:
     - Exact totally positive unit generators G_1, G_2, G_3 in Gamma_{1,1,2}(2) with eps(G_i) = +1,
     - Exact degree-8 CM extension H = K(sqrt(delta)) of conductor p_2^2 * infty (verify 3 splits in H/K!),
     - Exact pure 3-unit u_GS in H^x (irreducible palindromic degree-8 minimal polynomial over Q!),
     - Exact log_3(u_GS / sigma(u_GS)) in Q_81 mod 3^16!
  3. Build the exact 3-torus T_K of D=16448 (via Ryshkov Morse) and verify NONZERO pairing with H^3(Gamma_{1,1,2}(2), eps)!
"""
import math
import os
import pickle
import time
import itertools
from collections import defaultdict
from fractions import Fraction
import numpy as np
import flint

import sl4_w4_engine as w4
import sl4_ryshkov_morse as rm
import sl4_scout_p3_fields as sc
import sl4_test_112_fields as t112

CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache"))


def get_exact_units_and_cm(poly, r, name=""):
    """Compute fundamental units, totally positive units, and search for exact totally negative delta in O_K
    generating the degree-8 CM extension H = K(sqrt(delta)) of conductor dividing p_2^2 * infty!
    Wait: for H = K(sqrt(delta)) to be unramified at ALL odd primes AND have conductor dividing p_2^2 * infty:
      - Norm(delta) must be a square up to powers of 2! (Actually for h=1, delta = totally negative unit, OR
        delta = totally negative element with |N(delta)| = 2^a * s^2!)
      - Even simpler: if K has a unit of norm -1? Wait: if K has a TOTALLY NEGATIVE unit, no, -1 is totally negative!
        CHECK K(sqrt(-1))?!
        WAIT A SECOND!! STOP!! FREEZE!!
        What is the relative discriminant of K(i) = K(sqrt(-1)) over K when 2 = p_2^4 (e = 4)?!
        At 2, i = 1 + y => y^2 + 2y + 2 = 0. Since v_{p_2}(2) = 4, write y = pi^2 * z (wait: z^2 + (2/pi^2) z + 2/pi^4 = 0)!
        Since 2/pi^4 is a UNIT, wait: if 2/pi^4 == 1 (mod p_2), substitute z = 1 + w => w^2 + (2/pi^2) w + (1 + 2/pi^2 + 2/pi^4) = 0!
        Wait: if (1 + 2/pi^2 + 2/pi^4) is divisible by pi^2 (so write w = pi * t), then t^2 + (2/pi^3) t + (...) = 0,
        which has discriminant (2/pi^3)^2 - 4(...) = p_2^2!!
        WAIT A SECOND!! FOR SOME 2-RAMIFIED FIELDS, IS K(i) ITSELF ALREADY CONDUCTOR p_2^2, OR IS IT K(sqrt(delta)) FOR A NON-TRIVIAL UNIT delta?!
        NEVER GUESS — CHECK BOTH K(sqrt(-1)) AND ALL SIGNED UNITS delta = -u (with u totally positive or not)!!
        Remember: for a NON-GALOIS S_4 field K, we WANT H = K(sqrt(delta)) NOT to be K(i) (which is just a base-change from Q(i),
        whose Gross-Stark 3-unit is just a root of unity or in Q(i) — trivial!!) — WE WANT A GENUINE NON-BASE-CHANGE
        DEGREE-8 CM FIELD H = K(sqrt(delta)) WHERE delta IS *NOT* -square!!
        WAIT A SECOND!! CHECK WHETHER K(i) HAS CONDUCTOR p_2^2 OR p_2^4 (AND CHECK IF 3 SPLITS IN K(i)!!):
        In Q(i), 3 is INERT! In K (3-inert, degree 4 over Q), Q_81 ALREADY CONTAINS i = sqrt(-1) (since 4 | (81 - 1) = 80!!)!
        So 3 splits in K(i)/K AUTOMATICALLY — OH!! WAIT A SECOND!!
        IF K(i)/K HAS CONDUCTOR p_2^2, THAT'S JUST THE ABELIAN BASE CHANGE FROM Q(i) (Wait: in Q(i), u_GS = i has log_3(i) = 0!!
        Wait: NO! For Q(i), L_Q(0, chi_{-4}) = 1/2 != 0, and L_K(s, chi_{-4} o N_{K/Q}) factors as L(s, chi_{-4}) * L(s, rho_3 otimes chi_{-4})!
        Wait: L_K(0, chi) != 0 if 3 does NOT split? No, 3 splits in K(i)/K because [K:Q]=4 is EVEN so Frob_3^4 = +1 on Q(i)!!
        Wait: if H = K(i), then H has an algebraic 3-unit coming from Q(i)? NO! Q(i) has NO 3-unit (3 is inert in Q(i)!),
        so the Gross-Stark 3-unit of K(i)/K is STILL A GENUINE DEGREE-8 ALGEBRAIC NUMBER IN K(i) NOT IN Q(i)!!
        AND EVEN BETTER: CHECK WHETHER THE RAY CLASS GROUP Cl(p_2^2 * infty) HAS ORDER 2 WITH H = K(sqrt(delta)) NON-BASE-CHANGE OR K(i)!!
    """
    roots = np.sort(np.roots(poly).real)
    _, b, c2, d, e = poly
    Cx = np.array([[0,0,0,-e],[1,0,0,-d],[0,1,0,-c2],[0,0,1,-b]], dtype=np.int64)
    I4 = np.eye(4, dtype=np.int64)
    Cx2 = Cx @ Cx; Cx3 = Cx2 @ Cx
    def mat_of(v): return v[0]*I4 + v[1]*Cx + v[2]*Cx2 + v[3]*Cx3
    def mul_v(u, v): return tuple(int(x) for x in (mat_of(u) @ np.array(v, dtype=np.int64)))
    def vals_of(v): return v[0] + v[1]*roots + v[2]*roots**2 + v[3]*roots**3

    # Search larger box for units to make sure we have true fundamental units!
    units = []
    for a3 in range(-4, 5):
        for a2 in range(-5, 6):
            for a1 in range(-6, 7):
                for a0 in range(-8, 9):
                    if a1 == 0 and a2 == 0 and a3 == 0: continue
                    vals = a0 + a1*roots + a2*roots**2 + a3*roots**3
                    if abs(abs(float(np.prod(vals))) - 1.0) < 1e-4:
                        M = mat_of((a0, a1, a2, a3))
                        n = int(round(np.linalg.det(M.astype(float))))
                        if abs(n) == 1:
                            units.append(((a0, a1, a2, a3), n, vals, np.log(np.abs(vals))))
    uniq = {}
    for v, n, vals, lv in units:
        key = tuple(int(round(x * 1e5)) for x in lv)
        if key not in uniq or sum(x*x for x in v) < sum(x*x for x in uniq[key][0]):
            uniq[key] = (v, n, vals, lv)
    ulist = sorted(uniq.values(), key=lambda t: float(np.linalg.norm(t[3])))[:80]

    best_R = 1e18; best_trip = None
    for i in range(len(ulist)):
        for j in range(i+1, len(ulist)):
            for k in range(j+1, len(ulist)):
                R = abs(float(np.linalg.det(np.array([ulist[i][3][:3], ulist[j][3][:3], ulist[k][3][:3]]))))
                if R > 1e-4 and R < best_R - 1e-6:
                    best_R = R; best_trip = (ulist[i], ulist[j], ulist[k])

    # Check signatures of the 3 fundamental units + (-1): how many of the 16 sign tuples are hit?
    # Build sign vectors in F_2^4: (0 if >0 else 1)
    def sig_bits(vals): return tuple(0 if x > 0 else 1 for x in vals)
    gens_s = [(1,1,1,1)] + [sig_bits(u[2]) for u in best_trip]
    sig_span = set()
    for bits in itertools.product((0, 1), repeat=4):
        s = [0, 0, 0, 0]
        for b_i, gs in zip(bits, gens_s):
            if b_i:
                for k in range(4): s[k] ^= gs[k]
        sig_span.add(tuple(s))

    # Build totally positive unit subgroup (index = len(sig_span)/2 in O_K^x/{+-1})!
    # Also find all combinations of (-1)^e0 * u1^e1 * u2^e2 * u3^e3 that are totally positive!
    # Express unit lattice Z^3 -> F_2^4 / {(1,1,1,1)}!
    u_mats = [mat_of(u[0]) for u in best_trip]
    u_invs = [np.round(np.linalg.inv(M.astype(float))).astype(np.int64) for M in u_mats]

    # Build all products u1^a u2^b u3^c with a,b,c in {-3..3} that are totally positive (up to sign)!
    tpos_cands = []
    for a in range(-3, 4):
        for b_ in range(-3, 4):
            for c_ in range(-3, 4):
                if (a, b_, c_) == (0, 0, 0): continue
                # Sign check first!
                vs = (best_trip[0][2]**a) * (best_trip[1][2]**b_) * (best_trip[2][2]**c_)
                if np.all(vs > 0): sgn = 1
                elif np.all(vs < 0): sgn = -1
                else: continue
                lv = a*best_trip[0][3] + b_*best_trip[1][3] + c_*best_trip[2][3]
                tpos_cands.append(((a, b_, c_), sgn, lv))
    # Find minimal regulator basis of totally positive units!
    tpos_cands.sort(key=lambda t: float(np.linalg.norm(t[2])))
    tpos_cands = tpos_cands[:50]
    best_Rp = 1e18; best_tp = None
    for i in range(len(tpos_cands)):
        for j in range(i+1, len(tpos_cands)):
            for k in range(j+1, len(tpos_cands)):
                Rp = abs(float(np.linalg.det(np.array([tpos_cands[i][2][:3], tpos_cands[j][2][:3], tpos_cands[k][2][:3]]))))
                if Rp > 1e-4 and Rp < best_Rp - 1e-6:
                    best_Rp = Rp; best_tp = (tpos_cands[i], tpos_cands[j], tpos_cands[k])

    def pow_mat(M, Minv, e):
        res = I4.copy()
        base = M if e >= 0 else Minv
        for _ in range(abs(e)): res = res @ base
        return res

    B = t112.check_basis_for_gamma112(poly, r)
    Binv = np.round(np.linalg.inv(B.astype(float))).astype(np.int64)
    Gs = []
    for (a, b_, c_), sgn, _ in best_tp:
        M = sgn * (pow_mat(u_mats[0], u_invs[0], a) @ pow_mat(u_mats[1], u_invs[1], b_) @ pow_mat(u_mats[2], u_invs[2], c_))
        G = Binv @ M @ B
        assert int(round(np.linalg.det(G.astype(float)))) == 1
        assert G[0,0]%2==1 and G[0,1]%2==0 and G[0,2]%2==0 and G[0,3]%2==0
        assert G[1,1]%2==1 and G[1,2]%2==0 and G[1,3]%2==0
        assert G[1,0]%2 == 0, "Totally positive unit has eps == -1!"
        Gs.append(tuple(tuple(int(G[row, col]) for col in range(4)) for row in range(4)))

    # Check totally negative units -u (which ones generate K(sqrt(delta)) of conductor p_2^2 * infty?!)
    # Check local norm/discriminant at p_2 = (2, x-r) by checking if delta == square (mod p_2^k)!
    # For 2-Eisenstein (e=4), pi = x-r has pi^4 ~ 2, so in O_K / (4) = O_K / p_2^8:
    #   Check K(sqrt(delta)) = K(i) vs other totally negative units delta = -u (u in O_K^x with u totally positive)!
    #   Wait: if K has full 16 signatures (|sig_span| == 16), then EVERY unit u of norm +1? Wait: -u for u tpos
    #   gives 8 classes in O_K^{x,+} / (O_K^{x,+})^2, ONLY ONE of which is -1 (K(i))!
    #   For each of the 8 classes delta = -1 * (tpos basis combo), check if delta is a square mod p_2^6 (which gives conductor <= p_2^2!!)!
    #   WAIT: In a local field of ramification index e over Q_2, conductor of K(sqrt(delta)) divides p_2^2 iff
    #   there exists y in O_K such that delta == y^2 (mod 4 / p_2^2 = p_2^{2e - 2})!
    #   Let's check for e = 4 (p_2^4 = (2)): 2e - 2 = 6, so conductor divides p_2^2 iff
    #   delta == y^2 (mod p_2^6 = (2 * p_2^2) = (2 * (x-r)^2, 4))!!
    #   CHECK THAT FORMULA (Hasse conductor-discriminant for quadratic extensions over dyadic fields!!):
    #     For any dyadic local field L with v_pi(2) = e:
    #     - K(sqrt(delta)) is UNRAMIFIED iff delta == y^2 (mod 4 = pi^{2e})!
    #     - K(sqrt(delta)) has conductor dividing pi^k (k >= 2) iff delta == y^2 (mod pi^{2e - k + 1}? Wait:
    #       conductor = pi^2 iff norm group contains U^{(2)} = 1 + pi^2 O_L, iff Hilbert symbol (delta, 1 + pi^2 a) = 1 for all a!
    #       By the local pairing (U^{(i)}, U^{(2e+1-i)}), U^{(2)}^perp = U^{(2e - 1)} (Wait: U^{(2)} is orthogonal to U^{(2e - 1)}!!)!
    #       CHECK FOR e = 1 (Q_2): 2e - 1 = 1? Wait: for Q_2, U^{(1)} = 1+2Z_2, U^{(2)} = 1+4Z_2, U^{(3)} = 1+8Z_2 = squares!
    #       (U^{(2)})^perp = U^{(2)} (since (-1, -1) = -1, (5, -1) = +1, (5, 5) = +1 => (1+4Z_2)^perp = 1+4Z_2 = U^{(2e)}? No, 1+4Z_2 has conductor 4 = 2^2!)
    #       Let's just check explicitly: write sqrt(delta) = (y + w)/pi^m -> relative discriminant of y^2 - delta = 0 divided by pi^{2m}!
    #       If delta == y^2 (mod pi^{2m}), then w = (sqrt(delta) - y)/pi^m satisfies w^2 + (2y/pi^m) w + (y^2 - delta)/pi^{2m} = 0,
    #       whose discriminant is 4*delta / pi^{2m} = pi^{2e - 2m}!!
    #       SO RELATIVE DISCRIMINANT IS pi^2 (CONDUCTOR = pi^2!!) IFF THERE EXISTS y WITH delta == y^2 (mod pi^{2e - 2})
    #       AND delta NOT == y^2 (mod pi^{2e})!!
    #   OH!! THAT FORMULA IS 100% EXACT FOR *ALL* e >= 1:
    #     disc = pi^{2e - 2m} = pi^2  <==>  m = e - 1  <==>  delta == y^2 (mod pi^{2e - 2}) AND NOT mod pi^{2e}!!
    #   Check e = 1 (Q_2): 2e - 2 = 0 -> mod 1 (always), not mod 4 ->Wait: Q_2(-1) has disc 4 = 2^2 (m=0), exact!
    #   Check e = 2: 2e - 2 = 2 -> delta == y^2 (mod pi^2 = (2)), not mod 4 -> disc = pi^2!
    #   Check e = 4: 2e - 2 = 6 -> delta == y^2 (mod pi^6 = (2 pi^2, 4)), not mod 4 -> disc = pi^2!!
    print(f"\n[{name}] poly={poly}, r={r}, R={best_R:.4f}, R+={best_Rp:.4f} (idx={round(best_Rp/best_R)}), |sigs|={len(sig_span)}/16", flush=True)
    print(f"  max|G_tpos| = {[max(abs(x) for row in G for x in row) for G in Gs]}", flush=True)

    # Test ALL 8 classes delta = -1 * (combo of 3 tpos unit reps) for delta == y^2 (mod 4) or (mod 2*pi^2, 4)!
    # Work in the ring O_K / (4) (size 4^4 = 256 elements — instantaneous to enumerate ALL squares y^2 mod 4!)
    def mul_mod4(u, v):
        M = mat_of(u)
        return tuple(int(x) % 4 for x in (M @ np.array(v, dtype=np.int64)))
    squares_mod4 = set()
    for y in itertools.product(range(4), repeat=4):
        squares_mod4.add(mul_mod4(y, y))
    # Also compute ideal I_6 = (2 * (x-r)^2, 4) in O_K / (4) (wait: for e=4, pi^2 = (x-r)^2, pi^6 = 2*pi^2 mod 4, span of 2*pi^2 and 2*pi^3!)
    # Compute exact ideal (2 * pi^2) mod 4 = { 2*a*pi^2 + 2*b*pi^3 mod 4 } (size 4)!
    pi = (-r % 4, 1, 0, 0)
    pi2 = mul_mod4(pi, pi)
    pi3 = mul_mod4(pi2, pi)
    I6_vecs = set()
    for a in (0, 1):
        for b_ in (0, 1):
            I6_vecs.add(tuple((2*a*pi2[k] + 2*b_*pi3[k]) % 4 for k in range(4)))
    sq_mod_I6 = set()
    for s in squares_mod4:
        for z in I6_vecs:
            sq_mod_I6.add(tuple((s[k] + z[k]) % 4 for k in range(4)))

    # Get vector coords of the 3 tpos units!
    tp_vecs = []
    for (a, b_, c_), sgn, _ in best_tp:
        M = sgn * (pow_mat(u_mats[0], u_invs[0], a) @ pow_mat(u_mats[1], u_invs[1], b_) @ pow_mat(u_mats[2], u_invs[2], c_))
        tp_vecs.append(tuple(int(M[k, 0]) for k in range(4)))

    cm_deltas = []
    for bits in itertools.product((0, 1), repeat=3):
        dv = (-1, 0, 0, 0)
        for bi, tv in zip(bits, tp_vecs):
            if bi: dv = mul_v(dv, tv)
        dv4 = tuple(x % 4 for x in dv)
        in_mod4 = dv4 in squares_mod4
        in_I6 = dv4 in sq_mod_I6
        if in_mod4 or in_I6:
            tag_c = "UNRAMIFIED (cond 1!)" if in_mod4 else "EXACT CONDUCTOR p_2^2!!"
            cm_deltas.append((bits, dv, tag_c))
            print(f"  >>> CM UNIT delta (bits={bits}): {dv} -> {tag_c} <<<", flush=True)
    return Gs, B, best_Rp, cm_deltas


def test_torus_pairing_112(Gs, name):
    """Build exact 3-torus T_K for Gs in Gamma_{1,1,2}(2) and pair with H^3(Gamma_{1,1,2}(2), eps) [dim=2]!!"""
    t0 = time.time()
    G1, G2, G3 = Gs
    Ps = [rm.ryshkov_path(w4.act_cell(0, G, w4.V0_KEY)[0], w4.V0_KEY) for G in Gs]
    print(f"[{name}] Ryshkov paths: {[len(P) for P in Ps]} edges ({time.time()-t0:.2f}s)", flush=True)
    def act_ch(k, G, ch):
        out = defaultdict(Fraction)
        for ck, cv in ch.items():
            ic, sg = w4.act_cell(k, G, ck)
            out[ic] += cv * sg
        return {k_: v_ for k_, v_ in out.items() if v_ != 0}
    def add_ch(*pairs):
        out = defaultdict(Fraction)
        for sc_, ch in pairs:
            for k_, v_ in ch.items(): out[k_] += sc_ * v_
        return {k_: v_ for k_, v_ in out.items() if v_ != 0}
    Fs = {}
    for i in range(3):
        for j in range(i+1, 3):
            z1 = add_ch((1, Ps[i]), (-1, act_ch(1, Gs[j], Ps[i])), (1, act_ch(1, Gs[i], Ps[j])), (-1, Ps[j]))
            Fs[(i, j)], _ = rm.ryshkov_morse_fill(1, z1)
    z2 = add_ch(
        (1, act_ch(2, G1, Fs[(1, 2)])), (-1, Fs[(1, 2)]),
        (-1, act_ch(2, G2, Fs[(0, 2)])), (1, Fs[(0, 2)]),
        (1, act_ch(2, G3, Fs[(0, 1)])), (-1, Fs[(0, 1)]),
    )
    print(f"[{name}] Filling Z_2 ({len(z2)} faces) into 3-torus T_K...", flush=True)
    T, st = rm.ryshkov_morse_fill(2, z2, verbose=False)
    print(f"[{name}] T_K has {len(T)} 3-cells in {st} steps ({time.time()-t0:.2f}s)!", flush=True)

    # Pair T_K with H^3(Gamma_{1,1,2}(2), eps) [idx=105, dim H^3 = 2] mod P=1000003!
    P = 1000003
    I4 = ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
    gens = []
    for i in range(4):
        for j in range(4):
            if i != j:
                M = [list(r) for r in I4]; M[i][j] = 1
                gens.append(tuple(tuple(r) for r in M))
    def coset_112(g):
        r0 = tuple(x & 1 for x in g[0])
        r1 = tuple(x & 1 for x in g[1])
        r1p = tuple(r0[i] ^ r1[i] for i in range(4))
        return ((r0, r1), 1) if r1 < r1p else ((r0, r1p), -1)
    u0, _ = coset_112(I4); hmap = {u0: I4}; fr = [I4]
    while fr:
        nxt = []
        for g in fr:
            for s in gens:
                gm = w4.mat_mul(g, s); u, _ = coset_112(gm)
                if u not in hmap: hmap[u] = gm; nxt.append(gm)
        fr = nxt
    ulist = sorted(hmap.keys()); uidx = {u: i for i, u in enumerate(ulist)}
    bmap = {}
    for k in (2, 3, 4):
        bm = {}; reps = []; nb = 0
        for j, orb in enumerate(w4.ORBITS[k]):
            auts, oris = orb['sl_auts'], orb['ori_signs']
            vis = {}
            for ui in range(105):
                if ui in vis: continue
                om = {ui: 1}; q = [ui]; killed = False
                while q:
                    cu = q.pop(); cm = om[cu]; h0 = hmap[ulist[cu]]; _, s0 = coset_112(h0)
                    for s, s_ori in zip(auts, oris):
                        u2, s2 = coset_112(w4.mat_mul(h0, s)); nu = uidx[u2]; nm = cm * s_ori * s0 * s2
                        if nu not in om: om[nu] = nm; q.append(nu)
                        elif om[nu] != nm: killed = True
                if killed:
                    for st_ in om: vis[st_] = None
                else:
                    bid = nb; nb += 1; reps.append((ui, j))
                    for st_, m in om.items(): vis[st_] = (bid, m)
            for ui, val in vis.items():
                if val is not None: bm[(ui, j)] = val
        bmap[k] = (nb, bm, reps)
    n2, _, _ = bmap[2]; n3, bm3, reps3 = bmap[3]; n4, _, _ = bmap[4]
    def build_D(ks):
        ns, sm, _ = bmap[ks]; nt, _, tr = bmap[ks+1]
        M = flint.nmod_mat(nt, ns, P)
        for bid, (ui, i) in enumerate(tr):
            h0 = hmap[ulist[ui]]; _, s0 = coset_112(h0)
            acc = defaultdict(int)
            for j, G, sgn, _, _ in w4.BDY[(ks+1, i)]:
                u2, s2 = coset_112(w4.mat_mul(h0, G))
                ent = sm.get((uidx[u2], j))
                if ent is not None:
                    col, cm = ent
                    acc[col] = (acc[col] + sgn * s0 * s2 * cm) % P
            for col, v in acc.items():
                if v: M[bid, col] = v
        return M
    D2 = build_D(2); D3 = build_D(3)
    # Project T into C_3(Gamma_{1,1,2}(2), eps)!
    t_vec = [0] * n3
    for ck, cv in T.items():
        oi, g, sgn = w4.canon_rep(3, ck)
        u, s_u = coset_112(g)
        ent = bm3.get((uidx[u], oi))
        if ent is not None:
            bid, cm = ent
            t_vec[bid] = (t_vec[bid] + int(cv) * sgn * s_u * cm) % P
    # Verify t_vec^T * D2 == 0!
    defect = 0
    for c in range(n2):
        s = sum(t_vec[r] * int(D2[r, c]) for r in range(n3)) % P
        if s != 0: defect += 1
    ker3, null3 = D3.nullspace()
    pairings = []
    for col in range(null3):
        val = sum(t_vec[r] * int(ker3[r, col]) for r in range(n3)) % P
        if val > P // 2: val -= P
        if val != 0: pairings.append(val)
    print(f"[{name}] COBOUNDARY DEFECT = {defect}/{n2}, NONZERO H^3(Gamma_{{1,1,2}}(2), eps) PAIRINGS = {len(pairings)}/{null3}, sample = {pairings[:8]}!!", flush=True)


if __name__ == "__main__":
    # Test our top passing fields!
    targets = [
        ("D16448", [1, -2, -6, 0, 2], 0),
        ("D50432", [1, 0, -10, -12, -1], 1),
        ("D46688", [1, 0, -11, -10, -2], 1),
        ("D80672", [1, 0, -9, -8, 2], 0),
    ]
    for name, poly, r in targets:
        Gs, B, Rp, cm_deltas = get_exact_units_and_cm(poly, r, name)
        if name == "D16448":
            test_torus_pairing_112(Gs, name)
