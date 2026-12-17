#!/usr/bin/env python3
"""
Retrospective Heuristic 4D LLL Trace-Free Degree-8 CM Recognition Diagnostic on SL_4(Z).

Inputs (no target polynomial passed into the search routine; release precision B3 = 9
corresponds to the observed M = 12 four-field ceiling; for unconditional zero-float
certification at e = 1 over full maximal orders O_K, use verify_paper17.py --exact-only):
  1. Finite-precision 3-adic distribution lift Phi (M_deg = 12, full 12/12 filtered depth
     for 3*Phi on both delta^3 and stabilizer equivariance),
  2. Canonical primitive integral 3-cycle period Omega_true in Q_3^x (computed from H^3_tf(Gamma, Z; eps)),
  3. The 4 non-Galois S_4 totally real quartic 3-tori T_K (D = 16448, 99584, 80672, 50432).

Formula:
  I_prim(T_K) = I_reg^{Phi}(T_K) / Omega_true   mod 3^{K_out}  (K_out = min(12, K_vec - sh_eff - v_om, K_om))
  log_u_inv   = (1/8) * (1 - sigma)^{-1}(I_prim(T_K)) = (1/32) * (3 + 2*sigma + sigma^2)(I_prim(T_K))
  u_0         = exp_3(log_u_inv) in Z_81^x.

Prescribed orientation sign: s_K = -sgn(R_or) = (+1, -1, +1, -1) on (D16448, D99584, D80672, D50432).
"""
import itertools
import json
import math
import os
import pickle
import sys
import time
import numpy as np

if os.environ.get("PAPER17_USE_REPO_PYLIBS") == "1":
    cur = os.path.dirname(os.path.abspath(__file__))
    for _ in range(8):
        cand = os.path.join(cur, ".pylibs")
        if os.path.isdir(cand):
            if cand not in sys.path:
                sys.path.insert(0, cand)
            break
        nxt = os.path.dirname(cur)
        if nxt == cur:
            break
        cur = nxt
CACHE_DIR = os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import flint
import sl4_q81_blind_synth as q81
import sl4_p3_112_eval as ev

PREP_V1  = os.path.join(CACHE_DIR, "sl4_p3_112_prep_v1.pkl")
PRIM_PKL = os.path.join(CACHE_DIR, "sl4_p3_112_primitive_period.pkl")


def blind_synth_trace_free_q81(poly, log_u_inv, B3, e_range=(1, 2, 3), max_c=500):
    """Trace-free degree-8 palindromic CM minimal polynomial recovery from trace-free log_u_inv mod 3^{B3}."""
    F = q81.Q81Field(poly, B3)
    M = F.MOD
    assert F.v3_elem(log_u_inv) >= 1, "log_u_inv must have v_3 >= 1!"
    u0 = F.exp3(tuple(x % M for x in log_u_inv))

    # Build 40 Teichmuller reps mu_80 / {+-1}
    def ord3(v):
        cur = (1, 0, 0, 0)
        for k in range(1, 81):
            cur = tuple(x % 3 for x in F.mul(cur, v))
            if cur == (1, 0, 0, 0):
                return k
        return -1

    g0 = next(v for v in itertools.product(range(3), repeat=4) if any(v) and ord3(v) == 80)
    gt = g0
    for _ in range(5):
        g79 = F.pow_elem(gt, 79)
        gt = F.sub(gt, F.mul(F.sub(F.mul(g79, gt), (1, 0, 0, 0)), F.inv(F.scale(80, g79))))
    assert F.pow_elem(gt, 80) == (1, 0, 0, 0)
    zetas = [(1, 0, 0, 0)]
    for _ in range(39):
        zetas.append(F.mul(zetas[-1], gt))

    # Exact integer multiplication matrices of 1, alpha, alpha^2, alpha^3 in Z[alpha]
    _, b1, b2, b3, b4 = poly
    M_a = np.array([[0, 0, 0, -b4], [1, 0, 0, -b3], [0, 1, 0, -b2], [0, 0, 1, -b1]], dtype=np.int64)
    I4 = np.eye(4, dtype=np.int64)
    A_pows = [I4, M_a, M_a @ M_a, M_a @ M_a @ M_a]

    # Precompute real roots of poly to check |t_embed| <= 2 * 3^e cleanly!
    real_roots = np.roots(poly)
    assert np.all(np.abs(np.imag(real_roots)) < 1e-8)
    real_roots = np.real(real_roots)

    hits = []
    seen = set()
    L_tgt = F.sub(tuple(x % M for x in log_u_inv), F.frob(tuple(x % M for x in log_u_inv)))
    L_neg = F.sub((0, 0, 0, 0), L_tgt)
    for z in zetas:
        a = F.mul(z, u0)
        b = F.inv(a)
        # Exact row-HNF lattice basis for L_zeta = span_Z(a, b) + M*Z^4 (handles ALL 40 branches including rank-deficient mu_4!)
        rows_6 = [
            list(a),
            list(b),
            [M, 0, 0, 0],
            [0, M, 0, 0],
            [0, 0, M, 0],
            [0, 0, 0, M],
        ]
        H_lat = flint.fmpz_mat(rows_6).hnf()
        L_mat = flint.fmpz_mat([[int(H_lat[i, j]) for j in range(4)] for i in range(4)]).lll()
        bvecs = [[int(L_mat[i, j]) for j in range(4)] for i in range(4)]

        # Optional unit-minor fast pre-filter when a, b are F_3-independent (38/40 branches)
        piv = None
        for r1, r2 in itertools.combinations(range(4), 2):
            det = (a[r1] * b[r2] - a[r2] * b[r1]) % M
            if det % 3 != 0:
                piv = (r1, r2, pow(det, -1, M))
                break

        # Search small primitive integer combinations of the first 2 LLL vectors (and individual vectors b0..b3)
        cands_c = [bvecs[i] for i in range(4)]
        for k0 in range(-3, 4):
            for k1 in range(-3, 4):
                if k0 == 0 and k1 == 0:
                    continue
                if k0 < 0 or (k0 == 0 and k1 < 0):
                    continue
                cands_c.append([k0 * bvecs[0][j] + k1 * bvecs[1][j] for j in range(4)])

        for c in cands_c:
            if max(abs(x) for x in c) > max_c:
                continue
            t_q = tuple(x % M for x in c)
            if F.v3_elem(t_q) > 0:
                continue
            if piv is not None:
                r1, r2, inv_d = piv
                X = ((b[r2] * c[r1] - b[r1] * c[r2]) * inv_d) % M
                Y = ((-a[r2] * c[r1] + a[r1] * c[r2]) * inv_d) % M
                inv_Y = pow(Y, -1, M) if (Y % 3 != 0) else None
                inv_X = pow(X, -1, M) if (X % 3 != 0) else None
                if inv_Y is None and inv_X is None:
                    continue
            for e_val in e_range:
                if piv is not None:
                    p3_2e = (3 ** (2 * e_val)) % M
                    ok_xy = (inv_Y is not None and X == (p3_2e * inv_Y) % M) or (
                        inv_X is not None and Y == (p3_2e * inv_X) % M
                    )
                    if not ok_xy:
                        continue
                s = 3 ** e_val
                # Check strict CM archimedean bound |t(alpha_k)| < 2 * s at ALL 4 real embeddings!
                t_reals = c[0] + c[1] * real_roots + c[2] * (real_roots ** 2) + c[3] * (real_roots ** 3)
                if np.max(np.abs(t_reals)) >= 2.0 * s - 1e-6:
                    continue
                # Direct local log_3 verification: recover unit x = 3^{-e} u via Hensel contraction x = (t - 3^{2e} x)^{-1}!
                x_it = F.inv(t_q)
                for _ in range(B3 + 2):
                    x_it = F.inv(F.sub(t_q, F.scale(3 ** (2 * e_val), x_it)))
                lu_cand = F.log3(x_it)
                L_cand = F.sub(lu_cand, F.frob(lu_cand))
                if L_cand != L_tgt and L_cand != L_neg:
                    continue
                T_mat = c[0] * A_pows[0] + c[1] * A_pows[1] + c[2] * A_pows[2] + c[3] * A_pows[3]
                cp4 = flint.fmpz_mat(T_mat.tolist()).charpoly()
                cs = [int(cp4[j]) for j in range(5)]  # c0, c1, c2, c3, 1
                p8 = [0] * 9
                for j in range(5):
                    cj = cs[j] * (s ** j)
                    for m in range(j + 1):
                        p8[4 + j - 2 * m] += cj * math.comb(j, m)
                g = math.gcd(*[abs(x) for x in p8 if x])
                p8 = [x // g for x in p8]
                if p8[-1] < 0:
                    p8 = [-x for x in p8]
                lc = p8[-1]
                while lc % 3 == 0:
                    lc //= 3
                if lc != 1:
                    continue
                rts = np.roots(p8[::-1])
                if float(np.max(np.abs(np.abs(rts) - 1.0))) > 1e-6:
                    continue
                _, facs = flint.fmpz_poly(p8).factor()
                if len(facs) != 1 or facs[0][1] != 1:
                    continue
                p8_t = tuple(p8)
                p8_neg = tuple(v * ((-1) ** k) for k, v in enumerate(p8))
                key = min(p8_t, p8_neg)
                if key not in seen:
                    seen.add(key)
                    hits.append((p8_t, tuple(c), e_val))
    return hits


def poly_of_i_times_u(p8):
    """Exact minimal polynomial of i * u given minimal polynomial p8(Y) of u!
    P(Y) = sum a_k Y^k -> P(-i Y) * P(i Y) = sum ... -> wait: since P is palindromic of even deg 8,
    minpoly(i*u) divides P(-i Y) * P(i Y) = (even part)^2 + (odd part)^2?
    Wait: for u in K(i), if u = (A + Bi)/(A - Bi), then i*u = (-B + Ai)/(A - Bi) = ((A-B) + (A+B)i)/((A-B) - (A+B)i)...
    Wait: check directly by computing P_8 of i*u from A_u, B_u!
    """
    return None


def true_minpoly_of_zeta_u(poly, A_u, B_u, mult_i=False):
    """Exact primitive palindromic degree-8 minimal polynomial of u_GS (or i*u_GS if mult_i=True) over Q!"""
    _, b1, b2, b3, b4 = poly
    M_a = np.array([[0, 0, 0, -b4], [1, 0, 0, -b3], [0, 1, 0, -b2], [0, 0, 1, -b1]], dtype=object)
    I4 = np.eye(4, dtype=object)
    Ap = [I4, M_a, M_a @ M_a, M_a @ M_a @ M_a]
    Am = sum(A_u[k] * Ap[k] for k in range(4))
    Bm = sum(B_u[k] * Ap[k] for k in range(4))
    # u = (A + Bi)/(A - Bi) = ((A^2 - B^2) + 2AB i) / (A^2 + B^2) -> Re(u) = (A^2 - B^2)/(A^2 + B^2), Im(u) = 2AB/(A^2 + B^2)!
    # If mult_i: Re(i*u) = -Im(u) = -2AB / (A^2 + B^2)!
    # So t = u + u^{-1} = 2*Re(u) = 2*(A^2 - B^2)/(A^2 + B^2) [or -4*AB/(A^2 + B^2) for i*u]!
    # Compute exact rational matrix T_q = 2*(A^2 - B^2)*(A^2 + B^2)^{-1} using flint.fmpq_mat!
    A2 = Am @ Am
    B2 = Bm @ Bm
    Den = flint.fmpq_mat((A2 + B2).tolist())
    if not mult_i:
        Num = flint.fmpq_mat((2 * (A2 - B2)).tolist())
    else:
        Num = flint.fmpq_mat((-4 * (Am @ Bm)).tolist())
    T_q = Num * Den.inv()
    cp = T_q.charpoly()  # monic deg 4 in Q[T]
    # Expand Y^4 * cp(Y + Y^{-1}) -> primitive integer palindromic deg-8 poly!
    from fractions import Fraction
    cs = [Fraction(int(cp[j].p), int(cp[j].q)) for j in range(5)]
    p8_q = [Fraction(0)] * 9
    for j in range(5):
        for m in range(j + 1):
            p8_q[4 + j - 2 * m] += cs[j] * math.comb(j, m)
    lcm_d = 1
    for fr in p8_q:
        lcm_d = math.lcm(lcm_d, fr.denominator)
    p8 = [int(fr * lcm_d) for fr in p8_q]
    g = math.gcd(*[abs(x) for x in p8 if x])
    p8 = [x // g for x in p8]
    if p8[-1] < 0:
        p8 = [-x for x in p8]
    return tuple(p8)


def main():
    t0 = time.time()
    M_deg = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    # Release recognition precision B3 = 9 at M = 12 (or explicit CLI arg 2).
    B3_frozen = int(sys.argv[2]) if len(sys.argv) > 2 else 9
    phi_path = os.path.join(CACHE_DIR, f"Phi_sl4_112_p3_v1_M{M_deg}.pkl")
    with open(PREP_V1, "rb") as f: P = pickle.load(f)
    with open(PRIM_PKL, "rb") as f: pr = pickle.load(f)
    with open(phi_path, "rb") as f: Phi_pack = pickle.load(f)

    v_om = int(pr['v_omega_true'])
    om_u = int(pr['omega_u_true'])
    K_om = int(pr['K_om'])
    print(f"================================================================================", flush=True)
    print(f"=== RETROSPECTIVE 4D LLL DEGREE-8 CM DIAGNOSTIC (M_deg={M_deg}, D={Phi_pack['D']}, B3={B3_frozen}) ===", flush=True)
    print(f"=== Canonical Primitive Period: Omega_true = 3^{v_om} * {om_u} (mod 3^{K_om}) ===", flush=True)
    print(f"================================================================================", flush=True)

    # Precompute sh_eff once and apply the uniform release precision cap K_out = min(12, K_vec - sh_eff - v_om, K_om)!
    Phi_raw = Phi_pack['Phi']
    mv_phi = 24
    nz = np.nonzero(Phi_raw)
    for r_, c_ in zip(nz[0], nz[1]):
        vz = ev.v3_int(int(Phi_raw[r_, c_]), mv_phi)
        if vz < mv_phi: mv_phi = vz
        if mv_phi == 0: break
    sh_eff = int(Phi_pack['sh_tot']) - min(int(Phi_pack['sh_tot']), mv_phi)
    K_vec = 15
    K_prim = min(12, K_vec - sh_eff - v_om, K_om)
    assert K_prim >= B3_frozen, f"Normalized precision K_prim={K_prim} < B3_frozen={B3_frozen}!"
    M_prim = 3 ** K_prim
    inv_om = pow(om_u, -1, M_prim)
    PRED_SIGN_BY_TAG = {"D16448": 1, "D99584": -1, "D80672": 1, "D50432": -1}

    summary = []
    for tag in ("D16448", "D99584", "D80672", "D50432"):
        tp = os.path.join(CACHE_DIR, f"torus_p3_{tag}.pkl")
        with open(tp, "rb") as f: td = pickle.load(f)
        res = ev.integrate_torus(P, Phi_pack, td, check_doubling=(tag == "D16448"))

        I_unsc = res['I_unsc']
        poly = res['poly']
        true_p8 = res['true_p8']
        true_p8_i = true_minpoly_of_zeta_u(poly, td['A_u'], td['B_u'], mult_i=True)
        # Verify our true_minpoly_of_zeta_u matches true_p8 for mult_i=False!
        chk_p8 = true_minpoly_of_zeta_u(poly, td['A_u'], td['B_u'], mult_i=False)
        chk_p8_neg = tuple(c * ((-1) ** k) for k, c in enumerate(chk_p8))
        assert true_p8 == chk_p8 or true_p8 == chk_p8_neg, f"Mismatch true_p8 vs formula: {true_p8} vs {chk_p8}"

        assert all(x % (3 ** v_om) == 0 for x in I_unsc), f"I_unsc not div by 3^{v_om}!"
        I_prim = tuple(((x // (3 ** v_om)) * inv_om) % M_prim for x in I_unsc)

        L_GS = tuple(x % M_prim for x in res['L_GS_true'])
        F_p = q81.Q81Field(poly, K_prim)
        pred_sgn = PRED_SIGN_BY_TAG[tag]
        target_8L = F_p.scale((8 * pred_sgn) % M_prim, L_GS)
        diff = F_p.sub(I_prim, target_8L)
        best_vs = [ev.v3_int(d, K_prim) for d in diff]
        best_mv = min(best_vs)
        best_sgn = pred_sgn
        v_L = F_p.v3_elem(L_GS)
        sig_digits = best_mv - v_L
        print(f"  >>> [{tag}] PRESCRIBED-SIGN COMPARISON I_prim(T_K) vs ({best_sgn:+d}) * 8 * (1 - sigma) log_3(u):", flush=True)
        print(f"      diff valuations = {best_vs} (min={best_mv}, v_3(L_GS)={v_L} -> {sig_digits} post-valuation digits, K_out={K_prim})", flush=True)

        inv8 = pow(8, -1, M_prim)
        I_div8 = F_p.scale(inv8, I_prim)
        log_u_inv = F_p.inv_1_minus_frob(I_div8)

        # Target-independent blind recognition at FROZEN precision B3_frozen (never tuned from target unit!)
        B3_use = B3_frozen
        ts = time.time()
        hits = blind_synth_trace_free_q81(poly, tuple(x % (3 ** B3_use) for x in log_u_inv), B3_use, e_range=(1, 2, 3))

        def same_up_to_sign(p, q):
            return p == q or p == tuple(c * ((-1) ** k) for k, c in enumerate(q))

        found_u = any(same_up_to_sign(h[0], true_p8) for h in hits)
        found_iu = any(same_up_to_sign(h[0], true_p8_i) for h in hits)
        spurious = [h for h in hits if not (same_up_to_sign(h[0], true_p8) or same_up_to_sign(h[0], true_p8_i))]
        print(f"  >>> [{tag}] RETROSPECTIVE TRACE-FREE DEGREE-8 CM RECOGNITION at B_3={B3_use} ternary digits ({B3_use*1.585:.1f} bits, {time.time()-ts:.2f}s):", flush=True)
        print(f"      n_hits = {len(hits)} (EXACT u_GS={found_u}, EXACT i*u_GS={found_iu}, SPURIOUS={len(spurious)})!!", flush=True)
        for h in hits[:6]:
            if same_up_to_sign(h[0], true_p8):
                mark = " <--- EXACT MATCH TO TRUE u_GS MIN POLY!!"
            elif same_up_to_sign(h[0], true_p8_i):
                mark = " <--- EXACT MATCH TO TRUE (i * u_GS) MIN POLY (same CM field K(i))!!"
            else:
                mark = " (spurious)"
            print(f"        P_8(Y) = {list(h[0])} (c={list(h[1])}, e={h[2]}){mark}", flush=True)

        summary.append({
            'tag': tag, 'poly': poly, 'sign': best_sgn,
            'v_L': v_L, 'zero_cal_diff_v3': best_vs, 'zero_cal_min_v3': best_mv, 'sig_digits': sig_digits,
            'B3_used': B3_use, 'n_blind_hits': len(hits),
            'found_u_GS': found_u, 'found_iu_GS': found_iu, 'n_spurious': len(spurious),
            'true_p8': list(true_p8), 'true_p8_i': list(true_p8_i),
            'hits': [{'p8': list(h[0]), 'c': list(h[1]), 'e': h[2]} for h in hits],
        })

    print(f"\n================================================================================", flush=True)
    print(f"=== COMPLETE ZERO-CALIBRATION BLIND SYNTHESIS SUMMARY (M_deg={M_deg}, B3_frozen={B3_frozen}, {time.time()-t0:.1f}s) ===", flush=True)
    for s in summary:
        print(f"  {s['tag']:7s}: sign={s['sign']:+d}, match={s['zero_cal_diff_v3']} (B3_frozen={s['B3_used']}, sig={s['sig_digits']}), "
              f"hits={s['n_blind_hits']} (u_GS={s['found_u_GS']}, i*u_GS={s['found_iu_GS']}, spurious={s['n_spurious']})!", flush=True)
    print(f"================================================================================", flush=True)

    out_json = os.path.join(CACHE_DIR, f"sl4_p3_112_blind_results_M{M_deg}.json")
    tmp_json = out_json + ".tmp"
    with open(tmp_json, "w") as f:
        json.dump({'M_deg': M_deg, 'B3_frozen': B3_frozen, 'v_omega_true': v_om, 'omega_u_true': str(om_u), 'fields': summary}, f, indent=2)
    os.replace(tmp_json, out_json)
    print(f"Saved {out_json}!", flush=True)


if __name__ == "__main__":
    main()
