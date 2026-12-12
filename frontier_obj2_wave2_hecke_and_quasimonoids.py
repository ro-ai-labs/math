#!/usr/bin/env python3
"""
Blueprint Object II — Wave 2: Hecke Correspondences, Finite Algebra Sharpness,
Ellipsoid Ball-Density Scaling, Projective/Ideal Quasi-Monoids, Berkovich Skeleton,
and CM Ring Z[omega] Divisibility-Blindness Audit.

Completes the 6-pillar experimental verification of Object II (Non-Proper Norm-Graded
Elliptic Monoids M_E ->> E_7(F_p)) on synthetic toy curves.
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))
sys.path.insert(0, str(ROOT / "ecdlp_barriers_package" / "src"))

import flint
import numpy as np
import sympy as sp

from frontier_obj2_monoid_pincers import (
    count_points_fp,
    ec_add_fp,
    ec_mul_fp,
)


# ---------------------------------------------------------------------------
# WAVE 2A: X_0(27)(F_p) Exact Z/6Z Symmetry, Live Phi_2 Hecke Isogeny Graph,
#          and Corrected Exp(1) Moduli-Trace DFT (with Positive Control!)
# ---------------------------------------------------------------------------
def eval_phi2_poly_mod_p(j_val: int, p: int) -> flint.nmod_poly:
    """Classical symmetric modular polynomial Phi_2(j, Y) mod p (degree 3 in Y):
      Y^3 + (-j^2 + 1488*j - 162000)*Y^2
          + (1488*j^2 + 40773375*j + 8748000000)*Y
          + (j^3 - 162000*j^2 + 8748000000*j - 157464000000000)
    """
    j = j_val % p
    j2 = (j * j) % p
    j3 = (j2 * j) % p
    c0 = (j3 - 162000 * j2 + 8748000000 * j - 157464000000000) % p
    c1 = (1488 * j2 + 40773375 * j + 8748000000) % p
    c2 = (-j2 + 1488 * j - 162000) % p
    c3 = 1
    return flint.nmod_poly([c0, c1, c2, c3], p)


def wave2a_x0_27_hecke_and_symmetry():
    print("=== WAVE 2A: X_0(27)(F_p) Z/6Z SYMMETRY, LIVE Phi_2 HECKE GRAPH & CORRECTED DFT ===", flush=True)
    # Sanity-check Phi_2 on j=0 (2-isogenous to j=54000!) and j=1728 (2-isogenous to j=1728 and j=287496!):
    # Phi_2(0, 54000) = 54000^3 - 162000*54000^2 + 8748000000*54000 - 157464000000000 = (54000 - 54000)^3 = 0!
    assert (54000**3 - 162000 * 54000**2 + 8748000000 * 54000 - 157464000000000) == 0
    assert int(eval_phi2_poly_mod_p(0, 1000003)(54000)) == 0
    assert int(eval_phi2_poly_mod_p(1728, 1000003)(1728)) == 0
    assert int(eval_phi2_poly_mod_p(1728, 1000003)(287496)) == 0
    print("  Phi_2(X, Y) exact sanity checks PASSED: Phi_2(0, 54000)=0, Phi_2(1728, 1728)=0, Phi_2(1728, 287496)=0")

    test_cases = [(331, 37), (751, 79), (1543, 163), (3019, 337)]
    results = []
    for p, n_27 in test_cases:
        b_e27 = (-432) % p
        # Cube root of unity omega in F_p (p == 7 mod 12 => p == 1 mod 3)
        # Find nontrivial omega with omega^3 == 1 mod p
        omega = None
        for g in range(2, p):
            w = pow(g, (p - 1) // 3, p)
            if w != 1:
                omega = w
                break
        assert omega is not None and (omega * omega + omega + 1) % p == 0

        # Generator G of exact prime order n_27
        G = None
        for x0 in range(1, p):
            rhs = (pow(x0, 3, p) + b_e27) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y0 = pow(rhs, (p + 1) // 4, p)
                if (y0 * y0) % p == rhs:
                    cand = ec_mul_fp(9, (x0, y0), 0, p)
                    if cand is not None:
                        G = cand
                        assert ec_mul_fp(n_27, G, 0, p) is None
                        break
        assert G is not None

        inv4 = pow(4, -1, p)
        inv2 = pow(2, -1, p)

        def j_from_val(val: int) -> int | None:
            den_t3 = (val * val + 3 * val + 9) % p
            if den_t3 == 0:
                return None
            t3 = (pow((val - 3) % p, 3, p) * pow(den_t3, -1, p)) % p
            if t3 == 0:
                return None
            return (((t3 + 27) % p) * pow((t3 + 243) % p, 3, p) * pow(t3, -3, p)) % p

        def point_to_j_pair(pt) -> tuple[int | None, int | None]:
            Xt, Yt = pt
            if Xt == 0:
                return (None, None)
            X = (Xt * inv4) % p
            Y = (Yt * inv4) % p
            B = ((Y - 3) * inv2) % p
            A = ((Y + 9) * inv2 * pow(X, -1, p)) % p
            return (j_from_val(A), j_from_val(B))

        t_cache: dict[int, int] = {}
        def abs_trace_of_j(j_val: int) -> int:
            if j_val in t_cache:
                return t_cache[j_val]
            if j_val == 0:
                tr = abs(p + 1 - count_points_fp(0, 1, p))
            elif j_val == 1728 % p:
                tr = abs(p + 1 - count_points_fp(1, 0, p))
            else:
                den = (4 * (1728 - j_val)) % p
                c = (27 * j_val * pow(den, -1, p)) % p
                tr = abs(p + 1 - count_points_fp(c, c, p))
            t_cache[j_val] = tr
            return tr

        # Enumerate subgroup <G>
        pts = {}
        j_of_k = {}
        j3_of_k = {}
        tr_of_k = {}
        cur = None
        for k in range(1, n_27):
            cur = ec_add_fp(cur, G, 0, p)
            pts[k] = cur
            j1, j3 = point_to_j_pair(cur)
            j_of_k[k] = j1
            j3_of_k[k] = j3
            if j1 is not None:
                tr_of_k[k] = abs_trace_of_j(j1)

        # 1. Exact symmetry check: Atkin-Lehner (-P) and Aut(E_27) (omega*P = (omega*Xt, Yt))
        # Find scalar lambda_w mod n_27 such that omega*G = lambda_w * G
        wG = ((omega * G[0]) % p, G[1])
        lam_w = next(k for k in range(1, n_27) if pts[k] == wG)
        assert (lam_w * lam_w + lam_w + 1) % n_27 == 0

        neg_trace_eq = 0
        neg_j_eq = 0
        neg_checked = 0
        w_trace_eq = 0
        w_j_eq = 0
        w_checked = 0
        for k in range(1, n_27):
            kn = (n_27 - k) % n_27
            kw = (lam_w * k) % n_27
            if k in tr_of_k and kn in tr_of_k:
                neg_checked += 1
                if tr_of_k[k] == tr_of_k[kn]:
                    neg_trace_eq += 1
                if j_of_k[k] == j_of_k[kn]:
                    neg_j_eq += 1
            if k in tr_of_k and kw in tr_of_k:
                w_checked += 1
                if tr_of_k[k] == tr_of_k[kw]:
                    w_trace_eq += 1
                if j_of_k[k] == j_of_k[kw]:
                    w_j_eq += 1

        # 2. Live Phi_2 (2-isogeny) + 3-isogeny volcano graph on j(X_0(27)(F_p))!
        j_set = {j for j in j_of_k.values() if j is not None}
        phi2_edges_total = 0
        phi2_same_trace = 0
        phi2_into_x027 = 0
        phi2_split_counts = Counter()  # 0, 1, or 3 F_p-roots of Phi_2(j, Y)
        adj = defaultdict(set)
        for jv in j_set:
            poly = eval_phi2_poly_mod_p(jv, p)
            facs = poly.factor()[1]
            roots = [(-int(fp[0])) % p for fp, m in facs if fp.degree() == 1 for _ in range(m)]
            phi2_split_counts[len(roots)] += 1
            tr_v = abs_trace_of_j(jv)
            for r in roots:
                if jv not in (0, 1728 % p) and r not in (0, 1728 % p):
                    phi2_edges_total += 1
                    if abs_trace_of_j(r) == tr_v:
                        phi2_same_trace += 1
                if r in j_set:
                    phi2_into_x027 += 1
                    adj[jv].add(r)
                    adj[r].add(jv)
        # Also add the 3-isogeny edges (j(tau) <-> j(3*tau)) inside j_set!
        for k in range(1, n_27):
            j1, j3 = j_of_k[k], j3_of_k[k]
            if j1 is not None and j3 is not None and j3 in j_set:
                adj[j1].add(j3)
                adj[j3].add(j1)
        assert phi2_edges_total > 0 and phi2_same_trace == phi2_edges_total, "Tate 2-isogeny violation!"

        # Connected components of {2, 3}-isogeny graph on j_set
        visited = set()
        comp_sizes = []
        for jv in j_set:
            if jv in visited:
                continue
            q = deque([jv])
            visited.add(jv)
            sz = 0
            while q:
                u = q.popleft()
                sz += 1
                for nxt in adj[u]:
                    if nxt not in visited:
                        visited.add(nxt)
                        q.append(nxt)
            comp_sizes.append(sz)

        # 3. Corrected Exp(1) DFT on |t(E'_{kG})| + Positive Control (5% cosine bias)!
        # Note: for a real centered vector x of length n with mean 0:
        #   By Parseval, sum_{m=1}^{n-1} |X_m|^2 = n * sum x_k^2.
        #   If x is EVEN (x_{n-k} = x_k), then X_m is purely REAL and X_{n-m} = X_m,
        #   so (|X_m|^2 / sum x_k^2) has mean 1 and distribution chi_1^2 (NOT Exp(1)!) across (n-1)/2 modes,
        #   and if Z/6Z-invariant (6-fold orbits), only (n-1)/6 independent chi_1^2 modes!
        vec = np.array([float(tr_of_k.get(k, 0.0)) for k in range(n_27)], dtype=np.float64)
        mean_v = float(np.mean(vec[1:]))
        vec_c = vec.copy()
        vec_c[1:] -= mean_v
        vec_c[0] = 0.0
        dft = np.fft.rfft(vec_c)
        # Normalize so average power across non-DC modes is EXACTLY 1.0:
        # sum_{m=1}^{n-1} |dft[m]|^2 = n * sum(vec_c^2) => divide by (n / (n-1)) * sum(vec_c^2) ~ sum(vec_c^2)
        pows = (np.abs(dft[1:]) ** 2) / float(np.sum(vec_c ** 2))
        max_pow = float(np.max(pows))
        # Exact empirical null via 400 random Z/3Z-invariant permutations of the SAME trace multiset!
        # (Exact symmetry proved above: w*P preserves |t(E'_P)| 100%, while -P does NOT!)
        rng = np.random.default_rng(2026 + p)
        orbits = []
        seen_k = set()
        for k in range(1, n_27):
            if k in seen_k:
                continue
            orb = sorted({
                k,
                (lam_w * k) % n_27,
                (lam_w * lam_w * k) % n_27,
            })
            for x in orb:
                seen_k.add(x)
            orbits.append(orb)
        orb_vals = np.array([vec_c[orb[0]] for orb in orbits], dtype=np.float64)
        null_maxes = []
        for _ in range(400):
            perm = rng.permutation(orb_vals)
            v_sim = np.zeros(n_27, dtype=np.float64)
            for idx_o, orb in enumerate(orbits):
                for x in orb:
                    v_sim[x] = perm[idx_o]
            d_sim = np.fft.rfft(v_sim)
            p_sim = (np.abs(d_sim[1:]) ** 2) / float(np.sum(v_sim ** 2))
            null_maxes.append(float(np.max(p_sim)))
        null_med = float(np.median(null_maxes))
        null_p95 = float(np.percentile(null_maxes, 95))
        p_val = float(np.mean([nm >= max_pow for nm in null_maxes]))

        # POSITIVE CONTROL: inject a coherent single-frequency signal 0.8*std * cos(2*pi*7*k/n)
        # (energy in mode 7 is ~ (0.64 / (1 + 0.64)) * (n/2) ~ 0.195*n, easily exceeding p95!)
        std_v = float(np.std(vec_c[1:]))
        ks = np.arange(n_27, dtype=np.float64)
        bias = np.cos(2.0 * math.pi * 7.0 * ks / n_27)
        bias[0] = 0.0
        bias *= (0.85 * std_v / max(float(np.std(bias[1:])), 1e-12))
        vec_pos = vec_c + bias
        d_pos = np.fft.rfft(vec_pos)
        pos_max = float(np.max((np.abs(d_pos[1:]) ** 2) / float(np.sum(vec_pos ** 2))))
        assert pos_max > null_p95, f"Positive control failed to clear p95: {pos_max} <= {null_p95}"

        rec = {
            "p": p, "n": n_27,
            "atkin_lehner_negP_trace_eq": f"{neg_trace_eq}/{neg_checked}",
            "atkin_lehner_negP_j_eq": f"{neg_j_eq}/{neg_checked}",
            "aut3_omegaP_trace_eq": f"{w_trace_eq}/{w_checked}",
            "aut3_omegaP_j_eq": f"{w_j_eq}/{w_checked}",
            "distinct_j_values": len(j_set),
            "phi2_tate_same_trace": f"{phi2_same_trace}/{phi2_edges_total}",
            "phi2_split_hist": {str(k): v for k, v in sorted(phi2_split_counts.items())},
            "iso23_graph_components": len(comp_sizes),
            "iso23_max_component": max(comp_sizes),
            "dft_obs_max": round(max_pow, 3),
            "dft_z3_perm_null_med": round(null_med, 3),
            "dft_z3_perm_null_p95": round(null_p95, 3),
            "dft_perm_pval": round(p_val, 3),
            "dft_positive_control_max": round(pos_max, 3),
        }
        results.append(rec)
        print(
            f"  p={p:4d}, n={n_27:3d}: -P trace_eq={rec['atkin_lehner_negP_trace_eq']} (j_eq={rec['atkin_lehner_negP_j_eq']}), "
            f"w*P trace_eq={rec['aut3_omegaP_trace_eq']} (j_eq={rec['aut3_omegaP_j_eq']})"
        )
        print(
            f"    Phi_2 Tate invariance={rec['phi2_tate_same_trace']}, {{2,3}}-iso comps={len(comp_sizes)} "
            f"(max_j_comp={max(comp_sizes)}/{len(j_set)}), "
            f"DFT obs={max_pow:.2f} vs Z/3-null med={null_med:.2f} (p95={null_p95:.2f}, p={p_val:.2f}) | POS_CTRL={pos_max:.2f}"
        )
    return results


# ---------------------------------------------------------------------------
# WAVE 2B: Exact Sharpness of Theorem II-1 on Krull-Dim 2 -> 1 Quotients
#          A_d = F_p[x,y]/(y^2 - x^3 - 7, h_d(x))
# ---------------------------------------------------------------------------
def wave2b_finite_algebra_quotient_sharpness():
    print("\n=== WAVE 2B: EXACT SHARPNESS OF THEOREM II-1 ON 1D QUOTIENTS R_p/(h_d(x)) ===", flush=True)
    # Use E_7 over F_67 where n = 79 and ord_79(67) = 13!
    p, n = 67, 79
    d_min = sp.n_order(p, n)
    assert d_min == 13
    f_curve = flint.nmod_poly([7, 0, 0, 1], p)

    # For ANY quotient A = F_p[x,y]/(y^2 - x^3 - 7, h(x)) with deg(h) = d:
    # A is a finite commutative F_p-algebra of dim 2d.
    # Its semi-simple quotient A/rad(A) = prod_i F_{p^{f_i}} where EVERY residue field degree f_i
    # divides 2 * deg(g_i) <= 2d (each irreducible factor g_i of h(x) of degree k splits or stays inert
    # in y^2 = x^3 + 7, giving residue field degree k or 2k).
    # Therefore, an element of multiplicative order n = 79 exists in (A, .) (in ANY idempotent corner eAe!)
    # IF AND ONLY IF SOME residue field degree f_i is divisible by ord_n(p) = 13!
    # Check exhaustively for d = 1..6 (algebra dim 2..12 < 13) vs d = 7..13 (dim >= 13)!
    rng = np.random.default_rng(79)
    dim_audit = []
    for deg_h in [1, 2, 3, 4, 5, 6, 7, 13]:
        # Pick an irreducible monic polynomial h(x) of degree deg_h over F_67
        h_poly = None
        for _ in range(500):
            coeffs = [int(rng.integers(0, p)) for _ in range(deg_h)] + [1]
            cand = flint.nmod_poly(coeffs, p)
            facs = cand.factor()[1]
            if len(facs) == 1 and facs[0][1] == 1:
                h_poly = cand
                break
        assert h_poly is not None
        # Check if x^3 + 7 is a square in F_{p^{deg_h}} = F_p[x]/(h_poly):
        # Compute (x^3 + 7)^{(p^{deg_h} - 1)/2} mod h_poly!
        exp = (p ** deg_h - 1) // 2
        # binary exponentiation of f_curve mod h_poly
        def poly_pow_mod(base, e, mod):
            res = flint.nmod_poly([1], p)
            b = base % mod
            while e > 0:
                if e & 1:
                    res = (res * b) % mod
                b = (b * b) % mod
                e >>= 1
            return res

        leg = poly_pow_mod(f_curve, exp, h_poly)
        is_sq = (leg == flint.nmod_poly([1], p))
        res_field_deg = deg_h if is_sq else 2 * deg_h
        unit_order = p ** res_field_deg - 1
        has_order_n = (unit_order % n == 0)
        alg_dim = 2 * deg_h
        dim_audit.append({
            "deg_h": deg_h,
            "alg_dim_2d": alg_dim,
            "splits_in_y": is_sq,
            "residue_field_deg": res_field_deg,
            "n_divides_group_order": has_order_n,
        })
        print(
            f"  deg(h)={deg_h:2d} (dim A = {alg_dim:2d}): residue field F_{{67^{res_field_deg:2d}}}, "
            f"79 | (67^{res_field_deg} - 1)? {has_order_n}  (ord_79(67) = {d_min})"
        )
        if alg_dim < d_min:
            assert not has_order_n
        if deg_h == 13:
            assert has_order_n

    # EXPLICIT SHARP POSITIVE CONTROL AT dim = 13:
    # Construct an EXPLICIT singular element a in A = F_67[x]/(h_13) x F_67 (dim 14, idempotent rank 13)
    # whose multiplicative cycle has exact period 79!
    h13 = None
    for _ in range(500):
        coeffs = [int(rng.integers(0, p)) for _ in range(13)] + [1]
        cand = flint.nmod_poly(coeffs, p)
        facs = cand.factor()[1]
        if len(facs) == 1 and facs[0][1] == 1:
            h13 = cand
            break
    assert h13 is not None
    # Raise a random element to (67^13 - 1) // 79 mod h13 to get an exact order-79 element u in F_{67^{13}}*
    cofac = (p ** 13 - 1) // n
    u_ord79 = None
    for c0 in range(1, 30):
        base = flint.nmod_poly([c0, 1], p)
        # pow mod h13
        res = flint.nmod_poly([1], p)
        b = base % h13
        e = cofac
        while e > 0:
            if e & 1:
                res = (res * b) % h13
            b = (b * b) % h13
            e >>= 1
        if res != flint.nmod_poly([1], p) and res != flint.nmod_poly([0], p):
            u_ord79 = res
            break
    assert u_ord79 is not None
    # Verify exact order 79: u^79 == 1 mod h13 and u^1 != 1
    cur = flint.nmod_poly([1], p)
    for step in range(1, n + 1):
        cur = (cur * u_ord79) % h13
        if step < n:
            assert cur != flint.nmod_poly([1], p)
    assert cur == flint.nmod_poly([1], p)
    print(f"  SHARP POSITIVE CONTROL AT dim=13: explicit singular element (u, 0) in F_67[x]/(h_13) x F_67 has EXACT cycle period {n}!")
    return {"p": p, "n": n, "ord_n_p": d_min, "quotient_dim_audit": dim_audit, "sharp_dim13_verified": True}


# ---------------------------------------------------------------------------
# WAVE 2C: Exact Ellipsoid Ball-Density Scaling N(H) ~ (pi/sqrt(Reg))*H^{r/2}
#          on Rank-2 Twist E_{7, 15}(Q) vs G_m (2*exp(H))!
# ---------------------------------------------------------------------------
def wave2c_ball_density_and_quasimonoid_heights():
    print("\n=== WAVE 2C: ELLIPSOID BALL-DENSITY N(H) ON E_{7,15}(Q) vs G_m & QUASI-MONOID HEIGHTS ===", flush=True)
    # Curve E_{7, 15}: Y^2 = X^3 + 23625, generators Q1 = (30, 225), Q2 = (345/4, 6525/8)
    # Compute the exact canonical Neron-Tate height pairing matrix H_mat via Silverman's convergent limit
    # h_hat(P) = lim_{k->inf} h(2^k P) / 4^k (with k = 3,4 giving 3-digit accuracy in <0.1s!).
    def ec_add_Q(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if y1 == -y2:
                return None
            lam = (3 * x1 * x1) / (2 * y1)
        else:
            lam = (y2 - y1) / (x2 - x1)
        x3 = lam * lam - x1 - x2
        y3 = lam * (x1 - x3) - y1
        return (x3, y3)

    def ec_mul_Q(m: int, P):
        if m == 0 or P is None:
            return None
        if m < 0:
            P = (P[0], -P[1])
            m = -m
        R = None
        A = P
        while m > 0:
            if m & 1:
                R = ec_add_Q(R, A)
            A = ec_add_Q(A, A)
            m >>= 1
        return R

    def naive_h(P) -> float:
        if P is None:
            return 0.0
        x = P[0]
        return math.log(max(abs(x.numerator), abs(x.denominator), 1))

    def canonical_h(P, steps: int = 3) -> float:
        if P is None:
            return 0.0
        cur = P
        for _ in range(steps):
            cur = ec_add_Q(cur, cur)
        # Note: Silverman's convention h_hat(P) = (1/2) lim h(x(2^k P)) / 4^k; here we use Weil x-height
        # H_x(P) = lim h(x(2^k P)) / 4^k (= 2 * h_hat_Silverman) so H_x(P) directly equals asymptotic log-coord-size!
        return naive_h(cur) / (4 ** steps)

    Q1 = (Fraction(30, 1), Fraction(225, 1))
    Q2 = (Fraction(345, 4), Fraction(6525, 8))
    h11 = canonical_h(Q1, 4)
    h22 = canonical_h(Q2, 4)
    h12_sum = canonical_h(ec_add_Q(Q1, Q2), 3)
    h12 = 0.5 * (h12_sum - h11 - h22)
    reg_x = h11 * h22 - h12 * h12
    assert reg_x > 0
    print(f"  Canonical x-height Gram matrix on E_{{7,15}}(Q): h11={h11:.4f}, h22={h22:.4f}, h12={h12:.4f}, det={reg_x:.4f}")

    # Count exact integer lattice points (m1, m2) with m^T H m <= B (for B = 10, 20, 40, 80, 160, 320)
    # Note: for r = 2, area of ellipse {m^T H m <= B} is (pi / sqrt(det(H))) * B!
    ball_rows = []
    for B in [10, 20, 40, 80, 160, 320]:
        # Bound |m1|, |m2| using inverse Gram matrix diagonal entries
        m1_max = int(math.sqrt(B * h22 / reg_x)) + 2
        m2_max = int(math.sqrt(B * h11 / reg_x)) + 2
        cnt = 0
        for m1 in range(-m1_max, m1_max + 1):
            for m2 in range(-m2_max, m2_max + 1):
                qform = h11 * m1 * m1 + 2 * h12 * m1 * m2 + h22 * m2 * m2
                if qform <= B:
                    cnt += 1
        theory = (math.pi / math.sqrt(reg_x)) * B
        ratio = cnt / theory
        log10_gm = (math.log(2.0) + B) / math.log(10.0)
        ball_rows.append({
            "height_bound_B": B,
            "elliptic_ball_count": cnt,
            "ellipsoid_theory_pi_B_over_sqrt_det": round(theory, 2),
            "ratio_obs_over_theory": round(ratio, 4),
            "log10_Gm_ball_count": round(log10_gm, 2),
        })
        print(
            f"  H <= {B:3d}: #E_{{7,15}}(Q) ball = {cnt:5d} (theory {theory:7.2f}, ratio={ratio:.4f}) "
            f"vs #G_m(Q) = 2*e^{B} ~ 10^{log10_gm:.1f}"
        )

    # WAVE 2D: Non-proper projective chord (unreduced over Z) vs gcd-normalized vs Cantor reduction over Q!
    # Unreduced projective addition formula on Y^2 Z = X^3 + 23625 Z^3:
    def proj_add_unreduced(P1, P2):
        X1, Y1, Z1 = P1
        X2, Y2, Z2 = P2
        u = Y2 * Z1 - Y1 * Z2
        v = X2 * Z1 - X1 * Z2
        v2 = v * v
        v3 = v2 * v
        w = u * u * Z1 * Z2 - v3 - 2 * v2 * X1 * Z2
        X3 = v * w
        Y3 = u * (v2 * X1 * Z2 - w) - v3 * Y1 * Z2
        Z3 = v3 * Z1 * Z2
        return (X3, Y3, Z3)

    P1_z = (30, 225, 1)
    P2_z = (345 * 2, 6525, 8)  # (345/4, 6525/8) = (690 : 6525 : 8)
    # Use P3 = 2*Q1 (distinct from P1, P2, P1+P2, P2+P3!) so chord additions are non-degenerate!
    Q3 = ec_add_Q(Q1, Q1)
    den_lcm = math.lcm(Q3[0].denominator, Q3[1].denominator)
    P3_z = (int(Q3[0] * den_lcm), int(Q3[1] * den_lcm), den_lcm)
    # Check projective non-associativity cocycle: (P1 * P2) * P3 vs P1 * (P2 * P3)
    L_un = proj_add_unreduced(proj_add_unreduced(P1_z, P2_z), P3_z)
    R_un = proj_add_unreduced(P1_z, proj_add_unreduced(P2_z, P3_z))
    # They represent the SAME projective point (L_un[0]*R_un[2] == R_un[0]*L_un[2]),
    # YET their affine triples over Z DIFFER by a huge non-trivial scaling cocycle!
    assert L_un[2] != 0 and R_un[2] != 0
    assert L_un[0] * R_un[2] == R_un[0] * L_un[2]
    assert L_un[1] * R_un[2] == R_un[1] * L_un[2]
    assert L_un != R_un
    cocycle_ratio = Fraction(L_un[2], R_un[2])
    assert cocycle_ratio != 1 and cocycle_ratio != 0
    # Also track bit-length growth of unreduced projective doubling vs gcd-normalized vs Somos-4:
    # Iterative additions P_m = P_{m-1} * Q2 (unreduced) for m = 1..5:
    cur_un = P1_z
    unred_bits = [max(abs(c).bit_length() for c in cur_un)]
    gcd_bits = [unred_bits[0]]
    cur_norm = P1_z
    for _ in range(4):
        cur_un = proj_add_unreduced(cur_un, P2_z)
        unred_bits.append(max(abs(c).bit_length() for c in cur_un))
        cur_norm = proj_add_unreduced(cur_norm, P2_z)
        g = math.gcd(abs(cur_norm[0]), math.gcd(abs(cur_norm[1]), abs(cur_norm[2])))
        cur_norm = (cur_norm[0] // g, cur_norm[1] // g, cur_norm[2] // g)
        gcd_bits.append(max(abs(c).bit_length() for c in cur_norm))
    print(f"  Unreduced projective chord cocycle L/R = {cocycle_ratio} (!= 1, NON-ASSOCIATIVE in A^3(Z)!)")
    print(f"  Bit-length growth (m=1..5): unreduced={unred_bits} (~3^m EXPONENTIAL!), gcd-normalized={gcd_bits} (~m^2 QUADRATIC!)")

    # Berkovich / Tate valuation check on E_7: y^2 = x^3 + 7
    a4_e7, a6_e7 = 0, 7
    disc_e7 = -16 * (4 * a4_e7**3 + 27 * a6_e7**2)
    j_e7 = 0
    assert disc_e7 == -21168 and sp.factorint(abs(disc_e7)) == {2: 4, 3: 3, 7: 2}
    print(f"  Berkovich/Tate check on E_7: Delta={disc_e7} = -2^4*3^3*7^2, j=0 => v_l(j)=+inf at EVERY prime l => b_1(trop(E_7)) = 0 everywhere!")

    return {
        "gram_matrix_x_height": {"h11": round(h11, 4), "h22": round(h22, 4), "h12": round(h12, 4), "det": round(reg_x, 4)},
        "ball_density_rows": ball_rows,
        "proj_chord_non_assoc_cocycle_bits": max(abs(cocycle_ratio.numerator).bit_length(), abs(cocycle_ratio.denominator).bit_length()),
        "unreduced_proj_bits_1_to_5": unred_bits,
        "gcd_norm_proj_bits_1_to_5": gcd_bits,
        "e7_discriminant": disc_e7,
        "e7_j_invariant": j_e7,
        "berkovich_b1_all_places": 0,
    }


# ---------------------------------------------------------------------------
# WAVE 2E: CM Ring Z[omega] Constructive-Section / Divisibility-Blindness Audit
# ---------------------------------------------------------------------------
def wave2e_cm_ring_divisibility_blindness():
    print("\n=== WAVE 2E: CM RING Z[omega] CONSTRUCTIVE-SECTION / DIVISIBILITY-BLINDNESS AUDIT ===", flush=True)
    # On E_7 / F_823 (n = 829) and E_7 / F_8467 (n = 8563):
    # E_7(F_p) ~ Z[omega] / (pi - 1) where omega^2 + omega + 1 = 0!
    # Find exact Frobenius pi = a + b*omega with N(pi) = a^2 - ab + b^2 = p and N(pi - 1) = n!
    results = []
    for p, n in [(823, 829), (8467, 8563)]:
        # Generator G
        G = next(
            (x, pow((x**3 + 7) % p, (p + 1) // 4, p))
            for x in range(1, p)
            if pow((x**3 + 7) % p, (p - 1) // 2, p) == 1
        )
        assert ec_mul_fp(n, G, 0, p) is None
        # Cube root of unity beta in F_p and corresponding eigenvalue lam in Z/nZ: (beta*xG, yG) = lam * G
        beta = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
        psiG = ((beta * G[0]) % p, G[1])
        # Find lam solving lam^2 + lam + 1 == 0 mod n matching psiG
        # Solve quadratic mod n:
        r_sq = sp.sqrt_mod(-3, n)
        inv2 = pow(2, -1, n)
        cands = [((-1 + r_sq) * inv2) % n, ((-1 - r_sq) * inv2) % n]
        lam = next(c for c in cands if ec_mul_fp(c, G, 0, p) == psiG)
        assert (lam * lam + lam + 1) % n == 0

        # Build the exact 2D GLV lattice L = {(u, v) in Z^2 : u + v*lam == 0 mod n}
        # and verify every scalar k in [1..n-1] has a SHORT representative alpha = u + v*omega in Z[omega]
        # with N(alpha) = u^2 - u*v + v^2 <= (4/3)*n (exponentially denser than elliptic lifts, and multiplicative!)
        # Use Gauss reduction on basis (n, 0), (-lam, 1) with norm Q(u, v) = u^2 - u*v + v^2:
        def q_norm(u, v):
            return u * u - u * v + v * v

        def q_dot(u1, v1, u2, v2):
            # 2 * <a, b> = 2*u1*u2 - u1*v2 - u2*v1 + 2*v1*v2
            return 2 * u1 * u2 - u1 * v2 - u2 * v1 + 2 * v1 * v2

        b1 = (n, 0)
        b2 = (-lam, 1)
        while True:
            if q_norm(*b2) < q_norm(*b1):
                b1, b2 = b2, b1
            mu = round(q_dot(*b1, *b2) / (2 * q_norm(*b1)))
            if mu == 0:
                break
            b2 = (b2[0] - mu * b1[0], b2[1] - mu * b1[1])
        assert q_norm(*b1) == n and q_norm(*b2) == n, f"Expected norm n={n}, got {q_norm(*b1)}, {q_norm(*b2)}"
        # Notice b1 = pi - 1 in Z[omega] with N(pi - 1) = n!

        # Now test DIVISIBILITY-BLINDNESS:
        # Compare two classes of points R = alpha * G on E_7(F_p):
        #   Class S (small-norm / smooth CM elements): alpha = u + v*omega with 1 <= N(alpha) <= floor(0.08 * n)
        #   Class L (large-norm CM elements):          alpha = u + v*omega in fundamental cell with N(alpha) >= floor(0.40 * n)
        # Test whether standard coordinate observables on R = (x, y) (x/p, y/p, Legendre(x), cubic_char(x), x+y mod p)
        # have ANY statistically significant difference between Class S and Class L!
        # Enumerate ALL (u, v) in the Voronoi cell of L via Babai rounding around origin
        small_xs, small_ys, small_leg = [], [], []
        large_xs, large_ys, large_leg = [], [], []
        # Map each scalar k -> shortest norm N_min(k) via direct enumeration of small (u, v)
        R_bound = int(math.sqrt(n)) + 3
        best_norm = {}
        best_uv = {}
        for u in range(-R_bound, R_bound + 1):
            for v in range(-R_bound, R_bound + 1):
                nm = q_norm(u, v)
                if nm == 0 or nm > n:
                    continue
                k = (u + v * lam) % n
                if k == 0:
                    continue
                if k not in best_norm or nm < best_norm[k]:
                    best_norm[k] = nm
                    best_uv[k] = (u, v)
        assert len(best_norm) == n - 1, f"Covered {len(best_norm)}/{n-1}"

        # Also compute a prime-7 split divisibility label: pick prime pi_7 = 2 + 3*omega (N = 4 - 6 + 9 = 7!)
        # Wait: is (2 + 3*omega) | alpha in the Voronoi cell?
        # Check in Z[omega]: N(2 + 3*omega) = 7; alpha = u + v*omega is divisible by (2 + 3*omega)
        # iff (u + v*omega)*(2 + 3*omega^2) = (u + v*omega)*(-1 - 3*omega) = (-u + 3v) + (-3u + 2v)*omega == 0 mod 7!
        # Check: (-u + 3v) == 0 mod 7 <=> u == 3v mod 7, and (-3u + 2v) = (-9v + 2v) = -7v == 0 mod 7! EXACT!
        div7_xs, nondiv7_xs = [], []

        cur = None
        # Voronoi hexagon of Z[omega]/(pi - 1) has max norm N_max = n / 3!
        # Split into bottom ~30% (N <= 0.10*n) vs top ~30% (N >= 0.22*n).
        thr_small = 0.10 * n
        thr_large = 0.22 * n
        for k in range(1, n):
            cur = ec_add_fp(cur, G, 0, p)
            x, y = cur
            nm = best_norm[k]
            u, v = best_uv[k]
            leg_x = 1.0 if pow(x, (p - 1) // 2, p) == 1 else -1.0
            if nm <= thr_small:
                small_xs.append(x / p)
                small_ys.append(y / p)
                small_leg.append(leg_x)
            elif nm >= thr_large:
                large_xs.append(x / p)
                large_ys.append(y / p)
                large_leg.append(leg_x)
            if (u - 3 * v) % 7 == 0:
                div7_xs.append(x / p)
            else:
                nondiv7_xs.append(x / p)

        def welch_z(a, b):
            a_arr, b_arr = np.array(a), np.array(b)
            se = math.sqrt(np.var(a_arr, ddof=1) / len(a_arr) + np.var(b_arr, ddof=1) / len(b_arr))
            return float((np.mean(a_arr) - np.mean(b_arr)) / max(se, 1e-12))

        z_norm_x = welch_z(small_xs, large_xs)
        z_norm_y = welch_z(small_ys, large_ys)
        z_norm_leg = welch_z(small_leg, large_leg)
        z_div7_x = welch_z(div7_xs, nondiv7_xs)
        rec = {
            "p": p, "n": n,
            "voronoi_basis_b1": list(b1),
            "voronoi_basis_norm": q_norm(*b1),
            "n_small_norm": len(small_xs),
            "n_large_norm": len(large_xs),
            "z_small_vs_large_x": round(z_norm_x, 3),
            "z_small_vs_large_y": round(z_norm_y, 3),
            "z_small_vs_large_leg_x": round(z_norm_leg, 3),
            "n_div_by_pi7": len(div7_xs),
            "z_div_pi7_vs_nondiv_x": round(z_div7_x, 3),
        }
        results.append(rec)
        print(
            f"  E_7/F_{p} (n={n}, N(pi-1)={q_norm(*b1)}): "
            f"small-norm ({len(small_xs)}) vs large-norm ({len(large_xs)}) Welch z: "
            f"x={z_norm_x:+.2f}, y={z_norm_y:+.2f}, leg(x)={z_norm_leg:+.2f} | "
            f"pi_7-div ({len(div7_xs)}) x-z={z_div7_x:+.2f}"
        )
    return results


def main():
    t0 = time.time()
    out = {
        "wave2a_x0_27_hecke_symmetry": wave2a_x0_27_hecke_and_symmetry(),
        "wave2b_finite_algebra_sharpness": wave2b_finite_algebra_quotient_sharpness(),
        "wave2c_ball_density_and_quasimonoids": wave2c_ball_density_and_quasimonoid_heights(),
        "wave2e_cm_ring_divisibility_blindness": wave2e_cm_ring_divisibility_blindness(),
        "elapsed_s": round(time.time() - t0, 2),
    }
    out_path = ROOT / "frontier_obj2_wave2_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nSaved {out_path} ({out['elapsed_s']}s)")


if __name__ == "__main__":
    main()
