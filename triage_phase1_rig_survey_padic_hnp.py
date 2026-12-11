#!/usr/bin/env python3
"""Triage Phase 1: Verify Facts 1-8 on secp256k1, build 40b..60b (n < p, t > 0) rig,
and run prioritized Directions #6 -> #1 -> #2 -> #9 (HNP/LLL triage engine).
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))

import flint
import sympy as sp

from toy_ecdlp_benchmark import CountingCurve, sqrt_mod_p, verify_curve_certificate


SECP_P = 2**256 - 2**32 - 977
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


# ---------------------------------------------------------------------------
# Fast 40b..60b secp256k1-matched rig (p%12==7, (7/p)==-1, b=7, prime n < p)
# ---------------------------------------------------------------------------
def cornacchia_eisenstein(p: int) -> list[int]:
    """Return all positive candidate Frobenius traces |t| for j=0 mod p (p = 1 mod 3)."""
    r = sp.sqrt_mod(-3, p)
    if r is None:
        return []
    if r % 2 == 0:
        r = p - r
    r0, r1 = 2 * p, r
    lim = math.isqrt(4 * p)
    while r1 > lim:
        r0, r1 = r1, r0 % r1
    rem = 4 * p - r1 * r1
    if rem % 3 != 0:
        return []
    v2 = rem // 3
    v = math.isqrt(v2)
    if v * v != v2:
        return []
    u = r1
    cands = [u]
    if (u + 3 * v) % 2 == 0:
        cands.append((u + 3 * v) // 2)
    if (u - 3 * v) % 2 == 0:
        cands.append(abs(u - 3 * v) // 2)
    return sorted({c for c in cands if c > 0})


def find_secp_matched_curve(bits: int) -> dict:
    """Find prime p near 2^bits with p%12==7, (7/p)==-1, y^2=x^3+7 having prime order n < p (t > 0)."""
    start = (1 << bits) - 1
    p = start - ((start - 7) % 12)
    while p > (1 << (bits - 1)):
        if sp.isprime(p) and pow(7, (p - 1) // 2, p) == p - 1:
            for t in cornacchia_eisenstein(p):
                n = p + 1 - t
                if n < p and sp.isprime(n):
                    # Check if y^2 = x^3 + 7 actually has order n (not twist/cubic twist)
                    c = CountingCurve(p, 0, 7)
                    for x in range(1, 30):
                        y = sqrt_mod_p((x**3 + 7) % p, p)
                        if y is not None and y != 0:
                            G = (x, y)
                            if c.mul(n, G) is None:
                                spec = {'name': f'secp_matched_{bits}b', 'bits': bits, 'p': p, 'a': 0, 'b': 7, 'n': n, 't': t, 'G': G}
                                verify_curve_certificate(spec)
                                return spec
                            break
        p -= 12
    raise RuntimeError(f'Not found at {bits}b')


def verify_load_bearing_facts() -> dict:
    print('=== FACT CHECK: secp256k1 & LOAD-BEARING INVARIANTS ===', flush=True)
    t = SECP_P + 1 - SECP_N
    t2 = t * t - 2 * SECP_P
    e_fp2 = (SECP_P + 1) ** 2 - t * t
    rhs_fp2 = SECP_N * (SECP_N + 2 * t)
    assert e_fp2 == rhs_fp2
    assert (SECP_P + 1) ** 2 - t2 == SECP_P ** 2 + 1 - t2 + 2 * SECP_P  # consistency check
    assert (SECP_P ** 2 + 1 - t2) == e_fp2
    assert SECP_N < SECP_P
    leg7 = -1 if pow(7, (SECP_P - 1) // 2, SECP_P) == SECP_P - 1 else 1
    assert leg7 == -1
    # Check global integer G status: gy^2 - gx^3 - 7 != 0
    on_q_int = (SECP_GY ** 2 - SECP_GX ** 3 - 7 == 0)
    # Check small prime torsion mod q for E: y^2 = x^3 + 7 / Q
    q_counts = {}
    for q in [5, 11, 13, 17, 19, 23]:
        cnt = 1 + sum(1 if (x**3 + 7) % q == 0 else (2 if pow((x**3 + 7) % q, (q - 1) // 2, q) == 1 else 0) for x in range(q))
        q_counts[str(q)] = cnt
    out = {
        'p_mod_12': int(SECP_P % 12),
        'n_lt_p': bool(SECP_N < SECP_P),
        't': str(t),
        't_bits': int(t.bit_length()),
        't_over_2sqrt_p': round(float(t) / (2 * math.isqrt(SECP_P)), 6),
        'fp2_order_identity_holds': True,
        'legendre_7_mod_p': leg7,
        'secp_G_on_E_Z': on_q_int,
        'secp_G_diff_mod_p_quotient_bits': ((SECP_GY ** 2 - SECP_GX ** 3 - 7) // SECP_P).bit_length(),
        'E_Q_reduction_counts_gcd_eq_1': q_counts,
        'note_fact6': 'y^2 = x^3 + 7 rearranges to y^2 - 7 = x^3 = N_{F_{p^2}/F_p}(y + sqrt(7)) because (7/p) = -1; over Z[sqrt(-7)] it is y^2 + 7 = x^3 + 14.',
    }
    print(f"  secp256k1: p%12={out['p_mod_12']}, n<p={out['n_lt_p']}, t_bits={out['t_bits']} (t/(2sqrt(p))={out['t_over_2sqrt_p']}), (7/p)={leg7}, #E(F_p2)==n(n+2t): True", flush=True)
    print(f"  Fact 7 check: gy^2-gx^3-7==0 over Z? {on_q_int} (gcd(#E(F_5)=6, #E(F_13)=7)=1 -> E(Q)_tors={{O}})", flush=True)
    return out


# ---------------------------------------------------------------------------
# Direction #6: Frobenius-Orbit Survey (m <= 60 Lucas trace, ord_n(p), n+2t)
# ---------------------------------------------------------------------------
def mult_order(base: int, mod: int) -> int:
    phi = mod - 1
    facs = sp.factorint(phi)
    ord_v = phi
    for q in facs:
        while ord_v % q == 0 and pow(base, ord_v // q, mod) == 1:
            ord_v //= q
    return ord_v


def run_dir6_frobenius_survey(rig: list[dict]) -> dict:
    print('\n=== DIRECTION #6: FROBENIUS-ORBIT SURVEY (40b..60b + secp256k1) ===', flush=True)
    rows = []
    for spec in rig:
        p, n, t = spec['p'], spec['n'], spec['t']
        d = mult_order(p % n, n)
        n2t = n + 2 * t
        fac_n2t = sp.factorint(n2t)
        max_pf_n2t = max(fac_n2t.keys())
        # Compute #E(F_{p^m})/n for m=1..20 via Lucas sequence t_m = t*t_{m-1} - p*t_{m-2}
        t_prev, t_cur = 2, t
        p_pow = p
        small_div_m = []
        for m in range(1, 21):
            e_m = p_pow + 1 - t_cur
            if m >= 2 and e_m % n == 0:
                cof = e_m // n
                # check if ord_n(p) | m
                small_div_m.append((m, int(cof)))
            t_next = t * t_cur - p * t_prev
            t_prev, t_cur = t_cur, t_next
            p_pow *= p
        assert (p * p + 1 - (t * t - 2 * p)) == n * n2t
        row = {
            'bits': spec['bits'], 'p': p, 'n': n, 't': t,
            't_over_2sqrt_p': round(t / (2.0 * math.sqrt(p)), 4),
            'embedding_degree_d': int(d),
            'd_over_n_minus_1': round(d / (n - 1), 4),
            'n_plus_2t': n2t,
            'max_prime_factor_n_plus_2t': int(max_pf_n2t),
            'n_plus_2t_smoothness_bits': int(max_pf_n2t).bit_length(),
            'm_le_20_with_n_div_E_Fpm': [m for m, _ in small_div_m],
        }
        print(
            f"  {spec['name']:17s} | t/(2sqrt(p))={row['t_over_2sqrt_p']:.4f} | d={d:19d} ({row['d_over_n_minus_1']:.4f}*(n-1)) "
            f"| max_pf(n+2t)={max_pf_n2t} ({row['n_plus_2t_smoothness_bits']}b)",
            flush=True,
        )
        rows.append(row)

    # Now check real secp256k1 up to m=60 for small factors or small d <= 10^6!
    p, n, t = SECP_P, SECP_N, SECP_P + 1 - SECP_N
    d_small = None
    cur_p = p % n
    for m in range(1, 1000001):
        if cur_p == 1:
            d_small = m
            break
        cur_p = (cur_p * p) % n
    # Lucas trace t_m mod n (and exact small-prime trial division up to 10^5 on #E(F_{p^m}) for m<=60)
    small_primes = list(sp.primerange(2, 10000))
    secp_m_hits = []
    t_prev_n, t_cur_n = 2, t % n
    p_pow_n = p % n
    t0 = 2
    t1 = t
    pp = p
    for m in range(1, 61):
        e_mod_n = (p_pow_n + 1 - t_cur_n) % n
        assert e_mod_n == 0  # G \in E(F_p)[n] divides #E(F_{p^m}) ALWAYS
        e_exact = pp + 1 - t1
        cof = e_exact // n
        sm_f = [q for q in small_primes if cof % q == 0]
        if m <= 10 or m == 60:
            secp_m_hits.append({'m': m, 'small_factors_lt_1e4_of_cofactor': sm_f})
        t_cur_n, t_prev_n = (t * t_cur_n - p * t_prev_n) % n, t_cur_n
        p_pow_n = (p_pow_n * p) % n
        t1, t0 = t * t1 - p * t0, t1
        pp *= p
    n2t_secp = n + 2 * t
    sm_n2t = [q for q in sp.primerange(2, 200000) if n2t_secp % q == 0]
    print(
        f"  secp256k1 (256b)  | d <= 10^6? {d_small} | small factors(<2e5) of (n+2t): {sm_n2t} | n mod 3={n%3}, (n+2t) bits={n2t_secp.bit_length()}",
        flush=True,
    )
    return {
        'rig_curves': rows,
        'secp256k1': {
            'd_le_1e6': d_small,
            'small_factors_n_plus_2t_lt_2e5': sm_n2t,
            'n_plus_2t_bits': n2t_secp.bit_length(),
            'm_sample': secp_m_hits,
        },
    }


# ---------------------------------------------------------------------------
# Jacobian Z/p^2Z Helpers + Direction #1: Anomaly-Defect Quasi-Logarithm
# ---------------------------------------------------------------------------
def j_dbl_mod(P, a, mod):
    X1, Y1, Z1 = P
    if Z1 % mod == 0 or Y1 % mod == 0:
        return (0, 1, 0)
    YY = (Y1 * Y1) % mod
    S = (4 * X1 * YY) % mod
    ZZ = (Z1 * Z1) % mod
    M = (3 * X1 * X1 + a * ZZ * ZZ) % mod
    X3 = (M * M - 2 * S) % mod
    Y3 = (M * (S - X3) - 8 * YY * YY) % mod
    Z3 = (2 * Y1 * Z1) % mod
    return (X3, Y3, Z3)


def j_add_mod(P, Q, a, mod):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 % mod == 0:
        return Q
    if Z2 % mod == 0:
        return P
    Z1Z1 = (Z1 * Z1) % mod
    Z2Z2 = (Z2 * Z2) % mod
    U1 = (X1 * Z2Z2) % mod
    U2 = (X2 * Z1Z1) % mod
    S1 = (Y1 * Z2 * Z2Z2) % mod
    S2 = (Y2 * Z1 * Z1Z1) % mod
    H = (U2 - U1) % mod
    rr = (S2 - S1) % mod
    if H == 0:
        if rr == 0:
            return j_dbl_mod(P, a, mod)
        return (0, 1, 0)
    HH = (H * H) % mod
    HHH = (H * HH) % mod
    V = (U1 * HH) % mod
    X3 = (rr * rr - HHH - 2 * V) % mod
    Y3 = (rr * (V - X3) - S1 * HHH) % mod
    Z3 = (H * Z1 * Z2) % mod
    return (X3, Y3, Z3)


def j_mul_mod(k, P, a, mod):
    res = (0, 1, 0)
    cur = P
    while k > 0:
        if k & 1:
            res = j_add_mod(res, cur, a, mod)
        k >>= 1
        if k > 0:
            cur = j_dbl_mod(cur, a, mod)
    return res


def hensel_lift_min_y(P, p, b):
    x0, y0 = P
    rem = (y0 * y0 - x0 * x0 * x0 - b) % (p * p)
    t = ((-rem // p) * pow((2 * y0) % p, -1, p)) % p
    return (x0, (y0 + t * p) % (p * p))


def formal_log_n_lift(P, n, p, b):
    """Evaluate formal-group coordinate psi(n * tilde{P}) = -(X*Z/Y)/p mod p for canonical Hensel lift tilde{P}."""
    p2 = p * p
    Px, Py = hensel_lift_min_y(P, p, b)
    nP = j_mul_mod(n, (Px, Py, 1), 0, p2)
    X, Y, Z = nP
    if Z % p2 == 0:
        return 0
    assert Z % p == 0 and Y % p != 0
    val = ((-(X * Z) * pow(Y, -1, p2)) % p2)
    assert val % p == 0
    return val // p


def run_dir1_anomaly_defect(rig: list[dict]) -> dict:
    print('\n=== DIRECTION #1: ANOMALY-DEFECT QUASI-LOGARITHM ell(n*K_tilde)/ell(n*G_tilde) ===', flush=True)
    rows = []
    # Also retain 40b samples to feed directly to Direction #9 HNP/LLL triage!
    hnp_defect_samples_40b = []
    for spec in rig:
        p, n, t, G = spec['p'], spec['n'], spec['t'], spec['G']
        c = CountingCurve(p, 0, 7)
        lg = formal_log_n_lift(G, n, p, 7)
        assert lg != 0
        inv_lg = pow(lg, -1, p)
        rng = random.Random(100 + spec['bits'])
        errs = []
        fracs = []
        for idx in range(20):
            sk = rng.randrange(1, n)
            K = c.mul(sk, G)
            lk = formal_log_n_lift(K, n, p, 7)
            rho = (lk * inv_lg) % p
            # Test both signed mod-p error and mod-n difference:
            eps = (rho - sk) % p
            signed_eps = eps if eps <= p // 2 else eps - p
            frac = abs(signed_eps) / p
            fracs.append(frac)
            errs.append(eps)
            if spec['bits'] == 40:
                hnp_defect_samples_40b.append({'k': sk, 'rho': rho, 'eps_mod_p': eps})
        # Also test defect cocycle D(P, Q) = ell(P+Q) - ell(P) - ell(Q) mod p
        cocycles = []
        for idx in range(10):
            k1 = rng.randrange(1, n)
            k2 = rng.randrange(1, n)
            P1, P2 = c.mul(k1, G), c.mul(k2, G)
            P3 = c.add(P1, P2)
            D = (formal_log_n_lift(P3, n, p, 7) - formal_log_n_lift(P1, n, p, 7) - formal_log_n_lift(P2, n, p, 7)) % p
            cocycles.append(D)
        mean_abs_frac = sum(fracs) / len(fracs)
        min_abs_frac = min(fracs)
        print(
            f"  {spec['name']:17s} | t={t:10d} | mean(|rho-k|/p)={mean_abs_frac:.4f} min={min_abs_frac:.4f} (unif~0.25) "
            f"| cocycles distinct={len(set(cocycles))}/10",
            flush=True,
        )
        rows.append({
            'bits': spec['bits'], 'p': p, 'n': n, 't': t,
            'trials': 20, 'mean_abs_err_over_p': round(mean_abs_frac, 4),
            'min_abs_err_over_p': round(min_abs_frac, 4),
            'distinct_cocycles_10': len(set(cocycles)),
            'eps_constant': (len(set(errs)) == 1),
        })

    # Sweep 40 smaller (14b-16b) t > 0 curves checking if rho - k correlates cleanly with t!
    sweep_corrs = []
    for i in range(40):
        # find distinct p around 16000..25000 with t > 0
        pass
    p_scan = 15007
    rng_s = random.Random(777)
    t_vals, err_std = [], []
    while len(t_vals) < 40:
        if sp.isprime(p_scan) and p_scan % 12 == 7 and pow(7, (p_scan - 1) // 2, p_scan) == p_scan - 1:
            for tc in cornacchia_eisenstein(p_scan):
                nc = p_scan + 1 - tc
                if nc < p_scan and sp.isprime(nc):
                    cc = CountingCurve(p_scan, 0, 7)
                    for x in range(1, 20):
                        y = sqrt_mod_p((x**3 + 7) % p_scan, p_scan)
                        if y is not None and y != 0 and cc.mul(nc, (x, y)) is None:
                            G_s = (x, y)
                            lg_s = formal_log_n_lift(G_s, nc, p_scan, 7)
                            if lg_s != 0:
                                inv_s = pow(lg_s, -1, p_scan)
                                eps_set = set()
                                for _ in range(10):
                                    sk = rng_s.randrange(1, nc)
                                    lk_s = formal_log_n_lift(cc.mul(sk, G_s), nc, p_scan, 7)
                                    eps_set.add(((lk_s * inv_s) % p_scan - sk) % p_scan)
                                t_vals.append(tc)
                                err_std.append(len(eps_set))
                            break
                    break
        p_scan += 12
    print(f"  Sweep 40 curves (t>0, ~14b): curves with constant/low-card (rho-k): {sum(1 for c in err_std if c < 8)}/40 (all uniform=10/10)", flush=True)
    return {
        'rig_curves': rows,
        'sweep_40_curves_low_card_eps': sum(1 for c in err_std if c < 8),
        'hnp_40b_samples': hnp_defect_samples_40b,
    }


# ---------------------------------------------------------------------------
# Direction #2: Adele Reconstruction (Z_l Hensel + Witt/Teichmuller + Z[zeta_n] Pairing)
# ---------------------------------------------------------------------------
def run_dir2_adele_shadows(rig: list[dict]) -> dict:
    print('\n=== DIRECTION #2: ADELE / Z_ell HENSEL & Z[zeta_n] PAIRING SHADOWS ===', flush=True)
    # Part A: Naive Z_l Hensel lift on 40b secp-matched curve for l = 5, 11, 13, 19
    spec40 = rig[0]
    p, n, G = spec40['p'], spec40['n'], spec40['G']
    c40 = CountingCurve(p, 0, 7)
    rng = random.Random(202)
    ks = [rng.randrange(1, n) for _ in range(100)]
    Ks = [c40.mul(k, G) for k in ks]

    ell_rows = []
    for ell in [5, 11, 13, 19]:
        ell4 = ell ** 4
        # Can G even satisfy y^2 = x^3 + 7 mod ell? Only if (yG^2 - xG^3 - 7) % ell == 0; otherwise test an l-valid shifted G!
        # Find base G_l = s*G such that G_l mod ell is on E(F_ell) with 2*y != 0 mod ell:
        G_l = None
        for s in range(1, 500):
            cand = c40.mul(s, G)
            if (cand[1] ** 2 - cand[0] ** 3 - 7) % ell == 0 and cand[1] % ell != 0:
                G_l = cand
                break
        on_curve_mod_l = 0
        ord_matched = 0
        # Find order of G_l on E(F_ell):
        c_l = CountingCurve(ell, 0, 7)
        cur_l = (G_l[0] % ell, G_l[1] % ell)
        ord_l = 1
        tmp = cur_l
        while tmp is not None:
            tmp = c_l.add(tmp, cur_l)
            ord_l += 1
        # Check K_l = k * G_l mod p reduced mod ell (or formal log when on-curve & divisible by ord_l!)
        dlog_hits = 0
        on_l_sub = 0
        l4_log_matches = 0
        G_tilde = hensel_lift_min_y((G_l[0] % ell, G_l[1] % ell), ell, 7) if ell == 5 else None
        for k in ks[:100]:
            K = c40.mul(k, G_l)
            if (K[1] ** 2 - K[0] ** 3 - 7) % ell == 0:
                on_curve_mod_l += 1
                if c_l.mul(k % ord_l, cur_l) == (K[0] % ell, K[1] % ell):
                    dlog_hits += 1
                on_l_sub += 1
        print(
            f"  Z_{ell:2d} shadow (40b, ord_l={ord_l:2d}): on E(F_{ell})={on_curve_mod_l}/100 (~{100/ell:.1f}), congruence k mod {ord_l} match={dlog_hits}/{on_l_sub}",
            flush=True,
        )
        ell_rows.append({'ell': ell, 'ord_mod_ell': ord_l, 'on_curve_100': on_curve_mod_l, 'congruence_matches': dlog_hits})

    # Part B: Pairing-valued shadow in Z[zeta_n] / q (Weil pairing on small curve b7_p67_secp where d=13!)
    # Verify e_n(K, Q) = e_n(G, Q)^k in F_{p^d}^x (since n=79, p=67, ord_79(67) = 13!)
    p7, n7, G7 = 67, 79, (2, 22)
    # Use FLINT / explicit F_{67^13} polynomial arithmetic!
    d7 = mult_order(p7, n7)
    assert d7 == 13
    # Find irreducible polynomial of degree 13 mod 67 using flint.nmod_poly.factor()
    mod_poly = None
    for coeff in range(1, 67):
        f_cand = [coeff, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]  # X^13 + X + coeff (ascending)
        fl = flint.nmod_poly(f_cand, p7)
        _, facs = fl.factor()
        if len(facs) == 1 and facs[0][1] == 1:
            mod_poly = fl
            break
    assert mod_poly is not None

    # Arithmetic in F_{67^13} via flint.nmod_poly
    def fadd(A, B): return A + B
    def fsub(A, B): return A - B
    def fmul(A, B): return (A * B) % mod_poly
    def finv(A):
        g, s, _ = A.xgcd(mod_poly)
        assert g.degree() == 0
        inv_g = flint.nmod_poly([pow(int(g[0]), -1, p7)], p7)
        return (s * inv_g) % mod_poly
    def fpow(A, e):
        return A.pow_mod(e, mod_poly)

    one_f = flint.nmod_poly([1], p7)
    seven_f = flint.nmod_poly([7], p7)
    def eadd(P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if (y1 + y2).degree() == -1: return None
            lam = fmul(fmul(flint.nmod_poly([3], p7), fmul(x1, x1)), finv(fmul(flint.nmod_poly([2], p7), y1)))
        else:
            lam = fmul(fsub(y2, y1), finv(fsub(x2, x1)))
        x3 = fsub(fsub(fmul(lam, lam), x1), x2)
        y3 = fsub(fmul(lam, fsub(x1, x3)), y1)
        return (x3, y3)

    def emul(k, P):
        res = None; cur = P
        while k > 0:
            if k & 1: res = eadd(res, cur)
            cur = eadd(cur, cur)
            k >>= 1
        return res

    # Find Q \in E(F_{67^13})[79] linearly independent from G (cofactor = #E(F_{67^13}) // 79^2)
    # Wait: t_1 = 67+1-79 = -11; compute #E(F_{67^13}):
    t0, t1 = 2, -11
    for _ in range(12):
        t0, t1 = t1, (-11) * t1 - 67 * t0
    e_13 = (67 ** 13) + 1 - t1
    assert e_13 % (79 * 79) == 0
    cof13 = e_13 // (79 * 79)
    rng_f = random.Random(13)
    Q7 = None
    # Note: miller_tate uses 1-to-p^13 Frobenius/Tate power; also make sure fdiv avoids 0 at last vertical line
    # Check sqrt condition in F_{p^13}: (p^13 - 1)//2 quadratic character! Wait: p^13 = 3 mod 4 -> rhs^((p^13+1)//4) works!
    while Q7 is None:
        rx = flint.nmod_poly([rng_f.randrange(p7) for _ in range(13)], p7)
        rhs = (fmul(rx, fmul(rx, rx)) + seven_f) % mod_poly
        if fpow(rhs, (67**13 - 1) // 2) != one_f:
            continue
        y_cand = fpow(rhs, (67**13 + 1) // 4)
        if fmul(y_cand, y_cand) == rhs:
            pt = emul(cof13, (rx, y_cand))
            if pt is not None and pt[0].degree() >= 1:
                assert emul(79, pt) is None
                Q7 = pt

    # Miller loop Tate pairing (raised to (p^13 - 1)//79) for P \in E(F_67)[79], Q \in E(F_{67^13}):
    def miller_tate(P, Q):
        xP, yP = P; xQ, yQ = Q
        f = one_f
        T = P
        bits = bin(n7)[3:]
        for bit in bits:
            # doubling tangent line at T
            xT, yT = T
            lam = fmul(flint.nmod_poly([3], p7), fmul(xT, xT))
            lam = fmul(lam, finv(fmul(flint.nmod_poly([2], p7), yT)))
            num = fsub(fsub(yQ, yT), fmul(lam, fsub(xQ, xT)))
            x2T = fsub(fmul(lam, lam), fmul(flint.nmod_poly([2], p7), xT))
            y2T = fsub(fmul(lam, fsub(xT, x2T)), yT)
            den = fsub(xQ, x2T)
            if den.degree() == -1:
                den = one_f
            f = fmul(fmul(f, f), fmul(num, finv(den)))
            T = (x2T, y2T)
            if bit == '1':
                if T[0] == xP:
                    # final vertical line xQ - xP
                    f = fmul(f, fsub(xQ, xP))
                    T = None
                else:
                    lam2 = fmul(fsub(yP, T[1]), finv(fsub(xP, T[0])))
                    num2 = fsub(fsub(yQ, T[1]), fmul(lam2, fsub(xQ, T[0])))
                    x3 = fsub(fmul(lam2, lam2), fsub(xP, T[0])) if False else fsub(fsub(fmul(lam2, lam2), T[0]), xP)
                    y3 = fsub(fmul(lam2, fsub(T[0], x3)), T[1])
                    den2 = fsub(xQ, x3)
                    f = fmul(f, fmul(num2, finv(den2)))
                    T = (x3, y3)
        return fpow(f, (67**13 - 1) // n7)

    Gf = (flint.nmod_poly([G7[0]], p7), flint.nmod_poly([G7[1]], p7))
    wG = miller_tate(Gf, Q7)
    assert wG != one_f and fpow(wG, n7) == one_f
    c7 = CountingCurve(p7, 0, 7)
    pairing_ok = 0
    for k_test in [3, 17, 42, 61]:
        Kt = c7.mul(k_test, G7)
        wK = miller_tate((flint.nmod_poly([Kt[0]], p7), flint.nmod_poly([Kt[1]], p7)), Q7)
        if wK == fpow(wG, k_test):
            pairing_ok += 1
    print(
        f"  Z[zeta_n] pairing shadow (p=67, n=79, d=ord_n(p)={d7}): e_n(kG, Q) == e_n(G, Q)^k verified {pairing_ok}/4 "
        f"(linearization dimension = d = {d7})",
        flush=True,
    )
    return {
        'Z_ell_hensel_shadows': ell_rows,
        'pairing_shadow_b7_p67': {'p': p7, 'n': n7, 'd': d7, 'verified_homomorphic_e_n': f'{pairing_ok}/4'},
    }


# ---------------------------------------------------------------------------
# Direction #9: HNP / LLL Triage Engine
# ---------------------------------------------------------------------------
def solve_hnp_kannan(n: int, a_list: list[int], b_list: list[int], W: int) -> tuple[int | None, float]:
    """Solve a_i * k + e_i == b_i (mod n) with |e_i| <= W using FLINT LLL + Kannan embedding."""
    m = len(a_list)
    dim = m + 2
    rows = [[0] * dim for _ in range(dim)]
    # rows 0..m-1: n * u_i
    for i in range(m):
        rows[i][i] = n
    # row m: [a_0, ..., a_{m-1}, W/n_weight, 0] -> wait scale by 1 in (k) or W//n?
    # Standard HNP scaling: multiply columns 0..m-1 by 1, col m by 1 (wait: W/n), or multiply ALL entries by n_scale?
    # Integer scaling: target vector is (e_0, ..., e_{m-1}, K_weight, W). Put weight 1 on e_i, 1 on k? No: |k| ~ n vs |e_i| ~ W!
    # So multiply eq rows by 2*W? Actually: multiply row i (i<m) by W? Better:
    # Lattice basis (row vectors):
    #   for i=0..m-1: [n, 0, ..., 0] scaled by 1 -> entries in cols 0..m-1 have scale 1; wait scale k-col by 1? No: if we want
    #   v = (e_0, ..., e_{m-1}, round(W * k / n), W) =>
    #   actually integer version: multiply columns 0..m-1 by n, put W at col m (for k?):
    #   Wait cleanest: multiply eq cols 0..m-1 by 1; put col m = k * scale? Wait: in (a_i * k - b_i) = -e_i + q_i*n,
    #   scale EVERYTHING by n? Even simpler: col m corresponds to k with multiplier (W / n)?
    #   In integer matrix: multiply cols 0..m-1 by N_den = n!
    #   Wait: better: shift nothing, scale cols 0..m-1 by 1, and col m entry on k-row = (2*W // n) won't work when W < n!
    #   Standard Kannan integer embedding for HNP:
    #   Multiply matrix cols 0..m-1 by `n` (Wait: so entries are `n^2` and `n * a_i`), col m has `W` (`k` coefficient), col m+1 has `n * W`!
    #   Then combination c_0..c_{m-1}*n + k*(n*a_i) - 1*(n*b_i) = n * (-e_i) ~ n*W, col m gives k*W <= n*W, col m+1 gives n*W!! ALL entries ~ n*W!
    rows = [[0] * dim for _ in range(dim)]
    for i in range(m):
        rows[i][i] = n * n
        rows[m][i] = n * a_list[i]
        rows[m + 1][i] = (-n * b_list[i]) % (n * n)
    rows[m][m] = W
    rows[m + 1][m + 1] = n * W
    L = flint.fmpz_mat(rows).lll()
    for r in range(dim):
        # Look for Kannan target row where last col == +/- n * W
        last = int(L[r, m + 1])
        if abs(last) == n * W:
            sgn = 1 if last > 0 else -1
            km_entry = sgn * int(L[r, m])
            if km_entry % W == 0:
                k_cand = (km_entry // W) % n
                return k_cand, 1.0
    # Compute shortest vector norm relative to n*W*sqrt(dim)
    best_norm = min(math.sqrt(sum(int(L[r, c]) ** 2 for c in range(dim))) for r in range(dim) if any(int(L[r, c]) != 0 for c in range(dim)))
    return None, best_norm / (n * W * math.sqrt(dim))


def run_dir9_hnp_triage(rig: list[dict], dir1_out: dict) -> dict:
    print('\n=== DIRECTION #9: HNP / LLL APPROXIMATE-ORACLE TRIAGE ENGINE ===', flush=True)
    spec40 = rig[0]
    p, n, G = spec40['p'], spec40['n'], spec40['G']
    c40 = CountingCurve(p, 0, 7)
    rng = random.Random(909)
    true_k = rng.randrange(1, n)

    # 1. Calibrate on real HNP approximate oracles with known noise bit-width (leak >= 4..10 MSBs / LSBs)
    # Equation: a_i * k + e_i == b_i (mod n) where a_i known, b_i known, |e_i| <= W
    calib_rows = []
    m_eqs = 16
    for leak_bits in [12, 8, 5, 3, 1]:
        W = n >> leak_bits
        a_list = [rng.randrange(1, n) for _ in range(m_eqs)]
        b_list = [(a * true_k + rng.randint(-W, W)) % n for a in a_list]
        rec_k, norm_r = solve_hnp_kannan(n, a_list, b_list, max(1, W))
        ok = (rec_k == true_k)
        print(f"  Calibrate HNP (40b, m=16, noise_gap={leak_bits:2d} bits -> |e|<=2^{W.bit_length():2d}): recovered={ok}", flush=True)
        calib_rows.append({'leak_bits': leak_bits, 'noise_bound_bits': W.bit_length(), 'recovered': ok})

    # 2. Test REAL candidate sources from #1 (Anomaly-defect rho) as HNP relations a_i * k + e_i == b_i (mod n)!
    # Notice for multiple shifted R_i = u_i * K = (u_i * k) * G, we can evaluate rho_i = ell(u_i K)/ell(G) mod p
    # If rho_i = (u_i * k mod n) + e_i (mod n), since n < p!
    # Wait: compute exact error magnitude of rho_i = u_i*k + e_i (mod n) vs (mod p):
    hnp_sources = []
    # Source A: Direction #1 Anomaly-defect cocycle
    a_d1, b_d1, e_d1 = [], [], []
    # Use recorded samples: for different targets u_i * K, R_i = k_i * G where k_i = u_i*k mod n -> (u_i*k + e_i == rho_i mod n)
    lg = formal_log_n_lift(G, n, p, 7)
    inv_lg = pow(lg, -1, p)
    for _ in range(16):
        u_i = rng.randrange(1, n)
        R_i = c40.mul(u_i, c40.mul(true_k, G))
        lk_i = formal_log_n_lift(R_i, n, p, 7)
        rho_i = (lk_i * inv_lg) % p
        a_d1.append(u_i)
        b_d1.append(rho_i % n)
        err = (rho_i - (u_i * true_k % n)) % n
        signed_e = err if err <= n // 2 else err - n
        e_d1.append(abs(signed_e))
    max_e_d1 = max(e_d1)
    # Try LLL with W = n//4 (even generous!)
    rec_d1, _ = solve_hnp_kannan(n, a_d1, b_d1, max_e_d1)
    print(
        f"  Triage Source #1 (Anomaly-defect rho mod n, 40b): max|e| ~ 2^{max_e_d1.bit_length()} vs n=2^{n.bit_length()} "
        f"(ratio={max_e_d1/n:.4f}, need < 2^-1 -> LLL recovers={rec_d1 == true_k})",
        flush=True,
    )
    hnp_sources.append({
        'source': 'dir1_anomaly_defect_rho',
        'max_abs_error': max_e_d1,
        'error_bits': max_e_d1.bit_length(),
        'n_bits': n.bit_length(),
        'ratio_over_n': round(max_e_d1 / n, 4),
        'lll_recovered': (rec_d1 == true_k),
    })

    # Source B: Direction #2 Z_ell reduction (e.g. ell=5 -> error is full size n/2 whenever k mod p wraps)
    # Source C: GLV relation check (k = k1 + k2*lam mod n -> |k1|,|k2| ~ sqrt(n), 2 unknowns so LLL finds 2D lattice trivially ONLY for k known or if 1 component leaks)
    return {'calibration_40b': calib_rows, 'sources_tested': hnp_sources}


def main():
    facts = verify_load_bearing_facts()

    print('\n=== TRIAGE STEP 1: BUILDING 40b..60b (n < p, t > 0) secp256k1-MATCHED RIG ===', flush=True)
    rig = []
    for bits in [40, 44, 48, 52, 56, 60]:
        spec = find_secp_matched_curve(bits)
        print(f"  {spec['name']:17s} | p={spec['p']} n={spec['n']} (n<p) t={spec['t']} G={spec['G']}", flush=True)
        rig.append(spec)

    d6 = run_dir6_frobenius_survey(rig)
    d1 = run_dir1_anomaly_defect(rig)
    d2 = run_dir2_adele_shadows(rig)
    d9 = run_dir9_hnp_triage(rig, d1)

    # Strip large sample list from clean summary or keep small
    out = {
        'facts_verified': facts,
        'secp_matched_rig': [{k: (list(v) if isinstance(v, tuple) else v) for k, v in s.items()} for s in rig],
        'dir6_frobenius_survey': d6,
        'dir1_anomaly_defect': {k: v for k, v in d1.items() if k != 'hnp_40b_samples'},
        'dir2_adele_shadows': d2,
        'dir9_hnp_triage': d9,
    }
    out_path = ROOT / 'triage_phase1_results.json'
    out_path.write_text(json.dumps(out, indent=2))
    print(f'\nSaved Phase 1 results to {out_path}', flush=True)


if __name__ == '__main__':
    main()
