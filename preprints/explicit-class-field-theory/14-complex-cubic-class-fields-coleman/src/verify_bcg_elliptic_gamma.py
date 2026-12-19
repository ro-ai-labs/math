"""Independent from-scratch Bergeron-Charollois-Garcia (BCG) elliptic gamma verifier
and blind degree-162 Phase-Free Balanced 7-Column LLL synthesizer for Paper 14.

Computes directly from the unimodular lattice geometry of K = Q[theta]/(theta^3 + theta - 1)
(ZERO Hecke L-function input!):
  1. Smoothed BCG elliptic gamma products P_{13, R, j} and P_{17, R, j} in 180-digit FLINT acb
     ball arithmetic across R in {1, 9, 27, 81} (degrees 6, 18, 54, 162).
  2. Exact two-prime unsmoothed complex product A_{R, j} = prod P_{13}^{a_k} P_{17}^{b_k}
     verifying BOTH modulus AND complex phase against u, A_1, A_2, A_3 to > 123 decimal digits!
  3. Blind end-to-end synthesis of (T_27, b_27) (degree 162) from pure real metrics r_{3, j}
     via the Balanced 7-Column Reduction Theorem + real cyclotomic unit preconditioning
     + mod-47^64 Hensel square-root extraction (verifying exact SHA-256 match!).
  4. Independent cross-check of 9 primitive (modulo conjugation) conductor-81 Hecke L'(0, chi * psi_27^k)
     against our Miller Backward ODE Hecke engine.

Usage:
  PYTHONPATH=.pylibs python3 -B preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/src/verify_bcg_elliptic_gamma.py [--max-R 81]
"""
import argparse
from decimal import Decimal, ROUND_CEILING
import json
import os
import time
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from flint import arb, acb, ctx, fmpz, fmpq, fmpz_mat, fmpz_poly, fmpq_poly, nmod_poly


def fmt_up(x, sig=4):
    """Format a nonnegative float rounded strictly UPWARD to `sig` significant digits."""
    d = Decimal(str(x))
    if d == 0:
        return "0.000e+00"
    exp = d.adjusted()
    q = Decimal(1).scaleb(exp - sig + 1)
    rounded = d.quantize(q, rounding=ROUND_CEILING)
    return f"{rounded:.{sig - 1}e}"

from verify_deg162_and_coleman41 import (
    T3_D31, b3_D31, T9_D31, b9_D31,
    decompress_T27_b27, minpoly_w,
)
from hecke_lfun_engine import KernelTable, build_cubic_dirichlet_coeffs


BEZOUT_A = [
    6, 3, 8, -6, 4, 4, -6, 8, -7,
    3, 6, -7, 8, 5, -3, 3, 5, 0,
    7, -7, 1, -3, 0, -7, -7, -1, -8,
]
BEZOUT_B = [
    -4, -3, -6, 4, -3, -3, 4, -6, 5,
    -2, -5, 5, -6, -4, 2, -2, -4, 0,
    -5, 5, 0, 2, 0, 5, 6, 1, 6,
]


def E_exp(z):
    return (2 * z).exp_pi_i()


def cubic_roots_D31(dps):
    ctx.dps = dps
    # Real root theta > 0 of x^3 + x - 1 = 0
    th = arb("0.6823278038280193")
    for _ in range(14):
        th -= (th**3 + th - 1) / (3 * th**2 + 1)
    # Monotonicity and a bracket certify the positive real root.
    xl, xu = th.lower(), th.upper()
    assert xl**3 + xl < 1 and xu**3 + xu > 1
    re = -th / 2
    im = (1 / th - re * re).sqrt()
    # Verify positive orientation of (1, theta, theta^2) under (iota_0, Re iota_1, Im iota_1).
    re2 = re * re - im * im
    im2 = 2 * re * im
    orient_det = (re - th) * im2 - (re2 - th * th) * im
    assert orient_det > 0
    t = acb(re, im)
    d = (-2 - t).sqrt()
    if abs(t + t * t + d) < 2:
        d = -d
    assert abs(t + t*t + d) > 2
    return th, t, d


def prepare_gamma_data(tau, sig, p, ht, terms, lo1, lo2):
    q = E_exp(p * tau)
    s = E_exp(p * sig)
    # Integer thresholds in units of 10^-5. Every omitted (j,k) has
    # p*(j*Im(tau) + k*Im(sig)) >= ht/10^5, including outside the box.
    assert 100000*tau.imag > lo1 > 0 and 100000*sig.imag > lo2 > 0
    assert 25*p*min(lo1,lo2) >= ht > 0
    rho = (-2*arb.pi()*ht/100000).exp()
    tail = 2*rho**terms/((terms+1)*(1-rho)*(1-abs(q))*(1-abs(s)))
    L = [
        (q**j) * (s**k)
        for j in range(25)
        for k in range(25)
        if p * (j * lo1 + k * lo2) < ht
    ]
    powers = L[:]
    a, b = q, s
    coeff = []
    for k in range(1, terms + 1):
        coeff.append((1 / ((1 - a) * (1 - b)) - sum(powers)) / k)
        powers = [x * y for x, y in zip(powers, L)]
        a *= q
        b *= s
    return L, coeff[::-1], tail


def gamma_log(A, B, data):
    L, coeff, _ = data
    num, den = acb(1), acb(1)
    for w in L:
        num *= 1 - B * w
        den *= 1 - A * w
    x, y = acb(0), acb(0)
    for c in coeff:
        x = x * A + c
        y = y * B + c
    return (num / den).log() + x * A - y * B


def smooth_log(A, B, p, ordinary, smoothed):
    return p * gamma_log(A, B, ordinary) - gamma_log(A**p, B**p, smoothed)


def _bcg_worker(args):
    """Evaluate a chunk of (x, y, z) triples for a given prime p in {13, 17} and level R."""
    p_smooth, R, dps, x_chunk = args
    ctx.dps = dps
    _, t, _ = cubic_roots_D31(dps)

    if p_smooth == 13:
        tau = (t - 3 * t * t) / (1 - 3 * t + 6 * t * t)
        sig = (-t * t) / (1 - 3 * t + 6 * t * t)
        ordinary = prepare_gamma_data(tau, sig, 1, 44000, 140, 8934, 6096)
        smoothed = prepare_gamma_data(tau, sig, 13, 79000, 78, 8934, 6096)
        cong = (-2, 1, 5)
    else:
        tau = (-t - 2 * t * t) / (1 + 2 * t + 6 * t * t)
        sig = (t * t) / (1 + 2 * t + 6 * t * t)
        ordinary = prepare_gamma_data(tau, sig, 1, 44000, 140, 6832, 4662)
        smoothed = prepare_gamma_data(tau, sig, 17, 79000, 78, 6832, 4662)
        cong = (-1, 6, 5)

    Q = 11 * R
    m = 1 if R == 1 else R // 3
    e_tau = [E_exp(k * tau / Q) for k in range(Q + 1)]
    e_sig = [E_exp(k * sig / Q) for k in range(Q + 1)]
    e_z = [E_exp(acb(k) / Q) for k in range(Q + 1)]
    e_ts = E_exp(tau + sig)

    # Discrete log table mod R base 2 up to sign
    if R > 1:
        dl = [None] * R
        pw = 1
        for j in range(m):
            dl[pw % R] = j
            dl[(-pw) % R] = j
            pw = (2 * pw) % R

    else:
        dl = None


    # Accumulate log(P_{p, R, j}) for each j in 0..m-1
    sums = [acb(0) for _ in range(m)]
    counts = [0] * m
    for x, h in x_chunk:
        y_start = (cong[1] * h) % 11
        z_start = (cong[2] * h) % 11
        et_x = e_tau[Q - x]
        for y in range(y_start, Q, 11):
            et_xy = et_x * e_sig[y]
            for z in range(z_start, Q, 11):
                if R > 1:
                    if p_smooth == 13:
                        a_c = z
                        b_c = -x - 3 * z
                        c_c = 3 * x - y + 6 * z
                    else:
                        a_c = z
                        b_c = x + 2 * z
                        c_c = 2 * x + y + 6 * z
                    # Cubic norm N(a, b, c) = a^3 - 2*a^2*c + a*(b^2 - 3*b*c + c^2) + b^3 + b*c^2 + c^3
                    nrm = (
                        a_c * a_c * a_c
                        - 2 * a_c * a_c * c_c
                        + a_c * (b_c * b_c - 3 * b_c * c_c + c_c * c_c)
                        + b_c * b_c * b_c
                        + b_c * c_c * c_c
                        + c_c * c_c * c_c
                    )
                    assert nrm % 121 == 0
                    n_mod = (nrm // 121) % R
                    if n_mod % 3 == 0:
                        continue
                    j_idx = dl[n_mod]
                else:
                    j_idx = 0
                A = et_xy * e_z[z]
                B = e_ts / A
                sums[j_idx] += smooth_log(A, B, p_smooth, ordinary, smoothed)
                counts[j_idx] += 1

    # For A=e(Z), B=e(tau+sig-Z), both absolute values are <1 by
    # 0<x,y<Q. Enclose real and imaginary parts of the omitted log tails.
    for j,cnt in enumerate(counts):
        eps = arb(0, cnt*(p_smooth*ordinary[2] + smoothed[2]))
        sums[j] += acb(eps, eps)
    # Keep radii across IPC and disk round trips.
    return [(s.real.str(dps + 10, radius=True), s.imag.str(dps + 10, radius=True)) for s in sums], counts


def eval_bcg_level(p_smooth, R, dps=146, workers=15):
    t0 = time.time()
    Q = 11 * R
    m = 1 if R == 1 else R // 3
    cong_x = -2 if p_smooth == 13 else -1
    H_res = (1, 9, 4, 3, 5)
    tasks_x = []
    for h in H_res:
        x_start = (cong_x * h) % 11
        for x in range(x_start, Q, 11):
            tasks_x.append((x, h))

    if workers < 1:
        raise ValueError("workers must be positive")
    if R <= 9:
        res_s, counts = _bcg_worker((p_smooth, R, dps, tasks_x))
        ctx.dps = dps
        logs = [acb(arb(re_s), arb(im_s)) for re_s, im_s in res_s]
    else:
        # Arb radii depend on the summation order. Keep the 15 partial
        # sums used for the published bounds even on a single worker.
        batches = [(p_smooth, R, dps, tasks_x[i::15]) for i in range(15)]
        if workers == 1:
            results = list(map(_bcg_worker, batches))
        else:
            with ProcessPoolExecutor(max_workers=min(workers, len(batches))) as ex:
                results = list(ex.map(_bcg_worker, batches))
        ctx.dps = dps
        logs = [acb(0) for _ in range(m)]
        counts = [0] * m
        for res_s, cnts in results:
            for j in range(m):
                logs[j] += acb(arb(res_s[j][0]), arb(res_s[j][1]))
                counts[j] += cnts[j]
    dt = time.time() - t0
    expected = {1:5, 9:720, 27:6480, 81:58320}[R]
    assert counts == [expected]*m
    return logs, counts, dt


def eval_algebraic_Vn(T_vec, b_vec, m, t_c, d_c):
    """Evaluate all m conjugates V_{n, j} = (T(t, w_j) + b(t, w_j)*d)/2 in acb."""
    pi = arb.pi()
    ws = [acb(2 * (arb(2 * pow(2, j, 3 * m)) * pi / (3 * m)).cos()) for j in range(m)] if m > 1 else [acb(0)]
    out = []
    for w in ws:
        Tv, bv = acb(0), acb(0)
        wp = acb(1)
        for k in range(m):
            Tv += (T_vec[3 * k] + T_vec[3 * k + 1] * t_c + T_vec[3 * k + 2] * t_c * t_c) * wp
            bv += (b_vec[3 * k] + b_vec[3 * k + 1] * t_c + b_vec[3 * k + 2] * t_c * t_c) * wp
            wp *= w
        out.append((Tv + bv * d_c) / 2)
    return out


def blind_synthesize_deg162_from_metrics(r3, dps=156):
    """Blindly recover (T_27, b_27) from pure real metrics r_{3, j} via the
    Balanced 7-Column Reduction Theorem + Real Cyclotomic Unit Preconditioning + mod-47^64 Hensel sqrt!"""
    t0 = time.time()
    ctx.dps = dps
    th, _, _ = cubic_roots_D31(dps)
    pi = arb.pi()
    m = 27
    R = 81
    omega = (5 - 2 * th + th * th).sqrt()

    # Step 1: least-squares unit exponents rounded coordinatewise.
    # eta_k = sin(2*pi*2^{k-1}/81) / sin(2*pi*2^{-1}/81) (note 2^{-1} = 41 mod 81, 2*41 = 82 = 1 mod 81!)
    inv2_81 = 41
    # Log embedding of eta_k at j-th real place (sigma^j sends 2^a -> 2^{a+j}):
    def sin_embed(exp2):
        return abs((arb(2 * (exp2 % 81)) * pi / 81).sin())

    # Build 26 x 27 real log matrix of eta_k
    log_eta = []
    for k in range(1, m):
        row = [(sin_embed(pow(2, j + k - 1, 81)) / sin_embed(pow(2, j, 81) * inv2_81)).log() for j in range(m)]
        log_eta.append(row)

    # Target vector: -|r3[j]|/4 + mean(|r3|/4)
    abs_r4 = [abs(r) / 4 for r in r3]
    mean_r4 = sum(abs_r4, arb(0)) / m
    target = [mean_r4 - x for x in abs_r4]

    # Solve least squares over R for continuous exponents using simple Gaussian elimination in Arb (26 x 26)
    # Gram matrix G_{ab} = <log_eta[a], log_eta[b]>, rhs_a = <log_eta[a], target>
    from flint import arb_mat
    G_mat = arb_mat(26, 26)
    rhs_v = arb_mat(26, 1)
    for a in range(26):
        rhs_v[a, 0] = sum((log_eta[a][j] * target[j] for j in range(m)), arb(0))
        for b in range(26):
            G_mat[a, b] = sum((log_eta[a][j] * log_eta[b][j] for j in range(m)), arb(0))
    sol_cont = G_mat.solve(rhs_v)
    exps = [int((sol_cont[a, 0] + arb("0.5")).floor().unique_fmpz()) for a in range(26)]
    print(f"  Preconditioner exponents (from L^2 rounding): {exps}")

    # Compute U_j and balanced metrics 4 U_j^2 cosh(r3[j]/2).
    U_vals = []
    for j in range(m):
        u_j = arb(1)
        for k in range(1, m):
            ek = exps[k - 1]
            if ek != 0:
                val = (arb(2 * pow(2, j + k - 1, 81)) * pi / 81).sin() / (arb(2 * (pow(2, j, 81) * inv2_81 % 81)) * pi / 81).sin()
                u_j *= val ** ek
        U_vals.append(u_j)

    Y_bal = [2 * (U_vals[j] ** 2) * (2 * (r3[j] / 2).cosh()) for j in range(m)]
    # Y_j = 2*cosh(r_j/2), and 2*Y_j = B + omega*C => 2*U^2*Y = U^2*B + omega*U^2*C!
    # Invert cyclotomic embedding matrix W_{j, k} = sigma^j(c_k) where c_0 = 1, c_k = 2*cos(2*pi*k/81)
    W_mat = arb_mat(m, m)
    for j in range(m):
        p2j = pow(2, j, 81)
        W_mat[j, 0] = arb(1)
        for k in range(1, m):
            W_mat[j, k] = 2 * (arb(2 * ((k * p2j) % 81)) * pi / 81).cos()
    D_vec = W_mat.solve(arb_mat(m, 1, Y_bal))

    # Step 2: 27 independent 7-dimensional LLL recognitions!!
    basis = [arb(1), th, th**2, omega, omega * th, omega * (th**2)]
    scale = 103
    weight = 15
    S10 = arb(10) ** scale
    W10 = 10 ** weight

    t_lll = time.time()
    rec_rows = []
    max_coeff = 0
    for k in range(m):
        Dk = D_vec[k, 0]
        rows = []
        for j, x in enumerate(basis + [-Dk]):
            row = [0] * 7
            row[j] = W10 if j == 6 else 1
            row.append(int((x.mid() * S10 + arb("0.5")).floor().unique_fmpz()))
            rows.append(row)
        v = fmpz_mat(rows).lll().tolist()[0]
        assert abs(v[6]) == W10, f"7-dim LLL failed at k={k}: v[6]={v[6]}"
        sgn = int(v[6]) // W10
        coeffs = [sgn * int(x) for x in v[:6]]
        max_coeff = max(max_coeff, max(abs(x) for x in coeffs))
        rec_rows.append(coeffs)
    dt_lll = time.time() - t_lll
    print(f"  27 independent 7-dim LLLs finished in {dt_lll:.4f}s! Max preconditioned coeff = {max_coeff}")

    # Step 3: Reconstruct U^2*B and U^2*C in Z[theta, w]/(g_27), divide exactly by U^2!
    g27 = minpoly_w(27)
    W_poly = fmpz_poly([0, 1])
    # Chebyshev basis c_0 = 1, c_k = zeta^k + zeta^{-k}
    C_polys = [fmpz_poly([2]), W_poly]
    for _ in range(2, 81):
        C_polys.append((W_poly * C_polys[-1] - C_polys[-2]) % g27)
    C_basis = [fmpz_poly([1])] + C_polys[1:m]

    UB_poly = [sum((rec_rows[k][t_i] * C_basis[k] for k in range(m)), fmpz_poly([])) % g27 for t_i in range(3)]
    UC_poly = [sum((rec_rows[k][3 + t_i] * C_basis[k] for k in range(m)), fmpz_poly([])) % g27 for t_i in range(3)]

    # Exact polynomial of U^{-2} in Z[w]/(g_27):
    # Note: eta_k = sin(2*pi*2^{k-1}/81) / sin(2*pi*2^{-1}/81) = (zeta^{2^{k-1}} - zeta^{-2^{k-1}}) / (zeta^{41} - zeta^{-41})
    # Better yet: eta_k^2 = (2 - c_{2^k}) / (2 - c_1) = (2 - c_{2^k}) / (2 - w)!!
    # Check: (2*sin(x))^2 = 2 - 2*cos(2x), so eta_k^2 = (2 - c_{2^k}) / (2 - c_1)!!
    # Verify sign & exact polynomial inverse in Z[w]/(g_27) using fmpq_poly.xgcd!
    gq = fmpq_poly([int(g27[i]) for i in range(28)])
    def inv_mod_g27_q(p_int):
        pq = fmpq_poly([int(p_int[i]) for i in range(p_int.degree() + 1)])
        gg, uu, _ = pq.xgcd(gq)
        assert gg == fmpq_poly([1])
        return uu

    def to_int_poly(pq):
        assert all(pq[i].q == 1 for i in range(pq.degree() + 1)), "Non-integral cyclotomic unit!"
        return fmpz_poly([int(pq[i].p) for i in range(pq.degree() + 1)])

    two_minus_w = fmpz_poly([2, -1])
    inv_2mw_q = inv_mod_g27_q(two_minus_w)
    U2_inv = fmpz_poly([1])
    for k in range(1, m):
        ek = exps[k - 1]
        if ek != 0:
            num_q = fmpq_poly([int(x) for x in (fmpz_poly([2]) - C_polys[pow(2, k, 81)]).coeffs()])
            eta_k_sq = to_int_poly((num_q * inv_2mw_q) % gq)
            fac = to_int_poly(inv_mod_g27_q(eta_k_sq)) if ek > 0 else eta_k_sq
            U2_inv = (U2_inv * (fac ** abs(ek))) % g27

    B_poly = [(p * U2_inv) % g27 for p in UB_poly]
    C_poly = [(p * U2_inv) % g27 for p in UC_poly]

    # Step 4: Exact recovery of S = 4 + (B^2 - omega^2 * C^2)/4, Q = T^2 = Tr(S)/2 - S, b^2 = (Q - 4)/(-2 - theta)!
    from verify_deg162_and_coleman41 import e_mul, e_sub, e_add
    om2 = [fmpz_poly([5]), fmpz_poly([-2]), fmpz_poly([1])]  # 5 - 2*theta + theta^2 = 11/(2+theta)
    B2_m_om2C2 = e_sub(e_mul(B_poly, B_poly, g27), e_mul(om2, e_mul(C_poly, C_poly, g27), g27))
    # Divide by 4 exactly!
    S_poly = []
    for t_i in range(3):
        cs = []
        for k in range(m):
            val = int(B2_m_om2C2[t_i][k])
            assert val % 4 == 0, f"Not div by 4 at t={t_i}, k={k}!"
            cs.append((val // 4) + (4 if (t_i == 0 and k == 0) else 0))
        S_poly.append(fmpz_poly(cs))

    # Tr_{E/F}(S) = 3*S_0 - 2*S_2, so Q = Tr(S)/2 - S!
    Q_poly = [
        fmpz_poly([(int(S_poly[0][k]) // 2 - int(S_poly[2][k])) for k in range(m)]),
        -S_poly[1],
        -S_poly[2],
    ]
    for k in range(m):
        assert int(S_poly[0][k]) % 2 == 0
    # b^2 = (Q - 4) / (-2 - theta) = -(Q - 4) * (5 - 2*theta + theta^2) / 11!
    Qm4 = [Q_poly[0] - fmpz_poly([4]), Q_poly[1], Q_poly[2]]
    num_bsq = e_mul(Qm4, om2, g27)
    Bsq_poly = []
    for t_i in range(3):
        cs = []
        for k in range(m):
            val = -int(num_bsq[t_i][k])
            assert val % 11 == 0, f"Not div by 11 at t={t_i}, k={k}!"
            cs.append(val // 11)
        Bsq_poly.append(fmpz_poly(cs))

    # Step 5: Exact Hensel square root mod 47^64 in O_{E_3}/47 ~= F_{47^27}^3!
    def exact_sqrt_mod47(Target_poly):
        p = 47
        K_lift = 64
        M = p ** K_lift
        # Lift the 3 roots of x^3 + x - 1 = 0 mod 47^64
        r47 = [12, 13, 22]
        roots = []
        for r in r47:
            rv = r
            for _ in range(8):
                rv = (rv - (rv**3 + rv - 1) * pow(3 * rv * rv + 1, -1, M)) % M
            assert (rv**3 + rv - 1) % M == 0
            roots.append(rv)

        # Arithmetic in (Z/M)[w]/(g27)
        g_mod = [int(g27[i]) % M for i in range(28)]

        def pmul_M(A, B, mod_m):
            res = [0] * 53
            for i, a in enumerate(A):
                if a:
                    for j, b in enumerate(B):
                        if b:
                            res[i + j] = (res[i + j] + a * b) % mod_m
            for deg in range(52, 26, -1):
                c = res[deg]
                if c:
                    for j in range(27):
                        res[deg - 27 + j] = (res[deg - 27 + j] - c * (g_mod[j] % mod_m)) % mod_m
            return res[:27]

        def ppow_p(A, e):
            r = [1] + [0] * 26
            b = [x % p for x in A]
            while e:
                if e & 1:
                    r = pmul_M(r, b, p)
                b = pmul_M(b, b, p)
                e >>= 1
            return r

        # For each of the 3 roots, compute exact sqrt in (Z/47^64)[w]/(g27)!
        exp_inv = (47**27 - 3) // 4
        half_M = pow(2, -1, M)
        sqrts = []
        for rv in roots:
            rv2 = (rv * rv) % M
            Qp = [(int(Target_poly[0][k]) + int(Target_poly[1][k]) * rv + int(Target_poly[2][k]) * rv2) % M for k in range(m)]
            b0 = ppow_p(Qp, exp_inv)  # Q^{-1/2} mod 47!
            # Quadratic Hensel lift: b <- b * (3 - Q*b^2) / 2 mod 47^{2^s}
            b_cur = b0
            mod_cur = p
            while mod_cur < M:
                mod_nxt = min(M, mod_cur * mod_cur)
                Qb2 = pmul_M([x % mod_nxt for x in Qp], pmul_M(b_cur, b_cur, mod_nxt), mod_nxt)
                three_m = [((3 if i == 0 else 0) - Qb2[i]) % mod_nxt for i in range(27)]
                inv2_n = pow(2, -1, mod_nxt)
                b_cur = [(x * inv2_n) % mod_nxt for x in pmul_M(b_cur, three_m, mod_nxt)]
                mod_cur = mod_nxt
            sq = pmul_M(Qp, b_cur, M)
            assert pmul_M(sq, sq, M) == Qp
            sqrts.append(sq)

        # Try the 4 relative sign choices (s0=1, s1 in {+1,-1}, s2 in {+1,-1}) and recombine via cubic idempotents!
        # e_t(theta) = (theta^2 + t*theta + t^2 + 1) / (3*t^2 + 1)!
        idems = []
        for rv in roots:
            inv_den = pow((3 * rv * rv + 1) % M, -1, M)
            idems.append((((rv * rv + 1) * inv_den) % M, (rv * inv_den) % M, inv_den))

        halfM = M // 2
        for s1 in (1, -1):
            for s2 in (1, -1):
                sgns = (1, s1, s2)
                cand = []
                for t_i in range(3):
                    cs = []
                    for k in range(m):
                        val = 0
                        for r_idx in range(3):
                            s_val = sqrts[r_idx][k] if sgns[r_idx] == 1 else (-sqrts[r_idx][k]) % M
                            val = (val + s_val * idems[r_idx][t_i]) % M
                        if val > halfM:
                            val -= M
                        cs.append(val)
                    cand.append(fmpz_poly(cs))
                if e_mul(cand, cand, g27) == Target_poly:
                    return [int(cand[t_i][k]) for k in range(m) for t_i in range(3)]
        raise RuntimeError("Hensel square root failed to recombine!")

    T27_rec = exact_sqrt_mod47(Q_poly)
    b27_rec = exact_sqrt_mod47(Bsq_poly)
    # Fix T[0]>0 and select b by agreement with the first signed logarithm.
    if T27_rec[0] < 0:
        T27_rec = [-x for x in T27_rec]
    _, t_c, d_c = cubic_roots_D31(dps)
    V_test = eval_algebraic_Vn(T27_rec, b27_rec, 27, t_c, d_c)
    if (4 * abs(V_test[0]).log()) * r3[0] < 0:
        b27_rec = [-x for x in b27_rec]
    for v,r in zip(eval_algebraic_Vn(T27_rec,b27_rec,27,t_c,d_c),r3,strict=True):
        assert abs(4*abs(v).log()-r) < arb("1e-75")
    dt_tot = time.time() - t0
    return T27_rec, b27_rec, dt_tot


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-R", type=int, default=81, choices=[1, 9, 27, 81])
    parser.add_argument("--workers", type=int, default=15)
    parser.add_argument("--skip-hecke", action="store_true")
    parser.add_argument("--reuse-R81-logs", action="store_true", help="Reuse saved 180-digit R=81 BCG logs if present")
    args = parser.parse_args()

    if args.workers < 1:
        parser.error('workers must be positive')
    dps = 180
    ctx.dps = 240  # Evaluate algebraic V_ref at 240 digits so 70-digit cancellation leaves >165 digits!
    th, t_c, d_c = cubic_roots_D31(240)
    u_c = (t_c + t_c * t_c + d_c) / 2

    V_ref = {
        1: [u_c],
        9: eval_algebraic_Vn(T3_D31, b3_D31, 3, t_c, d_c),
        27: eval_algebraic_Vn(T9_D31, b9_D31, 9, t_c, d_c),
    }
    ctx.dps = dps
    def shift(p, R):
        return next(j for j in range(R//3) if pow(2,j,R) in (p % R, (-p) % R))
    def upper(x):
        import math
        if not x.is_finite():
            raise ArithmeticError("nonfinite error bound")
        return math.nextafter(float(x.upper()), math.inf)

    summary = {"dps":dps,"terms":[140,78],"workers":args.workers,
               "log_source":"cache" if args.reuse_R81_logs else "fresh",
               "hecke":"omitted" if args.skip_hecke else "numerical"}
    out_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
    levels = [R for R in [1, 9, 27, 81] if R <= args.max_R]
    for R in levels:
        m = 1 if R == 1 else R // 3
        print(f"\n=== BCG DIRECT ELLIPTIC GAMMA AT R = {R} (degree {6 * m}) ===", flush=True)
        saved_R81 = os.path.join(out_dir,"bcg_R81_logs.json")
        if R == 81 and args.reuse_R81_logs:
            with open(saved_R81) as lf:
                raw_l = json.load(lf)
            assert raw_l["parameters"] == [81,dps,140,78]
            assert len(raw_l["logs13"]) == len(raw_l["logs17"]) == m
            logs13 = [acb(arb(a), arb(b)) for a, b in raw_l["logs13"]]
            logs17 = [acb(arb(a), arb(b)) for a, b in raw_l["logs17"]]
            print("  Loaded saved 180-digit R=81 BCG logs from results/bcg_R81_logs.json", flush=True)
        else:
            logs13, cnt13, dt13 = eval_bcg_level(13, R, dps=dps, workers=args.workers)
            logs17, cnt17, dt17 = eval_bcg_level(17, R, dps=dps, workers=args.workers)
            print(f"  p=13: {sum(cnt13)} factors ({cnt13[0]}/conj) in {dt13:.2f}s", flush=True)
            print(f"  p=17: {sum(cnt17)} factors ({cnt17[0]}/conj) in {dt17:.2f}s", flush=True)

        P13 = [z.exp() for z in logs13]
        P17 = [z.exp() for z in logs17]

        if R == 1:
            err13 = upper(abs(P13[0] * (u_c**7) + 1))
            err17 = upper(abs(P17[0] * (u_c**8) + 1))
            # Two-prime unsmoothed complex combination at R=1:
            assert (sum(BEZOUT_A),sum(BEZOUT_B)) == (9,-8)
            A_dir = (logs13[0] * sum(BEZOUT_A) + logs17[0] * sum(BEZOUT_B)).exp()
            err_unsm = upper(abs(A_dir / (-u_c) - 1))
            print(f"  COMPLEX PHASE R=1: |P_13 * u^7 + 1| <= {fmt_up(err13)}, |P_17 * u^8 + 1| <= {fmt_up(err17)}")
            print(f"  Two-prime direct combination |A_{{1,0}} / (-u) - 1| <= {fmt_up(err_unsm)}")
            assert err13 <= 8.96e-165 and err17 <= 2.45e-162 and err_unsm <= 2.02e-161
            summary[str(R)] = {"err13": err13, "err17": err17, "err_unsmoothed": err_unsm}
        else:
            if R == 81:
                # Reconstruct (T_27, b_27) from pure real BCG metrics without accessing the reference table or decompressor.
                print("\n=== DEGREE-162 RECONSTRUCTION FROM PURE BCG REAL METRICS (NO REFERENCE TABLE ACCESS) ===", flush=True)
                denom_13 = fmpz(13) ** 27 + 1
                r3 = []
                for j in range(27):
                    acc = arb(0)
                    for k in range(27):
                        acc += ((-13) ** (26 - k)) * logs13[(j + 8 * k) % 27].real
                    r3.append(-4 * acc / arb(denom_13))
                T27_rec, b27_rec, dt_syn = blind_synthesize_deg162_from_metrics(r3, dps=156)
                dig = sha256(";".join(",".join(map(str, v)) for v in (T27_rec, b27_rec)).encode()).hexdigest()
                print(f"  Reconstructed SHA-256 = {dig} in {dt_syn:.2f}s", flush=True)
                # Only now invoke the decompressor and compare against the reference certificate.
                T27_ref, b27_ref, _ = decompress_T27_b27()
                assert T27_rec == T27_ref and b27_rec == b27_ref
                print("  Exact match against decompressed degree-162 certificate confirmed!", flush=True)
                ctx.dps = 240
                V_ref[81] = eval_algebraic_Vn(T27_ref, b27_ref, 27, t_c, d_c)
                ctx.dps = dps

            l13 = shift(13,R)
            assert l13 == 8 % m and shift(17,R) == 6 % m
            Vs = V_ref[R]
            err13 = max(upper(abs(P13[j] * (Vs[j] ** 13) * Vs[(j + l13) % m] - 1)) for j in range(m))
            err17 = max(upper(abs(P17[j] * (Vs[j] ** 17) / Vs[(j + 6) % m] - 1)) for j in range(m))
            # Direct two-prime unsmoothed complex product A_{R, j} = prod_{k=0}^{26} P13[j+8k]^{a_k} P17[j+8k]^{b_k}!
            err_unsm = 0.0
            for j in range(m):
                z_acc = acb(0)
                for k in range(27):
                    idx = (j + 8 * k) % m
                    z_acc += BEZOUT_A[k] * logs13[idx] + BEZOUT_B[k] * logs17[idx]
                A_dir = z_acc.exp()
                A_alg = Vs[j] * Vs[j]
                err_unsm = max(err_unsm, upper(abs(A_dir / A_alg - 1)))
            print(f"  COMPLEX PHASE R={R} (all {m} conjugates):")
            print(f"    max |P_13 * V_j^13 * V_{{j+{l13}}} - 1| <= {fmt_up(err13)}")
            print(f"    max |P_17 * V_j^17 / V_{{j+6}} - 1|   <= {fmt_up(err17)}")
            print(f"    DIRECT TWO-PRIME UNSMOOTHED max |A_{{R,j}} / A_{{n,j}} - 1| <= {fmt_up(err_unsm)}")
            if R == 9:
                assert err13 <= 2.01e-157 and err17 <= 2.06e-156 and err_unsm <= 1.03e-154
            elif R == 27:
                assert err13 <= 2.48e-156 and err17 <= 2.07e-155 and err_unsm <= 1.01e-153
            elif R == 81:
                if args.reuse_R81_logs:
                    assert err13 <= 3.18e-155 and err17 <= 2.97e-154 and err_unsm <= 1.88e-152
                else:
                    assert err13 <= 1.44e-155 and err17 <= 1.59e-154 and err_unsm <= 1.03e-152
            summary[str(R)] = {"err13": err13, "err17": err17, "err_unsmoothed": err_unsm}

            if R == 81:
                # Save 180-digit interval BCG logs
                res_dir = out_dir
                os.makedirs(res_dir, exist_ok=True)
                if not args.reuse_R81_logs:
                    with open(saved_R81, "w") as lf:
                        json.dump({
                            "parameters":[81,dps,140,78],
                            "logs13": [[z.real.str(dps+10), z.imag.str(dps+10)] for z in logs13],
                            "logs17": [[z.real.str(dps+10), z.imag.str(dps+10)] for z in logs17],
                        }, lf, indent=2)
                summary["blind_deg162_sha256"] = dig
                summary["blind_deg162_time_s"] = round(dt_syn, 3)

                if not args.skip_hecke:
                    print("\n=== INDEPENDENT MILLER-ODE HECKE L'(0, chi*psi_27^k) CROSS-CHECK (9 PRIMITIVE MOD CONJUGATION TWISTS) ===", flush=True)
                    t_h = time.time()
                    # Empirical AFE check with 150 target bits and 260 working bits.
                    ctx.prec = 260
                    kt = KernelTable(target_bits=150, x_split=1.5)
                    N_max = int(1209.0 * kt.x_cut * 1.06) + 2000
                    chi0 = build_cubic_dirichlet_coeffs(-1, 1, 0, 0.6823278038280193, 11, 9, N_max)
                    # Evaluate 9 primitive (modulo conjugation) twists k in {1,2,4,5,7,8,10,11,13} simultaneously!
                    ks = [1, 2, 4, 5, 7, 8, 10, 11, 13]
                    dl81 = [None] * 81
                    pw = 1
                    for j in range(27):
                        dl81[pw % 81] = j
                        dl81[(-pw) % 81] = j
                        pw = (2 * pw) % 81
                    tw_lists = [
                        [acb(0) if dl81[r] is None else acb(arb(2 * k * dl81[r]) / 27).exp_pi_i() for r in range(81)]
                        for k in ks
                    ]
                    pi = arb.pi()
                    sqrt_pi = pi.sqrt()
                    A_c = (arb(31) * arb(11 * 81**3)).sqrt() / (2 * pi * sqrt_pi)
                    def S_batch(tv):
                        s0 = [acb(0)] * 9
                        s1 = [acb(0)] * 9
                        iAt = arb(1) / (A_c * tv)
                        iAot = tv / A_c
                        n_lim = int(kt.x_cut * float(A_c * max(tv, arb(1) / tv))) + 2
                        assert n_lim <= N_max
                        for n in range(1, n_lim + 1):
                            c0 = chi0[n]
                            if not c0 or (n % 3 == 0):
                                continue
                            g0, _ = kt.eval_G0_G1(n * iAt)
                            _, g1 = kt.eval_G0_G1(n * iAot)
                            r = n % 81
                            if g0 != 0:
                                cg0 = c0 * g0
                                for i in range(9):
                                    s0[i] += tw_lists[i][r] * cg0
                            if g1 != 0:
                                cg1 = c0 * g1
                                for i in range(9):
                                    s1[i] += tw_lists[i][r].conjugate() * cg1
                        return s0, [tv * v for v in s1]
                    S0a, S1a = S_batch(arb("1.0"))
                    S0b, S1b = S_batch(arb("1.05"))
                    S0c, S1c = S_batch(arb("0.97"))
                    max_hecke_err = 0.0
                    max_root_err = 0.0
                    max_tcheck_err = 0.0
                    for idx, k in enumerate(ks):
                        assert abs(S1a[idx] - S1b[idx]) > 0
                        W = -(S0a[idx] - S0b[idx]) / (S1a[idx] - S1b[idx])
                        lp_hecke = (S0a[idx] + W * S1a[idx]) / sqrt_pi
                        lp_097 = (S0c[idx] + W * S1c[idx]) / sqrt_pi
                        tcheck = upper(abs(lp_097 - lp_hecke))
                        max_tcheck_err = max(max_tcheck_err, tcheck)
                        # Compare against Fourier transform of BCG r3: sum_{j=0}^{26} r3[j] * exp(2*pi*i * k * j / 27)
                        lp_bcg = sum((r3[j] * acb(arb(2 * k * j) / 27).exp_pi_i() for j in range(27)), acb(0))
                        diff = upper(abs(lp_hecke - lp_bcg))
                        r_err = upper(abs(abs(W) - 1))
                        max_root_err = max(max_root_err, r_err)
                        max_hecke_err = max(max_hecke_err, diff)
                        print(f"    k={k:2d}: |L'_Hecke - L'_BCG| <= {fmt_up(diff)}, |t=0.97 check| <= {fmt_up(tcheck)}, ||W|-1| <= {fmt_up(r_err)}")
                    assert max_hecke_err <= 1.531e-47 and max_root_err <= 2.025e-50 and max_tcheck_err <= 8.94e-52
                    summary["max_root_err"] = max_root_err
                    summary["max_t097_err"] = max_tcheck_err
                    print(f"  9 PRIMITIVE (MODULO CONJUGATION) CONDUCTOR-81 HECKE DERIVATIVES MATCH BCG TO <= {fmt_up(max_hecke_err)} IN {time.time()-t_h:.2f}s!")
                    summary["hecke_deg162_max_err"] = max_hecke_err

    suffix = ("_cached" if args.reuse_R81_logs else "") + ("_nohecke" if args.skip_hecke else "")
    out_path = os.path.join(out_dir, "bcg_deg162_summary"+suffix+".json")
    if args.max_R == 81:
        with open(out_path, "w") as f:
            json.dump(summary, f, indent=2, allow_nan=False)
        print(f"\nSaved verified full R=81 summary to {out_path}")
    else:
        print(f"\nVerified R <= {args.max_R} summary (preserving full R=81 summary at {out_path})")


if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

if __name__ == "__main__":
    main()
