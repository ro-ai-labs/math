"""Direct contour-integral Acb test of M_{A,q}, det M_{A,q}, M_{A,q}^{-1}, and tr(M_{A,-q} M_{A,q}) for q = 0, 1, 2, 3.

Verifies Theorem 4 (det, inverse, first trace, and second trace eq. (2))
in sextic_gamma_units.tex by numerically integrating the 3x3 integral matrices
L_{il} and L_{-,il} along analytic 1-periodic contours C (inside |Im z| < Im S / 4)
and reflected contours z -> -conj(z) (above m_i a and below -m_i a), for both
a distinct triple A = (1, 2, -3) and a repeated triple A = (1, 1, -2).
"""

from concurrent.futures import ProcessPoolExecutor
import multiprocessing
import os
from flint import acb, acb_poly, arb, ctx
from verify_sextic_traces import gamma_ratios


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def e(z):
    return (2 * acb(z)).exp_pi_i()


def theta1(z, t):
    return acb.modular_theta(acb(z), acb(t))[0]


def theta1_prime0(t):
    et = acb.modular_eta(t)
    return 2 * arb.pi() * (et ** 3)


def prepare_gamma(t, s, terms=3400):
    qt, ps = e(t), e(s)
    coeffs = []
    for k in range(1, terms + 1):
        if k % 64 == 1:
            qk = e(k * t)
            pk = e(k * s)
        else:
            qk *= qt
            pk *= ps
        coeffs.append(1 / (k * (1 - qk) * (1 - pk)))
    denom_lb = (1 - abs(qt)) * (1 - abs(ps))
    return e(t + s), coeffs, denom_lb


def gamma_fn(z, gdata):
    ets, coeffs, denom_lb = gdata
    ez = e(z)
    ez_inv = ets / ez
    s = acb(0)
    block = 64
    terms = len(coeffs)
    for idx in range(0, terms, block):
        if idx == 0:
            a = ez
            b = ez_inv
        else:
            a = e((idx + 1) * z)
            b = ets ** (idx + 1) / a
        for c in coeffs[idx:idx + block]:
            s += c * (a - b)
            a *= ez
            b *= ez_inv
    rho_w = max(abs(ez).upper(), abs(ez_inv).upper())
    tail = 2 * (rho_w ** (terms + 1)) / ((terms + 1) * denom_lb * (1 - rho_w))
    pad = acb(arb(0, tail), arb(0, tail))
    return (s + pad).exp()


def gamma_shifted(z, T, S, gdata):
    shift = acb(1)
    w = acb(z)
    im_s = S.imag
    mid_im = (T.imag + im_s) / 2
    et_T = acb.modular_eta(T)
    qT12 = e(T / 12)
    pref_T = -acb(0, 1) / (et_T * qT12)
    while w.imag < mid_im - im_s / 2:
        shift /= pref_T * theta1(w, T) * e(w / 2)
        w += S
    while w.imag > mid_im + im_s / 2:
        w -= S
        shift *= pref_T * theta1(w, T) * e(w / 2)
    return shift * gamma_fn(w, gdata)


_G_DATA = None
_G_T = None
_G_S = None
_G_LAM = None
_G_D1T = None
_G_A = None
_G_ZS = None
_G_DZS = None
_G_RQS = None


def _init_l_worker(A, T_str, S_str, lam_str, z_strs, dz_strs, rq_list):
    global _G_DATA, _G_T, _G_S, _G_LAM, _G_D1T, _G_A, _G_ZS, _G_DZS, _G_RQS
    ctx.prec = 160
    _G_A = A
    _G_T = acb(arb(T_str[0]), arb(T_str[1]))
    _G_S = acb(arb(S_str[0]), arb(S_str[1]))
    _G_LAM = acb(arb(lam_str[0]), arb(lam_str[1]))
    _G_D1T = theta1_prime0(_G_T)
    _G_DATA = prepare_gamma(_G_T, _G_S, terms=2000)
    _G_ZS = [acb(arb(xr), arb(xi)) for xr, xi in z_strs]
    _G_DZS = [acb(arb(dr), arb(di)) for dr, di in dz_strs]
    _G_RQS = rq_list


def _worker_L_indices(indices):
    ctx.prec = 160
    a = arb(1) / 19
    is_rep = (_G_A[0] == _G_A[1])
    T = _G_T
    S = _G_S
    lam = _G_LAM
    d1_T = _G_D1T

    params = []
    for r, q in _G_RQS:
        alpha_T = arb(10 * r) / 19 + arb(q) / 7
        beta_T = -arb(r) / 19 + arb(q) / 7
        eta_T = alpha_T * T - beta_T
        alpha_q = -arb(10 * r) / 19 + arb(q) / 7
        beta_q = arb(r) / 19 + arb(q) / 7
        eta_q = alpha_q * T - beta_q
        params.append((alpha_T, beta_T, eta_T, alpha_q, beta_q, eta_q))

    mats = [[[acb(0)] * 3 for _ in range(3)] for _ in _G_RQS]
    shifts = sorted(set(_G_A) | {-m for m in _G_A})
    for idx in indices:
        z = _G_ZS[idx]
        dz = _G_DZS[idx]
        g_cache = {s: gamma_shifted(z + s * a, T, S, _G_DATA) for s in shifts}
        G_z = dz
        for m in _G_A:
            G_z *= g_cache[m] / g_cache[-m]
        for p_idx, (alpha_T, beta_T, eta_T, alpha_q, beta_q, eta_q) in enumerate(params):
            if not is_rep:
                kTs = [k_t(z - m * a, T, alpha_T, beta_T, d1_T, eta_T) for m in _G_A]
                kSs = [lam * k_t(lam * (z - m * a), T, alpha_q, beta_q, d1_T, eta_q) for m in _G_A]
            else:
                m0, m2 = _G_A[0], _G_A[2]
                kTs = [
                    k_t(z - m0 * a, T, alpha_T, beta_T, d1_T, eta_T),
                    -k_t_deriv(z - m0 * a, T, alpha_T, beta_T, d1_T, eta_T),
                    k_t(z - m2 * a, T, alpha_T, beta_T, d1_T, eta_T),
                ]
                kSs = [
                    lam * k_t(lam * (z - m0 * a), T, alpha_q, beta_q, d1_T, eta_q),
                    -(lam * lam) * k_t_deriv(lam * (z - m0 * a), T, alpha_q, beta_q, d1_T, eta_q),
                    lam * k_t(lam * (z - m2 * a), T, alpha_q, beta_q, d1_T, eta_q),
                ]
            L = mats[p_idx]
            for i in range(3):
                for l in range(3):
                    L[i][l] += G_z * kTs[i] * kSs[l]

    out = []
    for L in mats:
        out.append([
            [
                ((L[i][l].real.mid().str(52), float(L[i][l].real.rad())),
                 (L[i][l].imag.mid().str(52), float(L[i][l].imag.rad())))
                for l in range(3)
            ]
            for i in range(3)
        ])
    return out


def k_t(z, t, alpha, beta, d1_t, et_eta):
    ez = e(alpha * z)
    return ez * d1_t * theta1(z + et_eta, t) / (theta1(z, t) * theta1(et_eta, t))


def k_t_deriv(z, t, alpha, beta, d1_t, et_eta):
    # Centered step (2e-22 step at 160 bits -> derivative error < 1e-22)
    h = arb("1e-22")
    return (k_t(z + h, t, alpha, beta, d1_t, et_eta) - k_t(z - h, t, alpha, beta, d1_t, et_eta)) / (2 * h)


def gl_nodes(n=16):
    """High-precision Gauss-Legendre nodes/weights on [-1, 1] in arb."""
    pi = arb.pi()
    nodes, weights = [], []
    # Initial double guesses, polish with Newton in 300-bit arb
    import math
    for i in range(1, (n + 1) // 2 + 1):
        x = arb(math.cos(math.pi * (i - 0.25) / (n + 0.5)))
        for _ in range(12):
            p0, p1 = arb(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            x = x - p1 / dp
        p0, p1 = arb(1), x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        dp = n * (x * p1 - p0) / (x * x - 1)
        w = 2 / ((1 - x * x) * dp * dp)
        nodes.append(-x)
        weights.append(w)
        if i <= n // 2:
            nodes.append(x)
            weights.append(w)
    pairs = sorted(zip(nodes, weights), key=lambda p: float(p[0].mid()))
    return pairs


def contour_quad_points(A, eps, sgn_flip=1, N_trap=12288):
    """Uniform periodic trapezoidal rule on analytic 1-periodic contour
    z(x) = x + i * sgn_flip * eps * eta0(x) inside |Im z| < Im S / 2.
    Exponentially convergent with error O(exp(-2 * pi * h * N_trap)).
    """
    pi = arb.pi()
    two_pi = 2 * pi
    sharp = arb(120)
    uniq_A = sorted(set(A))
    pos_pts = [arb(-m) / 19 for m in uniq_A]
    neg_pts = [arb(m) / 19 for m in uniq_A]
    w_dx = arb(1) / N_trap

    pts = []
    for k in range(N_trap):
        x = arb(k) / N_trap
        y = arb(0)
        dy = arb(0)
        for p in pos_pts:
            s = (pi * (x - p)).sin()
            c = (pi * (x - p)).cos()
            val = (-sharp * s * s).exp()
            y += val
            dy += val * (-sharp * two_pi * s * c)
        for p in neg_pts:
            s = (pi * (x - p)).sin()
            c = (pi * (x - p)).cos()
            val = (-sharp * s * s).exp()
            y -= val
            dy -= val * (-sharp * two_pi * s * c)
        pts.append((acb(x, sgn_flip * eps * y), acb(arb(1), sgn_flip * eps * dy) * w_dx))
    return pts


def compute_all_L_contour(A_orig, sign_A, T, S, lam, eps, rq_list, N_trap=16384):
    A = [sign_A * m for m in A_orig]
    pts = contour_quad_points(A_orig, eps, sgn_flip=sign_A, N_trap=N_trap)
    z_strs = [(z.real.mid().str(52), z.imag.mid().str(52)) for z, _ in pts]
    dz_strs = [(dz.real.mid().str(52), dz.imag.mid().str(52)) for _, dz in pts]
    T_str = (T.real.mid().str(52), T.imag.mid().str(52))
    S_str = (S.real.mid().str(52), S.imag.mid().str(52))
    lam_str = (lam.real.mid().str(52), lam.imag.mid().str(52))
    n_workers = min(16, os.cpu_count() or 4)
    chunks = [list(range(i, len(pts), n_workers)) for i in range(n_workers)]
    with ProcessPoolExecutor(
        max_workers=n_workers,
        mp_context=multiprocessing.get_context("spawn"),
        initializer=_init_l_worker,
        initargs=(A, T_str, S_str, lam_str, z_strs, dz_strs, rq_list),
    ) as pool:
        res_chunks = list(pool.map(_worker_L_indices, chunks))
    L_dict = {}
    for p_idx, rq in enumerate(rq_list):
        L = [[acb(0)] * 3 for _ in range(3)]
        for ch_res in res_chunks:
            mat = ch_res[p_idx]
            for i in range(3):
                for l in range(3):
                    (rm, rr), (im, ir) = mat[i][l]
                    L[i][l] += acb(arb(rm, rr), arb(im, ir))
        L_dict[rq] = L
    return L_dict


def build_M_from_L(A_orig, sign_A, r, q, T, lam, L, d1_T):
    A = [sign_A * m for m in A_orig]
    is_rep = (A[0] == A[1])
    a = arb(1) / 19

    # P: residue matrix of f_A(z) = prod theta1(z+ma)/theta1(z-ma) at m_i a
    # Notice constant -i/(eta(T)*e(T/12)) cancels completely in f_A!
    P = [[acb(0)] * 3 for _ in range(3)]
    if not is_rep:
        for i in range(3):
            mi = A[i] * a
            num = acb(1)
            den = d1_T
            for l in range(3):
                num *= theta1(mi + A[l] * a, T)
                if l != i:
                    den *= theta1(mi - A[l] * a, T)
            P[i][i] = num / den
    else:
        m0, m2 = A[0] * a, A[2] * a
        # Extract Laurent u2/w^2 + u1/w at w -> 0 via 32-point circle of radius 1e-3 (exact analytic!)
        rad = arb("1e-3")
        nc = 32
        u1, u2 = acb(0), acb(0)
        for k in range(nc):
            ang = arb(k) / nc
            w = rad * e(ang)
            fval = acb(1)
            for l in range(3):
                fval *= theta1(m0 + A[l] * a + w, T) / theta1(m0 - A[l] * a + w, T)
            u1 += fval * w / nc
            u2 += fval * (w * w) / nc
        P[0][0], P[0][1] = u1, u2
        P[1][0], P[1][1] = u2, acb(0)
        num2 = acb(1)
        for l in range(3):
            num2 *= theta1(m2 + A[l] * a, T)
        den2 = d1_T * (theta1(m2 - m0, T) ** 2)
        P[2][2] = num2 / den2

    psi_T = e(arb(r) / 19 + arb(q) / 7)
    D = [psi_T ** m for m in A]
    R = [acb(1), (1 / lam) if is_rep else acb(1), acb(1)]
    E = [acb(1), acb(-1) if is_rep else acb(1), acb(1)]
    mu = (lam - 1) / (2 * arb.pi() * acb(0, 1) * lam)

    M = [[acb(0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = acb(0)
            for l in range(3):
                s += P[i][l] * D[l] * R[l] * L[j][l]
            M[i][j] = mu * s
    J = [[P[i][l] * E[l] for l in range(3)] for i in range(3)]
    return M, J


def mat_det3(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def mat_mul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(3)), acb(0)) for j in range(3)] for i in range(3)]


def mat_trans(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def mat_tr(A):
    return sum((A[i][i] for i in range(3)), acb(0))


def main():
    ctx.prec = 160
    lam, zeta, E_arr, W_arr = gamma_ratios()
    r_base = arb(1) / 19
    T = (lam - 1) * r_base
    S = T / lam
    d1_T = theta1_prime0(T)
    eps = S.imag / arb("2.2")
    s2 = (lam - 1) ** 2 / lam
    omega = e(arb(1) / 7)

    def h_vals(A_list):
        H = [acb(1) for _ in range(19)]
        for j in range(19):
            v = acb(1)
            for m in A_list:
                v *= E_arr[(m - j) % 19] / E_arr[(-m - j) % 19]
            H[j] = v
        negA = {(-m) % 19 for m in A_list}
        return [H[(-j) % 19] if j in negA else H[j] for j in range(19)]

    triples = [
        ("distinct (1,2,-3)", [1, 2, -3]),
        ("repeated (1,1,-2)", [1, 1, -2]),
    ]
    rq_cases = [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 3)]
    all_rqs = list(dict.fromkeys(rq_cases + [(r, -q) for r, q in rq_cases if q != 0]))

    for name, A in triples:
        n_trap = 24576 if A[0] == A[1] else 20480
        L_pos_map = compute_all_L_contour(A, +1, T, S, lam, eps, all_rqs, N_trap=n_trap)
        L_neg_map = compute_all_L_contour(A, -1, T, S, lam, eps, rq_cases, N_trap=n_trap)

        phase = 9 * sum((A[i] - A[l]) ** 2 for i in range(3) for l in range(i + 1, 3))
        denom = acb(1)
        for m1 in A:
            for m2 in A:
                denom *= E_arr[(-m1 - m2) % 19]
        D_pred = ((lam - 1) / lam) ** 3 * (lam ** -3) * zeta[phase % 19] / denom
        hv = h_vals(A)
        B_kj = [[acb(0)] * 19 for _ in range(3)]
        for k_idx in range(3):
            for j in range(19):
                prod_b = acb(1)
                for m in A:
                    prod_b *= W_arr[k_idx][(m + j) % 19] * W_arr[k_idx][(m - j) % 19]
                B_kj[k_idx][j] = prod_b

        for r, q in rq_cases:
            M_pos, J_pos = build_M_from_L(A, +1, r, q, T, lam, L_pos_map[(r, q)], d1_T)
            M_neg, _ = build_M_from_L(A, -1, r, q, T, lam, L_neg_map[(r, q)], d1_T)

            det_rel = abs(mat_det3(M_pos) - D_pred) / abs(D_pred)
            require(det_rel < arb("1e-12"), f"{name} (r={r},q={q}) det mismatch: {det_rel}")

            lhs_inv = mat_mul(M_pos, mat_mul(J_pos, mat_trans(M_neg)))
            j_scale = max(abs(s2 * J_pos[i][j]) for i in range(3) for j in range(3))
            inv_rel = max(
                abs(lhs_inv[i][j] - s2 * J_pos[i][j])
                for i in range(3)
                for j in range(3)
            ) / j_scale
            require(inv_rel < arb("1e-12"), f"{name} (r={r},q={q}) inverse mismatch: {inv_rel}")

            if q == 0:
                tr1_obs = mat_tr(M_pos)
                tr1_pred = sum((zeta[(r * j) % 19] * hv[j] for j in range(19)), acb(0))
                tr1_err = abs(tr1_obs - tr1_pred) / abs(tr1_pred)
                require(tr1_err < arb("1e-12"), f"{name} (r={r},q=0) first trace mismatch: {tr1_err}")
                print(f"PASS {name} (r={r}, q=0): det={det_rel}, inv={inv_rel}, tr1={tr1_err}", flush=True)
            else:
                M_minus_q, _ = build_M_from_L(A, +1, r, -q, T, lam, L_pos_map[(r, -q)], d1_T)
                tr2_obs = mat_tr(mat_mul(M_minus_q, M_pos))
                tr2_pred = acb(0)
                for j in range(19):
                    bk = sum((omega ** ((q * (k + 1)) % 7) + omega ** ((-q * (k + 1)) % 7)) * B_kj[k][j] for k in range(3))
                    tr2_pred += zeta[(2 * r * j) % 19] * (hv[j] ** 2 + bk)
                tr2_pred *= (lam - 1) / (lam + 1)
                tr2_err = abs(tr2_obs - tr2_pred) / abs(tr2_pred)
                require(tr2_err < arb("1e-12"), f"{name} (r={r},q={q}) second trace mismatch: {tr2_err}")
                print(f"PASS {name} (r={r}, q={q}): det={det_rel}, inv={inv_rel}, tr2={tr2_err}", flush=True)


if __name__ == "__main__":
    main()
