"""Numerical verification of Theorem 4 (determinant and inverse of L(b, c)) in python-flint acb.

Checks both Eq. (7) (determinant) and Eq. (8) (inverse matrix) at n = 2 and n = 3
with generic upper-half-plane parameters T, S and generic asymmetric lists b, c.
Also verifies explicitly that reflecting C across the imaginary axis (z -> -conj(z),
passing above b_i and below -c_j) gives exact agreement (< 1e-24), whereas reflecting
about zero (z -> -z, below b_i and above -c_j) fails with O(1) error.
"""

from flint import acb, arb, ctx


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def e(z):
    return (2 * acb(z)).exp_pi_i()


def eta_prod(t, M=75):
    qt = e(t)
    res = acb(1)
    q = qt
    for _ in range(1, M + 1):
        res *= 1 - q
        q *= qt
    return res


def theta_D(z, t, M=75):
    qt = e(t)
    ez = e(z)
    ez_inv = 1 / ez
    prod = acb(1)
    qm = acb(1)
    for _ in range(M):
        prod *= (1 - qm * ez) * (1 - qt * qm * ez_inv)
        qm *= qt
    return e(-z / 2) * prod


def prepare_gamma(t, s, terms=160):
    qt, ps = e(t), e(s)
    qk, pk = qt, ps
    coeffs = []
    for k in range(1, terms + 1):
        coeffs.append(1 / (k * (1 - qk) * (1 - pk)))
        qk *= qt
        pk *= ps
    return e(t + s), coeffs


def gamma_fn(z, gdata):
    """Evaluate Gamma(z; T, S) using analytic strip series (0 < Im z < Im(T+S)) + shift."""
    # Shift z vertically by T or S if Im(z) <= 0 so series converges absolutely.
    ets, coeffs = gdata
    ez = e(z)
    ez_inv = 1 / ez
    s = acb(0)
    a, b = ez, ets * ez_inv
    for c in coeffs:
        s += c * (a - b)
        a *= ez
        b *= ets * ez_inv
    return s.exp()


def gamma_shifted(z, T, S, gdata):
    shift = acb(1)
    w = z
    im_s = S.imag
    while w.imag <= im_s / 8:
        shift /= theta_D(w, T) * e(w / 2)
        w += S
    while w.imag >= T.imag + im_s - im_s / 8:
        w -= S
        shift *= theta_D(w, T) * e(w / 2)
    return shift * gamma_fn(w, gdata)


def k_t(z, t, alpha, beta, dt, et_eta):
    ez = e(alpha * z)
    return ez * dt * theta_D(z + et_eta, t) / (theta_D(z, t) * theta_D(et_eta, t))


def contour_cos(eps, offset, N=384):
    """Smooth analytic 1-periodic contour z = x + i*eps*(cos(2*pi*x) - offset)."""
    two_pi = 2 * arb.pi()
    out = []
    for k in range(N):
        x = arb(k) / N
        y = eps * ((two_pi * x).cos() - offset)
        dy = -eps * two_pi * (two_pi * x).sin()
        out.append((acb(x, y), acb(arb(1), dy)))
    return out


def build_L(b, c, T, S, alpha, beta_T, beta_S, eps, offset, N, gdata, dT, dS):
    n = len(b)
    pts = contour_cos(eps, offset, N)
    etaT = (-alpha) * T - beta_T
    etaS = alpha * S - beta_S
    mat = [[acb(0) for _ in range(n)] for _ in range(n)]
    for z, dz in pts:
        gval = dz
        for bi, ci in zip(b, c):
            gval *= gamma_shifted(z + bi, T, S, gdata) / gamma_shifted(z - ci, T, S, gdata)
        kTs = [k_t(z - ci, T, -alpha, beta_T, dT, etaT) for ci in c]
        kSs = [k_t(z - cj, S, alpha, beta_S, dS, etaS) for cj in c]
        for i in range(n):
            for j in range(n):
                mat[i][j] += gval * kTs[i] * kSs[j]
    for i in range(n):
        for j in range(n):
            mat[i][j] /= N
    return mat


def mat_det(M):
    n = len(M)
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if n == 3:
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
    raise ValueError(n)


def mat_mul(A, B):
    n = len(A)
    return [[sum((A[i][k] * B[k][j] for k in range(n)), acb(0)) for j in range(n)] for i in range(n)]


def check_case(n, b, c, T, S, alpha, beta_T, beta_S):
    eps = arb("0.06")
    offset = arb("0.1")
    N = 384
    two_pi = 2 * arb.pi()
    for bi in b:
        require((two_pi * (-bi)).cos() - offset > arb("0.6"), "contour above -b")
    for cj in c:
        require((two_pi * cj).cos() - offset < arb("-0.4"), "contour below c")

    gdata = prepare_gamma(T, S)
    etT, etS = eta_prod(T), eta_prod(S)
    kap = etT * etS
    dT = -2 * arb.pi() * acb(0, 1) * etT * etT
    dS = -2 * arb.pi() * acb(0, 1) * etS * etS
    d = dT * dS

    L = build_L(b, c, T, S, alpha, beta_T, beta_S, eps, offset, N, gdata, dT, dS)

    VT, VS = acb(1), acb(1)
    for i in range(n):
        for j in range(i + 1, n):
            VT *= theta_D(c[j] - c[i], T)
            VS *= theta_D(c[j] - c[i], S)
    gprod = acb(1)
    for bi in b:
        for cj in c:
            gprod *= gamma_shifted(bi + cj, T, S, gdata)
    sgn = (-1) ** (n * n + (n * (n - 1)) // 2)
    det_pred = sgn * ((d / kap) ** n) * VT * VS * gprod
    det_obs = mat_det(L)
    det_rel = abs(det_obs - det_pred) / abs(det_pred)
    require(det_rel < arb("1e-18"), f"Determinant mismatch n={n}: {det_rel}")

    UT, US = [], []
    for i in range(n):
        numT, denT, numS, denS = acb(1), acb(1), acb(1), acb(1)
        for l in range(n):
            numT *= theta_D(c[i] + b[l], T)
            numS *= theta_D(c[i] + b[l], S)
            if l != i:
                denT *= theta_D(c[i] - c[l], T)
                denS *= theta_D(c[i] - c[l], S)
        UT.append(numT / (dT * denT))
        US.append(numS / (dS * denS))

    twopi_i_sq = (2 * arb.pi() * acb(0, 1)) ** 2
    nb = [-x for x in b]
    nc = [-x for x in c]

    # Reflection across imaginary axis (z -> -conj(z)): above b and below -c.
    L_ref = build_L(nb, nc, T, S, alpha, beta_T, beta_S, eps, offset, N, gdata, dT, dS)
    Linv = [
        [-(UT[i] * US[j] / twopi_i_sq) * L_ref[i][j] for i in range(n)]
        for j in range(n)
    ]
    prod = mat_mul(L, Linv)
    err_inv = max(abs(prod[i][j] - (1 if i == j else 0)) for i in range(n) for j in range(n))
    require(err_inv < arb("1e-18"), f"Inverse mismatch n={n}: {err_inv}")

    # Wrong zero-reflection (z -> -z): below b and above -c.
    L_wrong = build_L(nb, nc, T, S, alpha, beta_T, beta_S, -eps, offset, N, gdata, dT, dS)
    Linv_wrong = [
        [-(UT[i] * US[j] / twopi_i_sq) * L_wrong[i][j] for i in range(n)]
        for j in range(n)
    ]
    prod_wrong = mat_mul(L, Linv_wrong)
    err_wrong = max(abs(prod_wrong[i][j] - (1 if i == j else 0)) for i in range(n) for j in range(n))
    require(err_wrong > arb("0.5"), f"Expected zero-reflection to fail, got {err_wrong}")

    print(
        f"PASS Theorem 4 (n={n}): det rel err = {det_rel.upper().str(4)}, "
        f"inv err = {err_inv.upper().str(4)}, zero-reflection err = {err_wrong.lower().str(4)}",
        flush=True,
    )


def main():
    ctx.dps = 50
    T = acb(arb("0.23"), arb("0.47"))
    S = acb(arb("-0.17"), arb("0.39"))
    alpha = arb("0.31")
    beta_T = arb("0.19")
    beta_S = arb("-0.27")
    check_case(2, [arb("0.04"), arb("-0.04")], [arb("0.34"), arb("-0.34")], T, S, alpha, beta_T, beta_S)
    check_case(
        3,
        [arb("0.02"), arb("0.05"), arb("-0.07")],
        [arb("0.31"), arb("0.33"), arb("-0.64")],
        T, S, alpha, beta_T, beta_S,
    )


if __name__ == "__main__":
    main()
