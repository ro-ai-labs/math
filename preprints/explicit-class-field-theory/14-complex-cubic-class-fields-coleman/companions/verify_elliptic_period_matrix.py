"""Direct contour quadrature for elliptic_period_matrix.tex (python-flint 0.9.0)."""

from flint import acb, arb, acb_mat, ctx


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def pad(z, err):
    return z + acb(arb(0, err), arb(0, err))


ctx.prec = 192
ii = acb(0, 1)
pii = 2 * ii * arb.pi()


def e(z):
    return (pii * z).exp()


r = arb(2) / 3
for _ in range(6):
    r -= (r**3 + r - 1) / (3 * r * r + 1)
r += arb(0, abs(r**3 + r - 1))
check(r.lower() ** 3 + r.lower() < 1 < r.upper() ** 3 + r.upper(), "cubic bracket")
x = acb(-r / 2, (1 + 3 * r * r / 4).sqrt())
lam = x**5
T = (lam - 1) / 11
S = T / lam
zeta = [e(arb(j) / 11) for j in range(11)]
q, p = e(T), e(S)
N = 16384
P = N // 2
h = S.imag / 2
rho = arb("0.99225")
eta = arb("0.985")
check(0 < S.imag < T.imag and abs(p) < arb(".97") and abs(q) < arb(".97"), "periods")
check(e(ii * h).real < eta and e(ii * h / 2).real < rho, "analytic strip")
check(1 - arb(".97") ** (arb(1) / 11) > arb(1) / 400, "kernel denominator")
check(160000 / (1 - rho) ** 2 < 10**10, "kernel uniform bound")
Ktail = 160000 * (P + 2) * eta ** (P - 1) / (1 - eta) ** 2
Gtail = 64 * eta ** (P + 1) / ((P + 1) * (1 - eta))
alias = 2 * 10**10 * 10**20 * 1000 * rho**N / (1 - rho**N)
check(arb(23).exp() < 10**10 and alias < arb("1e-21"), "aliasing")


def Gline(h):
    x = arb(-2) * arb.pi() * h
    a = [
        2 * (zeta[j] - zeta[-j]) + zeta[-2 * j % 11] - zeta[2 * j % 11]
        for j in range(11)
    ]
    C = [acb(0)] * N
    # Sum absolute bounds independently at each outer edge of the strip.
    edges = [h / 2, 3 * h / 2]
    totals = [arb(0), arb(0)]
    for d in range(1, P + 1):
        u, v = q**d, p**d
        coef = a[d % 11] / (d * (1 - u) * (1 - v))
        if h > 0:
            b, c = 1, u * v
        else:
            b, c = u + v - u * v, u + v - 1
        C[-d] += coef * b * (d * x).exp()
        C[d] += coef * c * (-d * x).exp()
        if d <= 2048:
            for j, y in enumerate(edges):
                t = (-2 * arb.pi() * d * y).exp()
                totals[j] += abs(coef) * (abs(b) * t + abs(c) / t)
    check(arb(".97") ** 2048 < arb(".001"), "log denominators")
    check(
        all(v + 64 * rho**2049 / (2049 * (1 - rho)) < 23 for v in totals),
        "log strip norm",
    )
    return [pad(t, Gtail).exp() for t in acb.dft(C)]


def kline(t, a, b, j, h):
    # k_s(z-j/11), plus derivative with respect to the pole
    C = [acb(0)] * N
    D = [acb(0)] * N
    for n in range(-P, P):
        u = n + a
        d = e(t * u - b)
        C[-n] = -pii * (1 if h > 0 else d) / (1 - d) * e(u * (ii * h - arb(j) / 11))
        D[-n] = -pii * u * C[-n]
    return ([pad(t, Ktail) for t in acb.dft(C)], [pad(t, Ktail) for t in acb.dft(D)])


def mask(h):
    A = []
    for j in (1, 1, -2, -1, -1, 2):
        A.append(
            [zeta[(j * k) % 11] * (k if len(A) in (1, 4) else 1) for k in range(6)]
        )
    # derivatives zero
    coefs = acb_mat(A).solve(acb_mat([[v] for v in (1, 0, 1, 0, 0, 0)]))
    C = [acb(0)] * N
    check(
        1 + sum(abs(coefs[k, 0]) * e(-3 * ii * k * abs(h) / 2).real for k in range(6))
        < 1000,
        "mask",
    )
    for k in range(6):
        C[-k] = coefs[k, 0] * e(k * ii * h)
    if h > 0:
        C = [-z for z in C]
        C[0] += 1
    return acb.dft(C)


def Bmat():
    a = acb(1) / 11

    def phi(x, n=0):
        return x.modular_theta(T, n)[0]

    d = phi(acb(0), 1)

    def ll(x):
        return phi(x, 1) / phi(x)

    # f = phi(x+a)^2 phi(x-2a)/(phi(x-a)^2 phi(x+2a))
    A = phi(2 * a) ** 2 * phi(-a) / (d**2 * phi(3 * a))
    B = A * (2 * ll(2 * a) + ll(-a) - ll(3 * a))
    R = phi(-a) ** 2 * phi(-4 * a) / (phi(-3 * a) ** 2 * d)
    check(abs(B + R) < arb("1e-39"), "residue sum")
    return acb_mat([[B, A, 0], [A, 0, 0], [0, 0, R]])


def main():
    labels()
    a, b = arb(3) / 11, arb(1) / 11
    M = acb_mat(3, 3)
    for y in (h, -h):
        val = [g * m for g, m in zip(Gline(y), mask(y))]
        k, d = kline(T, -a, -b, 1, y)
        l, _ = kline(T, -a, -b, -2, y)
        H = [k, d, l]
        k, d = kline(S, a, b, 1, y)
        l, _ = kline(S, a, b, -2, y)
        Y = [k, d, l]
        for j in range(3):
            factor = zeta[[1, 1, -2][j]] / lam ** [1, 2, 1][j]
            for i in range(3):
                M[j, i] += (
                    pad(sum(v * x * w for v, x, w in zip(val, H[i], Y[j])) / N, alias)
                    * factor
                )
    M = Bmat() * M * ((lam - 1) / pii / zeta[8])
    root = unit_half()
    s = (lam - 1) / lam.sqrt()
    c = [zeta[i] + zeta[-i] for i in range(6)]

    def tr(w):
        return (
            w ** (-6)
            + c[1] * lam * w**4
            - c[2] * lam.sqrt() * w
            + c[3] * w ** (-4)
            + c[4]
            + c[5] * w**2
        )

    det = (-s * root**3) ** 3
    char = M.charpoly()
    print("degree, computed coefficient, absolute discrepancy")
    for d, t in enumerate([-det, det / s**2 * tr(1 / root), -tr(root)]):
        err = abs(char[d] - t)
        print(d, char[d].str(14), err.str(6))
        check(char[d].overlaps(t) and err < arb("1e-18"), "quadrature")
    print("PASS independent elliptic period matrix, determinant and inverse trace.")


def chi(k):
    if k % 11 == 0:
        return 0
    return 1 if k % 11 in (1, 3, 4, 5, 9) else -1


def labels():
    def phase(j):
        return 3 * j**3 + 8 * j**2 + 9 * j

    for sign in [1, -1]:
        labels = [sign, sign, -2 * sign]
        for j in range(-5, 6):
            k = -j if -j in labels else j
            pairs = [(l - k, -l - k) for l in labels]
            m = sum(int(y % 11 != 0) - int(x % 11 != 0) for x, y in pairs)
            n = sum(chi(y) - chi(x) for x, y in pairs)
            step = sum(phase(x) - phase(y) for x, y in pairs)
            check(m == [0, 2, 1, 0, 0, 0][abs(j)], "lambda exponent")
            check(n == sign * [-6, 4, 1, -4, 0, 2][abs(j)], "V exponent")
            check((step - 8 * sign) % 11 == 0, "trace phase")
        phase_det = 5 * sum(
            (x - y) ** 2 for i, x in enumerate(labels) for y in labels[i + 1 :]
        )
        phase_det -= sum(phase(-x - y) for x in labels for y in labels)
        check((phase_det - 24 * sign) % 11 == 0, "determinant phase")
        check(all(chi(-x - y) == sign for x in labels for y in labels), "ninth power")
    print("PASS exact label arithmetic.")


def unit_half():
    # The independent Lambert expansion for exp(D/2).
    Q, R = e((2 + x) / 11), e((4 - x * x) / 11)
    r = arb(2) / 3
    check(max(abs(Q), abs(R)) < r, "Lambert nomes")
    series = sum(
        chi(n) * (Q**n + R**n) / (n * (1 - Q**n) * (1 - R**n)) for n in range(1, 401)
    )
    return (
        -ii * arb(11).sqrt() * pad(series, 2 * r**401 / (401 * (1 - r) ** 3)) / 2
    ).exp()


if __name__ == "__main__":
    main()
