"""Self-contained FLINT/Arb Hecke L'(0, xi) engine for Paper 15.

Features:
  1. Miller's Backward ODE Taylor Table for x*f''' + f'' + 2*f = 0 (inverse Mellin kernels
     G_0(x), G_1(x) of Gamma((s+1)/2)*Gamma(s)), evaluated via native FLINT `arb_poly`.
  2. General class-number-1 complex cubic Dirichlet coefficient builder via 3x3 Minkowski LLL.
  Batch evaluation is in the calling scripts. Kernel truncations are numerical.
"""
import math
import time
from flint import arb, acb, arb_poly, ctx, fmpz, fmpq, fmpz_mat, fmpq_mat, fmpz_poly, fmpq_poly, nmod_poly


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def arb_round_fmpz(x):
    return fmpz(int((x + arb("0.5")).floor().unique_fmpz()))


class SmallXSeries:
    """Truncated convergent residue series for f(x), G_0(x), G_1(x) on (0, x_split]."""

    def __init__(self, K_max=150):
        self.K_max = K_max
        gamma_e = arb.const_euler()
        sqrt_pi = arb.pi().sqrt()
        log2 = arb(2).log()

        N_h = 2 * K_max + 3
        H = [arb(0)] * (N_h + 1)
        fact = [arb(1)] * (N_h + 1)
        for n in range(1, N_h + 1):
            H[n] = H[n - 1] + arb(1) / n
            fact[n] = fact[n - 1] * n

        self.sqrt_pi = sqrt_pi
        g32 = arb(3) * gamma_e / 2
        self.c0_const = sqrt_pi * (-g32 - log2)

        self.even_f = [arb(0)] * (K_max + 1)
        self.even0 = [arb(0)] * (K_max + 1)
        self.even1 = [arb(0)] * (K_max + 1)
        pow4 = arb(1)
        for k in range(1, K_max + 1):
            pow4 *= 4
            sgn = -1 if (k & 1) else 1
            base = (sgn * sqrt_pi * pow4 * fact[k] / fact[2 * k]) / fact[2 * k]
            self.even_f[k] = base
            self.even0[k] = base / (-2 * k)
            self.even1[k] = base / (-2 * k - 1)

        self.odd_fA = [arb(0)] * (K_max + 1)
        self.odd_fB = [arb(0)] * (K_max + 1)
        self.odd0_A = [arb(0)] * (K_max + 1)
        self.odd0_B = [arb(0)] * (K_max + 1)
        self.odd1_A = [arb(0)] * (K_max + 1)
        self.odd1_B = [arb(0)] * (K_max + 1)
        for k in range(K_max + 1):
            sgn = -1 if (k & 1) else 1
            pref = arb(sgn * 2) / (fact[k] * fact[2 * k + 1])
            hpart = H[k] / 2 + H[2 * k + 1] - g32
            d0 = 2 * k + 1
            d1 = 2 * k + 2
            self.odd0_B[k] = pref / d0
            self.odd0_A[k] = self.odd0_B[k] * (hpart + arb(1) / d0)
            self.odd1_B[k] = pref / d1
            self.odd1_A[k] = self.odd1_B[k] * (hpart + arb(1) / d1)
            self.odd_fA[k] = -pref * hpart
            self.odd_fB[k] = pref

    def eval_f_G0_G1(self, x):
        lx = x.log()
        x2 = x * x
        f_val = self.sqrt_pi
        g0 = self.c0_const - self.sqrt_pi * lx
        g1 = arb(1) / x - self.sqrt_pi
        xp_odd = x
        xp_even = x2
        tol = arb(2) ** (-(ctx.prec + 10))
        for k in range(self.K_max + 1):
            tf = (self.odd_fA[k] + self.odd_fB[k] * lx) * xp_odd
            t0 = (self.odd0_A[k] - self.odd0_B[k] * lx) * xp_odd
            t1 = (self.odd1_A[k] - self.odd1_B[k] * lx) * xp_odd
            f_val += tf
            g0 += t0
            g1 += t1
            if k >= 1:
                f_val += self.even_f[k] * xp_even
                g0 += self.even0[k] * xp_even
                g1 += self.even1[k] * xp_even
                xp_even *= x2
            xp_odd *= x2
            if k > 8 and abs(tf) < tol and abs(t0) < tol:
                break
        return f_val, g0, g1


class KernelTable:
    """Miller Backward ODE Taylor Table using native FLINT `arb_poly` evaluation."""

    def __init__(self, target_bits, x_split=1.5):
        if x_split <= 0:
            raise ValueError("x_split must be positive")
        t0 = time.time()
        self.target_bits = target_bits
        self.x_split = x_split
        alpha0 = 1.5 * (2.0 ** (1.0 / 3.0))
        ln2 = math.log(2.0)
        u_cut = (target_bits * ln2 + 14.0) / alpha0
        self.x_cut = u_cut ** 1.5
        if not (x_split < self.x_cut):
            raise ValueError(f"Require x_split ({x_split}) < x_cut ({self.x_cut})")
        u_start = u_cut + (target_bits * ln2 + 38.0) / (1.5 * alpha0)
        x_start = u_start ** 1.5

        old_prec = ctx.prec
        ctx.prec = target_bits + 90
        try:
            self.small = SmallXSeries(K_max=max(80, int(target_bits * 0.45)))

            nodes = [x_start]
            cur = x_start
            while cur > x_split + 1e-12:
                step = min(0.08 * cur, 0.45 * (cur ** (1.0 / 3.0)))
                nxt = max(x_split, cur - step)
                nodes.append(nxt)
                cur = nxt

            D_max = max(60, int(target_bits * 0.35))
            inv_n = [arb(0)] + [arb(1) / n for n in range(1, D_max + 5)]

            f0, f1, f2 = arb(1), arb(0), arb(0)
            g0_val, h1_val = arb(0), arb(0)
            raw_segs = []
            tol = arb(2) ** (-(target_bits + 50))

            for i in range(len(nodes) - 1):
                x0 = arb(nodes[i])
                x1 = arb(nodes[i + 1])
                dx = x1 - x0
                inv_x0 = arb(1) / x0
                c = [f0, f1, f2 / 2]
                g = [g0_val]
                h1c = [h1_val]
                dx_pow = arb(1)
                f_next, fp_next, fpp_next = c[0], arb(0), arb(0)
                g_next, h1_next = g[0], h1c[0]

                for k in range(D_max):
                    if k >= 3:
                        m = k - 3
                        ck = -inv_x0 * (
                            (m + 1) * inv_n[m + 3] * c[m + 2]
                            + 2 * inv_n[m + 3] * inv_n[m + 2] * inv_n[m + 1] * c[m]
                        )
                        c.append(ck)
                    gk1 = (-c[k] - (k * g[k] if k > 0 else arb(0))) * inv_x0 * inv_n[k + 1]
                    g.append(gk1)
                    h1c.append(-c[k] * inv_n[k + 1])

                    if k > 0:
                        dx_pow *= dx
                        f_next += c[k] * dx_pow
                    if k >= 1:
                        fp_next += k * c[k] * (dx_pow / dx if k > 1 else arb(1))
                    if k >= 2:
                        fpp_next += k * (k - 1) * c[k] * (dx_pow / (dx * dx) if k > 2 else arb(1))
                    dx_p1 = dx_pow * dx if k > 0 else dx
                    tg = gk1 * dx_p1
                    th = h1c[k + 1] * dx_p1
                    g_next += tg
                    h1_next += th
                    if k >= 10 and abs(c[k] * dx_pow) < tol * abs(f_next) and abs(tg) < tol * (abs(g_next) + arb(1)):
                        break

                if nodes[i + 1] <= self.x_cut:
                    raw_segs.append((nodes[i + 1], nodes[i], x0, g, h1c))
                f0, f1, f2 = f_next, fp_next, fpp_next
                g0_val, h1_val = g_next, h1_next

            f_ex, g0_ex, g1_ex = self.small.eval_f_G0_G1(arb(x_split))
            scale = f_ex / f0
            self.err_g0 = float(abs(scale * g0_val - g0_ex).upper())
            self.err_h1 = float(abs(scale * h1_val - arb(x_split) * g1_ex).upper())

            self.segs = []
            self.x_lefts = []
            for xl, xr, x0, g, h1c in reversed(raw_segs):
                gp = arb_poly([c * scale for c in g])
                hp = arb_poly([c * scale for c in h1c])
                self.segs.append((x0, gp, hp))
                self.x_lefts.append(xl)
        finally:
            ctx.prec = old_prec
        self.build_time = time.time() - t0

    def eval_G0_G1(self, x):
        xf = float(x)
        if xf <= self.x_split:
            _, g0, g1 = self.small.eval_f_G0_G1(x)
            return g0, g1
        if xf >= self.x_cut:
            return arb(0), arb(0)
        lo, hi = 0, len(self.x_lefts) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self.x_lefts[mid] <= xf:
                lo = mid
            else:
                hi = mid - 1
        x0, gp, hp = self.segs[lo]
        h = x - x0
        return gp(h), hp(h) / x


def build_cubic_dirichlet_coeffs(f0, f1, f2, r_real, q_p, r_q, N_max):
    """Build multiplicative Dirichlet coeffs a_n(chi_0) for a class-number-1 complex cubic
    K = Q[x]/(x^3 + f2*x^2 + f1*x + f0) with odd quadratic character at q = (q_p, theta - r_q)."""
    # Requires maximal power-basis order, class number one and a character
    # trivial on the positive units. Positive real sign equals norm sign.
    assert N_max >= 1 and q_p % 4 == 3 and fmpz(q_p).is_prime()
    assert (r_q**3 + f2*r_q**2 + f1*r_q + f0) % q_p == 0
    # Complex roots from real root r_real
    bq = f2 + r_real
    cq = f1 + r_real * bq
    r_re = -bq / 2.0
    r_im = math.sqrt(cq - r_re * r_re)
    s2 = math.sqrt(2.0)
    S = 10**9

    def norm_c(a0, a1, a2):
        # Multiply by 1, t, t^2 where t^3 = -f0 - f1*t - f2*t^2
        # e0 = (a0, a1, a2)
        # e1 = (-a2*f0, a0 - a2*f1, a1 - a2*f2)
        e1_0, e1_1, e1_2 = -a2 * f0, a0 - a2 * f1, a1 - a2 * f2
        # e2 = (-e1_2*f0, e1_0 - e1_2*f1, e1_1 - e1_2*f2)
        e2_0, e2_1, e2_2 = -e1_2 * f0, e1_0 - e1_2 * f1, e1_1 - e1_2 * f2
        return (
            a0 * (e1_1 * e2_2 - e1_2 * e2_1)
            - e1_0 * (a1 * e2_2 - a2 * e2_1)
            + e2_0 * (a1 * e1_2 - a2 * e1_1)
        )

    def find_gen(basis, target_norm):
        B3 = fmpz_mat(3, 3)
        for i, (a0, a1, a2) in enumerate(basis):
            vr = a0 + a1 * r_real + a2 * r_real * r_real
            vre = a0 + a1 * r_re + a2 * (r_re * r_re - r_im * r_im)
            vim = a1 * r_im + a2 * (2.0 * r_re * r_im)
            B3[i, 0] = int(round(S * vr))
            B3[i, 1] = int(round(S * s2 * vre))
            B3[i, 2] = int(round(S * s2 * vim))
        _, U = B3.lll(transform=True)
        red = []
        for i in range(3):
            u0, u1, u2 = int(U[i, 0]), int(U[i, 1]), int(U[i, 2])
            v = tuple(u0 * basis[0][k] + u1 * basis[1][k] + u2 * basis[2][k] for k in range(3))
            red.append(v)
            if abs(norm_c(*v)) == target_norm:
                return v
        for c0 in range(-2, 3):
            for c1 in range(-2, 3):
                for c2 in range(-2, 3):
                    if c0 or c1 or c2:
                        v = tuple(c0 * red[0][k] + c1 * red[1][k] + c2 * red[2][k] for k in range(3))
                        if abs(norm_c(*v)) == target_norm:
                            return v
        raise RuntimeError(f"Bounded LLL search inconclusive for norm {target_norm}")

    leg_tab = [legendre(x, q_p) for x in range(q_p)]
    r2_q = (r_q * r_q) % q_p

    def chi0_alpha(alpha):
        a0, a1, a2 = alpha
        res = (a0 + r_q * a1 + r2_q * a2) % q_p
        if res == 0:
            return 0
        val = norm_c(a0,a1,a2)
        return (1 if val > 0 else -1) * leg_tab[res]

    is_p = bytearray(b"\x01") * (N_max + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(N_max) + 1):
        if is_p[i]:
            is_p[i * i : N_max + 1 : i] = bytearray(len(range(i * i, N_max + 1, i)))

    a = [0] * (N_max + 1)
    a[1] = 1
    for p in range(2, N_max + 1):
        if not is_p[p]:
            continue
        _, facs = nmod_poly([f0, f1, f2, 1], p).factor()
        p_ids = []
        for g, _ in facs:
            d = g.degree()
            if d == 1:
                r = (-int(g[0])) % p
                p_ids.append((1, chi0_alpha(find_gen([(p, 0, 0), (-r, 1, 0), (0, -r, 1)], p))))
            elif d == 2 and p * p <= N_max:
                p_ids.append((2, chi0_alpha(find_gen([(p, 0, 0), (0, p, 0), (int(g[0]), int(g[1]), 1)], p * p))))
            elif d == 3 and p * p * p <= N_max:
                p_ids.append((3, chi0_alpha((p, 0, 0))))
        max_e, pw = 0, 1
        while pw * p <= N_max:
            pw *= p
            max_e += 1
        loc = [0] * (max_e + 1)
        loc[0] = 1
        for d, ch in p_ids:
            if ch:
                for e in range(d, max_e + 1):
                    loc[e] += ch * loc[e - d]
        for n in range(1, N_max // p + 1):
            an = a[n]
            if an and n % p != 0:
                pk, e = p, 1
                while n * pk <= N_max:
                    if loc[e]:
                        a[n * pk] = an * loc[e]
                    pk *= p
                    e += 1
    return a
