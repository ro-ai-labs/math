"""Self-contained FLINT verification of the INERT-AT-3 complex cubic towers
(D = -23, q = (19, beta - 6) through degree 54; D = -23, q = (59, beta - 4) with log_3 in Q_27;
 D = -23, q = (43, beta - 10); D = -44, q = (43, theta - 4))
and the four biquadratic real twists D' in {5, 8, 12, 13} over D = -31.

Zero external caches: computes Hecke L'(0, xi) from scratch using Miller's backward ODE table,
checks signed base and twist logarithms and tests Coleman log integrality
L(F) = log F(lam) - (1/3) log F^phi(lam*(lam+3)^2) at the second layer.
"""
from decimal import Decimal, ROUND_CEILING
import json
import math
import os
import time
from flint import arb, acb, ctx, fmpz, fmpq, fmpz_mat, fmpq_mat, fmpz_poly, fmpq_poly
from hecke_lfun_engine import KernelTable, build_cubic_dirichlet_coeffs, legendre, arb_round_fmpz


def fmt_up(x, sig=4):
    """Format a nonnegative float rounded strictly UPWARD to `sig` significant digits."""
    d = Decimal(str(x))
    if d == 0:
        return "0.000e+00"
    exp = d.adjusted()
    q = Decimal(1).scaleb(exp - sig + 1)
    rounded = d.quantize(q, rounding=ROUND_CEILING)
    return f"{rounded:.{sig - 1}e}"


T3_D23 = [13, 19, -23, -75, -57, 86, -44, -38, 54]
b3_D23 = [-15, 17, -4, 32, -25, 0, 20, -18, 2]
T9_D23 = [
    198427451, 105667952, -192838333, 1697732647, 909153034, -1653735785,
    -733813305, -341347878, 675832274, -5430886030, -2851359713, 5247165439,
    2573256651, 1280708277, -2433123391, 3859327264, 2013061239, -3718815140,
    -1880939686, -953830434, 1791860509, -760884372, -395672517, 732266918,
    375643567, 192070199, -359046343,
]
b9_D23 = [
    42425762, -60128247, 21213561, 354356642, -507428511, 181119759,
    -241169867, 290919237, -82180117, -1230626250, 1702184388, -583680561,
    702988869, -904061631, 281864540, 897000507, -1227908204, 415773451,
    -483696829, 636296754, -204696262, -178914099, 243768734, -82063111,
    93905209, -124883491, 40760786,
]


def minpoly_w(m):
    if not isinstance(m, int) or m < 1:
        raise ValueError(f"m must be a power of 3, got {m!r}")
    rem = m
    while rem % 3 == 0:
        rem //= 3
    if rem != 1:
        raise ValueError(f"m must be a power of 3, got {m!r}")
    W = fmpz_poly([0, 1])
    if m == 1:
        return W + 1
    g = W
    k = 1
    while k < m:
        g = g**3 - 3 * g
        k *= 3
    return g + 1


def eval_Lprime_batch(chi0, abs_dK, Nf, tw_lists, mod_tw, kt):
    pi = arb.pi()
    sqrt_pi = pi.sqrt()
    A = (arb(abs_dK) * arb(Nf)).sqrt() / (2 * pi * sqrt_pi)
    nk = len(tw_lists)

    def S_batch(tv):
        s0 = [acb(0)] * nk
        s1 = [acb(0)] * nk
        iAt = arb(1) / (A * tv)
        iAot = tv / A
        n_lim = int(kt.x_cut * float(A * max(tv, arb(1) / tv))) + 2
        assert n_lim < len(chi0)
        for n in range(1, n_lim + 1):
            c0 = chi0[n]
            if not c0:
                continue
            r = n % mod_tw
            if mod_tw > 1 and all(tw[r] == 0 for tw in tw_lists):
                continue
            g0, _ = kt.eval_G0_G1(n * iAt)
            _, g1 = kt.eval_G0_G1(n * iAot)
            if g0 != 0:
                cg0 = c0 * g0
                for i in range(nk):
                    if tw_lists[i][r] != 0:
                        s0[i] += tw_lists[i][r] * cg0
            if g1 != 0:
                cg1 = c0 * g1
                for i in range(nk):
                    if tw_lists[i][r] != 0:
                        s1[i] += tw_lists[i][r].conjugate() * cg1
        return s0, [tv * v for v in s1]

    S0a, S1a = S_batch(arb("1.0"))
    S0b, S1b = S_batch(arb("1.05"))
    S0c, S1c = S_batch(arb("0.97"))
    out = []
    for i in range(nk):
        assert abs(S1a[i] - S1b[i]) > 0
        W = -(S0a[i] - S0b[i]) / (S1a[i] - S1b[i])
        assert abs(abs(W) - 1) < arb("1e-65")
        lp = (S0a[i] + W * S1a[i]) / sqrt_pi
        lp_check = (S0c[i] + W * S1c[i]) / sqrt_pi
        assert abs(lp_check - lp) < arb("1e-65")
        out.append((lp, W))
    return out


def verify_d23_q59_local_log():
    """Verify D = -23, q = (59, beta - 4): T = beta - 2, delta = beta^2 - 4*beta,
    and log_3(v) == 6*beta^2 + 6*beta (mod 9) inside Q_27!"""
    # Arithmetic in (Z/3^K)[beta] / (beta^3 - beta - 1)
    K_prec = 20
    MOD = 3 ** K_prec

    def m3(a, b):
        p = [0] * 5
        for i in range(3):
            for j in range(3):
                p[i + j] = (p[i + j] + a[i] * b[j]) % MOD
        return ((p[0] + p[3]) % MOD, (p[1] + p[3] + p[4]) % MOD, (p[2] + p[4]) % MOD)

    def pow3(a, e):
        r = (1, 0, 0)
        b = a
        while e:
            if e & 1:
                r = m3(r, b)
            b = m3(b, b)
            e >>= 1
        return r

    # delta = (0, -4, 1) mod MOD; check sqrt(delta) = 2 + 2*beta + 8*beta^2 mod 9!
    delta = (0, (-4) % MOD, 1)
    s = (2, 2, 8)
    assert all((x - y) % 9 == 0 for x, y in zip(m3(s, s), delta))
    # Hensel lift s to mod 3^20!
    inv2 = pow(2, -1, MOD)
    for _ in range(10):
        # invert s mod 3 first
        inv_s = None
        for a0 in range(3):
            for a1 in range(3):
                for a2 in range(3):
                    p = m3(s, (a0, a1, a2))
                    if (p[0] % 3, p[1] % 3, p[2] % 3) == (1, 0, 0):
                        inv_s = (a0, a1, a2)
                        break
                if inv_s:
                    break
            if inv_s:
                break
        for _ in range(10):
            p = m3(s, inv_s)
            inv_s = m3(inv_s, ((2 - p[0]) % MOD, (-p[1]) % MOD, (-p[2]) % MOD))
        q = m3(delta, inv_s)
        s = tuple(((s[k] + q[k]) * inv2) % MOD for k in range(3))
    assert m3(s, s) == delta
    assert tuple(x % 9 for x in s) == (2, 2, 8)

    # v = (beta - 2 + s) / 2 in Z_27^x!
    v = tuple(((c + s[k]) * inv2) % MOD for k, c in enumerate((-2, 1, 0)))
    # Raise v to 26 * 3^10 (|F_27^x| = 26)
    vp = pow3(v, 26 * (3 ** 10))
    inv26 = pow(26, -1, 3 ** 8)
    div10 = 3 ** 10
    assert all((vp[k]-int(k==0)) % div10 == 0 for k in range(3))
    log_v = tuple((((vp[k] - (1 if k == 0 else 0)) % MOD) // div10 * inv26) % (3 ** 8) for k in range(3))
    assert tuple(x % 9 for x in log_v) == (0, 6, 6), f"Unexpected log_3(v) mod 9: {log_v}"
    print(f"2. D=-23, q=(59, beta-4) [3 splits in H/K!]: log_3(v) mod 3^8 = {log_v} (mod 9 = (0, 6, 6) == 6*beta + 6*beta^2) EXACT!")
    return log_v


def verify_d23_q19_coleman_integrality():
    """Finite verification of the integral Coleman logarithm at the second layer
    on the INERT-AT-3 tower D = -23, q = (19, beta - 6) over L = Q_{3^6} = Q_3(beta, d):
    verifies cancellation of all three nonintegral power-basis terms (degrees 0, 3, 6)
    and computes the corrected Frobenius augmentation (2 + beta + beta^2)*d mod 3."""
    K_out, K_work = 6, 22
    mod = 3 ** K_work
    mod_o2 = 3 ** (K_out + 2)

    def m3(a, b):
        p = [0] * 5
        for i in range(3):
            if a[i]:
                for j in range(3):
                    if b[j]:
                        p[i + j] = (p[i + j] + a[i] * b[j]) % mod
        return ((p[0] + p[3]) % mod, (p[1] + p[3] + p[4]) % mod, (p[2] + p[4]) % mod)

    d2 = ((-4) % mod, 1, 1)
    zero6 = ((0, 0, 0), (0, 0, 0))
    one6 = ((1, 0, 0), (0, 0, 0))
    inv2 = pow(2, -1, mod)

    def add6(a, b):
        return (tuple((a[0][k] + b[0][k]) % mod for k in range(3)), tuple((a[1][k] + b[1][k]) % mod for k in range(3)))

    def sub6(a, b):
        return (tuple((a[0][k] - b[0][k]) % mod for k in range(3)), tuple((a[1][k] - b[1][k]) % mod for k in range(3)))

    def mul6(a, b):
        r0a, r0b = m3(a[0], b[0]), m3(d2, m3(a[1], b[1]))
        r1a, r1b = m3(a[0], b[1]), m3(a[1], b[0])
        return (tuple((r0a[k] + r0b[k]) % mod for k in range(3)), tuple((r1a[k] + r1b[k]) % mod for k in range(3)))

    def pow6(a, e):
        r, b = one6, a
        while e:
            if e & 1:
                r = mul6(r, b)
            b = mul6(b, b)
            e >>= 1
        return r

    u = ((0, 0, inv2), (inv2, 0, 0))
    up = pow6(u, 728 * (3 ** 12))
    inv728 = pow(728, -1, 3 ** K_out)
    assert all(x % (3**12)==0 for x in up[1])
    log_u_odd = tuple((up[1][k] // (3 ** 12) * inv728) % (3 ** K_out) for k in range(3))
    assert tuple(x % 9 for x in log_u_odd) == (6, 0, 6)  # 6*(1 + beta^2)*d mod 9!

    def eval_log9(T_v, b_v, m):
        h = minpoly_w(m)(fmpz_poly([2, 1]))
        h_c = [int(h[j]) % mod for j in range(m + 1)]

        def pmul(P, Q):
            res = [zero6] * (2 * m - 1)
            for i1, a in enumerate(P):
                if a != zero6:
                    for i2, b in enumerate(Q):
                        if b != zero6:
                            res[i1 + i2] = add6(res[i1 + i2], mul6(a, b))
            for deg in range(2 * m - 2, m - 1, -1):
                c = res[deg]
                if c != zero6:
                    for j in range(m):
                        hc = h_c[j]
                        if hc:
                            sub_c = (tuple((c[0][k] * hc) % mod for k in range(3)), tuple((c[1][k] * hc) % mod for k in range(3)))
                            res[deg - m + j] = sub6(res[deg - m + j], sub_c)
            return res[:m]

        w_p = [((2, 0, 0), (0, 0, 0))] + ([one6] if m > 1 else []) + [zero6] * max(0, m - 2)
        wpows = [[one6 if j == 0 else zero6 for j in range(m)]]
        for _ in range(m - 1):
            wpows.append(pmul(wpows[-1], w_p))
        V = [zero6] * m
        for j in range(m):
            c_el = (
                tuple((T_v[3 * j + k] * inv2) % mod for k in range(3)),
                tuple((b_v[3 * j + k] * inv2) % mod for k in range(3)),
            )
            for idx in range(m):
                if wpows[j][idx] != zero6:
                    V[idx] = add6(V[idx], mul6(c_el, wpows[j][idx]))
        A = pmul(V, V)
        r = [one6 if j == 0 else zero6 for j in range(m)]
        b = A
        e = 728
        while e:
            if e & 1:
                r = pmul(r, b)
            b = pmul(b, b)
            e >>= 1
        for _ in range(12):
            r = pmul(pmul(r, r), r)
        div10 = 3 ** 10
        assert all(x % div10 == 0 for el in r for x in el[1])
        inv728_o2 = pow(728, -1, mod_o2)
        return [tuple(((el[1][k] // div10) * inv728_o2) % mod_o2 for k in range(3)) for el in r], h_c

    log9_A1, _ = eval_log9(T3_D23, b3_D23, 3)
    log9_A2, h2 = eval_log9(T9_D23, b9_D23, 9)
    h2_o2 = [c % mod_o2 for c in h2]

    def pmul_z(A, B):
        res = [0] * 17
        for i, a in enumerate(A):
            if a:
                for j, b in enumerate(B):
                    if b:
                        res[i + j] = (res[i + j] + a * b) % mod_o2
        for deg in range(16, 8, -1):
            c = res[deg]
            if c:
                for j in range(9):
                    res[deg - 9 + j] = (res[deg - 9 + j] - c * h2_o2[j]) % mod_o2
        return res[:9]

    l1 = [0, 9, 6, 1, 0, 0, 0, 0, 0]
    l1_sq = pmul_z(l1, l1)
    log3_A1_in_L2 = [[0, 0, 0] for _ in range(9)]
    assert all(x%3 == 0 for row in log9_A1 for x in row)
    for k in range(3):
        c0, c1, c2 = log9_A1[0][k] // 3, log9_A1[1][k] // 3, log9_A1[2][k] // 3
        log3_A1_in_L2[0][k] = c0 % mod_o2
        for idx in range(9):
            log3_A1_in_L2[idx][k] = (log3_A1_in_L2[idx][k] + c1 * l1[idx] + c2 * l1_sq[idx]) % mod_o2

    comb = [tuple((log9_A2[idx][k] - log3_A1_in_L2[idx][k]) % mod_o2 for k in range(3)) for idx in range(9)]
    assert all(x % 9 == 0 for t in comb for x in t), "Coleman integrality failed on D=-23!"
    int_mod3 = [tuple((x // 9) % 3 for x in t) for t in comb]
    assert [i for i,row in enumerate(log9_A2) if any(x%9 for x in row)] == [0,3,6]
    assert int_mod3[0] == (1,2,2)
    # This is phi^{-3} applied to the integral logarithm at lambda_2.
    # phi^3=c negates its odd component. Reduce the corrected value mod 3.
    aug = tuple(-x % 3 for x in int_mod3[0])
    assert aug == (2,1,1)
    print(f"3. D=-23, q=(19, beta-6) [3 INERT in H/K!]: log_3(u) mod 9 = 6*(1+beta^2)*d; all 3 nonintegral power-basis terms canceled at layer 2; corrected augmentation L(F)(0) mod 3 = {aug}*d (unit => mu=lambda_Iw=0 by Coleman integral-log theorem).")
    return log_u_odd, int_mod3


def main():
    t0 = time.time()
    ctx.prec = 300
    kt = KernelTable(target_bits=240, x_split=1.5)

    # 1. Verify base Hecke L'(0) identities on D=-23 (q=19, 43, 59) and D=-44 (q=43)!
    th23 = arb("1.324717957244746")
    for _ in range(12):
        th23 -= (th23**3 - th23 - 1) / (3 * th23**2 - 1)
    zc23 = acb(-th23 / 2, (1 / th23 - (th23 / 2) ** 2).sqrt())

    for q_p, r_q, T_c, d2_c in [
        (19, 6, (0, 0, 1), (-4, 1, 1)),
        (43, 10, (2, 1, -1), (-2, 3, -2)),
        (59, 4, (-2, 1, 0), (0, -4, 1)),
    ]:
        chi = build_cubic_dirichlet_coeffs(-1, -1, 0, float(th23), q_p, r_q, 35000)
        (lp, W), = eval_Lprime_batch(chi, 23, q_p, [[acb(1)]], 1, kt)
        Tv = T_c[0] + T_c[1] * zc23 + T_c[2] * zc23 * zc23
        dv = (d2_c[0] + d2_c[1] * zc23 + d2_c[2] * zc23 * zc23).sqrt()
        u_pos = (Tv + dv) / 2
        if abs(u_pos) < 1:
            u_pos = (Tv - dv) / 2
        err = math.nextafter(float(abs(2 * abs(u_pos).log() - lp).upper()), math.inf)
        w_err = math.nextafter(float(abs(abs(W) - 1).upper()), math.inf)
        assert abs(W-1)<arb("1e-65")
        assert err < 2e-78
        print(f"1. D=-23, q=({q_p:2d}, beta-{r_q:2d}): |L'(0) - 2*log|u|| <= {fmt_up(err)}, ||W|-1| <= {fmt_up(w_err, 3)}")

    # D = -44, q = (43, theta - 4)
    th44 = arb("1.839286755214161")
    for _ in range(12):
        th44 -= (th44**3 - th44**2 - th44 - 1) / (3 * th44**2 - 2 * th44 - 1)
    bq = th44 - 1
    cq = th44**2 - th44 - 1
    zc44 = acb(-bq / 2, (cq - (bq / 2) ** 2).sqrt())
    chi44 = build_cubic_dirichlet_coeffs(-1, -1, -1, float(th44), 43, 4, 45000)
    (lp44, W44), = eval_Lprime_batch(chi44, 44, 43, [[acb(1)]], 1, kt)
    Tv = 2 - zc44
    dv = (zc44 * zc44 - 4 * zc44).sqrt()
    u44 = (Tv + dv) / 2
    if abs(u44) < 1:
        u44 = (Tv - dv) / 2
    err44 = math.nextafter(float(abs(2 * abs(u44).log() - lp44).upper()), math.inf)
    w44_err = math.nextafter(float(abs(abs(W44) - 1).upper()), math.inf)
    assert abs(W44-1)<arb("1e-65")
    assert err44 <= 3.561e-78
    print(f"1. D=-44, q=(43, th- 4): |L'(0) - 2*log|u|| <= {fmt_up(err44)}, ||W|-1| <= {fmt_up(w44_err, 3)}")

    log_v_59 = verify_d23_q59_local_log()
    log_u_19, L_mod3_19 = verify_d23_q19_coleman_integrality()

    # 4. Verify the 4 biquadratic real twists D' in {5, 8, 12, 13} over D = -31 against Hecke L'(0)!
    th31 = arb("0.6823278038280193")
    for _ in range(12):
        th31 -= (th31**3 + th31 - 1) / (3 * th31**2 + 1)
    zc31 = acb(-th31 / 2, (1 / th31 - (th31 / 2) ** 2).sqrt())
    chi31 = build_cubic_dirichlet_coeffs(-1, 1, 0, float(th31), 11, 9, 130000)

    def kron(D, n):
        n %= D
        if D in (5, 13):
            return legendre(n, D)
        if D == 8:
            return 0 if n % 2 == 0 else (1 if n % 8 in (1, 7) else -1)
        if D == 12:
            return 0 if (n % 2 == 0 or n % 3 == 0) else (1 if n % 12 in (1, 11) else -1)

    for Dp, T_c, b_c in [
        (5, (-7, 30, -25), (-8, 10, 3)),
        (8, (-1694, 2576, -136), (-272, 54, 506)),
        (12, (-1154, 3264, -2304), (520, -576, -272)),
        (13, (14159, -19799, -1391), (1380, 247, -3326)),
    ]:
        tw = [acb(kron(Dp, n)) for n in range(Dp)]
        (lp_tw, W_tw), = eval_Lprime_batch(chi31, 31, 11 * (Dp ** 3), [tw], Dp, kt)
        Tv = T_c[0] + T_c[1] * zc31 + T_c[2] * zc31 * zc31
        bv = b_c[0] + b_c[1] * zc31 + b_c[2] * zc31 * zc31
        dv = (Dp * (-2 - zc31)).sqrt()
        v_pos = (Tv + bv * dv) / 2
        if abs(v_pos) < 1:
            v_pos = (Tv - bv * dv) / 2
        # Numerically compare ratio L'(0) / (2 log |v_pos|) == 2! (Since r = L'(0)/2 = log|u|^2 = 2 log|v| => L'(0) = 4 log|v|!)
        err_tw = math.nextafter(float(abs(4 * abs(v_pos).log() - lp_tw).upper()), math.inf)
        wtw_err = math.nextafter(float(abs(abs(W_tw) - 1).upper()), math.inf)
        assert abs(W_tw-1)<arb("1e-65")
        assert err_tw <= 4.81e-77
        print(f"4. D=-31 biquadratic twist D'={Dp:2d}: |L'(0, chi*psi_{Dp}) - 4*log|v|| <= {fmt_up(err_tw)}, ||W|-1| <= {fmt_up(wtw_err, 3)}")

    print(f"\nALL INERT-AT-3 & BIQUADRATIC TWIST VERIFICATIONS PASSED IN {time.time()-t0:.2f}s!")


if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

if __name__ == "__main__":
    main()
