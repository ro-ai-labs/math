"""Universal Class-Number-1 CM Cross-Trace Verification, Exact Closed-Form Height
Witnesses, and O(n log n) Rader-FFT Full-Spectrum Census for M_k = F_{y/x}(k).
"""
from __future__ import annotations

import math
from math import gcd
import time

import mpmath as mp
import numpy as np
import sympy as sp

from .arithmetic import (
    HEEGNER_LIST,
    canonical_lift_point,
    ec_add_proj_mod_M,
    ec_mul_proj_mod_M,
    eisenstein_mul,
    eisenstein_norm,
    find_e7_curves,
    find_heegner_prime_subgroup_curve,
    minimal_short_weierstrass,
    vectorized_e7_f_vals,
    weierstrass_setup,
)


def recognize_ok(val: mp.mpc, D: int, tol: float = 1e-40) -> tuple[bool, int, int, float]:
    """Recognize val in O_K = Z + Z*theta and return (is_integral, c0, c1, resid)."""
    if D == -3:
        theta = (mp.mpf(-1) + mp.mpc(0, mp.sqrt(3))) / 2
    elif D % 4 == 1:
        theta = (mp.mpf(1) + mp.mpc(0, mp.sqrt(-D))) / 2
    else:
        theta = mp.mpc(0, mp.sqrt(-D)) / 2
    c1 = int(mp.nint(mp.im(val) / mp.im(theta)))
    c0 = int(mp.nint(mp.re(val) - c1 * mp.re(theta)))
    resid = float(abs(val - (c0 + c1 * theta)))
    return (resid < tol, c0, c1, resid)


def ok_embed_mod_M(c0: int, c1: int, D: int, pi_coords: tuple[int, int], p: int, prec: int) -> int:
    """Evaluate c0 + c1*theta in Z/p^prec Z where pi_p = u + w*theta -> 0 mod p."""
    M = p**prec
    u, w = pi_coords
    th = (-u * pow(w, -1, p)) % p
    if D == -3:
        f_fn, df_fn = (lambda t: t * t + t + 1), (lambda t: 2 * t + 1)
    elif D % 4 == 1:
        c_t = (1 - D) // 4
        f_fn, df_fn = (lambda t: t * t - t + c_t), (lambda t: 2 * t - 1)
    else:
        c_t = (-D) // 4
        f_fn, df_fn = (lambda t: t * t + c_t), (lambda t: 2 * t)
    assert f_fn(th) % p == 0
    mod = p
    for _ in range(prec - 1):
        mod *= p
        th = (th - f_fn(th) * pow(df_fn(th), -1, mod)) % mod
    assert f_fn(th) % M == 0 and (u + w * th) % p == 0
    return (c0 + c1 * th) % M


def ok_mod_alpha(c0: int, c1: int, alpha_coords: tuple[int, int], n: int) -> int:
    ua, wa = alpha_coords
    th_n = (-ua * pow(wa, -1, n)) % n
    return (c0 + c1 * th_n) % n


def verify_all_heegner_cross_traces(dps: int = 100, verbose: bool = True) -> list[dict]:
    """Verify Theorem 6.1 across all 9 Heegner class-number-1 discriminants D in {-3..-163}."""
    mp.mp.dps = dps
    summary = []
    for D, j_val in HEEGNER_LIST:
        a0, b0 = minimal_short_weierstrass(D, j_val)
        p, order_E, cof, n, a, b, t, pi_coords, alpha_coords = find_heegner_prime_subgroup_curve(
            D, a0, b0, p_min=31, p_max=4000
        )
        tau, j_tau, _, _, eval_xy = weierstrass_setup(D, a, b, dps=dps)
        assert float(abs(j_tau - j_val)) < 1e-60 * max(1, abs(j_val))

        alpha_c = alpha_coords[0] + alpha_coords[1] * tau
        x_sym = sp.Symbol("x")
        rat_roots = [
            int(r)
            for r in sp.Poly(x_sym**3 + a * x_sym + b, x_sym).ground_roots()
            if r.is_integer
        ]

        h = (n - 1) // 2
        xs_c, ys_c, psi3_c = [None] * n, [None] * n, [None] * n
        for m in range(1, h + 1):
            xm, ym = eval_xy(mp.mpf(m) / alpha_c)
            xs_c[m], ys_c[m] = xm, ym
            xs_c[n - m], ys_c[n - m] = xm, -ym
            p3 = 3 * xm**4 + 6 * a * xm**2 + 12 * b * xm - a**2
            psi3_c[m] = psi3_c[n - m] = p3

        prec = 4
        M = p**prec
        G0 = None
        for x0 in range(p):
            rhs = (pow(x0, 3, p) + a * x0 + b) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                y0 = int(sp.sqrt_mod(rhs, p))
                P_c = ec_mul_proj_mod_M(cof, (x0, y0, 1), a, b, p)
                if P_c[2] % p != 0:
                    invZp = pow(P_c[2], -1, p)
                    G0 = ((P_c[0] * invZp) % p, (P_c[1] * invZp) % p)
                    assert ec_mul_proj_mod_M(n, (G0[0], G0[1], 1), a, b, p)[2] % p == 0
                    break
        assert G0 is not None
        G_lift = canonical_lift_point(G0[0], G0[1], a, b, p, n, prec)
        pts_p = [None] * n
        cur = (0, 1, 0)
        for m in range(1, n):
            cur = ec_add_proj_mod_M(cur, G_lift, a, b, M)
            invZ = pow(cur[2], -1, M)
            pts_p[m] = ((cur[0] * invZ) % M, (cur[1] * invZ) % M)

        test_ks = [2, 3, 5, h]
        tests = {}
        for name in ["Y", "U_psi3_over_y3", "Ustar_y3_over_psi3", "M_rat2tor", "X_control"]:
            if name == "M_rat2tor" and not rat_roots:
                continue
            e_tor = rat_roots[0] if rat_roots else None
            int_ok = cong_ok = p_emb = p_conj = 0
            for k in test_ks:
                s_c = mp.mpc(0)
                for m in range(1, h + 1):
                    mk = (m * k) % n
                    if name == "Y":
                        s_c += ys_c[mk] / ys_c[m]
                    elif name == "U_psi3_over_y3":
                        s_c += (psi3_c[mk] / ys_c[mk] ** 3) / (psi3_c[m] / ys_c[m] ** 3)
                    elif name == "Ustar_y3_over_psi3":
                        s_c += (ys_c[mk] ** 3 / psi3_c[mk]) / (ys_c[m] ** 3 / psi3_c[m])
                    elif name == "M_rat2tor":
                        s_c += (ys_c[mk] / (xs_c[mk] - e_tor)) / (ys_c[m] / (xs_c[m] - e_tor))
                    else:
                        s_c += xs_c[mk] / xs_c[m]
                is_int, c0, c1, _ = recognize_ok(s_c, D)
                if is_int:
                    int_ok += 1
                    val_a = ok_mod_alpha(c0, c1, alpha_coords, n)
                    if name == "Y":
                        exp_a = (-pow(2 * pow(k, 3, n), -1, n)) % n
                    elif name == "U_psi3_over_y3":
                        exp_a = (-k * pow(2, -1, n)) % n
                    elif name in ("Ustar_y3_over_psi3", "M_rat2tor"):
                        exp_a = (-pow(2 * k, -1, n)) % n
                    else:
                        exp_a = (-pow(2 * k * k, -1, n)) % n
                    if val_a == exp_a:
                        cong_ok += 1
                    s_p = 0
                    valid = True
                    for m in range(1, h + 1):
                        mk = (m * k) % n
                        xm, ym = pts_p[m]
                        xk, yk = pts_p[mk]
                        if name == "Y":
                            num_p, den_p = yk, ym
                        elif name == "U_psi3_over_y3":
                            p3m = (3 * pow(xm, 4, M) + 6 * a * xm * xm + 12 * b * xm - a * a) % M
                            p3k = (3 * pow(xk, 4, M) + 6 * a * xk * xk + 12 * b * xk - a * a) % M
                            num_p, den_p = (p3k * pow(ym, 3, M)) % M, (p3m * pow(yk, 3, M)) % M
                        elif name == "Ustar_y3_over_psi3":
                            p3m = (3 * pow(xm, 4, M) + 6 * a * xm * xm + 12 * b * xm - a * a) % M
                            p3k = (3 * pow(xk, 4, M) + 6 * a * xk * xk + 12 * b * xk - a * a) % M
                            num_p, den_p = (pow(yk, 3, M) * p3m) % M, (pow(ym, 3, M) * p3k) % M
                        elif name == "M_rat2tor":
                            num_p, den_p = (yk * (xm - e_tor)) % M, (ym * (xk - e_tor)) % M
                        else:
                            num_p, den_p = xk, xm
                        if gcd(den_p, p) != 1:
                            valid = False
                            break
                        s_p = (s_p + num_p * pow(den_p, -1, M)) % M
                    if valid:
                        emb = ok_embed_mod_M(c0, c1, D, pi_coords, p, prec)
                        if D == -3:
                            emb_c = ok_embed_mod_M(c0 - c1, -c1, D, pi_coords, p, prec)
                        elif D % 4 == 1:
                            emb_c = ok_embed_mod_M(c0 + c1, -c1, D, pi_coords, p, prec)
                        else:
                            emb_c = ok_embed_mod_M(c0, -c1, D, pi_coords, p, prec)
                        p_emb += int(s_p == emb)
                        p_conj += int(s_p == emb_c)
            tests[name] = {
                "tested": len(test_ks),
                "integral": int_ok,
                "congruence_ok": cong_ok,
                "padic_p4_ok": max(p_emb, p_conj),
            }
        # Strict assertions
        for req in ("Y", "U_psi3_over_y3", "Ustar_y3_over_psi3"):
            assert tests[req]["integral"] == 4 and tests[req]["congruence_ok"] == 4 and tests[req]["padic_p4_ok"] == 4
        if "M_rat2tor" in tests:
            assert tests["M_rat2tor"]["integral"] == 4 and tests["M_rat2tor"]["padic_p4_ok"] == 4
        assert tests["X_control"]["integral"] == (4 if D in (-3, -4) else 0)

        rec = dict(D=D, j=j_val, p=p, n=n, cofactor=cof, tests=tests)
        summary.append(rec)
        if verbose:
            print(
                f"  D={D:4d} (p={p:3d}, n={n:2d}, cof={cof}): "
                f"Y=4/4 U=4/4 U*=4/4 X_ctrl={tests['X_control']['integral']}/4"
            )
    return summary


def fft_all_mk(f_vals: np.ndarray, n: int) -> np.ndarray:
    """Compute M_k = sum_{m=1}^{(n-1)/2} f(mk)/f(m) for all k=1..n-1 in O(n log n) via Rader FFT."""
    h = (n - 1) // 2
    g = int(sp.primitive_root(n))
    f_full = np.empty(n, dtype=np.complex128)
    f_full[0] = 0.0
    f_full[1 : h + 1] = f_vals
    f_full[h + 1 :] = -f_vals[::-1]
    N = n - 1
    powers = np.empty(N, dtype=np.int64)
    cur = 1
    for s in range(N):
        powers[s] = cur
        cur = (cur * g) % n
    A = f_full[powers]
    B = 1.0 / A
    B_rev = np.empty(N, dtype=np.complex128)
    B_rev[0] = B[0]
    B_rev[1:] = B[N - 1 : 0 : -1]
    C = 0.5 * np.fft.ifft(np.fft.fft(A) * np.fft.fft(B_rev))
    M_arr = np.empty(n, dtype=np.complex128)
    M_arr[0] = 0.0
    M_arr[powers] = C
    return M_arr


def run_mk_spectrum_census(
    targets: list[int] | None = None, verbose: bool = True
) -> dict:
    """Run full-spectrum O(n log n) M_k census + exact witness verification on E_7 curves."""
    t0 = time.perf_counter()
    if targets is None:
        targets = [31, 79, 139, 199, 829, 2089, 8467]
    _, _, lam_mp, c0_mp, _ = weierstrass_setup(-3, 0, 7, dps=60)
    lam_c, c0_c = complex(lam_mp), complex(c0_mp)
    s3_2 = math.sqrt(3.0) / 2.0
    omega_c = complex(-0.5, s3_2)
    units = [(1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1), (1, 1)]
    mu3 = [(1, 0), (0, 1), (-1, -1)]
    one_m_w = (1, -1)

    curves = find_e7_curves(targets)
    rows = []
    total_labels = 0
    total_p2_ok = 0

    for p, n, al in curves:
        pi_coords = (al[0] + 1, al[1])
        _, _, f_vals = vectorized_e7_f_vals(al, n, lam_c, c0_c)
        M_arr = fft_all_mk(f_vals, n)

        c1_i = np.rint(M_arr[1:].imag / s3_2).astype(np.int64)
        c0_i = np.rint(M_arr[1:].real + 0.5 * c1_i).astype(np.int64)
        max_err = float(np.max(np.abs(M_arr[1:] - (c0_i + c1_i * omega_c))))
        assert max_err < 1e-4 and np.all(c0_i % 3 == 0) and np.all(c1_i % 3 == 0)

        # Verify M_k == -1/(2k) mod alpha for ALL n-1 labels
        om_n = (-al[0] * pow(al[1], -1, n)) % n
        ks = np.arange(1, n, dtype=np.int64)
        lhs_mod = (c0_i % n + (c1_i % n) * om_n) % n
        assert int(np.count_nonzero((2 * ks * lhs_mod + 1) % n)) == 0

        # Exact Voronoi unique-lift check at mod p^2
        pu, pw = eisenstein_mul(pi_coords, pi_coords)
        lu, lw = 3 * pu, 3 * pw
        v_units = [(lu, lw), (-lu, -lw), (-lw, lu - lw), (lw, lw - lu), (lu - lw, lu), (lw - lu, -lu)]
        n0 = c0_i * c0_i - c0_i * c1_i + c1_i * c1_i
        ok_p2 = np.ones(n - 1, dtype=bool)
        for du, dw in v_units:
            a, b = c0_i - du, c1_i - dw
            ok_p2 &= (a * a - a * b + b * b) > n0
        p2_cnt = int(np.count_nonzero(ok_p2))
        assert p2_cnt == n - 1

        # Verify exact closed-form witnesses: M_{2/(1-w)}, M_3^*, M_2^*, M_3!
        def get_c(k_idx: int) -> tuple[int, int]:
            return (int(c0_i[k_idx - 1]), int(c1_i[k_idx - 1]))

        # 1. M_{2/(1-w)} = (1-w)*(delta*alpha^2 - 1)/4
        k_ext = (2 * pow((1 - om_n) % n, -1, n)) % n
        delta = [d for d in mu3 if (d[0] - al[0]) % 2 == 0 and (d[1] - al[1]) % 2 == 0][0]
        dal2 = eisenstein_mul(delta, eisenstein_mul(al, al))
        num_ext = eisenstein_mul(one_m_w, (dal2[0] - 1, dal2[1]))
        assert (num_ext[0] // 4, num_ext[1] // 4) == get_c(k_ext)

        # 2. M_3^* = 3*(u - 1)/2
        m3s = get_c(pow(3, -1, n))
        assert any(
            (2 * m3s[0], 2 * m3s[1]) == (3 * (u[0] - 1), 3 * u[1])
            for eps in units
            for u in [eisenstein_mul(al, eps)]
        )

        # 3. M_2^* = (n - 4 + 3*gamma*u)/4
        m2s = get_c((n + 1) // 2)
        rem2s = (4 * m2s[0] - n + 4, 4 * m2s[1])
        gamma = (1, 0) if n % 4 == 1 else one_m_w
        assert any(
            rem2s == (3 * v[0], 3 * v[1])
            for eps in units
            for v in [eisenstein_mul(gamma, eisenstein_mul(al, eps))]
        )

        # 4. M_3 = (n - 1)/6 + q*alpha with |q| in {0, 1, 2}
        m3 = get_c(3)
        dm3 = (m3[0] - (n - 1) // 6, m3[1])
        q0 = dm3[0] * (al[0] - al[1]) + dm3[1] * al[1]
        q1 = dm3[1] * al[0] - dm3[0] * al[1]
        assert q0 % n == 0 and q1 % n == 0
        assert eisenstein_norm((q0 // n, q1 // n)) in (0, 1, 4)

        norms = c0_i.astype(np.float64) ** 2 - c0_i.astype(np.float64) * c1_i.astype(np.float64) + c1_i.astype(np.float64) ** 2
        rms = float(np.sqrt(np.mean(norms)))
        mu6 = {1, n - 1, om_n, (-om_n) % n, (1 + om_n) % n, (-1 - om_n) % n}
        mods = np.sqrt(norms)
        nonunit_mask = np.array([(k not in mu6) for k in range(1, n)], dtype=bool)
        max_nonunit_over_n = float(np.max(mods[nonunit_mask]) / n)

        total_labels += n - 1
        total_p2_ok += p2_cnt
        row = dict(
            p=p,
            n=n,
            p2_unique=p2_cnt,
            total=n - 1,
            rms=round(rms, 3),
            rms_over_sqrtn_logn=round(rms / (math.sqrt(n) * math.log(n)), 5),
            max_nonunit_over_n=round(max_nonunit_over_n, 5),
            witnesses_4_exact=True,
        )
        rows.append(row)
        if verbose:
            print(
                f"  n={n:5d} (p={p:5d}): p2_ok={p2_cnt}/{n-1} | "
                f"RMS/(sn*ln n)={row['rms_over_sqrtn_logn']:.4f} | "
                f"max_nonunit/n={max_nonunit_over_n:.5f} | 4 witnesses EXACT"
            )

    return dict(
        total_p2_ok=total_p2_ok,
        total_labels=total_labels,
        curves=rows,
        elapsed_s=round(time.perf_counter() - t0, 3),
    )
