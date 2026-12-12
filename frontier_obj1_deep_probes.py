#!/usr/bin/env python3
"""FRONTIER PROBE I (BLUEPRINT OBJECT I: Effective iota_p -> iota_inf Functor)

Three brand-new, previously untested probes targeting the exact remaining walls of Object I:

  Probe I-A (Adaptive Query Power of a Pure-F_p J_+(k, alpha) Oracle):
    Suppose a fast oracle evaluates J_+(k, alpha) in Z[omega] from (G, kG). Because J_+ is
    many-to-one (9.4% zeros, O(log log n) bits), does it have ANY local smoothness, shift
    autocorrelation (k vs k+1, k+2, ...), multiplicative correlation (k vs 2k, 3k), or
    gradient signal allowing adaptive o(sqrt(n)) recovery of k? We test on full spectra
    at n = 829, 2089, 8563 (exact J_+ values computed via our pure-F_p formula).

  Probe I-B (O(log p) p-Adic Deformation & Katz-Eisenstein E_1^*(P) Microscope):
    Without summing over n points, Hensel-deform E_7: y^2 = x^3 + 7 to
      E_eps: y^2 = x^3 + eps * x + 7   over (Z/p^M Z)[eps]/(eps^2),
    extract the unique n-torsion deformation delta_x(P) = d(x_tilde_eps(P))/d(eps)|_{eps=0}
    in O(log p) operations, and compare it against:
      (1) the O(log p) chord-slope telescoping sum Z_alg(P) = -(1/n) * Lambda_{n-1}(P),
      (2) the 80-digit complex completed Weierstrass zeta E_1^*(k*Omega/(pi_p - 1)) via
          the Halphen-Weierstrass identity dx/dg2|_{g2=0} = (1/(3*g3))*(Z(u)*wp'(u) + wp(u)^2).
    Then test whether ANY polynomial/rational 2-point invariant built ONLY from the O(log p)-
    computable data (x(G), y(G), Z(G), x(R), y(R), Z(R)) (and 2nd-order eps^2 jet!) has
    non-trivial correlation with k or lower degree/height than H_{pi-1}.

  Probe I-C (Separable Factor-Matrix & Projective Tensor Rank of the BSGS Evaluator):
    Earlier we proved the entrywise product M[b,a] = f((bB+a)R)/f((bB+a)G) has full rank B/B.
    Here we test the INDIVIDUAL factor matrices U[b,a] = f((bB+a)R), V[b,a] = 1/f((bB+a)G),
    their projective numerators/denominators (separately), and their Cauchy/Hankel/Toeplitz
    displacement ranks over F_p, plus test whether the bivariate bilinear contraction
    sum_{a,b} U[b,a]*V[b,a] admits any low-rank or fast-multiplication shortcut below n^{2/3}.
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))
sys.path.insert(0, str(ROOT / "ecdlp_barriers_package" / "src"))

import flint
import mpmath as mp
import numpy as np

from ecdlp_barriers.arithmetic import (
    canonical_lift_point,
    cornacchia_cm,
    ec_add_proj_mod_M,
    ec_mul_proj_mod_M,
)


def find_pi_e7(p: int, n: int) -> tuple[int, int]:
    """Find (pi_a, pi_b) with pi = pi_a + pi_b*omega in Z[omega] such that N(pi)=p and N(pi-1)=n."""
    r1, B = cornacchia_cm(-3, p)
    a0 = (r1 + B) // 2
    a1 = B
    cands = [(a0, a1), (a0 - a1, -a1)]
    all_c = []
    for x, y in cands:
        u, v = x, y
        for _ in range(6):
            all_c.append((u, v))
            all_c.append((-u, -v))
            u, v = -v, u - v
    for u, v in all_c:
        if u * u - u * v + v * v == p:
            a, b = u - 1, v
            if a * a - a * b + b * b == n:
                return (u, v)
    raise RuntimeError(f"No pi found for p={p}, n={n}")


# ---------------------------------------------------------------------------
# Fast E_7(F_p) arithmetic helpers
# ---------------------------------------------------------------------------
def ec_add_fp(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_fp(k, P, p):
    res = None
    add = P
    while k > 0:
        if k & 1:
            res = ec_add_fp(res, add, p)
        add = ec_add_fp(add, add, p)
        k >>= 1
    return res


def find_generator_e7(p, n):
    for x in range(1, p):
        rhs = (x * x * x + 7) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            if (y * y) % p == rhs:
                P = (x, y)
                if ec_mul_fp(n, P, p) is None:
                    return P
    raise RuntimeError(f"No generator found for p={p}, n={n}")


# ---------------------------------------------------------------------------
# PROBE I-A: Adaptive Oracle Query Structure of Pure-F_p J_+(k, alpha)
# ---------------------------------------------------------------------------
def compute_full_J_plus_spectrum(p: int, n: int) -> tuple[list[complex], tuple[int, int]]:
    """Compute exact global J_+(k, alpha) in Z[omega] for ALL k = 1..n-1 via pure-F_p Voronoi lift."""
    # Find alpha = pi_p - 1 in Z[omega] (a0 + a1*omega with N(alpha) = n)
    # Wait: use find_pi_e7(p, n) which returns (a, b) with pi = a + b*omega, N(pi)=p, N(pi-1)=n
    pi_a, pi_b = find_pi_e7(p, n)
    # Choose sign of Frobenius so N(pi - 1) == n
    al_a, al_b = pi_a - 1, pi_b
    assert al_a * al_a - al_a * al_b + al_b * al_b == n

    # Find cube root of unity omega mod p matching pi = a + b*omega = 0 mod pi_p
    # i.e. al_a + 1 + al_b * om_p == 0 mod p -> om_p = -(al_a + 1) / al_b mod p
    om_p = (-(pi_a) * pow(pi_b % p, -1, p)) % p
    assert (om_p * om_p + om_p + 1) % p == 0
    sqrt_m3_p = (2 * om_p + 1) % p
    assert (sqrt_m3_p * sqrt_m3_p + 3) % p == 0
    al_p = (al_a + al_b * om_p) % p
    # Note: pi_p = 0 mod pi_p => alpha = pi_p - 1 = -1 mod pi_p!
    assert al_p == p - 1

    G = find_generator_e7(p, n)
    xs = [0] * n
    ys = [0] * n
    cur = None
    for m in range(1, n):
        cur = ec_add_fp(cur, G, p)
        xs[m], ys[m] = cur

    # Precompute pure-F_p weight w_m = x_m / (y_m * (56 - x_m^3)) mod p
    # J_+(k, alpha) = (21 / (sqrt(-3) * alpha)) * sum_{m=1}^{n-1} w_m * (y_{km} - y_m) / x_{km}  mod p
    # Wait: simplify sum: sum w_m * (y_{km}/x_{km}) - sum w_m * (y_m/x_{km})!
    # Even faster: we have f_m = y_m / x_m and inv_x_m = 1 / x_m!
    w = [0] * n
    w_y = [0] * n
    f_arr = [0] * n
    inv_x = [0] * n
    for m in range(1, n):
        xm, ym = xs[m], ys[m]
        denom = (ym * ((56 - xm * xm * xm) % p)) % p
        wm = (xm * pow(denom, -1, p)) % p
        w[m] = wm
        w_y[m] = (wm * ym) % p
        ix = pow(xm, -1, p)
        inv_x[m] = ix
        f_arr[m] = (ym * ix) % p

    pref = (21 * pow((sqrt_m3_p * al_p) % p, -1, p)) % p

    # Wait: use FFT over multiplicative group (Z/nZ)^*!
    # Find primitive root g mod n so m = g^i mod n, km = g^{i+j} mod n -> EXACT O(n log n) convolution!
    def prim_root(mod):
        phi = mod - 1
        facs = []
        tmp = phi
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                facs.append(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1
        if tmp > 1:
            facs.append(tmp)
        for cand in range(2, mod):
            if all(pow(cand, phi // q, mod) != 1 for q in facs):
                return cand
        raise RuntimeError("No prim root")

    g = prim_root(n)
    L = n - 1
    pow_g = [1] * L
    for i in range(1, L):
        pow_g[i] = (pow_g[i - 1] * g) % n

    # We want S(j) = sum_{i=0}^{L-1} (w[g^i]*f[g^{i+j}] - w_y[g^i]*inv_x[g^{i+j}]) mod p!
    # Do exact cyclic cross-correlation via FLINT fmpz_poly multiplication!
    # sum_{i=0}^{L-1} A[i] * B[(i+j) mod L] = coeff of x^{L-1+j} in (sum A[i] x^{L-1-i}) * (sum B[r] x^r + x^L sum B[r] x^r)
    A1 = flint.fmpz_poly([w[pow_g[L - 1 - i]] for i in range(L)])
    B1_list = [f_arr[pow_g[i]] for i in range(L)]
    B1 = flint.fmpz_poly(B1_list + B1_list)
    C1 = A1 * B1

    A2 = flint.fmpz_poly([w_y[pow_g[L - 1 - i]] for i in range(L)])
    B2_list = [inv_x[pow_g[i]] for i in range(L)]
    B2 = flint.fmpz_poly(B2_list + B2_list)
    C2 = A2 * B2

    # 2D Gauss/LLL basis for ideal (pi_p) in Z[omega]:
    # pi_p = pi_a + pi_b*omega, omega*pi_p = -pi_b + (pi_a - pi_b)*omega
    # Given residue r mod p, lift r -> closest element u + v*omega in Z[omega] with u + v*om_p == r mod p!
    # Since (u + v*omega) = r + k*pi_p for k in Z[omega], Babai rounding in complex plane:
    # z_0 = r (real), divide by pi_c = pi_a + pi_b*omega_c, round to nearest Eisenstein integer!
    om_c = complex(-0.5, math.sqrt(3) / 2)
    pi_c = pi_a + pi_b * om_c
    # Precompute Eisenstein rounding helper: for z in C, find closest (u, v) in Z^2 to z = u + v*om_c
    def nearest_eisenstein(z: complex) -> tuple[int, int]:
        v_est = z.imag / (math.sqrt(3) / 2)
        u_est = z.real + 0.5 * v_est
        best = None
        best_d = 1e99
        for dv in (-1, 0, 1):
            v = round(v_est) + dv
            for du in (-1, 0, 1):
                u = round(u_est) + du
                zc = u + v * om_c
                d = (z.real - zc.real) ** 2 + (z.imag - zc.imag) ** 2
                if d < best_d:
                    best_d = d
                    best = (u, v)
        return best

    J_vals = [0j] * n
    max_norm_ratio = 0.0
    for j in range(L):
        k = pow_g[j]
        val_p = (pref * (int(C1[L - 1 + j]) - int(C2[L - 1 + j]))) % p
        # Lift val_p (which equals u + v*om_p mod p) to shortest vector in val_p + pi_p * Z[omega]
        # Note: val_p - k_e * pi_p in Z[omega]
        q_u, q_v = nearest_eisenstein(val_p / pi_c)
        # Subtract (q_u + q_v*omega) * (pi_a + pi_b*omega)
        prod_u = q_u * pi_a - q_v * pi_b
        prod_v = q_u * pi_b + q_v * pi_a - q_v * pi_b
        u = val_p - prod_u
        v = -prod_v
        assert (u + v * om_p) % p == val_p
        zc = u + v * om_c
        J_vals[k] = zc
        max_norm_ratio = max(max_norm_ratio, abs(zc) / math.sqrt(p))

    # Sanity check duplication-conjugation involution on all k!
    # J_+(2/k, alpha) = delta_alpha * conj(J_+(k, alpha))
    # Find delta_alpha in {1, om, om^2} from k=1 vs k=2
    inv2 = pow(2, -1, n)
    # Check max_norm_ratio < 0.35 (expected ~0.2887)
    assert max_norm_ratio < 0.35, f"Unexpected lift ratio {max_norm_ratio}"
    return J_vals, (al_a, al_b)


def probe_1a_adaptive_oracle():
    print("=== PROBE I-A: ADAPTIVE ORACLE QUERY STRUCTURE OF J_+(k, alpha) ===", flush=True)
    curves = [(823, 829), (2143, 2089), (8467, 8563)]
    out = []
    for p, n in curves:
        t0 = time.time()
        J_vals, alpha = compute_full_J_plus_spectrum(p, n)
        mags = np.array([abs(J_vals[k]) for k in range(1, n)], dtype=np.float64)
        reals = np.array([J_vals[k].real for k in range(1, n)], dtype=np.float64)
        imags = np.array([J_vals[k].imag for k in range(1, n)], dtype=np.float64)
        zeros = np.array([1.0 if abs(J_vals[k]) < 1e-9 else 0.0 for k in range(1, n)], dtype=np.float64)

        # 1. Additive shift autocorrelations corr(|J_+(k)|, |J_+(k+h)|) for h = 1..8
        shift_corrs = {}
        for h in [1, 2, 3, 4, 6]:
            a = mags[:-h]
            b = mags[h:]
            c_mag = float(np.corrcoef(a, b)[0, 1])
            c_zero = float(np.corrcoef(zeros[:-h], zeros[h:])[0, 1])
            shift_corrs[f"h={h}"] = {"mag_corr": round(c_mag, 5), "zero_corr": round(c_zero, 5)}

        # 2. Multiplicative correlations corr(|J_+(k)|, |J_+(m*k mod n)|) for m = 2, 3, 5, -1
        # Note: m=-1 gives exact |J_+(-k)| = |J_+(k)| (corr = 1.000, positive control!)
        mult_corrs = {}
        for m in [2, 3, 5, n - 1]:
            shifted_mags = np.array([abs(J_vals[(m * k) % n]) for k in range(1, n)], dtype=np.float64)
            c_mag = float(np.corrcoef(mags, shifted_mags)[0, 1])
            # Also complex inner product normalized
            z1 = np.array([J_vals[k] for k in range(1, n)])
            z2 = np.array([J_vals[(m * k) % n] for k in range(1, n)])
            c_cplx = float(abs(np.vdot(z1, z2)) / (np.linalg.norm(z1) * np.linalg.norm(z2)))
            label = "-1(ctrl)" if m == n - 1 else f"m={m}"
            mult_corrs[label] = {"mag_corr": round(c_mag, 5), "cplx_abs_corr": round(c_cplx, 5)}

        # 3. Distance-to-maximum gradient test: if you know |J_+(k)| is LARGE (top 5%),
        # does |J_+(k+1)| or |J_+(k-1)| correlate with distance to the extremum k=2?
        # Also test Fourier spectrum of |J_+(k)| over Z/nZ (max normalized DFT peak!)
        mag_centered = np.zeros(n, dtype=np.float64)
        mag_centered[1:] = mags - np.mean(mags)
        dft = np.abs(np.fft.rfft(mag_centered))
        # Normalized power: max |DFT|^2 / (sum |x|^2) -> null max for Gaussian ~ 2*ln(n/2)
        energy = float(np.sum(mag_centered ** 2))
        max_pow = float(np.max(dft[1:] ** 2) / energy)
        null_expected = 2.0 * math.log(n / 2.0)

        # 4. Neighborhood of small k (k = 1..10 vs random): check whether |J_+(k)| has ANY
        # smooth basin around k = 2 (the unique maximum)!
        small_k_mags = {k: round(abs(J_vals[k]), 3) for k in range(1, 11)}
        # Check correlation between |J_+(k)| and min(k, n-k) (archimedean distance to 0 mod n!)
        dists = np.array([min(k, n - k) for k in range(1, n)], dtype=np.float64)
        dist_corr = float(np.corrcoef(mags, dists)[0, 1])
        inv_dist_corr = float(np.corrcoef(mags, 1.0 / dists)[0, 1])

        dt = time.time() - t0
        rec = {
            "p": p, "n": n, "alpha": list(alpha), "elapsed_s": round(dt, 2),
            "rms_J": round(float(np.sqrt(np.mean(mags ** 2))), 4),
            "max_J": round(float(np.max(mags)), 4),
            "zero_frac": round(float(np.mean(zeros)), 4),
            "shift_corrs": shift_corrs,
            "mult_corrs": mult_corrs,
            "dft_max_norm_pow": round(max_pow, 3),
            "dft_null_2lnN": round(null_expected, 3),
            "corr_with_dist_0": round(dist_corr, 5),
            "corr_with_1_over_dist_0": round(inv_dist_corr, 5),
            "small_k_mags": small_k_mags,
        }
        out.append(rec)
        print(f"  p={p}, n={n} ({dt:.2f}s): RMS={rec['rms_J']}, max={rec['max_J']}, zeros={rec['zero_frac']:.3f}")
        print(f"    shift corrs: h=1:{shift_corrs['h=1']['mag_corr']:+.4f}, h=2:{shift_corrs['h=2']['mag_corr']:+.4f}, h=3:{shift_corrs['h=3']['mag_corr']:+.4f}")
        print(f"    mult corrs:  m=2:{mult_corrs['m=2']['mag_corr']:+.4f} (cplx={mult_corrs['m=2']['cplx_abs_corr']:.4f}), m=3:{mult_corrs['m=3']['mag_corr']:+.4f}, ctrl(-1):{mult_corrs['-1(ctrl)']['mag_corr']:+.4f}")
        print(f"    DFT max power={max_pow:.2f} (null ~{null_expected:.2f}), corr(1/dist)={inv_dist_corr:+.4f}, small k mags={small_k_mags}")
    return out


# ---------------------------------------------------------------------------
# PROBE I-B: O(log p) Hensel Deformation on E_eps: y^2 = x^3 + eps*x + 7
#            & Katz-Eisenstein E_1^*(P) Microscope
# ---------------------------------------------------------------------------
def ec_add_dual_mod(P, Q, a0, a1, M):
    """Exact affine group law on y^2 = x^3 + (a0 + a1*eps)*x + 7 over (Z/MZ)[eps]/(eps^2).
    Points represented as ((x0, x1), (y0, y1)) or None (infinity).
    """
    if P is None:
        return Q
    if Q is None:
        return P
    (x10, x11), (y10, y11) = P
    (x20, x21), (y20, y21) = Q

    def inv_dual(u0, u1):
        iv = pow(u0 % M, -1, M)
        return (iv, (-u1 * iv * iv) % M)

    def mul_dual(u0, u1, v0, v1):
        return ((u0 * v0) % M, (u0 * v1 + u1 * v0) % M)

    if (x10 - x20) % M == 0:
        if (y10 + y20) % M == 0:
            # Check if exact negation (or formal-group near-infinity)
            if (x11 - x21) % M == 0 and (y11 + y21) % M == 0:
                return None
            raise ZeroDivisionError("Formal group hit (eps-offset from O)")
        # Doubling: lam = (3x^2 + a) / (2y)
        xx0, xx1 = mul_dual(x10, x11, x10, x11)
        num0, num1 = (3 * xx0 + a0) % M, (3 * xx1 + a1) % M
        den0, den1 = (2 * y10) % M, (2 * y11) % M
        id0, id1 = inv_dual(den0, den1)
        l0, l1 = mul_dual(num0, num1, id0, id1)
    else:
        num0, num1 = (y20 - y10) % M, (y21 - y11) % M
        den0, den1 = (x20 - x10) % M, (x21 - x11) % M
        id0, id1 = inv_dual(den0, den1)
        l0, l1 = mul_dual(num0, num1, id0, id1)

    ll0, ll1 = mul_dual(l0, l1, l0, l1)
    x30, x31 = (ll0 - x10 - x20) % M, (ll1 - x11 - x21) % M
    dx0, dx1 = (x10 - x30) % M, (x11 - x31) % M
    lx0, lx1 = mul_dual(l0, l1, dx0, dx1)
    y30, y31 = (lx0 - y10) % M, (lx1 - y11) % M
    return ((x30, x31), (y30, y31))


def ec_mul_dual_mod(k, P, a0, a1, M):
    res = None
    add = P
    while k > 0:
        if k & 1:
            res = ec_add_dual_mod(res, add, a0, a1, M)
        add = ec_add_dual_mod(add, add, a0, a1, M)
        k >>= 1
    return res


def chord_slope_Z_mod_M(P, n, M):
    """Compute Z(P) = -(1/n) * Lambda_{n-1}(P) mod M in O(log n) steps!
    Uses Z(A + B) = Z(A) + Z(B) + lam(A, B), where lam(A, B) is the chord/tangent slope on y^2=x^3+7.
    Since Z((n-1)P) = Z(-P) = -Z(P) = (n-1)*Z(P) + Lambda_{n-1}(P), we have Z(P) = -Lambda_{n-1}(P) / n!
    """
    def add_with_lam(A, zA, B, zB):
        if A is None:
            return B, zB
        if B is None:
            return A, zA
        x1, y1 = A
        x2, y2 = B
        if (x1 - x2) % M == 0:
            if (y1 + y2) % M == 0:
                return None, 0
            lam = (3 * x1 * x1 * pow((2 * y1) % M, -1, M)) % M
        else:
            lam = ((y2 - y1) * pow((x2 - x1) % M, -1, M)) % M
        x3 = (lam * lam - x1 - x2) % M
        y3 = (lam * (x1 - x3) - y1) % M
        return (x3, y3), (zA + zB + lam) % M

    k = n - 1
    res_P, res_L = None, 0
    add_P, add_L = P, 0
    while k > 0:
        if k & 1:
            res_P, res_L = add_with_lam(res_P, res_L, add_P, add_L)
        add_P, add_L = add_with_lam(add_P, add_L, add_P, add_L)
        k >>= 1
    # Check res_P == -P
    assert res_P[0] % M == P[0] % M and (res_P[1] + P[1]) % M == 0
    inv_n = pow(n, -1, M)
    return (-res_L * inv_n) % M


def probe_1b_deformation_and_katz_zeta():
    print("\n=== PROBE I-B: O(log p) HENSEL DEFORMATION E_eps: y^2 = x^3 + eps*x + 7 & KATZ E_1^*(P) ===", flush=True)
    # Test on p = 43, n = 31 (mod p^4) and compare directly to 60-digit complex E_1^*(k*Omega/(pi_p-1))!
    p, n = 43, 31
    prec = 4
    M = p ** prec
    pi_a, pi_b = find_pi_e7(p, n)
    al_a, al_b = pi_a - 1, pi_b
    G_fp = find_generator_e7(p, n)
    G_can_proj = canonical_lift_point(G_fp[0], G_fp[1], 0, 7, p, n, prec)
    G_can = (G_can_proj[0], G_can_proj[1])

    # Compute exact Hensel deformation dx(P) = d(x_eps)/d(eps)|_{eps=0} for P = k*G_can!
    # Start with fixed-x lift P_fix = ((x0, 0), (y0, x0/(2*y0))) on y^2 = x^3 + eps*x + 7:
    # Check: (y0 + eps*y1)^2 = y0^2 + 2*y0*y1*eps = x0^3 + 7 + eps*x0 => y1 = x0/(2*y0)!
    # Now compute (n-1)*P_fix + P_fix? Better: compute Q = (n-1)*P_fix on E_eps.
    # For the TRUE n-torsion lift P_eps = P_fix + eps*t*T_O (tangent shift by t in formal group:
    # shift on affine coords: x_eps = x0 + 2*y0*t*eps, y_eps = y0 + (y1 + 3*x0^2*t)*eps!
    # Wait: check curve eq: 2*y0*(y1 + 3*x0^2*t) = x0 + 6*x0^2*y0*t = 3*x0^2*(2*y0*t) + x0! YES!
    # Under [n-1], tangent shift t multiplies by (n-1), whereas for -P_eps it multiplies by -1:
    # ((n-1)*P_eps)_x = (-P_eps)_x = x0 + 2*y0*t*eps (since x(-P) = x(P)!)
    # Actually: P_eps + (n-1)*P_eps = O => x((n-1)*P_eps) = x(P_eps) and y((n-1)*P_eps) = -y(P_eps)!
    # Let (x_q0, x_q1) = x((n-1)*P_fix). Shifting P_fix -> P_fix + eps*t*T_O shifts
    # x((n-1)*P) by +2*y((n-1)P)*(n-1)*t = -2*y0*(n-1)*t (since y((n-1)P) = -y0!),
    # while x(P) shifts by +2*y0*t!
    # Setting them equal: x_q1 - 2*y0*(n-1)*t = 2*y0*t  =>  2*y0*n*t = x_q1  =>  dx = 2*y0*t = x_q1 / n!!
    # WHOA!! CHECK THAT ONE-LINE FORMULA: dx(P) = x_1((n-1)*P_fix) / n (mod M)!!
    inv_n = pow(n, -1, M)
    def compute_dx_and_Z(P_can):
        x0, y0 = P_can
        y1_fix = (x0 * pow((2 * y0) % M, -1, M)) % M
        P_fix = ((x0, 0), (y0, y1_fix))
        Q_fix = ec_mul_dual_mod(n - 1, P_fix, 0, 1, M)
        # Verify Q_fix base point is -P_can
        assert Q_fix[0][0] == x0 and (Q_fix[1][0] + y0) % M == 0
        dx = (Q_fix[0][1] * inv_n) % M
        # Verify true n-torsion lift P_eps satisfies (n-1)*P_eps == -P_eps!
        t = (dx * pow((2 * y0) % M, -1, M)) % M
        dy = (y1_fix + 3 * x0 * x0 * t) % M
        P_eps = ((x0, dx), (y0, dy))
        Q_eps = ec_mul_dual_mod(n - 1, P_eps, 0, 1, M)
        assert Q_eps[0] == (x0, dx) and (Q_eps[1][0] + y0) % M == 0 and (Q_eps[1][1] + dy) % M == 0
        Z_val = chord_slope_Z_mod_M(P_can, n, M)
        return dx, dy, Z_val

    # Check exact algebraic relation between dx(P) and Z(P) from Halphen-Weierstrass:
    # On y^2 = x^3 + eps*x + 7: g2 = -4*eps, g3 = -28.
    # Halphen: d(wp)/dg2|_{g2=0} = (1/(3*g3))*(Z(u)*wp'(u) + wp(u)^2) = (-1/84)*(2*y*Z + x^2)
    # Since g2 = -4*eps => d/deps = -4 * d/dg2 = (1/21)*(2*y*Z + x^2)!!
    # Wait: check sign of Z! In our chord-slope law, Z(u+v) - Z(u) - Z(v) = +lam = (y2-y1)/(x2-x1),
    # whereas Weierstrass zeta(u+v) - zeta(u) - zeta(v) = +1/2 * (wp'(u)-wp'(v))/(wp(u)-wp(v)) = +(y1-y2)/(x1-x2) = +lam!
    # Wait: wp'(u) = 2*y(u) (or -2*y(u)), let's check both signs!
    halphen_exact = 0
    P_cur = None
    dx_list = []
    Z_list = []
    pts_can = []
    for k in range(1, n):
        # Multiply k * G_can using projective mod M
        proj = ec_mul_proj_mod_M(k, (G_can[0], G_can[1], 1), 0, 7, M)
        invz = pow(proj[2], -1, M)
        Pk = ((proj[0] * invz) % M, (proj[1] * invz) % M)
        pts_can.append(Pk)
        dx, dy, Zv = compute_dx_and_Z(Pk)
        dx_list.append(dx)
        Z_list.append(Zv)
        # Check 21*dx == 2*y*Z + x^2  OR  21*dx == -2*y*Z + x^2 (mod M)!
        lhs = (21 * dx) % M
        rhs_plus = (2 * Pk[1] * Zv + Pk[0] * Pk[0]) % M
        rhs_minus = (-2 * Pk[1] * Zv + Pk[0] * Pk[0]) % M
        if lhs == rhs_plus or lhs == rhs_minus:
            halphen_exact += 1
        if k == 1:
            halphen_sign = "+2yZ+x^2" if lhs == rhs_plus else ("-2yZ+x^2" if lhs == rhs_minus else "OTHER")
            # Check general linear relation lhs vs y*Z and x^2
            print(f"  k=1 check mod p^4: 21*dx={lhs % p} (mod p), +2yZ+x^2={rhs_plus % p}, -2yZ+x^2={rhs_minus % p}, sign={halphen_sign}")

    # Verify against 60-digit complex E_1^*(u) on E_7(C) and check trace sum_{m=1}^{n-1} Z(mR)/Z(mG)!!
    # Wait: Z(P) is ODD (Z(-P) = -Z(P)), weight 1 under mu_6 (Z(omega*P) = omega^{-1}*Z(P)!!),
    # just like f(P) = y(P)/x(P)!
    # WAIT A SECOND! Check BOTH:
    #   (1) Is T_Z(G, R) = sum_{m=1}^{(n-1)/2} Z(mR)/Z(mG) in Z[omega]?! (It MUST be Galois-invariant!)
    #   (2) What is its n-adic congruence mod (pi_p - 1)?! Since Z(u) ~ 1/u near O, Z(kP)/Z(P) == 1/k mod (pi_p - 1)!!
    #   (3) What is its RMS height?! (Could Z have SMALLER height than y/x, or does it match Sczech?!)
    om_p = (-(pi_a) * pow(pi_b % p, -1, p)) % p
    om_c = complex(-0.5, math.sqrt(3) / 2)
    pi_c = pi_a + pi_b * om_c
    # Also compute exact complex E_1^*(k*Omega/alpha) for p=43, n=31 to confirm p-adic == complex!
    mp.mp.dps = 60
    om_mp = (mp.mpf(-1) + mp.mpc(0, mp.sqrt(3))) / 2
    # Lattice L = Omega * Z[omega] with g3(L) = -28:
    q_mp = mp.exp(2 * mp.pi * mp.j * om_mp)
    E6 = mp.mpc(1)
    qm = q_mp
    for m in range(1, 150):
        E6 -= 504 * (m ** 5) * qm / (1 - qm)
        qm *= q_mp
    g3_1 = (8 * mp.pi ** 6 / 27) * E6
    # g3(Omega * (Z+Z*om)) = g3_1 / Omega^6 = -28 => Omega = (-g3_1 / 28)^(1/6)
    Omega = (-g3_1 / 28) ** (mp.mpf(1) / 6)

    def wp_and_E1(u_rat):
        """Compute (wp(z), wp'(z)/2, E_1^*(z)) for z = u_rat * Omega on Z + Z*om scaled by Omega."""
        # Use q-series on lattice Z + Z*om first, then scale by Omega^{-2}, Omega^{-3}, Omega^{-1}
        z1 = u_rat
        w = mp.exp(2 * mp.pi * mp.j * z1)
        # Weierstrass zeta on Z + Z*om:
        # eta_1 = pi^2/3 * E_2(om) = 2*pi / sqrt(3) (WAIT: on Z+Z*om, E_2*(om) = 0 => E_2(om) = 3/(pi*Im(om)) = 2*sqrt(3)/pi => eta_1 = 2*pi/sqrt(3)!)
        # Wait: exact E_1^*(z) on Z + Z*om = pi*cot(pi*z) + 4*pi * sum_{m>=1} (q^m/(1-q^m)) * sin(2*pi*m*z) - (2*pi/sqrt(3)) * (2*Im(z) * i)?
        # Let's use exact formula: zeta(z) - eta_1*z = pi*cot(pi*z) + 4*pi*sum_{m>=1} (q^m/(1-q^m))*sin(2*pi*m*z)!
        # And Z_1(z) = zeta(z) - eta_1*z + (pi/Im(om))*(z - conj(z)) = zeta(z) - eta_1*z + (2*pi*i/Im(om))*Im(z)!
        # Check: at z -> z+1: unchanged; at z -> z+om: cot-sum shifts by -2*pi*i, and +(2*pi*i/Im(om))*Im(om) = +2*pi*i -> CANCELS!
        s_zeta = mp.pi * mp.cot(mp.pi * z1)
        qm = q_mp
        for m in range(1, 100):
            s_zeta += 4 * mp.pi * (qm / (1 - qm)) * mp.sin(2 * mp.pi * m * z1)
            qm *= q_mp
        E1_unit = s_zeta + (2 * mp.pi * mp.j / mp.im(om_mp)) * mp.im(z1)
        # Wait: check sign of -wp = d(zeta)/dz -> wp(z) = -s_zeta' - eta_1:
        # wp(z) = pi^2/sin^2(pi*z) - eta_1 - 8*pi^2 * sum_{m>=1} m*(q^m/(1-q^m))*cos(2*pi*m*z)
        eta1 = 2 * mp.pi / mp.sqrt(3)
        s_wp = (mp.pi / mp.sin(mp.pi * z1)) ** 2 - eta1
        s_wpp = -2 * (mp.pi ** 3) * mp.cos(mp.pi * z1) / (mp.sin(mp.pi * z1) ** 3)
        qm = q_mp
        for m in range(1, 100):
            c_m = qm / (1 - qm)
            s_wp -= 8 * (mp.pi ** 2) * m * c_m * mp.cos(2 * mp.pi * m * z1)
            s_wpp += 16 * (mp.pi ** 3) * (m ** 2) * c_m * mp.sin(2 * mp.pi * m * z1)
            qm *= q_mp
        return s_wp / (Omega ** 2), s_wpp / (2 * Omega ** 3), E1_unit / Omega

    # Find which u0 = r / alpha corresponds to G_can!
    al_mp = al_a + al_b * om_mp
    # Compute complex cross-trace of E_1^*: sum_{m=1}^{(n-1)/2} E_1^*(m*k/alpha) / E_1^*(m/alpha)
    # AND compare with p-adic sum_{m=1}^{(n-1)/2} Z_list[m*k-1] / Z_list[m-1] mod M!
    E1_cplx = [None] * n
    wp_cplx = [None] * n
    for m in range(1, n):
        x_c, y_c, e1_c = wp_and_E1(mp.mpc(m) / al_mp)
        wp_cplx[m] = x_c
        E1_cplx[m] = e1_c

    # Check if Z_sum_cplx(k) = sum_{m=1}^{(n-1)/2} E1(mk)/E1(m) is in Z[omega] (or 1/d * Z[omega])!
    TZ_info = []
    for k in [1, 2, 3, 5, 7]:
        s_c = sum(E1_cplx[(m * k) % n] / E1_cplx[m] for m in range(1, (n + 1) // 2))
        s_p = sum((Z_list[(m * k) % n - 1] * pow(Z_list[m - 1], -1, M)) % M for m in range(1, (n + 1) // 2)) % M
        # Check if s_c is close to an Eisenstein integer (or simple rational multiple)
        # Express s_c = u + v*om_mp
        v_c = mp.im(s_c) / (mp.sqrt(3) / 2)
        u_c = mp.re(s_c) + mp.mpf("0.5") * v_c
        # Check denominators 1, 2, 3, 6, n
        best_den = None
        for den in [1, 2, 3, 6, n, 2 * n, 3 * n]:
            err = max(abs(den * u_c - round(float(den * u_c))), abs(den * v_c - round(float(den * v_c))))
            if err < mp.mpf("1e-30"):
                best_den = (den, int(round(float(den * u_c))), int(round(float(den * v_c))), float(err))
                break
        # Also verify p-adic match if integer/rational found!
        padic_match = False
        if best_den is not None:
            den, uu, vv, _ = best_den
            # Lift om_p mod M via Hensel
            om_M = om_p
            for _ in range(4):
                om_M = (om_M - (om_M * om_M + om_M + 1) * pow((2 * om_M + 1) % M, -1, M)) % M
            val_M = ((uu + vv * om_M) * pow(den, -1, M)) % M
            val_M_conj = ((uu - vv - vv * om_M) * pow(den, -1, M)) % M
            padic_match = (s_p == val_M) or (s_p == val_M_conj)
        TZ_info.append({
            "k": k, "abs_TZ": round(float(abs(s_c)), 4),
            "rational_eisenstein": best_den, "padic_mod_p4_exact": padic_match,
        })

    # Also test: does Z(P) mod p itself correlate with k or with 1/k mod n?
    Z_fp = np.array([z % p for z in Z_list], dtype=np.float64)
    ks = np.arange(1, n, dtype=np.float64)
    # Check if Z(P)^2 / x(P) or Z(P) * x(P) / y(P) has any non-random correlation with k
    ratio_Z_f = np.array([((Z_list[i] % p) * pts_can[i][0] * pow(pts_can[i][1] % p, -1, p)) % p for i in range(n - 1)], dtype=np.float64)
    corr_Z_k = float(np.corrcoef(Z_fp, ks)[0, 1])
    corr_ratio_k = float(np.corrcoef(ratio_Z_f, ks)[0, 1])

    print(f"  Halphen-Weierstrass exact mod p^4 across all n-1={n-1} points: {halphen_exact}/{n-1} ({halphen_sign})")
    print(f"  Complex E_1^* cross-trace T_Z(k) vs O(log p) p-adic Z(P) cross-trace mod p^4:")
    for row in TZ_info:
        print(f"    k={row['k']}: |T_Z|={row['abs_TZ']}, rat_Eis={row['rational_eisenstein']}, p^4_match={row['padic_mod_p4_exact']}")
    print(f"  Single-point Z(P) mod p vs k corr={corr_Z_k:+.4f}, Z(P)/(y/x) mod p vs k corr={corr_ratio_k:+.4f}")

    return {
        "p": p, "n": n, "M": M,
        "halphen_exact": f"{halphen_exact}/{n-1}",
        "halphen_sign": halphen_sign,
        "TZ_cross_traces": TZ_info,
        "single_point_Z_corr_k": round(corr_Z_k, 5),
        "single_point_Z_over_f_corr_k": round(corr_ratio_k, 5),
    }


# ---------------------------------------------------------------------------
# PROBE I-C: Individual Factor-Matrix & Projective-Tensor Rank of BSGS Evaluator
# ---------------------------------------------------------------------------
def fp_matrix_rank(mat: list[list[int]], p: int) -> int:
    rows = len(mat)
    cols = len(mat[0])
    A = flint.nmod_mat(rows, cols, [val % p for row in mat for val in row], p)
    return A.rank()


def probe_1c_separable_bsgs_ranks():
    print("\n=== PROBE I-C: INDIVIDUAL FACTOR-MATRIX & PROJECTIVE TENSOR RANKS OF BSGS EVALUATOR ===", flush=True)
    results = []
    for p, n, B in [(823, 829, 28), (2143, 2089, 45)]:
        G = find_generator_e7(p, n)
        k = 137  # generic hidden scalar
        R = ec_mul_fp(k, G, p)
        # Build B x B matrices for m = 1 + a + b*B (0 <= a < B, 0 <= b < B)
        # 1. U[b, a] = f((1 + a + bB)*R) = y/x
        # 2. V[b, a] = 1/f((1 + a + bB)*G) = x/y
        # 3. M[b, a] = U[b, a] * V[b, a] (entrywise product)
        # 4. Affine cleared numerator N_U[b, a] and denominator D_U[b, a] of x(bBR + aR):
        #    x(P+Q) = ((yP-yQ)^2 - (xP+xQ)*(xP-xQ)^2) / (xP-xQ)^2
        #    Note: D_U[b,a] = (x(bBR) - x(aR))^2 has rank <= 3!
        #    N_U[b,a] = (y(bBR)-y(aR))^2 - (x(bBR)+x(aR))*(x(bBR)-x(aR))^2 has rank <= 5!
        # 5. Cauchy displacement rank of U: D_x * U - U * D_a, where D_x = diag(x(bBR)), D_a = diag(x(aR))!
        #    And squared-Cauchy displacement: D_x^2 U - 2 D_x U D_a + U D_a^2!
        # 6. Projective / rational-function tensor rank check on U[b,a] = f(P_b + Q_a) itself!
        P_R = [ec_mul_fp(1 + b * B, R, p) for b in range(B)]
        Q_R = [None if a == 0 else ec_mul_fp(a, R, p) for a in range(B)]
        # Shift Q_R by 1 so all Q_R != O and P_R != +/- Q_R: use m = (b+1)*B + (a+1)
        P_R = [ec_mul_fp((b + 1) * B, R, p) for b in range(B)]
        Q_R = [ec_mul_fp(a + 1, R, p) for a in range(B)]
        P_G = [ec_mul_fp((b + 1) * B, G, p) for b in range(B)]
        Q_G = [ec_mul_fp(a + 1, G, p) for a in range(B)]

        U = [[0] * B for _ in range(B)]
        V = [[0] * B for _ in range(B)]
        M_prod = [[0] * B for _ in range(B)]
        X_R = [[0] * B for _ in range(B)]
        N_XR = [[0] * B for _ in range(B)]
        D_XR = [[0] * B for _ in range(B)]
        for b in range(B):
            for a in range(B):
                pr = ec_add_fp(P_R[b], Q_R[a], p)
                pg = ec_add_fp(P_G[b], Q_G[a], p)
                u_val = (pr[1] * pow(pr[0], -1, p)) % p
                v_val = (pg[0] * pow(pg[1], -1, p)) % p
                U[b][a] = u_val
                V[b][a] = v_val
                M_prod[b][a] = (u_val * v_val) % p
                X_R[b][a] = pr[0]
                dx = (P_R[b][0] - Q_R[a][0]) % p
                dy = (P_R[b][1] - Q_R[a][1]) % p
                D_XR[b][a] = (dx * dx) % p
                N_XR[b][a] = (dy * dy - (P_R[b][0] + Q_R[a][0]) * dx * dx) % p

        # Displacement matrices for X_R and U:
        # 1st-order Cauchy: x_b * X_R[b,a] - X_R[b,a] * x_a
        # 2nd-order Cauchy: (x_b - x_a)^2 * X_R[b,a] = N_XR[b,a] (EXACT LOW RANK <= 4!)
        disp1_XR = [[((P_R[b][0] - Q_R[a][0]) * X_R[b][a]) % p for a in range(B)] for b in range(B)]
        disp1_U = [[((P_R[b][0] - Q_R[a][0]) * U[b][a]) % p for a in range(B)] for b in range(B)]
        disp2_U = [[(((P_R[b][0] - Q_R[a][0]) ** 2) * U[b][a]) % p for a in range(B)] for b in range(B)]
        # Wait: what is the denominator of f(P+Q) = y(P+Q)/x(P+Q)?
        # x(P+Q) = N_x / (xP-xQ)^2, y(P+Q) = N_y / (xP-xQ)^3 => f(P+Q) = N_y / ((xP-xQ) * N_x)!
        # So the denominator of U = f(P+Q) has N_x in it (NOT just (xP-xQ)), which is degree 3 in (xP,xQ)!
        # Check displacement rank of U with N_XR * (xP-xQ):
        disp_exact_U = [[((P_R[b][0] - Q_R[a][0]) * N_XR[b][a] * U[b][a]) % p for a in range(B)] for b in range(B)]

        rk_U = fp_matrix_rank(U, p)
        rk_V = fp_matrix_rank(V, p)
        rk_M = fp_matrix_rank(M_prod, p)
        rk_XR = fp_matrix_rank(X_R, p)
        rk_NXR = fp_matrix_rank(N_XR, p)
        rk_DXR = fp_matrix_rank(D_XR, p)
        rk_disp1_XR = fp_matrix_rank(disp1_XR, p)
        rk_disp1_U = fp_matrix_rank(disp1_U, p)
        rk_disp2_U = fp_matrix_rank(disp2_U, p)
        rk_disp_ex_U = fp_matrix_rank(disp_exact_U, p)

        rec = {
            "p": p, "n": n, "B": B,
            "rank_U_fR": rk_U, "rank_V_invfG": rk_V, "rank_M_prod": rk_M,
            "rank_XR": rk_XR, "rank_N_XR": rk_NXR, "rank_D_XR": rk_DXR,
            "rank_disp1_XR": rk_disp1_XR,
            "rank_disp1_U": rk_disp1_U, "rank_disp2_U": rk_disp2_U,
            "rank_exact_cleared_U": rk_disp_ex_U,
        }
        results.append(rec)
        print(f"  p={p}, n={n}, B={B}:")
        print(f"    rank(U=f(P+Q))={rk_U}/{B}, rank(V=1/f)={rk_V}/{B}, rank(M=U*V)={rk_M}/{B}")
        print(f"    rank(X_R)={rk_XR}/{B}, rank(N_XR=(xP-xQ)^2*X_R)={rk_NXR}/{B}, rank(D_XR=(xP-xQ)^2)={rk_DXR}/{B}")
        print(f"    rank((xP-xQ)*X_R)={rk_disp1_XR}/{B}, rank((xP-xQ)*U)={rk_disp1_U}/{B}, rank((xP-xQ)^2*U)={rk_disp2_U}/{B}, rank((xP-xQ)*N_XR*U)={rk_disp_ex_U}/{B}")
    return results


def main():
    res = {
        "probe_1a_adaptive_oracle": probe_1a_adaptive_oracle(),
        "probe_1b_deformation_katz_zeta": probe_1b_deformation_and_katz_zeta(),
        "probe_1c_separable_bsgs_ranks": probe_1c_separable_bsgs_ranks(),
    }
    out_path = ROOT / "frontier_obj1_results.json"
    out_path.write_text(json.dumps(res, indent=2) + "\n")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
