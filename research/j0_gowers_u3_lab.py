"""Track 2 (secp256k1 j=0 Non-Generic Lab): Exact Gowers U^2 / U^3 & 2D Eisenstein Probes.

Extends research/cm_lift_spectrum.py from linear DFT (U^2) to:
  1. Exact full-group Gowers U^2 and U^3 norms + global max ambiguity peak
     max_{h!=0, r} |DFT(f(k) * conj(f(k+h)))[r]| on twin-CM j=0 curves (exact tiny
     analogues of secp256k1 where y^2=x^3+7 mod p has prime order n AND mod n has order p),
     split into pre-registered DISCOVERY and HOLDOUT sets.
  2. Five distinct observables computable from P = kG without knowing k:
       - O1_qt:       exp(2*pi*i * q_p(t(tilde_P)) / p)            [mu_6-invariant]
       - O2_kappa:    exp(2*pi*i * kappa(P) / p)                   [weight-1 mu_6-equivariant,
                       where kappa(P) = (X - omega(x0))/(2*p*y0) mod p is the canonical
                       formal-group tangent drift relative to the Teichmuller-x lift]
       - O3_qx:       exp(2*pi*i * q_p(X(tilde_P)) / p)            [mu_6-invariant]
       - O4_kappa_p3: exp(2*pi*i * kappa_2(P) / p)                 [p^2-layer lift drift in E(Z/p^3Z)[n]]
       - O5_x_raw:    exp(2*pi*i * x0(P) / p)                      [raw F_p baseline, no lift]
  3. Strict matched symmetry & geometric controls:
       - Exact mu_6-invariant random phase ensemble (cm_inv_ctrl)
       - Exact weight-1 mu_6-equivariant random phase ensemble (cm_w1_ctrl)
       - Non-canonical lift y^2 = x^3 + p*x + 7 mod p^2 of the SAME j=0 curve (breaks CM lift!)
       - Non-CM ordinary curve y^2 = x^3 + a*x + b mod p^2 of similar prime order
  4. 2D Eisenstein (GLV) grid probe on u*G + v*zeta_3*G: 2D FFT peak + Eisenstein norm correlation.
  5. Large-curve local U^3 probe on the 32-bit twin-CM curve from research/cm_lift_spectrum.py.

Run from repository root:
  PYTHONPATH=.pylibs python3 -B research/j0_gowers_u3_lab.py
"""
from __future__ import annotations

from math import isqrt
import time
from typing import Any

import numpy as np
from flint import fmpz


def ec_add(P: tuple[int, int] | None, Q: tuple[int, int] | None, a_coef: int, mod: int) -> tuple[int, int] | None:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % mod == 0:
            return None
        num = (3 * x1 * x1 + a_coef) % mod
        den = (2 * y1) % mod
        lam = (num * pow(den, -1, mod)) % mod
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % mod, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return x3, y3


def ec_mul(k: int, P: tuple[int, int] | None, a_coef: int, mod: int) -> tuple[int, int] | None:
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a_coef, mod)
        k >>= 1
        Q = ec_add(Q, Q, a_coef, mod)
    return R


def find_prime_order_j0_twins(lo: int, hi: int, count: int) -> list[dict[str, int]]:
    """Find prime pairs (p, n) where p = a^2 - a*b + b^2, n = (a-1)^2 - (a-1)*b + b^2
    so y^2 = x^3 + 7 has order n over F_p AND order p over F_n (exact secp256k1 twin CM structure)."""
    out: list[dict[str, int]] = []
    # Scan Eisenstein primes pi = u + v*omega with p = u^2 - u*v + v^2 in [lo, hi]
    # Note: on y^2 = x^3 + 7 over F_p (p == 1 mod 3), #E(F_p) = p + 1 - t where t in {2u-v, ...}
    # Directly verify via point order on y^2 = x^3 + 7 mod p and mod n!
    seen: set[int] = set()
    for p in range(lo | 1, hi, 2):
        if p % 6 != 1 or not fmpz(p).is_prime():
            continue
        # Find a point on y^2 = x^3 + 7 mod p
        G = None
        for x in range(1, 50):
            rhs = (x * x * x + 7) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                # Tonelli-Shanks or p == 3 mod 4 fast path
                if p % 4 == 3:
                    y = pow(rhs, (p + 1) // 4, p)
                else:
                    # Use flint via modular square root? Easy Tonelli-Shanks:
                    y = _sqrt_mod_p(rhs, p)
                G = (x, y)
                break
        if G is None:
            continue
        # Compute exact order of E(F_p) via BSGS in Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]
        n = _curve_order_bsgs(p, 0, 7, G)
        if n is None or n == p or not fmpz(n).is_prime() or n % 6 != 1:
            continue
        # Check twin property: y^2 = x^3 + 7 mod n has order p!
        G_rev = None
        for x in range(1, 50):
            rhs = (x * x * x + 7) % n
            if pow(rhs, (n - 1) // 2, n) == 1:
                y = _sqrt_mod_p(rhs, n)
                G_rev = (x, y)
                break
        if G_rev is None or ec_mul(p, G_rev, 0, n) is not None:
            continue
        # Also find cube root of unity zeta_p in F_p and lambda_n in F_n corresponding to (x,y)->(zeta_p*x, y)
        zeta_p = _cube_root_of_unity(p)
        G_z = ((zeta_p * G[0]) % p, G[1])
        lam_cand = _cube_root_of_unity(n)
        if ec_mul(lam_cand, G, 0, p) == G_z:
            lam_n = lam_cand
        else:
            lam_n = (lam_cand * lam_cand) % n
            assert ec_mul(lam_n, G, 0, p) == G_z
        if p not in seen:
            seen.add(p)
            out.append({"p": p, "n": n, "Gx": G[0], "Gy": G[1], "zeta_p": zeta_p, "lam_n": lam_n})
            if len(out) >= count:
                break
    return out


def find_non_cm_control(p: int, target_n_lo: int, target_n_hi: int) -> dict[str, int]:
    """Find a non-CM ordinary curve y^2 = x^3 + a*x + b over F_p (j != 0, 1728) with prime order n."""
    for a in range(1, 50):
        for b in range(1, 50):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            G = None
            for x in range(1, 50):
                rhs = (x * x * x + a * x + b) % p
                if pow(rhs, (p - 1) // 2, p) == 1:
                    G = (x, _sqrt_mod_p(rhs, p))
                    break
            if G is None:
                continue
            n = _curve_order_bsgs(p, a, b, G)
            if n is not None and target_n_lo <= n <= target_n_hi and n != p and fmpz(n).is_prime():
                return {"p": p, "n": n, "a": a, "b": b, "Gx": G[0], "Gy": G[1]}
    raise RuntimeError("No non-CM control found")


def _sqrt_mod_p(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def _cube_root_of_unity(p: int) -> int:
    assert p % 3 == 1
    for g in range(2, p):
        z = pow(g, (p - 1) // 3, p)
        if z != 1:
            assert (z * z + z + 1) % p == 0
            return z
    raise RuntimeError("No cube root of unity")


def _curve_order_bsgs(p: int, a: int, b: int, G: tuple[int, int]) -> int | None:
    bound = 2 * isqrt(p) + 2
    step = isqrt(2 * bound) + 1
    table: dict[tuple[int, int] | None, int] = {}
    Q: tuple[int, int] | None = None
    for j in range(step):
        if Q not in table:
            table[Q] = j
        Q = ec_add(Q, G, a, p)
    # Giant step: start at (p + 1 - bound) * G
    start = max(1, p + 1 - bound)
    cur = ec_mul(start, G, a, p)
    giant = ec_mul(step, G, a, p)
    giant_neg = None if giant is None else (giant[0], (-giant[1]) % p)
    matches: list[int] = []
    for i in range(2 * bound // step + 3):
        if cur in table:
            cand = start + i * step - table[cur]
            if p + 1 - bound <= cand <= p + 1 + bound and ec_mul(cand, G, a, p) is None:
                matches.append(cand)
        cur = ec_add(cur, giant, a, p)
    # Keep prime candidates (if unique prime order, return it)
    primes = sorted({m for m in matches if m > 1 and fmpz(m).is_prime() and 2 * m > p + 1 + isqrt(4 * p)})
    return primes[0] if len(primes) == 1 else None


def lift_generator_mod_pk(p: int, n: int, a_coef: int, b_coef: int, G0: tuple[int, int], power: int) -> tuple[int, int]:
    """Unique prime-to-p n-torsion lift of G0 to E(Z/p^power Z)[n] on y^2 = x^3 + a_coef*x + b_coef."""
    x0, y0 = G0
    # Hensel lift y0 to y mod p^power
    y = y0
    cur_mod = p
    for _ in range(power - 1):
        nxt_mod = cur_mod * p
        f_val = (y * y - x0 * x0 * x0 - a_coef * x0 - b_coef) % nxt_mod
        assert f_val % cur_mod == 0
        y = (y - f_val * pow((2 * y) % nxt_mod, -1, nxt_mod)) % nxt_mod
        cur_mod = nxt_mod
    mod = p**power
    assert (y * y - x0 * x0 * x0 - a_coef * x0 - b_coef) % mod == 0
    # Kill the formal-group kernel E_1(Z/p^power Z) of order p^(power-1)
    pk_1 = p ** (power - 1)
    W = ec_mul(pk_1, (x0, y), a_coef, mod)
    G_lift = ec_mul(pow(pk_1, -1, n), W, a_coef, mod)
    assert G_lift is not None
    assert (G_lift[0] % p, G_lift[1] % p) == G0
    assert (G_lift[1] ** 2 - G_lift[0] ** 3 - a_coef * G_lift[0] - b_coef) % mod == 0
    assert ec_mul(n, G_lift, a_coef, mod) is None
    return G_lift


def compute_all_observables(
    p: int, n: int, a_coef: int, b_coef: int, G0: tuple[int, int], zeta_p: int | None = None, lam_n: int | None = None
) -> dict[str, np.ndarray]:
    """Compute all 5 complex-phase observables on all k = 0..n-1 of E(Z/p^3 Z)[n]."""
    mod2 = p * p
    mod3 = p * p * p
    G3 = lift_generator_mod_pk(p, n, a_coef, b_coef, G0, power=3)

    qt_arr = np.zeros(n, dtype=np.int64)
    qx_arr = np.zeros(n, dtype=np.int64)
    kap_arr = np.zeros(n, dtype=np.int64)
    kap2_arr = np.zeros(n, dtype=np.int64)
    xraw_arr = np.zeros(n, dtype=np.int64)

    P = G3
    for k in range(1, n):
        assert P is not None
        X3, Y3 = P
        X2, Y2 = X3 % mod2, Y3 % mod2
        x0, y0 = X2 % p, Y2 % p
        xraw_arr[k] = x0

        # O1: Fermat quotient of t = -x/y mod p^2
        if x0 != 0 and y0 != 0:
            t2 = (-X2 * pow(Y2, -1, mod2)) % mod2
            qt_arr[k] = ((pow(t2, p - 1, mod2) - 1) // p) % p
            qx_arr[k] = ((pow(X2, p - 1, mod2) - 1) // p) % p

        # O2: Canonical formal-group tangent drift kappa(P) = (X2 - omega(x0)) / (2*p*y0) mod p
        # Note: omega(x0) mod p^2 is x0^p mod p^2!
        if y0 != 0:
            wx2 = pow(x0, p, mod2)
            diff_x = (X2 - wx2) % mod2
            assert diff_x % p == 0
            kap_arr[k] = ((diff_x // p) * pow((2 * y0) % p, -1, p)) % p

            # O4: Second-order p^2-layer drift relative to Teichmuller lift omega(x0) mod p^3:
            # omega(x0) mod p^3 is x0^(p^2) mod p^3; subtract the p-layer shift using the
            # canonical formal-group shift of kappa(P)*p to isolate the pure p^2-layer residue!
            wx3 = pow(x0, mod2, mod3)
            # Expand X3 - wx3 = p * xi1 + p^2 * xi2 (mod p^3); divide by 2*y0 mod p^2:
            diff_x3 = (X3 - wx3) % mod3
            assert diff_x3 % p == 0
            # Pure p^2-digit of (X3 - wx3) / (2*Y3) mod p^2:
            # Shift by kappa*p to test the second p-adic digit directly:
            t_drift_p2 = ((diff_x3 // p) * pow((2 * Y2) % mod2, -1, mod2)) % mod2
            assert t_drift_p2 % p == kap_arr[k]
            kap2_arr[k] = (t_drift_p2 // p) % p

        P = ec_add(P, G3, a_coef, mod3)
    assert P is None

    # Sanity-check exact mu_6 symmetries when j=0 canonical lift!
    if a_coef == 0 and zeta_p is not None and lam_n is not None:
        for k in (1, 2, 7, 13, 101):
            if k >= n:
                continue
            k_neg = (-k) % n
            k_z = (lam_n * k) % n
            assert qt_arr[k_neg] == qt_arr[k] and qt_arr[k_z] == qt_arr[k], "qt must be mu_6-invariant!"
            assert qx_arr[k_neg] == qx_arr[k] and qx_arr[k_z] == qx_arr[k], "qx must be mu_6-invariant!"
            assert kap_arr[k_neg] == (-kap_arr[k]) % p, "kappa must be odd!"
            assert kap_arr[k_z] == (zeta_p * kap_arr[k]) % p, "kappa must be weight-1 mu_6-equivariant!"

    def to_phase(arr: np.ndarray) -> np.ndarray:
        z = np.exp((2j * np.pi / p) * arr.astype(np.float64))
        z[0] = 0.0
        return z

    return {
        "O1_qt": to_phase(qt_arr),
        "O2_kappa": to_phase(kap_arr),
        "O3_qx": to_phase(qx_arr),
        "O4_kappa_p3": to_phase(kap2_arr),
        "O5_x_raw": to_phase(xraw_arr),
        "_raw_kappa": kap_arr,
        "_raw_qt": qt_arr,
    }


def gowers_u2_u3_exact(f: np.ndarray) -> dict[str, float]:
    """Exact full-group U^2 norm, max linear Fourier peak, exact U^3 norm, and max ambiguity peak."""
    n = len(f)
    spec = np.fft.fft(f) / n
    abs_spec = np.abs(spec)
    u2_4 = float(np.sum(abs_spec**4))
    lin_peak = float(np.max(abs_spec))

    # Exact U^3^8 = (1/n) * sum_{h=0}^{n-1} ||Delta_h f||_{U^2}^4
    # Process in chunks to keep memory small and fast!
    u3_8_sum = 0.0
    max_ambig = 0.0
    chunk = 128
    f_conj = np.conj(f)
    # Build doubled array for O(1) slice shifts: f_conj[(k + h) % n]
    f_conj2 = np.concatenate([f_conj, f_conj])
    for h0 in range(0, n, chunk):
        h1 = min(n, h0 + chunk)
        # Matrix of shape (h1 - h0, n): row i is f * conj(roll(f, -(h0+i)))
        idx = np.arange(h0, h1)[:, None] + np.arange(n)[None, :]
        prod_mat = f[None, :] * f_conj2[idx]
        dfts = np.fft.fft(prod_mat, axis=1) / n
        mags = np.abs(dfts)
        u3_8_sum += float(np.sum(mags**4))
        if h0 == 0:
            if h1 > 1:
                max_ambig = max(max_ambig, float(np.max(mags[1:])))
        else:
            max_ambig = max(max_ambig, float(np.max(mags)))

    u3_8 = u3_8_sum / n
    return {
        "u2": u2_4**0.25,
        "lin_peak": lin_peak,
        "u3": u3_8**0.125,
        "u3_8_scaled": u3_8 * (n * n),  # For random unit phases, E[u3^8] ~ O(1/n^2)
        "max_ambig": max_ambig,
    }


def sample_matched_controls(
    p: int, n: int, zeta_p: int | None, lam_n: int | None, mode: str, trials: int, rng: np.random.Generator
) -> list[dict[str, float]]:
    """Sample random functions matching exact group symmetry:
       - 'cm_inv':   F(mu * k) = F(k) for all mu in mu_6
       - 'cm_w1':    phi(mu * k) = mu_p * phi(k) mod p for all mu in mu_6 (exact symmetry of kappa!)
       - 'even':     F(-k) = F(k) (exact symmetry of x_0 on non-CM curves)
       - 'conj_odd': phi(-k) = -phi(k) mod p (exact symmetry of kappa on non-CM / non-canonical curves)
       - 'iid':      uniform i.i.d. residues mod p
    """
    # Precompute orbits once
    orbits: list[list[tuple[int, int]]] = []
    if mode in ("cm_inv", "cm_w1"):
        assert zeta_p is not None and lam_n is not None
        mu_n = [1, (-1) % n, lam_n, (-lam_n) % n, (lam_n * lam_n) % n, (-(lam_n * lam_n)) % n]
        mu_p = [1, (-1) % p, zeta_p, (-zeta_p) % p, (zeta_p * zeta_p) % p, (-(zeta_p * zeta_p)) % p]
        visited = np.zeros(n, dtype=bool)
        visited[0] = True
        for k in range(1, n):
            if visited[k]:
                continue
            orb = []
            for mn, mp in zip(mu_n, mu_p):
                kk = (k * mn) % n
                if not visited[kk]:
                    visited[kk] = True
                    orb.append((kk, 1 if mode == "cm_inv" else mp))
            orbits.append(orb)
    elif mode in ("even", "conj_odd"):
        neg_mult = 1 if mode == "even" else (-1) % p
        visited = np.zeros(n, dtype=bool)
        visited[0] = True
        for k in range(1, n):
            if visited[k]:
                continue
            visited[k] = True
            k2 = (-k) % n
            if not visited[k2]:
                visited[k2] = True
                orbits.append([(k, 1), (k2, neg_mult)])
            else:
                orbits.append([(k, 1)])

    stats: list[dict[str, float]] = []
    for _ in range(trials):
        arr = np.zeros(n, dtype=np.int64)
        if mode == "iid":
            arr[1:] = rng.integers(0, p, size=n - 1)
        else:
            vals = rng.integers(0, p, size=len(orbits))
            for v, orb in zip(vals, orbits):
                v_int = int(v)
                for kk, mult in orb:
                    arr[kk] = (v_int * mult) % p
        f = np.exp((2j * np.pi / p) * arr.astype(np.float64))
        f[0] = 0.0
        stats.append(gowers_u2_u3_exact(f))
    return stats


def glv_2d_probe(f: np.ndarray, p: int, n: int, lam_n: int) -> dict[str, float]:
    """2D Eisenstein / GLV grid probe: F(u, v) = f((u + v*lam_n) mod n) on [0, L)^2."""
    L = isqrt(n)
    u = np.arange(L, dtype=np.int64)[:, None]
    v = np.arange(L, dtype=np.int64)[None, :]
    idx = (u + v * lam_n) % n
    grid = f[idx]
    fft2 = np.abs(np.fft.fft2(grid)) / (L * L)
    fft2[0, 0] = 0.0
    peak_2d = float(np.max(fft2))
    # Also test direct correlation with the 2D Eisenstein norm phase exp(2*pi*i * c*(u^2 - u*v + v^2)/p) for c=1..12
    norm_grid = (u * u - u * v + v * v) % p
    max_norm_corr = 0.0
    for c in range(1, 13):
        ph = np.exp((-2j * np.pi * c / p) * norm_grid.astype(np.float64))
        corr = abs(complex(np.mean(grid * ph)))
        if corr > max_norm_corr:
            max_norm_corr = corr
    return {"L": L, "peak_2d": peak_2d, "max_eisenstein_norm_corr": max_norm_corr}


def large_curve_local_u3_probe(p: int, n: int, y0: int, M: int = 8192, H: int = 256, seed: int = 2026) -> dict[str, Any]:
    """Local Gowers U^3 probe on the 32-bit twin-CM secp256k1 analogue from cm_lift_spectrum.py!"""
    mod2 = p * p
    G2 = lift_generator_mod_pk(p, n, 0, 7, (1, y0), power=2)
    rng = np.random.default_rng(seed)
    a = int(rng.integers(1, n))
    b = int(rng.integers(1, n))
    P = ec_mul(a, G2, 0, mod2)
    step = ec_mul(b, G2, 0, mod2)

    # Collect length (M + H) progression so we can evaluate Delta_h on length M for h = 1..H
    qt = np.zeros(M + H, dtype=np.int64)
    kap = np.zeros(M + H, dtype=np.int64)
    for j in range(M + H):
        if P is not None:
            X2, Y2 = P
            x0, y0_cur = X2 % p, Y2 % p
            if x0 != 0 and y0_cur != 0:
                t2 = (-X2 * pow(Y2, -1, mod2)) % mod2
                qt[j] = ((pow(t2, p - 1, mod2) - 1) // p) % p
            if y0_cur != 0:
                wx2 = pow(x0, p, mod2)
                kap[j] = (((X2 - wx2) % mod2 // p) * pow((2 * y0_cur) % p, -1, p)) % p
        P = ec_add(P, step, 0, mod2)

    results = {}
    for name, arr in [("O1_qt", qt), ("O2_kappa", kap), ("rand_ctrl", rng.integers(0, p, size=M + H))]:
        f = np.exp((2j * np.pi / p) * arr.astype(np.float64))
        f0 = f[:M]
        lin_peak = float(np.max(np.abs(np.fft.fft(f0, n=4 * M)) / M))
        u3_local_sum = 0.0
        max_amb = 0.0
        for h in range(1, H + 1):
            dh = f[:M] * np.conj(f[h : h + M])
            sp = np.abs(np.fft.fft(dh, n=2 * M)) / M
            u3_local_sum += float(np.sum(sp**4)) / 2.0  # Parseval factor for 2x zero-padding
            max_amb = max(max_amb, float(np.max(sp)))
        results[name] = {
            "lin_peak": lin_peak,
            "local_u3_8_scaled": (u3_local_sum / H) * M,  # For random phases, E[||Delta_h||_{U^2}^4] ~ 2/M
            "max_ambig": max_amb,
        }
    return {"p": p, "n": n, "M": M, "H": H, "a": a, "b": b, "results": results}


def zscore(val: float, ctrl_vals: list[float]) -> float:
    mu = float(np.mean(ctrl_vals))
    sd = float(np.std(ctrl_vals, ddof=1))
    return 0.0 if sd == 0 else (val - mu) / sd


def main() -> None:
    t0 = time.monotonic()
    rng = np.random.default_rng(20261216)

    print("=== Track 2: secp256k1 j=0 Non-Generic Gowers U^2 / U^3 & 2D Eisenstein Lab ===\n", flush=True)
    # Find 4 deterministic twin-CM j=0 curves around n ~ 2000..4500: 2 DISCOVERY + 2 HOLDOUT
    twins = find_prime_order_j0_twins(2000, 12000, count=4)
    assert len(twins) == 4
    discovery = twins[:2]
    holdout = twins[2:]

    print("Selected Twin-CM j=0 Curves (y^2=x^3+7 mod p has prime order n AND mod n has prime order p):")
    for tag, grp in [("DISCOVERY", discovery), ("HOLDOUT  ", holdout)]:
        for c in grp:
            print(f"  [{tag}] p={c['p']}, n={c['n']}, G=({c['Gx']},{c['Gy']}), zeta_p={c['zeta_p']}, lam_n={c['lam_n']}")

    # Also build matched non-CM ordinary curve control at p = discovery[0]['p']
    non_cm = find_non_cm_control(discovery[0]["p"], discovery[0]["n"] - 200, discovery[0]["n"] + 200)
    print(f"  [NON-CM   ] p={non_cm['p']}, n={non_cm['n']}, y^2=x^3+{non_cm['a']}x+{non_cm['b']}, G=({non_cm['Gx']},{non_cm['Gy']})\n", flush=True)

    N_CTRL = 24
    for label, curve, is_j0 in [
        ("DISCOVERY-1 (j=0 twin-CM canonical lift)", discovery[0], True),
        ("DISCOVERY-1 (j=0 NON-CANONICAL lift y^2=x^3+px+7)", discovery[0], False),
        ("DISCOVERY-2 (j=0 twin-CM canonical lift)", discovery[1], True),
        ("NON-CM CONTROL (ordinary j!=0,1728)", non_cm, False),
        ("HOLDOUT-1   (j=0 twin-CM canonical lift)", holdout[0], True),
        ("HOLDOUT-2   (j=0 twin-CM canonical lift)", holdout[1], True),
    ]:
        p, n = curve["p"], curve["n"]
        if "NON-CANONICAL" in label:
            a_c, b_c = p, 7  # reduces to y^2 = x^3 + 7 mod p, breaks CM lift mod p^2!
            zeta_p, lam_n = curve["zeta_p"], curve["lam_n"]
            ctrl_map = {"O1_qt": "even", "O2_kappa": "conj_odd", "O3_qx": "even", "O4_kappa_p3": "conj_odd", "O5_x_raw": "cm_inv"}
        elif is_j0:
            a_c, b_c = 0, 7
            zeta_p, lam_n = curve["zeta_p"], curve["lam_n"]
            ctrl_map = {"O1_qt": "cm_inv", "O2_kappa": "cm_w1", "O3_qx": "cm_inv", "O4_kappa_p3": "cm_w1", "O5_x_raw": "cm_inv"}
        else:
            a_c, b_c = curve["a"], curve["b"]
            zeta_p, lam_n = None, None
            ctrl_map = {"O1_qt": "even", "O2_kappa": "conj_odd", "O3_qx": "even", "O4_kappa_p3": "conj_odd", "O5_x_raw": "even"}

        obs = compute_all_observables(p, n, a_c, b_c, (curve["Gx"], curve["Gy"]), zeta_p if is_j0 else None, lam_n if is_j0 else None)

        # Build symmetry-matched random control distributions once per curve
        ctrl_cache: dict[str, list[dict[str, float]]] = {}
        for cmode in set(ctrl_map.values()):
            ctrl_cache[cmode] = sample_matched_controls(p, n, zeta_p, lam_n, cmode, trials=N_CTRL, rng=rng)

        print(f"--- {label} (p={p}, n={n}) ---")
        print(f"  {'Obs':<12} {'Ctrl':<7} | {'lin_pk (z)':>15} | {'U3^8*n^2 (z)':>17} | {'max_amb (z)':>15} | {'2D_pk / E_norm':>17}")
        for oname in ("O1_qt", "O2_kappa", "O3_qx", "O4_kappa_p3", "O5_x_raw"):
            st = gowers_u2_u3_exact(obs[oname])
            cmode = ctrl_map[oname]
            cs = ctrl_cache[cmode]
            z_lin = zscore(st["lin_peak"], [c["lin_peak"] for c in cs])
            z_u3 = zscore(st["u3_8_scaled"], [c["u3_8_scaled"] for c in cs])
            z_amb = zscore(st["max_ambig"], [c["max_ambig"] for c in cs])
            if lam_n is not None:
                g2 = glv_2d_probe(obs[oname], p, n, lam_n)
                g2_str = f"{g2['peak_2d']:.4f} / {g2['max_eisenstein_norm_corr']:.4f}"
            else:
                g2_str = "       n/a       "
            print(
                f"  {oname:<12} {cmode:<7} | "
                f"{st['lin_peak']:.4f} ({z_lin:+5.2f}s) | "
                f"{st['u3_8_scaled']:6.2f} ({z_u3:+5.2f}s) | "
                f"{st['max_ambig']:.4f} ({z_amb:+5.2f}s) | "
                f"{g2_str}"
            )
        print("", flush=True)

    # Probe 5: 32-bit twin-CM curve from research/cm_lift_spectrum.py (p=4293141679, n=4293058801, G=(1,265991579))
    print("--- LARGE 32-BIT TWIN-CM CURVE LOCAL U^3 PROBE (from cm_lift_spectrum.py) ---", flush=True)
    big = large_curve_local_u3_probe(4293141679, 4293058801, 265991579, M=8192, H=256)
    print(f"  p={big['p']}, n={big['n']}, M={big['M']}, H={big['H']} shifts")
    for kname, vals in big["results"].items():
        print(
            f"  {kname:<12} | lin_peak={vals['lin_peak']:.5f} | "
            f"local_U3^8*M={vals['local_u3_8_scaled']:.4f} | max_ambig={vals['max_ambig']:.5f}"
        )

    print(f"\nCompleted Track 2 Gowers U^2/U^3 lab in {time.monotonic() - t0:.2f}s.")


if __name__ == "__main__":
    main()
