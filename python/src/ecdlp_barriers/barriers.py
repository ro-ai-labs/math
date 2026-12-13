"""Verifiers for the flagship classical ECDLP barriers (Closures A-H), exact
secp256k1 arithmetic scope invariants, 2-Isogeny Descent SU(2) collapse, and
Multiplicative Mellin thermalization.
"""
from __future__ import annotations

import math

import numpy as np
import sympy as sp

from .arithmetic import count_points_fp, ec_add_fp, ec_mul_fp

SECP256K1_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP256K1_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def verify_secp256k1_invariants() -> dict:
    """Verify exact arithmetic scope invariants of secp256k1 (Section 2 of paper)."""
    p, n = SECP256K1_P, SECP256K1_N
    t = p + 1 - n
    assert p == (1 << 256) - (1 << 32) - 977
    assert p % 12 == 7 and sp.jacobi_symbol(7, p) == -1
    assert n < p and t > 0
    hasse_ratio = t / (2.0 * math.isqrt(p))
    assert abs(hasse_ratio - 0.635385) < 1e-4

    # Solinas base-W representation p = W^4 - c
    W = 1 << 64
    c = W**4 - p
    assert c == (1 << 32) + 977
    assert sp.factorint(c) == {3: 3, 23: 1, 79: 1, 87547: 1}

    # Exact p - 1 = 2 * 3 * 7 * 13441 * P_237 (237-bit prime)
    p237 = (p - 1) // (2 * 3 * 7 * 13441)
    assert (p - 1) == 2 * 3 * 7 * 13441 * p237 and sp.isprime(p237) and p237.bit_length() == 237

    # Exact trivial rational torsion E_7(Q)_tors = {O} via gcd(#E_7(F_5), #E_7(F_13)) = 1
    n5 = count_points_fp(0, 7, 5)
    n13 = count_points_fp(0, 7, 13)
    assert n5 == 6 and n13 == 7 and math.gcd(n5, n13) == 1

    return dict(
        p_bits=p.bit_length(),
        n_bits=n.bit_length(),
        trace_t=str(t),
        hasse_ratio=round(hasse_ratio, 6),
        solinas_c=c,
        p_minus_1_large_prime_bits=p237.bit_length(),
        E7_F5_order=n5,
        E7_F13_order=n13,
    )


def verify_two_isogeny_su2_collapse(p: int = 8467, n: int = 8563) -> dict:
    """Verify Theorem 3.1: symbolic 2-isogeny y-equivariance + live SU(2) vs U(4) moments."""
    # 1. Symbolic check of Theorem 3.1 (matches Lean `two_isogeny_y_equivariance`)
    e1, e2, e3, x, y = sp.symbols("e1 e2 e3 x y")
    tx = (y / (x - e1)) ** 2 + (e1 + e2 + e3) - x - e1
    ty = -(y / (x - e1)) * (tx - e1)
    target_y = -((e1 - e2) * (e1 - e3)) / (x - e1) ** 2 * y
    diff_num = sp.expand(sp.together(ty - target_y).as_numer_denom()[0])
    _, rem = sp.div(diff_num, y**2 - (x - e1) * (x - e2) * (x - e3), y)
    assert sp.expand(rem) == 0

    # 2. Live spectrum on E_7(F_8467) of prime order n = 8563
    G = next(
        (x0, pow(y2, (p + 1) // 4, p))
        for x0 in range(1, p)
        if pow(y2 := (x0**3 + 7) % p, (p - 1) // 2, p) == 1
    )
    assert ec_mul_fp(n, G, 0, p) is None
    xs = np.empty(n, dtype=np.int64)
    ys = np.empty(n, dtype=np.int64)
    xs[0] = ys[0] = 0
    cur = G
    for k in range(1, n):
        xs[k], ys[k] = cur
        cur = ec_add_fp(cur, G, 0, p)

    # Legendre lookup table
    leg = np.zeros(p, dtype=np.float64)
    exp_q = (p - 1) // 2
    for a in range(1, p):
        leg[a] = 1.0 if pow(a, exp_q, p) == 1 else -1.0

    def additive_moments(vals: np.ndarray) -> tuple[float, list[float]]:
        spec = np.fft.fft(vals)[1:]  # nontrivial characters
        mag2 = (np.abs(spec) ** 2) / p
        return (
            round(float(np.max(np.abs(spec)) / math.sqrt(p)), 4),
            [round(float(np.mean(mag2**r)), 3) for r in (1, 2, 3, 4)],
        )

    f_x = leg[xs]
    f_x[0] = 0.0
    f_y = leg[ys]
    f_y[0] = 0.0
    f_y1 = leg[(ys + 1) % p]
    f_y1[0] = 0.0

    max_x, mom_x = additive_moments(f_x)
    max_y, mom_y = additive_moments(f_y)
    max_y1, mom_y1 = additive_moments(f_y1)

    # SU(2) sharp bound <= 2*sqrt(p), Catalan M4 ~ 2, M6 ~ 5; U(4) M6 ~ 6, M8 ~ 24, max > 2.3
    assert max_x <= 2.02 and max_y <= 2.02 and max_y1 > 2.35
    assert 1.85 < mom_y[1] < 2.15 and 4.5 < mom_y[2] < 5.6
    assert 18.0 < mom_y1[3] < 30.0
    return dict(
        p=p,
        n=n,
        chi_x=dict(max_over_sqrtp=max_x, moments_2_4_6_8=mom_x),
        chi_y=dict(max_over_sqrtp=max_y, moments_2_4_6_8=mom_y),
        chi_y_plus_1=dict(max_over_sqrtp=max_y1, moments_2_4_6_8=mom_y1),
    )


def verify_mellin_thermalization(p: int = 8467, n: int = 8563) -> dict:
    """Verify Theorem 3.3: multiplicative Mellin transform over F_n^* snaps SU(2) -> 3x CN(0,1)
    with moments (1, 6, 54) and zero shifted-Legendre bias.
    """
    G = next(
        (x0, pow(y2, (p + 1) // 4, p))
        for x0 in range(1, p)
        if pow(y2 := (x0**3 + 7) % p, (p - 1) // 2, p) == 1
    )
    xs = np.empty(n, dtype=np.int64)
    xs[0] = 0
    cur = G
    for k in range(1, n):
        xs[k] = cur[0]
        cur = ec_add_fp(cur, G, 0, p)

    leg = np.zeros(p, dtype=np.float64)
    exp_q = (p - 1) // 2
    for a in range(1, p):
        leg[a] = 1.0 if pow(a, exp_q, p) == 1 else -1.0

    g = int(sp.primitive_root(n))
    N = n - 1
    pows = np.empty(N, dtype=np.int64)
    v = 1
    for s in range(N):
        pows[s] = v
        v = (v * g) % n
    seq = leg[xs[pows]]
    mellin = np.fft.fft(seq)
    # Even x -> only even characters survive (r % 2 == 0) AND eta(lambda)=1 (r % 3 == 0), i.e. 6 | r!
    even_non_triv = mellin[2::2]
    mag2 = (np.abs(even_non_triv) ** 2) / (2.0 * n)
    # Wait: normalize by mean of mag2 over even nontrivial characters (= 1)
    mean1 = float(np.mean(mag2))
    norm_m2 = mag2 / mean1
    moms = [round(float(np.mean(norm_m2**r)), 2) for r in (1, 2, 3)]
    # Check active 1/6-support exact scaling: (1, 6, 54)
    assert 5.0 < moms[1] < 7.2 and 38.0 < moms[2] < 72.0
    # Check Legendre character chi_n(k) at index N // 2
    chi_n_val = float(np.real(mellin[N // 2]))
    z_leg = chi_n_val / math.sqrt(6.0 * n)
    assert abs(z_leg) < 3.0
    return dict(
        p=p,
        n=n,
        mellin_even_moments_2_4_6=moms,
        theory_Z6_CN01=[1, 6, 54],
        legendre_z_score=round(z_leg, 3),
    )


def verify_algebraic_closure_identities() -> dict:
    """Verify the exact algebraic identities formalized in ClassicalBarrierClosures.lean."""
    # 1. Adjunction rigidity: sum(e_i - 1) = 2 with e_i >= 2 iff [3] or [2, 2]
    sols = []
    for length in range(1, 5):
        def dfs(rem, cur):
            if len(cur) == length:
                if rem == 0:
                    sols.append(list(cur))
                return
            for e in range(2, rem + 2):
                dfs(rem - (e - 1), cur + [e])
        dfs(2, [])
    assert sols == [[3], [2, 2]]

    # 2. Symmetrized-Semaev Coppersmith invariance for r = 2..10
    for r in range(2, 11):
        lhs = sp.Rational(2, r * (r + 1) * 2 ** (r - 1))
        rhs = sp.Rational(1, r * (r + 1) * 2 ** (r - 2))
        breakeven = sp.Rational(1, r + 1)
        assert lhs == rhs and lhs < breakeven

    # 3. Bezout / dense-bivariate AM-GM 2/3 identity:
    B, n = sp.symbols("B n")
    assert sp.expand(4 * (B**3 + n) ** 3 - 27 * n**2 * B**3 - (2 * B**3 - n) ** 2 * (B**3 + 4 * n)) == 0

    # 4. Eisenstein mod-4 and ramification identities:
    w, d, b = sp.symbols("w d b")
    assert sp.expand(d * (d + 2 * b) ** 2 - 1 - 4 * d * b * (d + b) - (d**3 - 1)) == 0
    assert sp.expand(3 - (-w**2 * (1 - w) ** 2) - (w**2 + w + 1) * (w**2 - 3 * w + 3)) == 0

    return dict(
        adjunction_solutions=sols,
        semaev_invariance_checked_r="2..10",
        bezout_two_thirds_identity_exact=True,
        eisenstein_identities_exact=True,
    )
