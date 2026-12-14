"""Paper 11: All-Orders Weight-Deformed Overconvergent Sczech Hida Families.

Implements exact all-orders weight-deformed overconvergent distribution cohomology in
D(Z_p)[eps] / (F^K, eps^{R+1}) over the four arithmetic congruence subgroups:
  - Gamma_0(6)  (p = 3, genus 0): Eisenstein Hida family (orders 0..R, U_3 = 1, U_2 = 2^{1+eps})
  - Gamma_0(10) (p = 5, genus 0, elliptic E_0, E_5): Eisenstein Hida family with exact all-orders
    elliptic seed recursion (orders 0..R, U_5 = 1, U_2 = 2^{1+eps})
  - Gamma_0(14) (p = 7, genus 1, E_14a1):
      (a) Exact Second-Order Eisenstein-Cuspidal Coupling Law (with U_2(eps) = A_0 + eps A_1 + ...):
            obs_2(kappa_7, kappa_7^(1)) = +(1/6) * L_7(E_14a1) * rho_0((A_0 - 2)kappa_7^(1) + A_1 kappa_7 - 2 log_7(2) kappa_7)
      (b) Pure Eisenstein Hida family (orders 0..R, U_7 = 1, U_2 = 2^{1+eps})
      (c) Cuspidal E_14a1 Hida family on BOTH Phi^- and Phi^+ (orders 0..11):
            - Order 1 Greenberg-Stevens: A_7'(2) = alpha_7'(0) = -(1/2) L_7(E_14a1) (no twists!)
            - Weight k = 8  (eps = 6):  f_{2,8} = eta(tau)^8 eta(2*tau)^8 in S_8(Gamma_0(2))
              (a_2 = -8, a_3 = +12, alpha_7 = unit root of X^2 - 1016 X + 7^7 = 0)
            - Weight k = 14 (eps = 12): f_{2,14}^- in S_14(Gamma_0(2))
              (a_2 = -64, a_3 = -1836, alpha_7 = unit root of X^2 + 433432 X + 7^13 = 0)
  - Gamma_0(11) (p = 11, genus 1, E_11a1, U_11 = I_3 on Hom(Gamma_0(11), Z)):
      (a) Pure Eisenstein Hida family (orders 0..R, U_11 = 1, T_2 = 1+2^{1+eps}, T_3 = 1+3^{1+eps})
      (b) Cuspidal E_11a1 Hida family on BOTH Phi^- and Phi^+ (orders 0..13):
            - Order 1 Greenberg-Stevens: A_11'(2) = alpha_11'(0) = -(1/2) L_11(E_11a1) (no chi_4 twist!)
            - Weight k = 12 (eps = 10): Ramanujan Delta = eta(tau)^24 in S_12(SL_2(Z))
              (a_2 = -24, a_3 = +252, alpha_11 = unit root of X^2 - 534612 X + 11^11 = 0 mod 11^13,
               certifying the nontrivial 11^11 and 11^12 quadratic-root digits!)
            - Weight k = 22 (eps = 20): f_{1,22} = E_10 * Delta in S_22(SL_2(Z))
              (a_2 = -288, a_3 = -128844, alpha_11 = unit root of X^2 + 94724929188 X + 11^21 = 0)
            - Exact Gamma_0(11) -> SL_2(Z) corestriction on V_10(Z_11) recovering BOTH exact
              Manin-Zagier period polynomials of Ramanujan's Delta:
                r_Delta^-(X) = 4 X^9 - 25 X^7 + 42 X^5 - 25 X^3 + 4 X
                r_Delta^+(X) = (36/691)(X^10 - 1) - (X^8 - X^2) + 3(X^6 - X^4)

All checks and guards inside this module use explicit raise ValueError (zero assert statements in this
module); because the imported TateCurve helper in overconvergent_sczech.py uses internal asserts,
audit_paper11.py explicitly refuses execution under python -O.

Author: Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.
"""
from __future__ import annotations

import math
import time
from fractions import Fraction
from typing import Any

from .overconvergent_eisenstein_gs import (
    OverconvergentEisensteinCocycle,
    mat_inv,
    mat_mul,
    padic_val,
    phi_dd_ell2,
)
from .overconvergent_sczech import TateCurve
from .weight_deformed_gross_stark import log_p_unit_scalar

Mat2 = tuple[tuple[int, int], tuple[int, int]]


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _floor_log_base(n: int, p: int) -> int:
    _check(n >= 1 and p >= 2, f"Invalid n={n}, p={p}")
    e = 0
    v = 1
    while v * p <= n:
        v *= p
        e += 1
    return e


def _vp_factorial(r: int, p: int) -> int:
    s = 0
    k = p
    while k <= r:
        s += r // k
        k *= p
    return s


def tail_precision_bound(p: int, R: int) -> int:
    """Exact global minimum prec_tail(p, R) = min_{r >= R + 1} (r - v_p(r!)) over ALL r >= R + 1.

    Uses Legendre's exact lower bound (p - 1) v_p(r!) + 1 <= r, i.e.,
      r - v_p(r!) >= ((p - 2) * r + 1) / (p - 1),
    to compute a finite provably exact stopping index beyond which no later term can drop below
    the running minimum.
    """
    _check(p >= 3 and R >= 0, f"Invalid tail_precision_bound params (p={p}, R={R})")
    r0 = R + 1
    best = r0 - _vp_factorial(r0, p)
    # Any r with ((p - 2) * r + 1) / (p - 1) >= best satisfies r - v_p(r!) >= best
    r_stop = ((p - 1) * best - 1) // (p - 2) + 1
    for r in range(r0 + 1, r_stop + 1):
        val = r - _vp_factorial(r, p)
        if val < best:
            best = val
    return best


def filtration_shift_bound(p: int, K: int, j: int) -> int:
    """Exact proved filtration shift for delta |_{eps^j} gamma (Paper 11 Theorem 2.2):
    For p >= 3, K >= 1, j >= 1, delta in Fil^K D(Z_p) => delta |_{eps^j} gamma in Fil^{K - shift} D(Z_p),
    where:
      - j = 1: floor(log_p K)  (Paper 10 Proposition 3.4(3))
      - j >= 2: min(K // p, j * (floor(log_p K) + 1)) + v_p(j!).
    """
    _check(p >= 3 and K >= 1 and j >= 1, f"Invalid (p={p}, K={K}, j={j})")
    if j == 1:
        return _floor_log_base(K, p)
    return min(K // p, j * (_floor_log_base(K, p) + 1)) + _vp_factorial(j, p)


def compute_staircase_depths(p: int, R: int, target_KR: int) -> list[int]:
    """Compute minimal strictly valid staircase K_0 >= K_1 >= ... >= K_R >= target_KR such that
    F^K = sum_{r=0}^R eps^r Fil^{K_r} D(Z_p) is an exact Sigma_0(p)-stable submodule of D(Z_p)[eps]/(eps^{R+1}):
        K_{r - j} - filtration_shift_bound(p, K_{r - j}, j) >= K_r   for all 1 <= j <= r <= R.
    """
    _check(p >= 3 and R >= 1 and target_KR >= 2, f"Invalid staircase params ({p}, {R}, {target_KR})")
    Ks = [0] * (R + 1)
    Ks[R] = target_KR
    for s in range(R - 1, -1, -1):
        # Find smallest K >= Ks[s + 1] such that K - shift(p, K, j) >= Ks[s + j] for all 1 <= j <= R - s
        cand = Ks[s + 1]
        while True:
            if all(cand - filtration_shift_bound(p, cand, j) >= Ks[s + j] for j in range(1, R - s + 1)):
                Ks[s] = cand
                break
            cand += 1
    verify_staircase_depths(p, Ks)
    return Ks


def verify_staircase_depths(p: int, Ks: list[int]) -> None:
    """Explicitly certify Sigma_0(p)-stability of the staircase mixed filtration F^K."""
    R = len(Ks) - 1
    _check(R >= 1 and all(k >= 1 for k in Ks), f"Invalid staircase {Ks}")
    for r in range(1, R + 1):
        _check(Ks[r - 1] >= Ks[r], f"Staircase not non-increasing at r={r}: {Ks}")
        for j in range(1, r + 1):
            lhs = Ks[r - j] - filtration_shift_bound(p, Ks[r - j], j)
            _check(
                lhs >= Ks[r],
                f"Staircase stability failed for p={p}, r={r}, j={j}: "
                f"K_{r-j}={Ks[r-j]}, shift={filtration_shift_bound(p, Ks[r-j], j)}, lhs={lhs} < K_{r}={Ks[r]}",
            )


def hensel_unit_root_quadratic(p: int, a_p: int, k: int, prec: int) -> int:
    """Hensel-lift the unique p-adic unit root of X^2 - a_p * X + p^{k-1} = 0 modulo p^prec
    (requires p nmid a_p and k >= 2)."""
    _check(a_p % p != 0 and k >= 2 and prec >= 1, f"Invalid quadratic Hensel params ({p}, {a_p}, {k}, {prec})")
    mod = p ** prec
    pk1 = pow(p, k - 1, mod)
    u = a_p % p
    for _ in range(prec + 4):
        fv = (u * u - a_p * u + pk1) % mod
        dfv = (2 * u - a_p) % mod
        u = (u - fv * pow(dfv, -1, mod)) % mod
    _check((u * u - a_p * u + pk1) % mod == 0 and u % p == a_p % p, "Quadratic Hensel lift failed")
    return u


def _rat_reconstruct(a: int, m: int) -> Fraction | None:
    a %= m
    if a == 0:
        return Fraction(0)
    r0, r1 = m, a
    t0, t1 = 0, 1
    lim = int(math.isqrt(m // 2))
    while r1 > lim:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if abs(t1) <= lim and math.gcd(abs(r1), abs(t1)) == 1:
        if t1 < 0:
            r1, t1 = -r1, -t1
        return Fraction(r1, t1)
    return None


def _exp_p_scalar(x: int, p: int, prec: int) -> int:
    """Exact p-adic exponential exp_p(x) mod p^prec for x in p*Z_p (p >= 3).

    Uses Legendre's exact bound v_p(x^n / n!) = n * v_p(x) - v_p(n!) >= (((p-1)*v - 1)*n + 1)/(p-1)
    to determine a provably safe stopping index (no premature early break).
    """
    _check(p >= 3 and prec >= 1 and x % p == 0, f"exp_p requires p>=3, prec>=1, p|x; got p={p}, prec={prec}")
    mod = p ** prec
    x_red = x % mod
    if x_red == 0:
        return 1 % mod
    v = padic_val(x_red, p)
    denom = (p - 1) * v - 1
    _check(denom >= 1, "Invalid valuation denominator in _exp_p_scalar")
    # For all n > max_n, n * v - v_p(n!) >= (((p - 1) * v - 1) * n + 1) / (p - 1) >= prec
    max_n = ((p - 1) * prec - 1) // denom + 1
    work_e = prec + _vp_factorial(max_n, p) + 2
    wmod = p ** work_e
    tot = 1
    term = 1
    for n in range(1, max_n + 1):
        term = (term * (x % wmod)) % wmod
        vn = padic_val(n, p)
        nu = n // (p ** vn)
        if vn > 0:
            _check(term % (p ** vn) == 0, "exp_p divisibility failure")
            term = ((term // (p ** vn)) * pow(nu, -1, wmod)) % wmod
        else:
            term = (term * pow(nu, -1, wmod)) % wmod
        tot = (tot + term) % wmod
    return tot % mod


# =============================================================================
# 1. Exact Classical Modular Form q-Expansions (Zero External Tables)
# =============================================================================

def compute_classical_eigenforms_exact() -> dict[str, Any]:
    """Compute exact integer Fourier coefficients of the classical target eigenforms directly
    from infinite eta-products and Eisenstein series (zero hardcoded tables):
      - f_{2,8}(tau)   = eta(tau)^8 * eta(2*tau)^8  in S_8(Gamma_0(2))
      - f_{2,14}^-(tau) in S_14(Gamma_0(2))         (a_2 = -64 eigenform in span(f_{2,8}*E_6(z), f_{2,8}*E_6(2z)))
      - Delta(tau)     = eta(tau)^24                in S_12(SL_2(Z))
      - f_{1,22}(tau)  = E_10(tau) * Delta(tau)     in S_22(SL_2(Z))
    """
    N = 28

    def eta_power_prod(exps: list[tuple[int, int]], max_n: int) -> list[int]:
        """Expand q^shift * prod_{(d, e)} prod_{m>=1} (1 - q^{d*m})^e up to q^{max_n}."""
        shift = sum(d * e for d, e in exps) // 24
        _check(sum(d * e for d, e in exps) % 24 == 0, "Non-integral q-shift")
        c = [0] * (max_n + 1)
        c[shift] = 1
        for d, e in exps:
            _check(e >= 0, "Negative eta exponent not supported here")
            for m in range(1, max_n // d + 1):
                step = d * m
                for _ in range(e):
                    for k in range(max_n, step - 1, -1):
                        c[k] -= c[k - step]
        return c

    def poly_mul(A: list[int], B: list[int], max_n: int) -> list[int]:
        C = [0] * (max_n + 1)
        for i in range(max_n + 1):
            ai = A[i]
            if ai:
                for j in range(max_n + 1 - i):
                    C[i + j] += ai * B[j]
        return C

    # 1. f_{2,8} = eta(tau)^8 * eta(2*tau)^8 in S_8(Gamma_0(2))
    f28 = eta_power_prod([(1, 8), (2, 8)], N)
    _check(f28[1] == 1 and f28[2] == -8 and f28[3] == 12 and f28[7] == 1016, f"Unexpected f28: {f28[:8]}")

    # 2. S_14(Gamma_0(2)) has dim = floor(14/4) - 1 = 2, spanned by g1 = f28 * E_6(z), g2 = f28 * E_6(2z)
    E6 = [1] + [-504 * sum(d ** 5 for d in range(1, n + 1) if n % d == 0) for n in range(1, N + 1)]
    E6_2 = [1] + [E6[n // 2] if n % 2 == 0 else 0 for n in range(1, N + 1)]
    g1 = poly_mul(f28, E6, N)
    g2 = poly_mul(f28, E6_2, N)
    # Verify linear independence: det [[g1[1], g2[1]], [g1[2], g2[2]]] = 1*(-8) - (-512)*1 = 504 != 0
    _check(g1[1] == 1 and g2[1] == 1 and g1[2] == -512 and g2[2] == -8, "Unexpected g1/g2 basis coefficients")
    _check(g1[1] * g2[2] - g1[2] * g2[1] == 504, "Basis (g1, g2) of S_14(Gamma_0(2)) not linearly independent")
    # Diagonalize U_2 on 2-dimensional S_14(Gamma_0(2)):
    #   f_{2,14}^- = (g1 + 8*g2) / 9   has U_2 = -64
    #   f_{2,14}^+ = (8*g2 - g1) / 7   has U_2 = +64
    # Sturm bound for M_14(Gamma_0(2)) is floor(14 * 3 / 12) = 3; we verify a_{2n} = +-64 a_n for all 1 <= n <= 14!
    _check(all((g1[n] + 8 * g2[n]) % 9 == 0 for n in range(N + 1)), "f_{2,14}^- not integral!")
    _check(all((8 * g2[n] - g1[n]) % 7 == 0 for n in range(N + 1)), "f_{2,14}^+ not integral!")
    f214_minus = [(g1[n] + 8 * g2[n]) // 9 for n in range(N + 1)]
    f214_plus = [(8 * g2[n] - g1[n]) // 7 for n in range(N + 1)]
    _check(
        all(f214_minus[2 * n] == -64 * f214_minus[n] for n in range(1, N // 2 + 1)),
        "f_{2,14}^- failed U_2 = -64 eigenform verification through n=14 (exceeding Sturm bound 3)!",
    )
    _check(
        all(f214_plus[2 * n] == 64 * f214_plus[n] for n in range(1, N // 2 + 1)),
        "f_{2,14}^+ failed U_2 = +64 complementary eigenform verification through n=14!",
    )
    _check(
        f214_minus[1] == 1
        and f214_minus[2] == -64
        and f214_minus[3] == -1836
        and f214_minus[4] == 4096
        and f214_minus[7] == -433432
        and f214_minus[14] == (-64) * (-433432),
        f"f_{{2,14}}^- multiplicativity/eigenvalue check failed: {f214_minus[:15]}",
    )

    # 3. Ramanujan Delta = eta(tau)^24 in S_12(SL_2(Z))
    Delta = eta_power_prod([(1, 24)], N)
    _check(
        Delta[1] == 1 and Delta[2] == -24 and Delta[3] == 252 and Delta[11] == 534612,
        f"Unexpected Delta: {Delta[:12]}",
    )

    # 4. f_{1,22} = E_10 * Delta in S_22(SL_2(Z)) (dim S_22(SL_2(Z)) = 1!)
    E10 = [1] + [-264 * sum(d ** 9 for d in range(1, n + 1) if n % d == 0) for n in range(1, N + 1)]
    f122 = poly_mul(E10, Delta, N)
    _check(
        f122[1] == 1 and f122[2] == -288 and f122[3] == -128844 and f122[11] == -94724929188,
        f"Unexpected f_{1,22}: {f122[:12]}",
    )

    return {
        "f_2_8": {"weight": 8, "level": 2, "a2": f28[2], "a3": f28[3], "a7": f28[7]},
        "f_2_14_minus": {"weight": 14, "level": 2, "a2": f214_minus[2], "a3": f214_minus[3], "a7": f214_minus[7]},
        "Delta": {"weight": 12, "level": 1, "a2": Delta[2], "a3": Delta[3], "a11": Delta[11]},
        "f_1_22": {"weight": 22, "level": 1, "a2": f122[2], "a3": f122[3], "a11": f122[11]},
    }


# =============================================================================
# 2. Exact Kulkarni Presentation & Word Factorization for Gamma_0(11)
# =============================================================================

GAMMA0_11_GENS: dict[str, Mat2] = {
    "T": ((1, 1), (0, 1)),
    "Ti": ((1, -1), (0, 1)),
    "G1": ((7, -2), (11, -3)),
    "G1i": ((-3, 2), (-11, 7)),
    "G2": ((8, -3), (11, -4)),
    "G2i": ((-4, 3), (-11, 8)),
}
_G11_INV_TOK = {"T": "Ti", "Ti": "T", "G1": "G1i", "G1i": "G1", "G2": "G2i", "G2i": "G2"}


def factor_gamma0_11(M: Mat2) -> list[str]:
    """Exact Kulkarni Farey word factorization on the free group Gamma_0(11)/{+-I} = <T, G1, G2>.
    Verifies the reconstructed product equals +-M identically."""
    _check(M[0][0] * M[1][1] - M[0][1] * M[1][0] == 1 and M[1][0] % 11 == 0, f"Not in Gamma_0(11): {M}")
    cur = M
    lw: list[str] = []
    for _ in range(1000):
        (a, b), (c, d) = cur
        if c == 0:
            if a < 0:
                a, b, c, d = -a, -b, -c, -d
            _check(a == 1 and d == 1, f"Unexpected parabolic remainder {cur}")
            if b > 0:
                lw.extend(["T"] * b)
            elif b < 0:
                lw.extend(["Ti"] * (-b))
            # Verify reconstructed product == +-M
            chk: Mat2 = ((1, 0), (0, 1))
            for tok in lw:
                chk = mat_mul(chk, GAMMA0_11_GENS[tok])
            _check(
                chk == M or chk == ((-M[0][0], -M[0][1]), (-M[1][0], -M[1][1])),
                f"Gamma_0(11) factorization mismatch for {M}: got {chk}",
            )
            return lw
        if c < 0:
            a, b, c, d = -a, -b, -c, -d
            cur = ((a, b), (c, d))
        q = a // c
        if q != 0:
            lw.extend(["T"] * q if q > 0 else ["Ti"] * (-q))
            cur = ((a - q * c, b - q * d), (c, d))
            (a, b), (c, d) = cur
        if 3 * a < c:
            tok = "G1"
        elif 2 * a < c:
            tok = "G2"
        elif 3 * a < 2 * c:
            tok = "G1i"
        else:
            tok = "G2i"
        lw.append(_G11_INV_TOK[tok])
        cur = mat_mul(GAMMA0_11_GENS[tok], cur)
    raise ValueError(f"Gamma_0(11) factorization did not terminate for {M}")


# =============================================================================
# 3. Universal All-Orders Weight-Deformed Overconvergent Jet Engine
# =============================================================================

class AllOrdersWeightDeformedCocycle:
    """Exact all-orders weight-deformed overconvergent distribution cocycle engine on
    D(Z_p)[eps] / (F^K, eps^{R+1}) for Gamma_0(2p) (p in {3, 5, 7}) or Gamma_0(11) (p = 11),
    with exact Sigma_0(p)-stable staircase mixed filtration F^K = sum_{r=0}^R eps^r Fil^{K_r} D(Z_p)."""

    def __init__(self, level: int, p: int, R: int, target_KR: int):
        _check((level, p) in ((6, 3), (10, 5), (14, 7), (11, 11)), f"Unsupported (level={level}, p={p})")
        self.level = level
        self.p = p
        self.R = R
        self.Ks = compute_staircase_depths(p, R, target_KR)
        self.K0 = self.Ks[0]
        # Internal working modulus p^{K_0 + extra_fact} so integer divisions by r! (r <= R) never lose accuracy
        self.work_exp = self.K0 + _vp_factorial(R, p) + _floor_log_base(self.K0 + 1, p) + 2
        self.mod = p ** self.work_exp

        if level == 11:
            self.gen_names = ["T", "G1", "G2"]
            self.elliptic_names: list[str] = []
            self.inf_gens = ["T", "G1", "G2"]
            self.gen_mat = dict(GAMMA0_11_GENS)
            self.factor_word = factor_gamma0_11
        else:
            # Reuse Paper 09's exact Kulkarni Farey presentation and factorization on Gamma_0(2p)
            coc_tmp = OverconvergentEisensteinCocycle(p, prec=6, guard=4)
            self.gen_names = list(coc_tmp.gen_names)
            self.elliptic_names = list(coc_tmp.elliptic_names)
            self.inf_gens = [nm for nm in self.gen_names if nm not in self.elliptic_names]
            self.gen_mat = dict(coc_tmp.gen_mat)
            self.factor_word = coc_tmp.factor_word

        self.inf_idx = {nm: i for i, nm in enumerate(self.inf_gens)}
        self.dim = len(self.inf_gens)

        self._s_pows_cache: dict[Mat2, list[list[tuple[int, int]]]] = {}
        self._L_pows_cache: dict[Mat2, list[list[tuple[int, int]]]] = {}
        self._hecke_tables: dict[int, dict[str, list[tuple[Mat2, Mat2]]]] = {}
        self._hecke_hom_mats: dict[int, list[list[int]]] = {}
        self._word_cache: dict[Mat2, list[str]] = {}

        # Precompute U_p (and U_2 for level=2p; T_2, T_3 for level=11)
        self.Up_mat = self.get_hecke_hom_matrix(p)

    def factor_cached(self, G: Mat2) -> list[str]:
        if G not in self._word_cache:
            self._word_cache[G] = self.factor_word(G)
        return self._word_cache[G]

    def get_hecke_table(self, ell: int) -> dict[str, list[tuple[Mat2, Mat2]]]:
        """Exact double-coset table for U_ell (if ell | level) or T_ell (if ell nmid level)."""
        if ell in self._hecke_tables:
            return self._hecke_tables[ell]
        cosets: list[Mat2] = [((1, b), (0, ell)) for b in range(ell)]
        if self.level % ell != 0:
            cosets.append(((ell, 0), (0, 1)))
        tbl: dict[str, list[tuple[Mat2, Mat2]]] = {}
        for nm in self.gen_names:
            g = self.gen_mat[nm]
            entries: list[tuple[Mat2, Mat2]] = []
            for ha in cosets:
                pr = mat_mul(ha, g)
                found = False
                for hb in cosets:
                    adj = ((hb[1][1], -hb[0][1]), (-hb[1][0], hb[0][0]))
                    m2 = mat_mul(pr, adj)
                    if all(x % ell == 0 for row in m2 for x in row):
                        gam_a: Mat2 = ((m2[0][0] // ell, m2[0][1] // ell), (m2[1][0] // ell, m2[1][1] // ell))
                        if gam_a[1][0] % self.level == 0:
                            entries.append((gam_a, hb))
                            found = True
                            break
                _check(found, f"Hecke double-coset failed for level={self.level}, ell={ell}, nm={nm}, ha={ha}")
            tbl[nm] = entries
        self._hecke_tables[ell] = tbl
        return tbl

    def get_hecke_hom_matrix(self, ell: int) -> list[list[int]]:
        if ell in self._hecke_hom_mats:
            return self._hecke_hom_mats[ell]
        tbl = self.get_hecke_table(ell)
        mat = [[0] * self.dim for _ in range(self.dim)]
        for i, nm in enumerate(self.inf_gens):
            for gam_a, _ in tbl[nm]:
                for tok in self.factor_cached(gam_a):
                    sgn = -1 if tok.endswith("i") else 1
                    base = tok[:-1] if tok.endswith("i") else tok
                    if base in self.inf_idx:
                        mat[i][self.inf_idx[base]] += sgn
        self._hecke_hom_mats[ell] = mat
        return mat

    def _get_s_pows(self, gamma: Mat2) -> list[list[tuple[int, int]]]:
        if gamma in self._s_pows_cache:
            return self._s_pows_cache[gamma]
        (a, b), (c, d) = gamma
        mod = self.mod
        K = self.K0
        _check(a % self.p != 0 and c % self.p == 0, f"Matrix {gamma} not in Sigma_0({self.p})")
        inva = pow(a, -1, mod)
        ba = (b * inva) % mod
        da = (d * inva) % mod
        r = (-c * inva) % mod
        s = [0] * K
        s[0] = ba
        coeff = (da + ba * r) % mod
        rp = 1
        for m in range(1, K):
            s[m] = (coeff * rp) % mod
            rp = (rp * r) % mod
        pows = [s]
        cur = s
        for _ in range(2, K):
            nxt = [0] * K
            for i, ai in enumerate(cur):
                if ai:
                    for j in range(K - i):
                        nxt[i + j] = (nxt[i + j] + ai * s[j]) % mod
            pows.append(nxt)
            cur = nxt
        sparse = [[(i, v) for i, v in enumerate(row) if v] for row in pows]
        self._s_pows_cache[gamma] = sparse
        return sparse

    def act0(self, mu: list[int], gamma: Mat2) -> list[int]:
        if gamma == ((1, 0), (0, 1)):
            return mu[:]
        sp_pows = self._get_s_pows(gamma)
        mod = self.mod
        K = self.K0
        out = [0] * K
        out[0] = mu[0] % mod
        for j in range(1, K):
            out[j] = sum(ci * mu[i] for i, ci in sp_pows[j - 1]) % mod
        return out

    def _get_L_pows(self, gamma: Mat2) -> list[list[tuple[int, int]]]:
        """Precompute sparse L_j(z) = (log_p(a + c*z))^j / j! for j = 0..R (L_0 = 1, and L_j in p*A(Z_p) for j >= 1; Z_p-integral for p >= 3)."""
        if gamma in self._L_pows_cache:
            return self._L_pows_cache[gamma]
        (a, _b), (c, _d) = gamma
        p = self.p
        mod = self.mod
        K = self.K0
        _check(a % p != 0 and c % p == 0, f"Matrix {gamma} not in Sigma_0({p})")
        L = [0] * K
        L[0] = log_p_unit_scalar(a, p, self.work_exp) % mod
        if c != 0:
            inva = pow(a, -1, mod)
            r_step = (-c * inva) % mod
            r_pow = 1
            for m in range(1, K):
                r_pow = (r_pow * r_step) % mod
                vm = padic_val(m, p)
                _check(r_pow % (p ** vm) == 0, f"log_p series non-integral at m={m}")
                L[m] = (-(r_pow // (p ** vm)) * pow(m // (p ** vm), -1, mod)) % mod
        pows_dense: list[list[int]] = [[1] + [0] * (K - 1), L]
        cur = L
        fact = 1
        for r in range(2, self.R + 1):
            nxt = [0] * K
            for i, ai in enumerate(cur):
                if ai:
                    for j in range(K - i):
                        nxt[i + j] = (nxt[i + j] + ai * L[j]) % mod
            cur = nxt
            fact *= r
            vf = padic_val(fact, p)
            inv_fu = pow(fact // (p ** vf), -1, mod)
            scaled = []
            for x in cur:
                _check(x % (p ** vf) == 0, f"exp_p(eps*L) non-integral at p={p}, r={r}")
                scaled.append(((x // (p ** vf)) * inv_fu) % mod)
            pows_dense.append(scaled)
        pows_sparse = [[(k, v) for k, v in enumerate(poly) if v] for poly in pows_dense]
        self._L_pows_cache[gamma] = pows_sparse
        return pows_sparse

    def act_twisted(self, mu: list[int], poly_sp: list[tuple[int, int]], gamma: Mat2) -> list[int]:
        """Compute mu(poly(z) * (f o s_gamma)) using sparse poly representation."""
        if not poly_sp:
            return [0] * self.K0
        mod = self.mod
        K = self.K0
        mu_p = [0] * K
        for k, pk in poly_sp:
            for m in range(K - k):
                mu_p[m] += pk * mu[m + k]
        for m in range(K):
            mu_p[m] %= mod
        return self.act0(mu_p, gamma)

    def act_jet(self, jet: list[list[int]], gamma: Mat2, order: int) -> list[list[int]]:
        """Exact right action of gamma in Sigma_0(p) on an order-r weight-deformed jet (mu_0, ..., mu_order).
        Uses linearity of act0 to combine jet[r] + sum_{j=1}^r (L_j * jet[r-j]) before a SINGLE act0 call."""
        Lp = self._get_L_pows(gamma)
        mod = self.mod
        K = self.K0
        out: list[list[int]] = []
        for r in range(order + 1):
            mu_tot = jet[r][:]
            has_nonzero = any(mu_tot)
            for j in range(1, r + 1):
                poly_sp = Lp[j]
                if poly_sp:
                    src = jet[r - j]
                    if any(src):
                        has_nonzero = True
                        for k, pk in poly_sp:
                            for m in range(K - k):
                                mu_tot[m] += pk * src[m + k]
            if not has_nonzero:
                out.append([0] * K)
            else:
                out.append(self.act0([x % mod for x in mu_tot], gamma))
        return out

    def eval_gamma_0(self, k0: dict[str, list[int]], G: Mat2) -> list[int]:
        """Fast weight-2 (order 0) evaluation of a single-order cocycle k0 on G."""
        mod = self.mod
        word = self.factor_cached(G)
        if not word:
            return [0] * self.K0
        acc: list[int] | None = None
        for tok in word:
            g = self.gen_mat[tok]
            if tok.endswith("i") and tok[:-1] in k0:
                v = self.act0(k0[tok[:-1]], g)
                v = [(-x) % mod for x in v]
            else:
                v = k0[tok]
            if acc is None:
                acc = v[:]
            else:
                a = self.act0(acc, g)
                acc = [(x + y) % mod for x, y in zip(a, v)]
        if acc is None:
            raise ValueError("Nonempty Farey word produced empty weight-2 accumulator")
        return acc

    def apply_hecke_0(self, k0: dict[str, list[int]], nm: str, ell: int) -> list[int]:
        """Fast weight-2 (order 0) Hecke operator U_ell / T_ell on a single-order cocycle."""
        tbl = self.get_hecke_table(ell)
        mod = self.mod
        tot = [0] * self.K0
        for gam_a, hb in tbl[nm]:
            v = self.eval_gamma_0(k0, gam_a)
            av = self.act0(v, hb)
            tot = [(x + y) % mod for x, y in zip(tot, av)]
        return tot

    def compute_B_order(
        self, kappas_prev: list[dict[str, list[int]]], order: int
    ) -> dict[str, list[int]]:
        """Compute the exact lower-order inhomogeneous U_p source term
        B_order = U_p(k_0, ..., k_{order-1}, 0)_order ONCE per order."""
        zero_top = {nm: [0] * self.K0 for nm in self.gen_names}
        k_with_zero = kappas_prev + [zero_top]
        return {nm: self.apply_hecke_jet(k_with_zero, nm, order, self.p)[order] for nm in self.gen_names}

    def solve_order_from_B(
        self,
        kappas_prev: list[dict[str, list[int]]],
        B_order: dict[str, list[int]],
        seed_order: dict[str, list[int]],
        alphas_sub: list[int],
        order: int,
    ) -> dict[str, list[int]]:
        """Fast exact fixed-point solver for k_order given precomputed B_order:
            k_order == U_p^{(0)}(k_order) + B_order - sum_{j=1}^order alphas_sub[j] * k_{order-j} mod Fil^{K_order}.
        Iterates ONLY the fast weight-2 operator U_p^{(0)} (zero weight-twist recomputation per iter)."""
        mod = self.mod
        const_shift: dict[str, list[int]] = {}
        for nm in self.gen_names:
            cs = B_order[nm][:]
            for j in range(1, order + 1):
                aj = alphas_sub[j]
                if aj:
                    kj = kappas_prev[order - j][nm]
                    cs = [(cs[m] - aj * kj[m]) % mod for m in range(self.K0)]
            const_shift[nm] = cs
        cur = {nm: seed_order[nm][:] for nm in self.gen_names}
        depth = self.Ks[order]
        for _ in range(depth + 15):
            nxt: dict[str, list[int]] = {}
            conv = True
            for nm in self.gen_names:
                u0 = self.apply_hecke_0(cur, nm, self.p)
                upd = [(u0[m] + const_shift[nm][m]) % mod for m in range(self.K0)]
                nxt[nm] = upd
                if not self.equal_mod_fil(upd, cur[nm], depth):
                    conv = False
            cur = nxt
            if conv:
                return cur
        raise ValueError(f"Order-{order} U_{self.p} lift did not converge at level={self.level}")

    def solve_order_up_fixed(
        self,
        kappas_prev: list[dict[str, list[int]]],
        seed_order: dict[str, list[int]],
        alphas_sub: list[int],
        order: int,
    ) -> tuple[dict[str, list[int]], dict[str, list[int]]]:
        B_order = self.compute_B_order(kappas_prev, order)
        return self.solve_order_from_B(kappas_prev, B_order, seed_order, alphas_sub, order), B_order

    def eval_jet_gamma(self, kappas: list[dict[str, list[int]]], G: Mat2, order: int) -> list[list[int]]:
        mod = self.mod
        K = self.K0
        word = self.factor_cached(G)
        if not word:
            return [[0] * K for _ in range(order + 1)]
        acc: list[list[int]] | None = None
        for tok in word:
            g = self.gen_mat[tok]
            if tok.endswith("i") and tok[:-1] in kappas[0]:
                base = tok[:-1]
                vj = self.act_jet([kappas[r][base] for r in range(order + 1)], g, order)
                vj = [[(-x) % mod for x in comp] for comp in vj]
            else:
                vj = [kappas[r][tok] for r in range(order + 1)]
            if acc is None:
                acc = [comp[:] for comp in vj]
            else:
                aj = self.act_jet(acc, g, order)
                acc = [[(x + y) % mod for x, y in zip(aj[r], vj[r])] for r in range(order + 1)]
        if acc is None:
            raise ValueError("Nonempty Farey word produced empty jet accumulator")
        return acc

    def apply_hecke_jet(
        self, kappas: list[dict[str, list[int]]], nm: str, order: int, ell: int
    ) -> list[list[int]]:
        tbl = self.get_hecke_table(ell)
        mod = self.mod
        K = self.K0
        tot = [[0] * K for _ in range(order + 1)]
        for gam_a, hb in tbl[nm]:
            vj = self.eval_jet_gamma(kappas, gam_a, order)
            av = self.act_jet(vj, hb, order)
            for r in range(order + 1):
                tot[r] = [(x + y) % mod for x, y in zip(tot[r], av[r])]
        return tot

    def equal_mod_fil(self, x: list[int], y: list[int], depth: int) -> bool:
        p = self.p
        return all((x[j] - y[j]) % (p ** (depth - j)) == 0 for j in range(depth))

    def sum_zero_mod_fil(self, x: list[int], y: list[int], depth: int) -> bool:
        p = self.p
        return all((x[j] + y[j]) % (p ** (depth - j)) == 0 for j in range(depth))

    def ordinary_projector_hom(self, vec: list[int], mod_out: int) -> list[int]:
        """Exact ordinary projector e_1 on Hom(Gamma, Z/mod_out) onto ker(U_p - I):
          - Gamma_0(11): U_11 = I_3 => e_1 = I_3
          - Gamma_0(2p) (p in {3,5,7}): (U_p - I)(U_p - pI) = 0 => e_1 = (p - 1)^{-1}(pI - U_p)."""
        if self.level == 11:
            return [x % mod_out for x in vec]
        p = self.p
        inv_pm1 = pow(p - 1, -1, mod_out)
        U = self.Up_mat
        return [
            ((p * vec[i] - sum(U[i][j] * vec[j] for j in range(self.dim))) * inv_pm1) % mod_out
            for i in range(self.dim)
        ]

    def lift_weight2_base(self, phi_vec: list[int], max_iters: int = 80) -> dict[str, list[int]]:
        """Lift a U_p-fixed weight-2 homomorphism phi_vec (on inf_gens) to D(Z_p)/Fil^{K_0}."""
        _check(len(phi_vec) == self.dim, f"Expected length {self.dim}, got {len(phi_vec)}")
        k0: dict[str, list[int]] = {}
        for i, nm in enumerate(self.inf_gens):
            k0[nm] = [phi_vec[i] % self.mod] + [0] * (self.K0 - 1)
        for enm in self.elliptic_names:
            k0[enm] = [0] * self.K0
        for it in range(1, max_iters + 1):
            new0: dict[str, list[int]] = {}
            conv = True
            for nm in self.gen_names:
                n0 = self.apply_hecke_0(k0, nm, self.p)
                new0[nm] = n0
                if not self.equal_mod_fil(n0, k0[nm], self.K0):
                    conv = False
            k0 = new0
            if conv:
                # Verify elliptic order-2 relations mod Fil^{K_0}
                for enm in self.elliptic_names:
                    chk = self.act0(k0[enm], self.gen_mat[enm])
                    _check(self.sum_zero_mod_fil(k0[enm], chk, self.K0), f"Weight-2 elliptic check failed on {enm}")
                return k0
        raise ValueError(f"Weight-2 U_{self.p} lift did not converge in {max_iters} iters")

    def build_elliptic_seed_at_order(
        self, kappas_prev: list[dict[str, list[int]]], order: int
    ) -> dict[str, list[int]]:
        """Exact all-orders order-2 elliptic seed lift (Theorem 2.2(3)):
        For E^2 = 1 (E_0, E_5 in Gamma_0(10)), sets kappa_order(G) = 0 on inf_gens and
        kappa_order(E) = -(1/2) * sum_{j=1}^order (kappa_{order-j}(E) |_{eps^j} E),
        which automatically solves (kappa |_{eps} E + kappa)_order = 0 mod Fil^{K_order}."""
        kr = {nm: [0] * self.K0 for nm in self.gen_names}
        inv2 = pow(2, -1, self.mod)
        for enm in self.elliptic_names:
            E = self.gen_mat[enm]
            Lp = self._get_L_pows(E)
            eta = [0] * self.K0
            for j in range(1, order + 1):
                tw = self.act_twisted(kappas_prev[order - j][enm], Lp[j], E)
                eta = [(x + y) % self.mod for x, y in zip(eta, tw)]
            kr[enm] = [(-inv2 * x) % self.mod for x in eta]
            # Verify exact order-r elliptic relation mod Fil^{K_order}!
            full_jet = [kappas_prev[r][enm] for r in range(order)] + [kr[enm]]
            chk = self.act_jet(full_jet, E, order)[order]
            _check(
                self.sum_zero_mod_fil(kr[enm], chk, self.Ks[order]),
                f"Order-{order} elliptic seed failed on {enm} mod Fil^{self.Ks[order]}",
            )
        return kr

    def apply_iota_jet(
        self, kappas: list[dict[str, list[int]]], order: int
    ) -> list[dict[str, list[int]]]:
        """Apply the exact all-orders parity involution (iota_eps kappa)(g) = kappa(J g J) |_{eps} J,
        where J = diag(-1, 1) acts on moments by (mu | J)_m = (-1)^m mu_m (since <-1> = 1)."""
        J: Mat2 = ((-1, 0), (0, 1))
        mod = self.mod
        out: list[dict[str, list[int]]] = [{} for _ in range(order + 1)]
        for nm in self.gen_names:
            JgJ = mat_mul(mat_mul(J, self.gen_mat[nm]), J)
            vj = self.eval_jet_gamma(kappas, JgJ, order)
            for r in range(order + 1):
                out[r][nm] = [((-x) % mod if m % 2 == 1 else x % mod) for m, x in enumerate(vj[r])]
        return out

    def project_parity_jet(
        self, kappas: list[dict[str, list[int]]], order: int, sign: int
    ) -> list[dict[str, list[int]]]:
        """Apply the exact orthogonal parity idempotent (1 + sign * iota_eps) / 2 (sign in {-1, +1})
        to a complete order-`order` jet cocycle."""
        _check(sign in (-1, 1), f"Invalid parity sign {sign}")
        mod = self.mod
        inv2 = pow(2, -1, mod)
        ik = self.apply_iota_jet(kappas, order)
        out: list[dict[str, list[int]]] = [{} for _ in range(order + 1)]
        for r in range(order + 1):
            for nm in self.gen_names:
                out[r][nm] = [
                    ((kappas[r][nm][m] + sign * ik[r][nm][m]) * inv2) % mod for m in range(self.K0)
                ]
        return out

    def project_Up_fixed_jet(
        self, jet_cocycle: list[dict[str, list[int]]], order: int, max_iters: int = 80
    ) -> list[dict[str, list[int]]]:
        """Iterate the coupled jet operator U_p on a cocycle jet whose cohomology class is U_p-fixed
        (alpha_p(eps) == 1, e.g. Eisenstein families on Gamma_0(11)), converging to its canonical
        coboundary-free U_p-fixed representative by annihilating d_eps(nu_eps) via V^n -> 0.

        NOTE: This is NOT the general factorial-power ordinary projector e_ord = lim U_p^{n!}; on
        non-fixed ordinary classes (A_p'(2) = alpha_p'(0) != 0) simple powers U_p^n diverge and raise ValueError.
        """
        cur = [{nm: jet_cocycle[r][nm][:] for nm in self.gen_names} for r in range(order + 1)]
        for _ in range(1, max_iters + 1):
            nxt = [{nm: [0] * self.K0 for nm in self.gen_names} for _ in range(order + 1)]
            conv = True
            for nm in self.gen_names:
                u = self.apply_hecke_jet(cur, nm, order, self.p)
                for r in range(order + 1):
                    nxt[r][nm] = u[r]
                    if not self.equal_mod_fil(u[r], cur[r][nm], self.Ks[r]):
                        conv = False
            cur = nxt
            if conv:
                return cur
        raise ValueError(
            f"U_{self.p}-fixed jet projection did not converge in {max_iters} iters for level={self.level} "
            "(simple powers U_p^n converge only on U_p-fixed classes with alpha_p(eps) == 1)"
        )

    def verify_jet_relations_staircase(
        self,
        kappas: list[dict[str, list[int]]],
        alphas: list[int],
        ell_eigens: list[tuple[int, list[int]]] | None = None,
        project_hecke_coboundary: bool = False,
        parity_sign: int | None = None,
        verify_Ap_integrality: bool = False,
    ) -> dict[str, Any]:
        """Verify ALL components r = 0..R simultaneously at their exact staircase depths Fil^{K_r}:
          1. U_p eigenvalue law: U_p(kappas)_r == sum_{j=0}^r alphas[j] * kappas[r-j] mod Fil^{K_r}
          2. Elliptic order-2 relations mod Fil^{K_r}
          3. Non-generator right 1-cocycle law mod Fil^{K_r}
          4. Optional secondary Hecke operator U_ell / T_ell eigenvalue laws mod Fil^{K_r}
          5. Optional full deformed parity eigenrelation iota_eps(kappas) == parity_sign * kappas mod Fil^{K_r}
          6. Optional divided-power A_p-integrality v_p(kappa_r(g)_m) >= min(K_r - m, r - v_p(r!))."""
        R = len(kappas) - 1
        _check(R == self.R and len(alphas) == R + 1, "Jet/eigenvalue length mismatch")
        mod = self.mod

        # 1. U_p eigenvalue law across all generators and all orders r = 0..R mod Fil^{K_r}
        for nm in self.gen_names:
            up_j = self.apply_hecke_jet(kappas, nm, R, self.p)
            for r in range(R + 1):
                rhs = [0] * self.K0
                for j in range(r + 1):
                    aj = alphas[j]
                    kj = kappas[r - j][nm]
                    for m in range(self.Ks[r]):
                        rhs[m] = (rhs[m] + aj * kj[m]) % mod
                _check(
                    self.equal_mod_fil(up_j[r], rhs, self.Ks[r]),
                    f"Staircase U_{self.p} eigenrelation failed at level={self.level}, nm={nm}, r={r} mod Fil^{self.Ks[r]}",
                )

        # 2. Elliptic order-2 relations mod Fil^{K_r}
        for enm in self.elliptic_names:
            E = self.gen_mat[enm]
            chk = self.act_jet([kappas[r][enm] for r in range(R + 1)], E, R)
            for r in range(R + 1):
                _check(
                    self.sum_zero_mod_fil(kappas[r][enm], chk[r], self.Ks[r]),
                    f"Staircase elliptic relation failed on {enm}, r={r} mod Fil^{self.Ks[r]}",
                )

        # 3. Non-generator right 1-cocycle spot checks mod Fil^{K_r}
        G1, G2, T = self.gen_mat["G1"], self.gen_mat["G2"], self.gen_mat["T"]
        test_pairs = [
            (mat_mul(G1, G2), mat_mul(T, G1)),
            (mat_mul(G2, T), mat_mul(mat_inv(G1), G2)),
        ]
        for g1, g2 in test_pairs:
            lhs = self.eval_jet_gamma(kappas, mat_mul(g1, g2), R)
            v1 = self.eval_jet_gamma(kappas, g1, R)
            v2 = self.eval_jet_gamma(kappas, g2, R)
            av1 = self.act_jet(v1, g2, R)
            for r in range(R + 1):
                rhs = [(av1[r][m] + v2[r][m]) % mod for m in range(self.K0)]
                _check(
                    self.equal_mod_fil(lhs[r], rhs, self.Ks[r]),
                    f"Staircase right 1-cocycle failed at level={self.level}, r={r} mod Fil^{self.Ks[r]}",
                )

        # 4. Optional secondary Hecke operators U_ell / T_ell eigenvalue check mod Fil^{K_r}
        hecke_ok = False
        if ell_eigens:
            for ell, eig_series in ell_eigens:
                _check(len(eig_series) == R + 1, "Secondary Hecke series length mismatch")
                if project_hecke_coboundary:
                    raw_h = [{nm: [0] * self.K0 for nm in self.gen_names} for _ in range(R + 1)]
                    for nm in self.gen_names:
                        hj = self.apply_hecke_jet(kappas, nm, R, ell)
                        for r in range(R + 1):
                            raw_h[r][nm] = hj[r]
                    ord_h = self.project_Up_fixed_jet(raw_h, R)
                    for nm in self.gen_names:
                        for r in range(R + 1):
                            rhs = [0] * self.K0
                            for j in range(r + 1):
                                bj = eig_series[j]
                                kj = kappas[r - j][nm]
                                for m in range(self.Ks[r]):
                                    rhs[m] = (rhs[m] + bj * kj[m]) % mod
                            _check(
                                self.equal_mod_fil(ord_h[r][nm], rhs, self.Ks[r]),
                                f"Staircase U_{self.p}-fixed(T_{ell}) eigenrelation failed at nm={nm}, r={r} mod Fil^{self.Ks[r]}",
                            )
                else:
                    for nm in self.gen_names:
                        hj = self.apply_hecke_jet(kappas, nm, R, ell)
                        for r in range(R + 1):
                            rhs = [0] * self.K0
                            for j in range(r + 1):
                                bj = eig_series[j]
                                kj = kappas[r - j][nm]
                                for m in range(self.Ks[r]):
                                    rhs[m] = (rhs[m] + bj * kj[m]) % mod
                            _check(
                                self.equal_mod_fil(hj[r], rhs, self.Ks[r]),
                                f"Staircase Hecke ell={ell} eigenrelation failed at nm={nm}, r={r} mod Fil^{self.Ks[r]}",
                            )
            hecke_ok = True

        # 5. Optional full deformed parity eigenrelation iota_eps(kappas) == parity_sign * kappas mod Fil^{K_r}
        parity_ok = False
        if parity_sign is not None:
            _check(parity_sign in (-1, 1), f"Invalid parity_sign {parity_sign}")
            ik = self.apply_iota_jet(kappas, R)
            for r in range(R + 1):
                for nm in self.gen_names:
                    expected = [(parity_sign * x) % mod for x in kappas[r][nm]]
                    _check(
                        self.equal_mod_fil(ik[r][nm], expected, self.Ks[r]),
                        f"Staircase deformed parity (sign={parity_sign}) failed at level={self.level}, nm={nm}, r={r}",
                    )
            parity_ok = True

        # 6. Optional divided-power A_p-integrality check across all orders and staircase moments
        ap_ok = False
        if verify_Ap_integrality:
            for r in range(1, R + 1):
                wr = r - _vp_factorial(r, self.p)
                Kr = self.Ks[r]
                for nm in self.gen_names:
                    for m in range(Kr):
                        req = min(Kr - m, wr)
                        if req > 0:
                            _check(
                                kappas[r][nm][m] % (self.p ** req) == 0,
                                f"A_p-integrality failed at level={self.level}, nm={nm}, r={r}, m={m}: need p^{req}",
                            )
            ap_ok = True

        return {
            "staircase_depths": list(self.Ks),
            "Up_eigenrelation_all_orders_verified": True,
            "elliptic_all_orders_verified": True,
            "right_cocycle_all_orders_verified": True,
            "secondary_hecke_all_orders_verified": hecke_ok,
            "deformed_parity_all_orders_verified": parity_ok,
            "Ap_integrality_all_moments_verified": ap_ok,
        }


# =============================================================================
# 4. Act I & Act II Certifications: Eisenstein Families & Second-Order Coupling
# =============================================================================

def certify_eisenstein_all_orders_and_coupling(
    R_eis: int = 8, target_KR_eis: int = 10
) -> dict[str, Any]:
    """Certify:
      1. Pure Eisenstein Hida families through order R_eis (>= 2) on Gamma_0(6) (p=3), Gamma_0(10) (p=5,
         with exact all-orders elliptic seeds on E_0, E_5), Gamma_0(14) (p=7), and Gamma_0(11) (p=11):
         - U_p = 1 (all obstructions obs_1..obs_R vanish identically)
         - U_2 = 2^{1+eps} = sum_r (2 * (log_p 2)^r / r!) eps^r (p=3,5,7), specializing at k=p+1 to 2^p!
         - On Gamma_0(11): U_11 = 1, T_2 = 1+2^{1+eps}, T_3 = 1+3^{1+eps} (specializing at k=12 to 2049, 177148!)
      2. Exact Second-Order Eisenstein-Cuspidal Coupling Law on Gamma_0(14) (p=7):
         - With U_2(eps) = A_0 + eps A_1 + ..., D_1 = rho_0((A_0 - 2) k_1 + A_1 k_0 - 2 log_7(2) k_0),
           the unprojected zero-seed lift k_1 has nonzero obs_2 matching +(1/6) L_7(E_14a1) D_1 mod 7^{K_2},
           with essential deformation source rho_0(A_1 k_0) == [0, 42, 28, 14, 0] mod 49!
         - Subtracting the exact cuspidal E_14a1 component annihilates obs_2..obs_R identically!
    """
    _check(R_eis >= 2, f"certify_eisenstein_all_orders_and_coupling requires R_eis >= 2, got {R_eis}")
    out: dict[str, Any] = {}

    # --- Gamma_0(6) (p=3), Gamma_0(10) (p=5), Gamma_0(14) (p=7) ---
    for level, p in ((6, 3), (10, 5), (14, 7)):
        eng = AllOrdersWeightDeformedCocycle(level, p, R=R_eis, target_KR=target_KR_eis)
        phi_vec = [phi_dd_ell2(p, eng.gen_mat[nm]) for nm in eng.inf_gens]
        k0 = eng.lift_weight2_base(phi_vec)
        kappas = [k0]
        alphas = [1] + [0] * R_eis

        # Exact theoretical U_2 eigenvalue series 2^{1+eps} = 2 * sum_r ((log_p 2)^r / r!) eps^r
        mod_w = eng.mod
        log2 = log_p_unit_scalar(2, p, eng.work_exp) % mod_w
        u2_exact_series = [2 % mod_w]
        lp_pow = 1
        fact = 1
        for r in range(1, R_eis + 1):
            lp_pow = (lp_pow * log2) % mod_w
            fact *= r
            vf = padic_val(fact, p)
            _check(lp_pow % (p ** vf) == 0, "log_p(2)^r / r! not integral")
            c_r = (2 * (lp_pow // (p ** vf)) * pow(fact // (p ** vf), -1, mod_w)) % mod_w
            u2_exact_series.append(c_r)

        # For p = 7, pre-lift the two cuspidal basis vectors CuspM, CuspP to project out E_14a1 at each order
        # AND explicitly certify the Second-Order Eisenstein-Cuspidal Coupling Law at order 2!
        coupling_cert: dict[str, Any] | None = None
        if p == 7:
            _check(
                eng.Ks[2] >= 3,
                f"Second-order coupling nonvanishing check at p=7 requires K_2 >= 3 "
                f"(got K_2={eng.Ks[2]} for R_eis={R_eis}, target_KR_eis={target_KR_eis})",
            )
            k0_cuspM = eng.lift_weight2_base([0, 1, 2, 2, 1])
            k0_cuspP = eng.lift_weight2_base([0, -1, 0, 0, 1])
            # Basis of U_2 = -1 inside ker(U_7 - I): CuspM = [0,1,2,2,1], CuspP = [0,-1,0,0,1]
            # Given any vector v in span(CuspM, CuspP): v[1] = cM - cP, v[4] = cM + cP => cM = (v[1]+v[4])/2, cP = (v[4]-v[1])/2!

        obs_vanished_orders: list[int] = []
        for order in range(1, R_eis + 1):
            kr = eng.build_elliptic_seed_at_order(kappas, order)
            B_order = eng.compute_B_order(kappas, order)
            mod_r = p ** eng.Ks[order]
            rho_b = [
                (eng.apply_hecke_0(kr, nm, p)[0] + B_order[nm][0] - kr[nm][0]) % mod_r
                for nm in eng.inf_gens
            ]
            obs = eng.ordinary_projector_hom(rho_b, mod_r)
            _check(all(x == 0 for x in obs), f"Eisenstein obs_{order} nonzero at p={p}: {obs}")
            obs_vanished_orders.append(order)

            k_lifted = eng.solve_order_from_B(kappas, B_order, kr, [0] * (order + 1), order)
            kappas.append(k_lifted)

            # At p = 7, project out the cuspidal E_14a1 contamination from kappas[order] (which lives in U_2 = -1)!
            if p == 7:
                # Compute res = ((U_2 - 2) k_order - sum_{j=1}^order u2_exact[j] k_{order-j})[0]
                res_vec = []
                for nm in eng.inf_gens:
                    u2_o = eng.apply_hecke_jet(kappas, nm, order, 2)[order][0]
                    sub2 = sum(u2_exact_series[j] * kappas[order - j][nm][0] for j in range(1, order + 1))
                    res_vec.append((u2_o - 2 * kappas[order][nm][0] - sub2) % mod_r)

                # At order == 1, BEFORE subtracting the cuspidal component, test the unprojected order-2 obstruction!
                if order == 1:
                    zero_k = {nm: [0] * eng.K0 for nm in eng.gen_names}
                    rho_A1_k0 = [eng.apply_hecke_jet([kappas[0], zero_k], nm, 1, 2)[1][0] for nm in eng.inf_gens]
                    k_tmp = kappas + [zero_k]
                    mod_2 = p ** eng.Ks[2]
                    rho_b2 = [eng.apply_hecke_jet(k_tmp, nm, 2, 7)[2][0] % mod_2 for nm in eng.inf_gens]
                    obs2_unproj = eng.ordinary_projector_hom(rho_b2, mod_2)
                    _check(any(x != 0 for x in obs2_unproj), "Expected nonzero unprojected obs_2 at p=7!")
                    tate14 = TateCurve(1, 0, 1, 4, -6, 7, eng.Ks[2] + 4)
                    L7 = tate14.L_inv % mod_2
                    inv6 = pow(6, -1, mod_2)
                    pred_obs2 = [(inv6 * L7 * (res_vec[i] % mod_2)) % mod_2 for i in range(eng.dim)]
                    _check(
                        obs2_unproj == pred_obs2,
                        f"Second-order Eisenstein-cuspidal coupling mismatch: {obs2_unproj} vs {pred_obs2}",
                    )
                    sample_prec = min(eng.Ks[2], 10)
                    coupling_cert = {
                        "mod_precision": eng.Ks[2],
                        "v7_L7_E14a1": padic_val(L7, 7),
                        "v7_obs2_unprojected": min(padic_val(x, 7) for x in obs2_unproj if x != 0),
                        "rho_A1_k0_mod_49": [x % 49 for x in rho_A1_k0],
                        "obs2_sample_prec": sample_prec,
                        "obs2_unprojected_mod_sample": [x % (7 ** sample_prec) for x in obs2_unproj],
                        "exact_coupling_formula_verified_mod_7pK2": True,
                        "cuspidal_projection_kills_obs2_identically": True,
                    }

                # Since (U_2 - 2) acts as -3 on span(CuspM, CuspP), c_cusp = -res_vec / 3!
                inv_neg3 = pow(-3, -1, mod_r)
                cusp_part = [(x * inv_neg3) % mod_r for x in res_vec]
                inv2 = pow(2, -1, mod_r)
                cM = ((cusp_part[1] + cusp_part[4]) * inv2) % mod_r
                cP = ((cusp_part[4] - cusp_part[1]) * inv2) % mod_r
                # Verify cusp_part == cM * [0,1,2,2,1] + cP * [0,-1,0,0,1] on all 5 coordinates!
                for i, (m_c, p_c) in enumerate(zip((0, 1, 2, 2, 1), (0, -1, 0, 0, 1))):
                    _check(
                        (cM * m_c + cP * p_c - cusp_part[i]) % mod_r == 0,
                        f"Non-cuspidal leak in p=7 U_2 residual at order {order}, i={i}",
                    )
                for nm in eng.gen_names:
                    kappas[order][nm] = [
                        (kappas[order][nm][m] - cM * k0_cuspM[nm][m] - cP * k0_cuspP[nm][m]) % mod_w
                        for m in range(eng.K0)
                    ]

        # Full staircase verification of BOTH U_p = 1 AND U_2 = 2^{1+eps} across ALL orders 0..R_eis!
        rel = eng.verify_jet_relations_staircase(kappas, alphas, ell_eigens=[(2, u2_exact_series)])

        # Verify weight k = p + 1 (eps = p - 1) specialization of U_2(2 + eps) == 2^p mod p^{prec_spec}!
        # Uses exact global minimum prec_tail(p, R_eis) = min_{r >= R_eis + 1} (r - v_p(r!))
        prec_spec = min(target_KR_eis, tail_precision_bound(p, R_eis))
        mod_spec = p ** prec_spec
        u2_spec = sum(u2_exact_series[r] * pow(p - 1, r, mod_spec) for r in range(R_eis + 1)) % mod_spec
        _check(u2_spec == pow(2, p, mod_spec), f"Eisenstein U_2(k={p+1}) != 2^{p} mod {p}^{prec_spec}")

        entry: dict[str, Any] = {
            "level": level,
            "p": p,
            "R": R_eis,
            "staircase_depths": eng.Ks,
            "obs_vanished_orders": obs_vanished_orders,
            "relations": rel,
            "classical_spec_weight": p + 1,
            "classical_spec_prec": prec_spec,
            "U2_at_weight_p_plus_1": pow(2, p),
            "U2_spec_verified": True,
        }
        if coupling_cert is not None:
            entry["second_order_eisenstein_cuspidal_coupling"] = coupling_cert
        out[f"Gamma0_{level}_p{p}"] = entry

    # --- Gamma_0(11) (p=11) Pure Eisenstein Hida family (orders 0..6) ---
    R11_e = 6
    eng11 = AllOrdersWeightDeformedCocycle(11, 11, R=R11_e, target_KR=10)
    k0_e11 = eng11.lift_weight2_base([5, 1, 1])
    k0_m11 = eng11.lift_weight2_base([0, 1, 1])
    k0_p11 = eng11.lift_weight2_base([0, -1, 1])
    kappas11 = [k0_e11]
    alphas11 = [1] + [0] * R11_e
    mod_w11 = eng11.mod

    def build_1_plus_ell_pow(ell: int) -> list[int]:
        lg = log_p_unit_scalar(ell, 11, eng11.work_exp) % mod_w11
        ser = [(1 + ell) % mod_w11]
        lp = 1
        ft = 1
        for r in range(1, R11_e + 1):
            lp = (lp * lg) % mod_w11
            ft *= r
            vf = padic_val(ft, 11)
            ser.append((ell * (lp // (11 ** vf)) * pow(ft // (11 ** vf), -1, mod_w11)) % mod_w11)
        return ser

    t2_eis11 = build_1_plus_ell_pow(2)
    t3_eis11 = build_1_plus_ell_pow(3)
    for order in range(1, R11_e + 1):
        kr = {nm: [0] * eng11.K0 for nm in eng11.gen_names}
        B_order = eng11.compute_B_order(kappas11, order)
        mod_r = 11 ** eng11.Ks[order]
        obs = [B_order[nm][0] % mod_r for nm in eng11.inf_gens]
        _check(all(x == 0 for x in obs), f"Gamma_0(11) Eisenstein obs_{order} != 0: {obs}")
        k_lifted = eng11.solve_order_from_B(kappas11, B_order, kr, [0] * (order + 1), order)
        kappas11.append(k_lifted)

        # Project out cuspidal E_11a1 component using U_11-fixed projection of T_2 (kills non-parabolic
        # coboundary d_eps(nu_eps) arising from kappa_Eis(T)[0] = 5 != 0): (T_2 - 3) acts as -5 on span(CuspM, CuspP)!
        t2_raw = [{nm: [0] * eng11.K0 for nm in eng11.gen_names} for _ in range(order + 1)]
        for nm in eng11.gen_names:
            v2 = eng11.apply_hecke_jet(kappas11, nm, order, 2)
            for r in range(order + 1):
                t2_raw[r][nm] = v2[r]
        t2_ord = eng11.project_Up_fixed_jet(t2_raw, order)
        res2 = []
        for nm in eng11.inf_gens:
            sub2 = sum(t2_eis11[j] * kappas11[order - j][nm][0] for j in range(1, order + 1))
            res2.append((t2_ord[order][nm][0] - 3 * kappas11[order][nm][0] - sub2) % mod_r)
        _check(res2[0] == 0, f"Gamma_0(11) Eis T_2 leak at order {order}: {res2}")
        inv_neg5 = pow(-5, -1, mod_r)
        inv2 = pow(2, -1, mod_r)
        cm = (((res2[1] + res2[2]) * inv2) * inv_neg5) % mod_r
        cp = (((res2[2] - res2[1]) * inv2) * inv_neg5) % mod_r
        for nm in eng11.gen_names:
            kappas11[order][nm] = [
                (kappas11[order][nm][m] - cm * k0_m11[nm][m] - cp * k0_p11[nm][m]) % mod_w11
                for m in range(eng11.K0)
            ]

    rel11_t2_t3 = eng11.verify_jet_relations_staircase(
        kappas11, alphas11, ell_eigens=[(2, t2_eis11), (3, t3_eis11)], project_hecke_coboundary=True
    )
    prec_s11 = min(eng11.Ks[R11_e], tail_precision_bound(11, R11_e))
    mod_s11 = 11 ** prec_s11
    t2_k12 = sum(t2_eis11[r] * pow(10, r, mod_s11) for r in range(R11_e + 1)) % mod_s11
    t3_k12 = sum(t3_eis11[r] * pow(10, r, mod_s11) for r in range(R11_e + 1)) % mod_s11
    _check(t2_k12 == (1 + 2 ** 11) % mod_s11 and t3_k12 == (1 + 3 ** 11) % mod_s11, "Eis11 k=12 mismatch")
    out["Gamma0_11_p11"] = {
        "level": 11,
        "p": 11,
        "R": R11_e,
        "staircase_depths": eng11.Ks,
        "obs_vanished_orders": list(range(1, R11_e + 1)),
        "relations_T2_T3": rel11_t2_t3,
        "classical_spec_weight": 12,
        "classical_spec_prec": prec_s11,
        "T2_at_weight_12": 1 + 2 ** 11,
        "T3_at_weight_12": 1 + 3 ** 11,
        "T2_T3_spec_verified": True,
    }
    return out


# =============================================================================
# 5. Act II & III: E_14a1 (p=7) and E_11a1 (p=11) Hida Families + Delta Periods
# =============================================================================

def certify_E14a1_hida_family(
    classical: dict[str, Any], R: int = 11, target_KR: int = 12
) -> dict[str, Any]:
    """Certify the full order-R cuspidal Hida family through E_14a1 on Gamma_0(14) (p=7) on BOTH
    Phi_{E_14a1}^- and Phi_{E_14a1}^+:
      - Order 1: A_7'(2) = alpha_7'(0) = -(1/2) L_7(E_14a1) exact mod 7^{K_1}
      - Parity independence: Phi^- and Phi^+ give identical alpha_7, a_2, a_3 Taylor coeffs at every
        native staircase depth mod 7^{K_r} (r = 0..R, in particular mod 7^{K_R} and mod 7^{prec_spec})
      - Weight k = 8  (eps = 6):  exact match to f_{2,8} = eta(tau)^8 eta(2*tau)^8 (a_2=-8, a_3=12, alpha_7 unit root)
      - Weight k = 14 (eps = 12): exact match to f_{2,14}^- in S_14(Gamma_0(2)) (a_2=-64, a_3=-1836, alpha_7 unit root)."""
    p = 7
    eng = AllOrdersWeightDeformedCocycle(14, 7, R=R, target_KR=target_KR)
    mod = eng.mod
    # Verified simultaneous Z_7-eigenbasis of ker(U_7 - I) on Hom(Gamma_0(14), Z_7)
    # (over Z, the span of these four columns has index 6 in ker(U_7 - I), and 6 is a 7-adic unit):
    #   Eis2  = [0, 1, 2, -1, 1]  (U_2 = +2, T_3 = +4)
    #   Eis1  = [1, 1, 1,  0, 1]  (U_2 = +1, T_3 = +4)
    #   CuspM = [0, 1, 2,  2, 1]  (U_2 = -1, T_3 = -2, odd)
    #   CuspP = [0, -1, 0, 0, 1]  (U_2 = -1, T_3 = -2, even)
    U7 = eng.Up_mat
    U2 = eng.get_hecke_hom_matrix(2)
    T3 = eng.get_hecke_hom_matrix(3)
    basis_vecs = {
        "Eis2": [0, 1, 2, -1, 1],
        "Eis1": [1, 1, 1, 0, 1],
        "CuspM": [0, 1, 2, 2, 1],
        "CuspP": [0, -1, 0, 0, 1],
    }
    expected_u2 = {"Eis2": 2, "Eis1": 1, "CuspM": -1, "CuspP": -1}
    expected_t3 = {"Eis2": 4, "Eis1": 4, "CuspM": -2, "CuspP": -2}
    for bnm, v in basis_vecs.items():
        u7v = [sum(U7[i][j] * v[j] for j in range(5)) for i in range(5)]
        u2v = [sum(U2[i][j] * v[j] for j in range(5)) for i in range(5)]
        t3v = [sum(T3[i][j] * v[j] for j in range(5)) for i in range(5)]
        _check(u7v == v, f"{bnm} not U_7=1: {u7v}")
        _check(u2v == [expected_u2[bnm] * x for x in v], f"{bnm} U_2 mismatch: {u2v}")
        _check(t3v == [expected_t3[bnm] * x for x in v], f"{bnm} T_3 mismatch: {t3v}")

    # Exact closed-form decomposition of any v = c0*Eis2 + c1*Eis1 + c2*CuspM + c3*CuspP in ker(U_7 - I):
    # v[0] = c1
    # v[1] = c0 + c1 + c2 - c3
    # v[2] = 2*c0 + c1 + 2*c2
    # v[3] = -c0 + 2*c2
    # v[4] = c0 + c1 + c2 + c3
    # => c1 = v[0], c3 = (v[4] - v[1])/2, c0+c2 = (v[1]+v[4])/2 - v[0],
    #    3*c2 = (v[3] + c0+c2) => c2 = (v[3] + (v[1]+v[4])/2 - v[0]) / 3, c0 = (c0+c2) - c2!
    def decomp4(v: list[int], mod_r: int) -> tuple[int, int, int, int]:
        inv2 = pow(2, -1, mod_r)
        inv3 = pow(3, -1, mod_r)
        c1 = v[0] % mod_r
        c3 = ((v[4] - v[1]) * inv2) % mod_r
        s02 = (((v[1] + v[4]) * inv2) - c1) % mod_r
        c2 = ((v[3] + s02) * inv3) % mod_r
        c0 = (s02 - c2) % mod_r
        # Check all 5 coordinates!
        for i in range(5):
            rec = (
                c0 * basis_vecs["Eis2"][i]
                + c1 * basis_vecs["Eis1"][i]
                + c2 * basis_vecs["CuspM"][i]
                + c3 * basis_vecs["CuspP"][i]
            ) % mod_r
            _check(rec == v[i] % mod_r, f"decomp4 residual at i={i}: {rec} != {v[i] % mod_r}")
        return c0, c1, c2, c3

    basis_k0 = {bnm: eng.lift_weight2_base(v) for bnm, v in basis_vecs.items()}
    tate14 = TateCurve(1, 0, 1, 4, -6, 7, eng.Ks[1] + 4)

    # Exact classical targets at k = 8 and k = 14
    prec_spec = min(target_KR, tail_precision_bound(7, R))  # R=11 => 11
    mod_spec = 7 ** prec_spec
    u7_f28 = hensel_unit_root_quadratic(7, classical["f_2_8"]["a7"], 8, prec_spec)
    u7_f214 = hensel_unit_root_quadratic(7, classical["f_2_14_minus"]["a7"], 14, prec_spec)

    # Canonical unit coordinate g_norm = inf_gens[4] (value +1 on BOTH CuspM and CuspP)
    norm_gen = eng.inf_gens[4]

    parity_out: dict[str, Any] = {}
    parity_native: dict[str, tuple[list[int], list[int], list[int]]] = {}
    for target_nm, p_sign, t_idx, o_idx in (("CuspM", -1, 2, 3), ("CuspP", +1, 3, 2)):
        kappas = [basis_k0[target_nm]]
        alphas = [1]
        a2s = [-1]
        a3s = [-2]
        for order in range(1, R + 1):
            B_order = eng.compute_B_order(kappas, order)
            mod_r = 7 ** eng.Ks[order]
            rho_b = [
                (
                    B_order[nm][0]
                    - sum(alphas[j] * kappas[order - j][nm][0] for j in range(1, order))
                )
                % mod_r
                for nm in eng.inf_gens
            ]
            obs = eng.ordinary_projector_hom(rho_b, mod_r)
            coeffs = decomp4(obs, mod_r)
            _check(
                coeffs[0] == 0 and coeffs[1] == 0 and coeffs[o_idx] == 0,
                f"E_14a1 {target_nm} ord {order} non-pure obs: {coeffs}",
            )
            alphas.append(coeffs[t_idx])
            zero_seed = {nm: [0] * eng.K0 for nm in eng.gen_names}
            k_lifted = eng.solve_order_from_B(kappas, B_order, zero_seed, alphas, order)
            kappas.append(k_lifted)

            # Project out Eis2 (U_2+1 = +3) and Eis1 (U_2+1 = +2) using U_2
            d2 = [
                (
                    eng.apply_hecke_jet(kappas, nm, order, 2)[order][0]
                    + kappas[order][nm][0]
                    - sum(a2s[j] * kappas[order - j][nm][0] for j in range(1, order))
                )
                % mod_r
                for nm in eng.inf_gens
            ]
            dc2 = decomp4(d2, mod_r)
            _check(dc2[o_idx] == 0, f"E_14a1 {target_nm} U_2 parity leak at ord {order}: {dc2}")
            a2s.append(dc2[t_idx])
            c_e2 = (dc2[0] * pow(3, -1, mod_r)) % mod_r
            c_e1 = (dc2[1] * pow(2, -1, mod_r)) % mod_r
            for nm in eng.gen_names:
                kappas[order][nm] = [
                    (kappas[order][nm][m] - c_e2 * basis_k0["Eis2"][nm][m] - c_e1 * basis_k0["Eis1"][nm][m]) % mod
                    for m in range(eng.K0)
                ]

            # Enforce exact full deformed parity (1 + sign * iota_eps) / 2 and canonical unit normalization!
            kappas = eng.project_parity_jet(kappas, order, p_sign)
            c_norm = kappas[order][norm_gen][0] % mod_r
            for nm in eng.gen_names:
                kappas[order][nm] = [
                    (kappas[order][nm][m] - c_norm * basis_k0[target_nm][nm][m]) % mod for m in range(eng.K0)
                ]

            # Extract T_3 eigenvalue coefficient a3s[order] and verify ZERO Eisenstein/parity leak!
            d3 = [
                (
                    eng.apply_hecke_jet(kappas, nm, order, 3)[order][0]
                    + 2 * kappas[order][nm][0]
                    - sum(a3s[j] * kappas[order - j][nm][0] for j in range(1, order))
                )
                % mod_r
                for nm in eng.inf_gens
            ]
            dc3 = decomp4(d3, mod_r)
            _check(
                dc3[0] == 0 and dc3[1] == 0 and dc3[o_idx] == 0,
                f"E_14a1 {target_nm} T_3 Eis/parity leak at ord {order}: {dc3}",
            )
            a3s.append(dc3[t_idx])

        # Full staircase verification on U_7, U_2, T_3, full deformed parity, and A_7-integrality!
        rel_u2_t3 = eng.verify_jet_relations_staircase(
            kappas,
            alphas,
            ell_eigens=[(2, a2s), (3, a3s)],
            parity_sign=p_sign,
            verify_Ap_integrality=True,
        )

        # Compute uncensored valuations at native staircase precision K_r
        v7_native: list[int] = []
        v7_exact_flags: list[bool] = []
        for r in range(R + 1):
            mr = 7 ** eng.Ks[r]
            ar = alphas[r] % mr
            if ar == 0:
                v7_native.append(eng.Ks[r])
                v7_exact_flags.append(False)
            else:
                v7_native.append(padic_val(ar, 7))
                v7_exact_flags.append(True)
        _check(all(v7_exact_flags), f"E_14a1 {target_nm}: censored valuation detected at native K_r!")

        # Order 1 Greenberg-Stevens check mod 7^{K_1}
        mod_k1 = 7 ** eng.Ks[1]
        gs_target = (-pow(2, -1, mod_k1) * (tate14.L_inv % mod_k1)) % mod_k1
        _check(alphas[1] % mod_k1 == gs_target, f"E_14a1 {target_nm} Greenberg-Stevens L_7 mismatch!")

        # Specializations at weight k = 8 (eps = 6) and weight k = 14 (eps = 12)
        def eval_series(ser: list[int], eps_val: int) -> int:
            return sum(ser[r] * pow(eps_val, r, mod_spec) for r in range(R + 1)) % mod_spec

        a7_k8, a2_k8, a3_k8 = eval_series(alphas, 6), eval_series(a2s, 6), eval_series(a3s, 6)
        a7_k14, a2_k14, a3_k14 = eval_series(alphas, 12), eval_series(a2s, 12), eval_series(a3s, 12)

        _check(a7_k8 == u7_f28, f"E_14a1 k=8 alpha_7 mismatch: {a7_k8} vs {u7_f28}")
        _check(a2_k8 == classical["f_2_8"]["a2"] % mod_spec, "E_14a1 k=8 a_2 mismatch")
        _check(a3_k8 == classical["f_2_8"]["a3"] % mod_spec, "E_14a1 k=8 a_3 mismatch")

        _check(a7_k14 == u7_f214, f"E_14a1 k=14 alpha_7 mismatch: {a7_k14} vs {u7_f214}")
        _check(a2_k14 == classical["f_2_14_minus"]["a2"] % mod_spec, "E_14a1 k=14 a_2 mismatch")
        _check(a3_k14 == classical["f_2_14_minus"]["a3"] % mod_spec, "E_14a1 k=14 a_3 mismatch")

        parity_native[target_nm] = (alphas, a2s, a3s)
        parity_out[target_nm] = {
            "parity_sign": p_sign,
            "canonical_norm_generator": norm_gen,
            "alphas_mod_spec": [x % mod_spec for x in alphas],
            "a2s_mod_spec": [x % mod_spec for x in a2s],
            "a3s_mod_spec": [x % mod_spec for x in a3s],
            "alphas_native_mod_Kr": [alphas[r] % (7 ** eng.Ks[r]) for r in range(R + 1)],
            "v7_alphas": v7_native,
            "v7_alphas_exact_at_native_Kr": v7_exact_flags,
            "greenberg_stevens_prec": eng.Ks[1],
            "greenberg_stevens_exact_match": True,
            "relations_U2_T3": rel_u2_t3,
            "weight_8_f28": {
                "prec": prec_spec,
                "alpha_7_mod": a7_k8,
                "a_2_exact": classical["f_2_8"]["a2"],
                "a_3_exact": classical["f_2_8"]["a3"],
                "quadratic_nontrivial_digits_above_7p7": max(0, prec_spec - 7),
                "exact_match": True,
            },
            "weight_14_f214_minus": {
                "prec": prec_spec,
                "alpha_7_mod": a7_k14,
                "a_2_exact": classical["f_2_14_minus"]["a2"],
                "a_3_exact": classical["f_2_14_minus"]["a3"],
                "exact_match": True,
            },
        }

    # Exact parity-independence check across ALL R+1 Taylor coefficients of alpha_7, a_2, a_3
    # at BOTH full native staircase depths mod 7^{K_r} (r = 0..R) AND specialization precision!
    for r in range(R + 1):
        mr = 7 ** eng.Ks[r]
        _check(
            parity_native["CuspM"][0][r] % mr == parity_native["CuspP"][0][r] % mr
            and parity_native["CuspM"][1][r] % mr == parity_native["CuspP"][1][r] % mr
            and parity_native["CuspM"][2][r] % mr == parity_native["CuspP"][2][r] % mr,
            f"E_14a1 CuspM vs CuspP native mod 7^{eng.Ks[r]} mismatch at order r={r}!",
        )
    _check(
        parity_out["CuspM"]["alphas_mod_spec"] == parity_out["CuspP"]["alphas_mod_spec"]
        and parity_out["CuspM"]["a2s_mod_spec"] == parity_out["CuspP"]["a2s_mod_spec"]
        and parity_out["CuspM"]["a3s_mod_spec"] == parity_out["CuspP"]["a3s_mod_spec"],
        "E_14a1 CuspM vs CuspP Taylor series mismatch!",
    )

    return {
        "level": 14,
        "p": 7,
        "R": R,
        "staircase_depths": eng.Ks,
        "spec_prec": prec_spec,
        "parity_independence_all_taylor_coeffs": True,
        "CuspM": parity_out["CuspM"],
        "CuspP": parity_out["CuspP"],
    }


def _act_V10(mu11: list[int], gamma: Mat2, mod: int) -> list[int]:
    """Exact right weight-12 polynomial action on V_10(Z/mod): (mu |_12 gamma)(z^j) = mu((a+cz)^{10-j}(b+dz)^j)."""
    (a, b), (c, d) = gamma
    out = [0] * 11
    for j in range(11):
        poly = [1]
        for _ in range(10 - j):
            nxt = [0] * (len(poly) + 1)
            for i, v in enumerate(poly):
                nxt[i] = (nxt[i] + v * a) % mod
                nxt[i + 1] = (nxt[i + 1] + v * c) % mod
            poly = nxt
        for _ in range(j):
            nxt = [0] * (len(poly) + 1)
            for i, v in enumerate(poly):
                nxt[i] = (nxt[i] + v * b) % mod
                nxt[i + 1] = (nxt[i + 1] + v * d) % mod
            poly = nxt
        out[j] = sum(poly[m] * mu11[m] for m in range(11)) % mod
    return out


def _factor_sl2z(M: Mat2) -> list[str]:
    cur = M
    w: list[str] = []
    for _ in range(200):
        (a, b), (c, d) = cur
        if c == 0:
            if a < 0:
                a, b, c, d = -a, -b, -c, -d
            w.extend(["T"] * b if b > 0 else ["Ti"] * (-b))
            return w
        if c < 0:
            a, b, c, d = -a, -b, -c, -d
            cur = ((a, b), (c, d))
        q = a // c
        if q != 0:
            w.extend(["T"] * q if q > 0 else ["Ti"] * (-q))
            cur = ((a - q * c, b - q * d), (c, d))
        w.append("S")
        cur = mat_mul(((0, 1), (-1, 0)), cur)
    raise ValueError(f"SL2Z factorization failed for {M}")


def _T2_on_sl2z_period_poly(P: list[int], mod: int) -> list[int]:
    """Compute the normalized T_2-image (with c(T) killed by the unique triangular coboundary)
    of a cocycle on SL_2(Z) with c(T) = 0, c(S) = P in V_10(Z/mod)."""
    S_mat: Mat2 = ((0, -1), (1, 0))
    T_mat: Mat2 = ((1, 1), (0, 1))
    Ti_mat: Mat2 = ((1, -1), (0, 1))
    cos2: list[Mat2] = [((1, 0), (0, 2)), ((1, 1), (0, 2)), ((2, 0), (0, 1))]

    def eval_c(M: Mat2) -> list[int]:
        acc = [0] * 11
        for tok in _factor_sl2z(M):
            if tok == "S":
                acc = [(x + y) % mod for x, y in zip(_act_V10(acc, S_mat, mod), P)]
            elif tok == "T":
                acc = _act_V10(acc, T_mat, mod)
            else:
                acc = _act_V10(acc, Ti_mat, mod)
        return acc

    def raw_T2(Xmat: Mat2) -> list[int]:
        tot = [0] * 11
        for ha in cos2:
            pr = mat_mul(ha, Xmat)
            for hb in cos2:
                m2 = mat_mul(pr, ((hb[1][1], -hb[0][1]), (-hb[1][0], hb[0][0])))
                if all(x % 2 == 0 for row in m2 for x in row):
                    ga: Mat2 = ((m2[0][0] // 2, m2[0][1] // 2), (m2[1][0] // 2, m2[1][1] // 2))
                    av = _act_V10(eval_c(ga), hb, mod)
                    tot = [(x + y) % mod for x, y in zip(tot, av)]
                    break
        return tot

    t2_T = raw_T2(T_mat)
    t2_S = raw_T2(S_mat)
    _check(t2_T[0] == 0, f"T2(P)(T)[0] != 0: {t2_T[0]}")
    nu = [0] * 11
    for j in range(1, 11):
        rhs = (-t2_T[j] - sum(math.comb(j, i) * nu[i] for i in range(j - 1))) % mod
        nu[j - 1] = (rhs * pow(j, -1, mod)) % mod
    nu_S = _act_V10(nu, S_mat, mod)
    return [(t2_S[j] + nu_S[j] - nu[j]) % mod for j in range(11)]


def certify_E11a1_hida_family_and_delta_periods(
    classical: dict[str, Any], R: int = 13, target_KR: int = 18
) -> dict[str, Any]:
    """Certify the full order-13 cuspidal Hida family through E_11a1 on Gamma_0(11) (p=11) on BOTH
    Phi_{E_11a1}^- and Phi_{E_11a1}^+:
      - Order 1: A_11'(2) = alpha_11'(0) = -(1/2) L_11(E_11a1) exact mod 11^{K_1}
      - Parity independence across all R+1 Taylor coeffs of alpha_11, a_2, a_3 at native depths mod 11^{K_r}
      - Weight k = 12 (eps = 10): exact match to Ramanujan's Delta (a_2=-24, a_3=+252,
        alpha_11 = unit root of X^2 - 534612 X + 11^11 = 0 mod 11^13 including 11^11 & 11^12 terms!)
      - Weight k = 22 (eps = 20): exact match to E_10*Delta (a_2=-288, a_3=-128844, alpha_11 mod 11^13)
      - Exact Gamma_0(11) -> SL_2(Z) corestriction on V_10(Z_11) mod 11^8 recovering BOTH exact
        Manin-Zagier period polynomials of Ramanujan's Delta:
          r_Delta^-(X) = 4 X^9 - 25 X^7 + 42 X^5 - 25 X^3 + 4 X
          r_Delta^+(X) = (36/691)(X^10 - 1) - (X^8 - X^2) + 3(X^6 - X^4)  (prime 691!)."""
    p = 11
    eng = AllOrdersWeightDeformedCocycle(11, 11, R=R, target_KR=target_KR)
    mod = eng.mod

    # Verify U_11 == I_3, T_2, T_3 matrices on Hom(Gamma_0(11), Z)
    _check(eng.Up_mat == [[1, 0, 0], [0, 1, 0], [0, 0, 1]], f"Expected U_11 = I_3, got {eng.Up_mat}")
    _check(eng.get_hecke_hom_matrix(2) == [[3, 0, 0], [1, -2, 0], [1, 0, -2]], "Unexpected T_2 on Gamma_0(11)")
    _check(eng.get_hecke_hom_matrix(3) == [[4, 0, 0], [1, -1, 0], [1, 0, -1]], "Unexpected T_3 on Gamma_0(11)")

    basis_k0 = {
        "Eis": eng.lift_weight2_base([5, 1, 1]),
        "CuspM": eng.lift_weight2_base([0, 1, 1]),
        "CuspP": eng.lift_weight2_base([0, -1, 1]),
    }

    def decomp3(v: list[int], mod_r: int) -> tuple[int, int, int]:
        inv5 = pow(5, -1, mod_r)
        inv2 = pow(2, -1, mod_r)
        cE = (v[0] * inv5) % mod_r
        cM = (((v[1] + v[2]) * inv2) - cE) % mod_r
        cP = ((v[2] - v[1]) * inv2) % mod_r
        return cE, cM, cP

    tate11 = TateCurve(0, -1, 1, -10, -20, 11, eng.Ks[1] + 4)

    # Exact global minimum tail precision prec_tail(11, R) = min_{r >= R+1} (r - v_11(r!))
    prec_spec = min(target_KR, tail_precision_bound(11, R))  # R=13 => 13
    mod_spec = 11 ** prec_spec
    u11_delta = hensel_unit_root_quadratic(11, classical["Delta"]["a11"], 12, prec_spec)
    u11_f122 = hensel_unit_root_quadratic(11, classical["f_1_22"]["a11"], 22, prec_spec)
    if prec_spec >= 12:
        _check(u11_delta != classical["Delta"]["a11"] % mod_spec, "Expected nontrivial 11^11 term in alpha_11(Delta)!")

    # Corestriction cosets for Gamma_0(11) \ SL_2(Z)
    cosets_sl2: list[Mat2] = [((1, 0), (0, 1))] + [((0, -1), (1, b)) for b in range(11)]
    S_mat: Mat2 = ((0, -1), (1, 0))
    T_mat: Mat2 = ((1, 1), (0, 1))
    # Moment j = 10 precision at eps = 10: min(K_R - 10, prec_spec) => exact mod 11^8 (7 digits after dividing by 11)!
    prec_per = min(target_KR - 10, prec_spec)
    _check(prec_per >= 8, f"Need prec_per >= 8 for rational reconstruction of -36/691, got {prec_per}")
    mod_per = 11 ** prec_per

    # Canonical unit coordinate g_norm = inf_gens[2] (G2, value +1 on BOTH CuspM and CuspP)
    norm_gen = eng.inf_gens[2]

    parity_out: dict[str, Any] = {}
    parity_native: dict[str, tuple[list[int], list[int], list[int]]] = {}
    for target_nm, p_sign, t_idx, o_idx in (("CuspM", -1, 1, 2), ("CuspP", +1, 2, 1)):
        kappas = [basis_k0[target_nm]]
        alphas = [1]
        a2s = [-2]
        a3s = [-1]
        for order in range(1, R + 1):
            B_order = eng.compute_B_order(kappas, order)
            mod_r = 11 ** eng.Ks[order]
            obs = [
                (
                    B_order[nm][0]
                    - sum(alphas[j] * kappas[order - j][nm][0] for j in range(1, order))
                )
                % mod_r
                for nm in eng.inf_gens
            ]
            cE, cM, cP = decomp3(obs, mod_r)
            coeffs = (cE, cM, cP)
            _check(coeffs[0] == 0 and coeffs[o_idx] == 0, f"E_11a1 {target_nm} ord {order} non-pure obs: {coeffs}")
            alphas.append(coeffs[t_idx])
            zero_seed = {nm: [0] * eng.K0 for nm in eng.gen_names}
            k_lifted = eng.solve_order_from_B(kappas, B_order, zero_seed, alphas, order)
            kappas.append(k_lifted)

            # Project out Eisenstein component via T_2 ((T_2 + 2) acts as +5 on Eis!)
            d2 = [
                (
                    eng.apply_hecke_jet(kappas, nm, order, 2)[order][0]
                    + 2 * kappas[order][nm][0]
                    - sum(a2s[j] * kappas[order - j][nm][0] for j in range(1, order))
                )
                % mod_r
                for nm in eng.inf_gens
            ]
            dc2 = decomp3(d2, mod_r)
            _check(dc2[o_idx] == 0, f"E_11a1 {target_nm} T_2 parity leak at ord {order}: {dc2}")
            a2s.append(dc2[t_idx])
            c_eis = (dc2[0] * pow(5, -1, mod_r)) % mod_r
            for nm in eng.gen_names:
                kappas[order][nm] = [
                    (kappas[order][nm][m] - c_eis * basis_k0["Eis"][nm][m]) % mod for m in range(eng.K0)
                ]

            # Enforce exact full deformed parity (1 + sign * iota_eps) / 2 and canonical unit normalization!
            kappas = eng.project_parity_jet(kappas, order, p_sign)
            c_norm = kappas[order][norm_gen][0] % mod_r
            for nm in eng.gen_names:
                kappas[order][nm] = [
                    (kappas[order][nm][m] - c_norm * basis_k0[target_nm][nm][m]) % mod for m in range(eng.K0)
                ]

            # Extract T_3 eigenvalue coefficient a3s[order] and verify ZERO Eis/parity leak!
            d3 = [
                (
                    eng.apply_hecke_jet(kappas, nm, order, 3)[order][0]
                    + kappas[order][nm][0]
                    - sum(a3s[j] * kappas[order - j][nm][0] for j in range(1, order))
                )
                % mod_r
                for nm in eng.inf_gens
            ]
            dc3 = decomp3(d3, mod_r)
            _check(dc3[0] == 0 and dc3[o_idx] == 0, f"E_11a1 {target_nm} T_3 Eis/parity leak at ord {order}: {dc3}")
            a3s.append(dc3[t_idx])

        rel_t2_t3 = eng.verify_jet_relations_staircase(
            kappas,
            alphas,
            ell_eigens=[(2, a2s), (3, a3s)],
            parity_sign=p_sign,
            verify_Ap_integrality=True,
        )

        # Compute uncensored valuations at native staircase precision K_r
        v11_native: list[int] = []
        v11_exact_flags: list[bool] = []
        for r in range(R + 1):
            mr = 11 ** eng.Ks[r]
            ar = alphas[r] % mr
            if ar == 0:
                v11_native.append(eng.Ks[r])
                v11_exact_flags.append(False)
            else:
                v11_native.append(padic_val(ar, 11))
                v11_exact_flags.append(True)
        _check(all(v11_exact_flags), f"E_11a1 {target_nm}: censored valuation detected at native K_r!")

        # Order 1 Greenberg-Stevens check mod 11^{K_1}
        mod_k1 = 11 ** eng.Ks[1]
        gs_target = (-pow(2, -1, mod_k1) * (tate11.L_inv % mod_k1)) % mod_k1
        _check(alphas[1] % mod_k1 == gs_target, f"E_11a1 {target_nm} Greenberg-Stevens L_11 mismatch!")

        # Specializations at k = 12 (Delta, eps = 10) and k = 22 (E_10 * Delta, eps = 20)
        def eval_ser(ser: list[int], eps_val: int) -> int:
            return sum(ser[r] * pow(eps_val, r, mod_spec) for r in range(R + 1)) % mod_spec

        a11_12, a2_12, a3_12 = eval_ser(alphas, 10), eval_ser(a2s, 10), eval_ser(a3s, 10)
        a11_22, a2_22, a3_22 = eval_ser(alphas, 20), eval_ser(a2s, 20), eval_ser(a3s, 20)

        _check(a11_12 == u11_delta, f"Delta alpha_11 mismatch: {a11_12} vs {u11_delta}")
        _check(a2_12 == classical["Delta"]["a2"] % mod_spec, "Delta tau(2)=-24 mismatch")
        _check(a3_12 == classical["Delta"]["a3"] % mod_spec, "Delta tau(3)=+252 mismatch")

        _check(a11_22 == u11_f122, f"E_10*Delta alpha_11 mismatch: {a11_22} vs {u11_f122}")
        _check(a2_22 == classical["f_1_22"]["a2"] % mod_spec, "E_10*Delta a_2=-288 mismatch")
        _check(a3_22 == classical["f_1_22"]["a3"] % mod_spec, "E_10*Delta a_3=-128844 mismatch")

        # Cross-check against Dummit-Hablicsek-Harron-Jain-Pollack-Ross (2016) a_2-series mod 11^5
        if R >= 4 and prec_spec >= 5:
            m5 = 11 ** 5
            a2_bal_5 = [x % m5 if x % m5 <= m5 // 2 else (x % m5) - m5 for x in a2s[:5]]
            _check(
                a2_bal_5 == [-2, -41118, -22748, 37268, 43923],
                f"Dummit et al. (2016) a_2-series mod 11^5 mismatch: {a2_bal_5}",
            )

        # Exact Gamma_0(11) -> SL_2(Z) corestriction on V_10(Z_11) mod 11^prec_per!
        def eval_mu12(G: Mat2) -> list[int]:
            vj = eng.eval_jet_gamma(kappas, G, R)
            return [sum(vj[r][j] * pow(10, r, mod_per) for r in range(R + 1)) % mod_per for j in range(11)]

        def eval_cor(Xmat: Mat2) -> list[int]:
            tot = [0] * 11
            for ri in cosets_sl2:
                pr = mat_mul(ri, Xmat)
                for rj in cosets_sl2:
                    gam = mat_mul(pr, mat_inv(rj))
                    if gam[1][0] % 11 == 0:
                        av = _act_V10(eval_mu12(gam), rj, mod_per)
                        tot = [(x + y) % mod_per for x, y in zip(tot, av)]
                        break
            return tot

        cor_T = eval_cor(T_mat)
        cor_S = eval_cor(S_mat)
        _check(cor_T[0] == 0, f"cor(T)[0] != 0: {cor_T[0]}")
        nu = [0] * 11
        for j in range(1, 11):
            rhs = (-cor_T[j] - sum(math.comb(j, i) * nu[i] for i in range(j - 1))) % mod_per
            nu[j - 1] = (rhs * pow(j, -1, mod_per)) % mod_per
        nu_S = _act_V10(nu, S_mat, mod_per)
        P_S = [(cor_S[j] + nu_S[j] - nu[j]) % mod_per for j in range(11)]

        # Uniform T_2 = -24 eigen-projection removing the single free coboundary nu_10 * (e_0 - e_10)
        # (ZERO manual parity zeroing: unwanted opposite-parity moments are ASSERTED identically zero!)
        e010 = [1] + [0] * 9 + [mod_per - 1]
        t2_e010 = _T2_on_sl2z_period_poly(e010, mod_per)
        _check(t2_e010[0] == 2049, f"Expected T_2(e_0 - e_10)[0] = 2049, got {t2_e010[0]}")
        t2_PS = _T2_on_sl2z_period_poly(P_S, mod_per)
        _check(
            all((t2_PS[j] + 24 * P_S[j]) % mod_per == 0 for j in range(1, 10)),
            f"Delta period polynomial ({target_nm}) failed T_2 = -24 on interior j=1..9!",
        )
        c_fix = (-(t2_PS[0] + 24 * P_S[0]) * pow(2049 + 24, -1, mod_per)) % mod_per
        P_eig = [(P_S[j] + c_fix * e010[j]) % mod_per for j in range(11)]
        t2_Peig = _T2_on_sl2z_period_poly(P_eig, mod_per)
        _check(
            all((t2_Peig[j] + 24 * P_eig[j]) % mod_per == 0 for j in range(11)),
            f"Projected Delta period polynomial ({target_nm}) failed T_2 = -24 on all j=0..10!",
        )

        if target_nm == "CuspM":
            # Verify ALL interior even moments of raw P_S and ALL six even moments of P_eig vanish identically!
            _check(
                all(P_S[j] == 0 for j in (2, 4, 6, 8)) and (P_S[0] + P_S[10]) % mod_per == 0,
                f"CuspM raw corestriction has nonzero interior even leak: {P_S}",
            )
            _check(
                all(P_eig[j] == 0 for j in (0, 2, 4, 6, 8, 10)),
                f"CuspM T_2-projected period has nonzero even coordinate: {P_eig}",
            )
            # Odd period polynomial r_Delta^-(X) = 4 X^9 - 25 X^7 + 42 X^5 - 25 X^3 + 4 X (scale choice: r_1 = 4)
            odd_sub = [P_eig[j] for j in (1, 3, 5, 7, 9)]
            mv = min(padic_val(x, 11) for x in odd_sub if x != 0)
            m_eff = 11 ** (prec_per - mv)
            inv1 = pow((P_eig[1] // (11 ** mv)) % m_eff, -1, m_eff)
            odd_poly_coeffs = []
            for j in (1, 3, 5, 7, 9):
                r_j = _rat_reconstruct(((P_eig[j] // (11 ** mv)) * inv1) % m_eff, m_eff)
                if r_j is None:
                    raise ValueError(f"Rational reconstruction failed on odd j={j}")
                c_j = r_j * Fraction(math.comb(10, j), math.comb(10, 1)) * 4
                odd_poly_coeffs.append(str(c_j))
            _check(
                odd_poly_coeffs == ["4", "-25", "42", "-25", "4"],
                f"Unexpected odd Delta period polynomial: {odd_poly_coeffs}",
            )
            period_cert = {
                "parity": "odd",
                "opposite_parity_moments_identically_zero": True,
                "effective_mod_exp": prec_per - mv,
                "v11_corestriction_scale": mv,
                "period_poly_coeffs_j1_3_5_7_9": odd_poly_coeffs,
                "exact_match_manin_zagier_4_m25_42_m25_4": True,
            }
        else:
            # Verify ALL five odd moments of BOTH raw P_S and T_2-projected P_eig vanish identically!
            _check(
                all(P_S[j] == 0 for j in (1, 3, 5, 7, 9)),
                f"CuspP raw corestriction has nonzero odd leak: {P_S}",
            )
            _check(
                all(P_eig[j] == 0 for j in (1, 3, 5, 7, 9)),
                f"CuspP T_2-projected period has nonzero odd coordinate: {P_eig}",
            )
            # Even period polynomial r_Delta^+(X) = (36/691)(X^10 - 1) - (X^8 - X^2) + 3(X^6 - X^4) (scale choice: r_2 = 1)
            ev_sub = [P_eig[j] for j in (0, 2, 4, 6, 8, 10)]
            mv = min(padic_val(x, 11) for x in ev_sub if x != 0)
            m_eff = 11 ** (prec_per - mv)
            inv2 = pow((P_eig[2] // (11 ** mv)) % m_eff, -1, m_eff)
            even_poly_coeffs = []
            for j in (0, 2, 4, 6, 8, 10):
                # Multiply by C(10,j)/C(10,2) BEFORE rational reconstruction so -36/691 has tiny num/den!
                scaled = (((P_eig[j] // (11 ** mv)) * inv2) * math.comb(10, j) * pow(math.comb(10, 2), -1, m_eff)) % m_eff
                c_j = _rat_reconstruct(scaled, m_eff)
                if c_j is None:
                    raise ValueError(f"Rational reconstruction failed on even j={j}")
                even_poly_coeffs.append(str(c_j))
            _check(
                even_poly_coeffs == ["-36/691", "1", "-3", "3", "-1", "36/691"],
                f"Unexpected even Delta period polynomial: {even_poly_coeffs}",
            )
            period_cert = {
                "parity": "even",
                "opposite_parity_moments_identically_zero": True,
                "effective_mod_exp": prec_per - mv,
                "v11_corestriction_scale": mv,
                "T2_eisenstein_denom_2049_plus_24": 2049 + 24,
                "ramanujan_prime_factor": (2049 + 24) // 3,
                "period_poly_coeffs_j0_2_4_6_8_10": even_poly_coeffs,
                "exact_match_manin_zagier_36_over_691": True,
            }

        parity_native[target_nm] = (alphas, a2s, a3s)
        parity_out[target_nm] = {
            "parity_sign": p_sign,
            "canonical_norm_generator": norm_gen,
            "alphas_mod_spec": [x % mod_spec for x in alphas],
            "a2s_mod_spec": [x % mod_spec for x in a2s],
            "a3s_mod_spec": [x % mod_spec for x in a3s],
            "alphas_native_mod_Kr": [alphas[r] % (11 ** eng.Ks[r]) for r in range(R + 1)],
            "v11_alphas": v11_native,
            "v11_alphas_exact_at_native_Kr": v11_exact_flags,
            "greenberg_stevens_prec": eng.Ks[1],
            "greenberg_stevens_exact_match": True,
            "relations_T2_T3": rel_t2_t3,
            "weight_12_Delta": {
                "prec": prec_spec,
                "alpha_11_mod": a11_12,
                "a_2_exact": classical["Delta"]["a2"],
                "a_3_exact": classical["Delta"]["a3"],
                "quadratic_nontrivial_digits_above_11p11": max(0, prec_spec - 11),
                "diff_from_tau11_div_11p11": ((a11_12 - classical["Delta"]["a11"]) % mod_spec) // (11 ** 11) if prec_spec >= 12 else None,
                "exact_match": True,
            },
            "weight_22_E10_Delta": {
                "prec": prec_spec,
                "alpha_11_mod": a11_22,
                "a_2_exact": classical["f_1_22"]["a2"],
                "a_3_exact": classical["f_1_22"]["a3"],
                "exact_match": True,
            },
            "delta_period_polynomial": period_cert,
        }

    for r in range(R + 1):
        mr = 11 ** eng.Ks[r]
        _check(
            parity_native["CuspM"][0][r] % mr == parity_native["CuspP"][0][r] % mr
            and parity_native["CuspM"][1][r] % mr == parity_native["CuspP"][1][r] % mr
            and parity_native["CuspM"][2][r] % mr == parity_native["CuspP"][2][r] % mr,
            f"E_11a1 CuspM vs CuspP native mod 11^{eng.Ks[r]} mismatch at order r={r}!",
        )
    _check(
        parity_out["CuspM"]["alphas_mod_spec"] == parity_out["CuspP"]["alphas_mod_spec"]
        and parity_out["CuspM"]["a2s_mod_spec"] == parity_out["CuspP"]["a2s_mod_spec"]
        and parity_out["CuspM"]["a3s_mod_spec"] == parity_out["CuspP"]["a3s_mod_spec"],
        "E_11a1 CuspM vs CuspP Taylor series mismatch!",
    )

    m5 = 11 ** 5
    dummit_a2_mod_11p5 = (
        [x % m5 if x % m5 <= m5 // 2 else (x % m5) - m5 for x in parity_out["CuspM"]["a2s_mod_spec"][:5]]
        if R >= 4 and prec_spec >= 5
        else []
    )

    return {
        "level": 11,
        "p": 11,
        "R": R,
        "staircase_depths": eng.Ks,
        "spec_prec": prec_spec,
        "period_prec": prec_per,
        "U11_matrix_is_I3": True,
        "parity_independence_all_taylor_coeffs": True,
        "dummit_et_al_2016_a2_mod_11p5": dummit_a2_mod_11p5,
        "CuspM": parity_out["CuspM"],
        "CuspP": parity_out["CuspP"],
    }


def certify_paper11_full() -> dict[str, Any]:
    """Run complete deterministic certification of Paper 11."""
    classical = compute_classical_eigenforms_exact()
    act1_eis = certify_eisenstein_all_orders_and_coupling(R_eis=8, target_KR_eis=10)
    act23_e14 = certify_E14a1_hida_family(classical, R=11, target_KR=12)
    act23_e11 = certify_E11a1_hida_family_and_delta_periods(classical, R=13, target_KR=18)

    # Derive all summary totals dynamically from the verified records (no hardcoded constants!)
    eis_keys = list(act1_eis.keys())
    eis_verified = sum(
        1
        for k in eis_keys
        if act1_eis[k].get("U2_spec_verified", False) or act1_eis[k].get("T2_T3_spec_verified", False)
    )
    cusp_families = [act23_e14, act23_e11]
    parity_verified = sum(
        1
        for fam in cusp_families
        for pkey in ("CuspM", "CuspP")
        if fam[pkey]["relations_U2_T3" if fam["level"] == 14 else "relations_T2_T3"][
            "deformed_parity_all_orders_verified"
        ]
    )
    gs_verified = sum(
        1 for fam in cusp_families for pkey in ("CuspM", "CuspP") if fam[pkey]["greenberg_stevens_exact_match"]
    )
    cusp_specs_verified = (
        int(act23_e14["CuspM"]["weight_8_f28"]["exact_match"] and act23_e14["CuspP"]["weight_8_f28"]["exact_match"])
        + int(
            act23_e14["CuspM"]["weight_14_f214_minus"]["exact_match"]
            and act23_e14["CuspP"]["weight_14_f214_minus"]["exact_match"]
        )
        + int(
            act23_e11["CuspM"]["weight_12_Delta"]["exact_match"]
            and act23_e11["CuspP"]["weight_12_Delta"]["exact_match"]
        )
        + int(
            act23_e11["CuspM"]["weight_22_E10_Delta"]["exact_match"]
            and act23_e11["CuspP"]["weight_22_E10_Delta"]["exact_match"]
        )
    )
    delta_polys_verified = int(
        act23_e11["CuspM"]["delta_period_polynomial"]["exact_match_manin_zagier_4_m25_42_m25_4"]
        and act23_e11["CuspM"]["delta_period_polynomial"]["opposite_parity_moments_identically_zero"]
    ) + int(
        act23_e11["CuspP"]["delta_period_polynomial"]["exact_match_manin_zagier_36_over_691"]
        and act23_e11["CuspP"]["delta_period_polynomial"]["opposite_parity_moments_identically_zero"]
    )
    p691_ok = act23_e11["CuspP"]["delta_period_polynomial"]["ramanujan_prime_factor"] == 691
    coup_rec = act1_eis["Gamma0_14_p7"]["second_order_eisenstein_cuspidal_coupling"]
    coup_ok = bool(
        coup_rec["exact_coupling_formula_verified_mod_7pK2"]
        and coup_rec["cuspidal_projection_kills_obs2_identically"]
    )

    return {
        "paper": "Paper 11: All-Orders Weight-Deformed Overconvergent Sczech Hida Families: Unconditional Proof of the Eisenstein Obstruction Vanishing, Greenberg-Stevens L-Invariants, Second-Order Eisenstein-Cuspidal Coupling, and Exact Specialization to eta^8 eta(2tau)^8, Ramanujan's Delta, and E_10 Delta",
        "attribution": "Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3",
        "classical_eigenforms": classical,
        "act1_all_orders_eisenstein_and_coupling": act1_eis,
        "act23_E14a1_hida_family": act23_e14,
        "act23_E11a1_hida_family_and_delta_periods": act23_e11,
        "summary_totals": {
            "congruence_subgroups_certified": len({act1_eis[k]["level"] for k in eis_keys}),
            "eisenstein_hida_families_verified": eis_verified,
            "cuspidal_hida_families_verified": len(cusp_families),
            "parity_components_verified": parity_verified,
            "classical_cuspidal_specializations_verified": cusp_specs_verified,
            "classical_eisenstein_specializations_verified": eis_verified,
            "greenberg_stevens_obstruction_L_invariants_verified": gs_verified,
            "delta_period_polynomials_exact_verified": delta_polys_verified,
            "ramanujan_prime_691_verified": p691_ok,
            "second_order_eisenstein_cuspidal_coupling_verified": coup_ok,
        },
    }
