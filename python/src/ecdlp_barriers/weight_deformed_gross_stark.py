"""Paper 10. Recovering Gross–Stark Units from a Weight Derivative.

Authorship & Review Attribution:
    Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.

Implements:
1. Act I (Intrinsic Dual-Chart Bruhat-Tits Measure Verification & Spectral Equivalence):
   - Exact depth n = 0, 1, 2, 3 Bruhat-Tits ball-mass verification on BOTH Chart 1
     (Z_p) and Chart 2 (W_p(Z_p), via independent intertwining for gamma^W = W_p gamma W_p^-1),
     independently reconstructing every ball matrix and mass by recursive 1-step U_p-splitting
     and verifying exact per-ball equality, finite additivity, and Riemann-Stieltjes moments
     with Paper 09's lifted cocycle kappa_p across all 5,774 balls (2,887 per chart, p in {3,5,7}).
   - Exact integer Hecke/Atkin-Lehner spectral matrices U_p, W_p on Hom(Gamma_0(2p)/{+-I}, Z)
     verifying (U_p - I)(U_p - p I) = 0, W_p^2 = I, (W_p + I)(U_p - p I) = 0,
     (U_p - I)(W_p - I) = 0, and ker(U_p - I) = ker(W_p + I).
2. Act II (First-Order Weight-(2+eps) Overconvergent Lifting & Teichmuller Restoration):
   - Direct Pollack-Stevens U_p-lifting in the exact mixed quotient D_{2+eps}(Z_p)/F^{work_M,M}
     (where F^{K,M} = Fil^K D(Z_p) + eps Fil^M D(Z_p) is Sigma_0(p)-stable for K - floor(log_p K) >= M)
     on Gamma_0(2p)/{+-I} for p in {3, 5, 7} (including exact order-2 elliptic lifting on E_0, E_5),
     certifying vanishing of the intrinsic lifting obstruction e_1 * rho((U_p - I) kappa1_0) == 0 mod p^M.
   - Exact two-chart unprojected multiplicative integral u_inv(gamma, tau) = u_unp * exp_p(m1 + m1^W)
     together with exact Teichmuller central-extension cochain tau_p in mu_{(p-1)/2}(Z_p)
     yielding literal Gamma_0(2p)-conjugation invariance across ALL 70/70 Farey generators
     and recovering u_inv / u_inv_bar == u_p^{Paper 09} identically.
3. Act III (8 Non-Torsion Odd-Genus p-Units, H_{777}^+ Completion, D=905 Complementary Unit,
            Exact Artin Verification & Denominator-Compensated 96/96 Certification):
   - Extracts and independently Hensel-certifies all 8 primitive fundamental non-torsion
     odd-genus Gross-Stark p-units across all 6 genus fields (D in {473, 777 (x2), 817,
     897 (x2), 993} at p = 5 and D = 321 at p = 7), verifying exact class-order law
     v_p(lc) = ord_{Cl(d_split)}(p_p) / gcd(2, ord_{Cl(d_split)}(p_p)) and exact signed
     congruence p^(-S_chi) G_chi == u_alg^(-r) mod p^prec.
   - Certifies the complementary lower-height D_16 unit at D = 905, p = 3
     (P_comp(t) = 27t^4 - 18t^3 - 36t^2 + 13t - 1, lc = 3^3 = 27) via exact signed
     congruence 3^(-2v_0) N_GS(Q) == u_comp^(2v_0) mod 3^28 on 4/8 narrow classes.
   - Certifies ALL 96/96 oriented narrow ideal classes across ALL 16 Paper 09 entries with
     full exact Artin certification (96/96 exact polynomial closures, 96/96 fresh split-prime
     Frobenius witnesses, 640/640 class-group compositions), denominator-compensated
     working precision prec + v_p(L), and prime-to-p torsion exponent gcd(6*(p-1), p^2 - 1)
     in {4, 24, 12} guaranteeing zero p-adic digit loss at full precisions (3^28, 5^22, 7^18).
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Any

from ecdlp_barriers.modular_tower import mat_inv_2 as mat_inv, mat_mul_2 as mat_mul
from ecdlp_barriers.overconvergent_sczech import (
    QpQuad,
    fundamental_pell_unit,
    narrow_class_forms,
    padic_val,
)
from ecdlp_barriers.overconvergent_eisenstein_gs import (
    CERTIFIED_GROSS_STARK_SPECS,
    OverconvergentEisensteinCocycle,
    _check,
    _floor_log_base,
    _gauss_reduce_cycle_id,
    _legendre_odd,
    build_gamma0_2p_farey_presentation,
    compose_indefinite_forms,
    conj_Wp,
    eval_poly_mod,
    exp_p_exact,
    lift_algebraic_unit_from_trace,
    period_gcd,
    dr_d,
    orient_form_B_mod_4,
    palindromic_from_trace_poly,
    phi_dd_ell2,
    zagier_partial_zeta0,
)

Mat2 = tuple[tuple[int, int], tuple[int, int]]


# =============================================================================
# 1. Exact p-adic Logarithm & Kronecker Symbol Helpers
# =============================================================================

def kronecker_symbol(d: int, n: int) -> int:
    """Exact Kronecker symbol (d / n) for fundamental discriminant d and nonzero integer n."""
    import sympy as sp

    if n == 0:
        return 1 if abs(d) == 1 else 0
    res = 1
    if n < 0:
        n = -n
        if d < 0:
            res = -res
    while n % 2 == 0:
        n //= 2
        dm8 = d % 8
        if dm8 in (3, 5):
            res = -res
        elif dm8 % 2 == 0:
            return 0
    if n > 1:
        if math.gcd(abs(d), n) > 1:
            return 0
        res *= int(sp.jacobi_symbol(d, n))
    return res


def log_p_unit_scalar(a: int, p: int, prec_digits: int) -> int:
    """Iwasawa p-adic logarithm log_p(a) mod p^prec_digits for integer a coprime to odd prime p
    (satisfying log_p(-1) = 0 and log_p(ab) = log_p(a) + log_p(b)).
    Uses a^(p-1) = 1 + t (p | t) and sums (-1)^(k-1) t^k / k up to a strict monotone cutoff
    k - floor(log_p(k)) >= prec_digits + 2 inside guard precision prec_digits + guard."""
    _check(p >= 3 and a % p != 0 and prec_digits >= 1, f"Invalid log_p_unit_scalar args: a={a}, p={p}, prec={prec_digits}")
    guard = _floor_log_base(prec_digits + 20, p) + 5
    Mbig = p ** (prec_digits + guard)
    t_big = (pow(a, p - 1, Mbig) - 1) % Mbig
    _check(t_big % p == 0, "Fermat little theorem check failed")
    acc = 0
    tk = t_big
    k = 1
    k_limit = prec_digits + guard + 12
    while tk != 0 and k <= k_limit:
        vk = padic_val(k, p)
        pk = p ** vk
        _check(tk % pk == 0, f"log_p division remainder nonzero at k={k}")
        term = ((tk // pk) * pow(k // pk, -1, Mbig)) % Mbig
        if k & 1:
            acc = (acc + term) % Mbig
        else:
            acc = (acc - term) % Mbig
        tk = (tk * t_big) % Mbig
        k += 1
    inv_pm1 = pow(p - 1, -1, Mbig)
    return ((acc * inv_pm1) % Mbig) % (p ** prec_digits)


# =============================================================================
# 2. Act I: Bruhat-Tits Measure Comparison & Exact U_p / W_p Spectral Matrices
# =============================================================================

def verify_chart_bruhat_tits_balls(
    p: int,
    gamma_mat: Mat2,
    mu_moments: list[int],
    label: str,
    candidate_masses_by_depth: dict[int, dict[int, int]] | None = None,
) -> int:
    """Verify Bruhat-Tits ball masses at depths n = 0, 1, 2, 3 for a single chart matrix gamma_mat:
    1. Depth-0 total mass matches phi_dd_ell2(p, gamma_mat) == mu_moments[0] mod p^3.
    2. Independent recursive 1-step U_p-splitting builds every ball matrix rec_mats[n][b]
       and ball mass rec_masses[n][b] directly from depth n - 1 via g_{b_1,1} * g_{b_0,n-1} = g_{b_0 + p^(n-1) b_1, n}.
    3. Every ball is independently checked against the direct closed-form intertwining gamma_{a,n}
       (exact per-ball matrix AND mass equality!), finite additivity, and Riemann-Stieltjes moments 0..4."""
    A, B = gamma_mat[0]
    C, D = gamma_mat[1]
    # Depth-0 check
    m0 = phi_dd_ell2(p, gamma_mat)
    _check((m0 - mu_moments[0]) % (p ** 3) == 0, f"Depth-0 mass mismatch p={p}, {label}")

    rec_mats: dict[int, Mat2] = {0: gamma_mat}
    prev_masses: dict[int, int] = {0: m0}
    checked = 0
    for n in (1, 2, 3):
        pn = p ** n
        p_prev = p ** (n - 1)
        # 1. Independent recursive 1-step U_p-splitting from depth n - 1 -> n
        next_rec_mats: dict[int, Mat2] = {}
        rec_masses: dict[int, int] = {}
        for b0, eta in rec_mats.items():
            eA, eB = eta[0]
            eC, eD = eta[1]
            inv_eA = pow(eA % p, -1, p)
            for a1 in range(p):
                b1 = ((eB + a1 * eD) * inv_eA) % p
                num1 = eB + a1 * eD - b1 * (eA + a1 * eC)
                _check(num1 % p == 0, f"Recursive 1-step division failed p={p}, {label}, n={n}")
                eta_child: Mat2 = ((eA + a1 * eC, num1 // p), (p * eC, eD - b1 * eC))
                b_child = b0 + p_prev * b1
                next_rec_mats[b_child] = eta_child
                rec_masses[b_child] = phi_dd_ell2(p, eta_child)
        _check(len(next_rec_mats) == pn, f"Recursive 1-step map not bijective p={p}, {label}, n={n}")

        # 2. Direct depth-n closed-form intertwining gamma_{a,n}
        direct_mats: dict[int, Mat2] = {}
        direct_masses: dict[int, int] = {}
        for a in range(pn):
            b = ((B + a * D) * pow((A + a * C) % pn, -1, pn)) % pn
            num = B + a * D - b * (A + a * C)
            _check(num % pn == 0, f"Bruhat-Tits division failed p={p}, {label}, n={n}, a={a}")
            gam_a: Mat2 = ((A + a * C, num // pn), (pn * C, D - b * C))
            _check(gam_a[1][0] % (2 * p) == 0, f"gam_a not in Gamma_0({2*p})")
            direct_mats[b] = gam_a
            direct_masses[b] = phi_dd_ell2(p, gam_a)
        _check(len(direct_masses) == pn, "Coset map not bijective mod p^n")

        # 3. Exact per-ball matrix and mass comparison (recursive vs direct, and vs candidate if supplied)
        masses = candidate_masses_by_depth[n] if (candidate_masses_by_depth and n in candidate_masses_by_depth) else direct_masses
        for b in range(pn):
            _check(
                next_rec_mats[b] == direct_mats[b],
                f"Recursive vs direct matrix mismatch p={p}, {label}, n={n}, b={b}",
            )
            _check(
                masses[b] == rec_masses[b],
                f"Per-ball mass mismatch vs recursive 1-step transfer p={p}, {label}, n={n}, b={b}",
            )
        checked += pn

        # 4. Exact finite additivity n - 1 -> n (including depth 0 -> 1) and Riemann-Stieltjes moments 0..4
        for b0 in range(p_prev):
            s_sub = sum(masses[b0 + k * p_prev] for k in range(p))
            _check(s_sub == prev_masses[b0], f"Ball finite additivity failed p={p}, {label}, n={n}")
        for j in range(5):
            rs = sum((b ** j) * m for b, m in masses.items())
            _check((rs - mu_moments[j]) % pn == 0, f"Riemann-Stieltjes mismatch p={p}, {label}, n={n}, j={j}")

        rec_mats = next_rec_mats
        prev_masses = masses
    return checked


def certify_act1_measure_comparison() -> dict[str, Any]:
    """Certify Act I:
    1. Exact Bruhat-Tits ball masses at depths n = 0, 1, 2, 3 on BOTH Chart 1 (Z_p, via gamma_{a,n})
       AND Chart 2 (W_p(Z_p), via independently computed (gamma^W)_{a',n}) for ALL Kulkarni
       generators of Gamma_0(2p) (p in {3, 5, 7}): independent recursive 1-step per-ball matrix
       and mass verification, exact finite additivity, and Riemann-Stieltjes agreement (5,774 balls).
    2. Exact integer matrices U_p and W_p on Hom(Gamma_0(2p)/{+-I}, Z) verifying
       (U_p - I)(U_p - p I) = 0, W_p^2 = I, (W_p + I)(U_p - p I) = 0, (U_p - I)(W_p - I) = 0,
       and ker(U_p - I) = ker(W_p + I) (canonical uniqueness of the weight-(2+eps) correction)."""
    import sympy as sp

    out: dict[str, Any] = {}
    for p in (3, 5, 7):
        coc = OverconvergentEisensteinCocycle(p, prec=6, guard=5)
        coc.lift(max_iters=45)
        inf_gens = [nm for nm in coc.gen_names if nm not in coc.elliptic_names]
        idx_map = {nm: i for i, nm in enumerate(inf_gens)}
        dim = len(inf_gens)

        finite_balls = 0
        comp_balls = 0
        for nm in coc.gen_names:
            gamma = coc.gen_mat[nm]
            finite_balls += verify_chart_bruhat_tits_balls(p, gamma, coc.kappa[nm], f"{nm}:chart1")
            gamma_W = conj_Wp(p, gamma)
            mu_W = coc.eval_gamma(gamma_W)
            comp_balls += verify_chart_bruhat_tits_balls(p, gamma_W, mu_W, f"{nm}:chart2_W")

        # 2. Exact integer U_p and W_p matrices on Hom(Gamma_0(2p)/{+-I}, Z)
        def word_abel(w: list[str]) -> list[int]:
            v = [0] * dim
            for tok in w:
                if tok in idx_map:
                    v[idx_map[tok]] += 1
                elif tok.endswith("i") and tok[:-1] in idx_map:
                    v[idx_map[tok[:-1]]] -= 1
            return v

        M_Up: list[list[int]] = []
        M_Wp: list[list[int]] = []
        for nm in inf_gens:
            gamma = coc.gen_mat[nm]
            A, B = gamma[0]
            C, D = gamma[1]
            invA = pow(A % p, -1, p)
            row = [0] * dim
            for a in range(p):
                b = ((B + a * D) * invA) % p
                num = B + a * D - b * (A + a * C)
                gam_a = ((A + a * C, num // p), (p * C, D - b * C))
                wa = word_abel(coc.factor_word(gam_a))
                for j in range(dim):
                    row[j] += wa[j]
            M_Up.append(row)
            M_Wp.append(word_abel(coc.factor_word(conj_Wp(p, gamma))))

        U = sp.Matrix(M_Up)
        W = sp.Matrix(M_Wp)
        I_m = sp.eye(dim)
        _check((U - I_m) * (U - p * I_m) == sp.zeros(dim, dim), f"(U-I)(U-pI) != 0 for p={p}")
        _check(W * W == I_m, f"W^2 != I for p={p}")
        _check((W + I_m) * (U - p * I_m) == sp.zeros(dim, dim), f"(W+I)(U-pI) != 0 for p={p}")
        _check((U - I_m) * (W - I_m) == sp.zeros(dim, dim), f"(U-I)(W-I) != 0 for p={p}")
        ker_u1 = (U - I_m).nullspace()
        ker_wm1 = (W + I_m).nullspace()
        _check(len(ker_u1) == len(ker_wm1) == dim - 1, f"Unexpected eigenspace dim for p={p}")
        _check(all((W + I_m) * v == sp.zeros(dim, 1) for v in ker_u1), "ker(U-I) not in ker(W+I)")
        _check(all((U - I_m) * v == sp.zeros(dim, 1) for v in ker_wm1), "ker(W+I) not in ker(U-I)")

        out[f"Gamma0_{2*p}_p{p}"] = {
            "p": p,
            "level": 2 * p,
            "generators_checked": coc.gen_names,
            "depths_checked": [1, 2, 3],
            "finite_chart_balls_checked": finite_balls,
            "complementary_chart_balls_checked": comp_balls,
            "total_bruhat_tits_balls_checked": finite_balls + comp_balls,
            "both_charts_verified": True,
            "recursive_per_ball_verified": True,
            "finite_additivity_verified": True,
            "riemann_stieltjes_moments_0_to_4_verified": True,
            "hom_rank": dim,
            "infinite_order_basis": inf_gens,
            "U_p_matrix": M_Up,
            "W_p_matrix": M_Wp,
            "spectral_identities_verified": True,
            "ker_Up1_equals_ker_Wp_neg1": True,
            "dim_Up1_Wp_neg1": len(ker_u1),
        }
    return out


# =============================================================================
# 3. Act II: First-Order Weight-(2+eps) Overconvergent Cocycle & Teichmuller Cochain
# =============================================================================

class WeightDeformedEisensteinCocycle:
    """First-order weight-(2+eps) overconvergent Eisenstein right 1-cocycle
    (kappa_0, kappa_1) in the Sigma_0(p)-stable mixed quotient D_{2+eps}(Z_p) / F^{work_M, M}
    (where F^{K,M} = Fil^K D(Z_p) + eps Fil^M D(Z_p) with K - floor(log_p K) >= M)
    on Gamma_0(2p)/{+-I}, p in {3, 5, 7}, equipped with the finite-order Teichmuller cochain tau_p."""

    def __init__(self, p: int, prec: int, guard: int = 6):
        _check(p in (3, 5, 7), f"Expected p in (3, 5, 7), got {p}")
        _check(prec >= 6 and guard >= 4, f"Invalid prec={prec}, guard={guard}")
        self.p = p
        self.prec = prec
        self.guard = guard
        self.M = prec + guard
        # Extra working precision absorbing log_p denominators v_p(m) across m < work_M
        self.work_M = self.M + _floor_log_base(self.M + 10, p) + 5
        self.K = self.work_M
        self.mod = p ** self.work_M
        _check(
            self.M - _floor_log_base(self.M, p) >= self.prec,
            f"Insufficient guard for p={p}, prec={prec}, M={self.M}",
        )
        _check(
            self.work_M - _floor_log_base(self.work_M, p) >= self.M,
            f"Insufficient logarithmic twist guard work_M={self.work_M} for M={self.M}, p={p}",
        )

        # Lift Paper 09's weight-2 cocycle to full work_M
        self.coc0 = OverconvergentEisensteinCocycle(p, prec=self.M, guard=self.work_M - self.M)
        self.coc0.lift(max_iters=100)
        self.gen_names: list[str] = self.coc0.gen_names
        self.elliptic_names: list[str] = self.coc0.elliptic_names
        self.gen_mat: dict[str, Mat2] = self.coc0.gen_mat
        self.factor_word = self.coc0.factor_word

        self.kappa0: dict[str, list[int]] = {nm: self.coc0.kappa[nm][:] for nm in self.gen_names}
        self.kappa1: dict[str, list[int]] = {nm: [0] * self.K for nm in self.gen_names}
        self._s_cache: dict[Mat2, list[int]] = {}
        self._s_pows_cache: dict[Mat2, list[list[tuple[int, int]]]] = {}
        self._L_cache: dict[Mat2, list[int]] = {}
        self.lift_iterations: int = 0
        self._lifted: bool = False
        self.obstruction_e1_rho_b_zero_mod_pM: bool = False

        # Exact order-2 elliptic seed lift: mu1[E] = -(1/2) * (mu0 |_eps E)
        # Checked in the exact Sigma_0(p)-stable mixed quotient D_{2+eps}(Z_p)/F^{K,M}:
        # base component kappa0 mod Fil^K (K = work_M), derivative component kappa1 mod Fil^M.
        inv2 = pow(2, -1, self.mod)
        for enm in self.elliptic_names:
            E = self.gen_mat[enm]
            eps_part = self.act_eps_only(self.kappa0[enm], E)
            self.kappa1[enm] = [(-inv2 * x) % self.mod for x in eps_part]
            chk0, chk1 = self.act_pair((self.kappa0[enm], self.kappa1[enm]), E)
            for j in range(self.K):
                _check(
                    (self.kappa0[enm][j] + chk0[j]) % (p ** (self.K - j)) == 0,
                    f"Elliptic order-2 base seed check failed on {enm} mod Fil^{self.K} at j={j}",
                )
            for j in range(self.M):
                _check(
                    (self.kappa1[enm][j] + chk1[j]) % (p ** (self.M - j)) == 0,
                    f"Elliptic order-2 weight-(2+eps) seed check failed on {enm} mod Fil^{self.M} at j={j}",
                )

        # Verify intrinsic lifting obstruction (p*I - U_p) * rho((U_p - I) kappa1_seed) == 0 mod p^M
        inf_gens = [nm for nm in self.gen_names if nm not in self.elliptic_names]
        idx_map = {nm: i for i, nm in enumerate(inf_gens)}
        dim = len(inf_gens)
        mod_M = p ** self.M
        rho_b: list[int] = []
        M_Up: list[list[int]] = []
        for nm in inf_gens:
            g = self.gen_mat[nm]
            _, n1 = self.apply_Up_to_gen(g)
            rho_b.append((n1[0] - self.kappa1[nm][0]) % mod_M)
            A, B = g[0]
            C, D = g[1]
            invA = pow(A % p, -1, p)
            row = [0] * dim
            for a in range(p):
                b_i = ((B + a * D) * invA) % p
                num = B + a * D - b_i * (A + a * C)
                gam_a = ((A + a * C, num // p), (p * C, D - b_i * C))
                for tok in self.factor_word(gam_a):
                    if tok in idx_map:
                        row[idx_map[tok]] += 1
                    elif tok.endswith("i") and tok[:-1] in idx_map:
                        row[idx_map[tok[:-1]]] -= 1
            M_Up.append(row)
        obs_ok = True
        for i in range(dim):
            uv_i = sum(M_Up[i][j] * rho_b[j] for j in range(dim))
            if (p * rho_b[i] - uv_i) % mod_M != 0:
                obs_ok = False
        _check(obs_ok, f"Intrinsic weight-(2+eps) obstruction (pI - U_{p})*rho(b) != 0 mod p^{self.M}")
        self.obstruction_e1_rho_b_zero_mod_pM = obs_ok

        # Transfer computes the canonical derivative sum before iteration.
        # b is a homomorphism, so a word only needs the signed letter counts.
        self._seed_derivative = {k: v.copy() for k, v in self.kappa1.items()}
        self._mass_defect = dict(zip(inf_gens, rho_b, strict=True))
        self._period = (self._defect(conj_Wp(p, self.gen_mat["T"]))
                        * pow(1-p, -1, mod_M)) % mod_M

    def _defect(self, h: Mat2) -> int:
        return sum(-self._mass_defect.get(t[:-1], 0) if t.endswith("i")
                   else self._mass_defect.get(t, 0) for t in self.factor_word(h))

    def derivative_sum_from_seed(self, h: Mat2) -> int:
        """Evaluate the two derivative masses using only the initial seed."""
        t = self.eval_word(self.factor_word(h), self._seed_derivative)[1][0]
        tw = self.eval_word(self.factor_word(conj_Wp(self.p, h)), self._seed_derivative)[1][0]
        return (t + tw + self._defect(h) + self._period*dr_d(2, h)) % self.p**self.M

    def _s_coeffs(self, gamma: Mat2) -> list[int]:
        if gamma in self._s_cache:
            return self._s_cache[gamma]
        a, b = gamma[0]
        c, d = gamma[1]
        mod = self.mod
        K = self.K
        _check(a % self.p != 0 and c % self.p == 0, "Matrix not in Sigma_0(p)")
        inva = pow(a, -1, mod)
        r = (-c * inva) % mod
        ba = (b * inva) % mod
        da = (d * inva) % mod
        s = [0] * K
        s[0] = ba
        coeff1 = (da + ba * r) % mod
        rp = 1
        for m in range(1, K):
            s[m] = (coeff1 * rp) % mod
            rp = (rp * r) % mod
            if rp == 0:
                break
        self._s_cache[gamma] = s
        return s

    def _L_coeffs(self, gamma: Mat2) -> list[int]:
        """Power series coefficients L[m] of log_p(a + cz) = log_p(a) - sum_{m>=1} (r^m / m) z^m."""
        if gamma in self._L_cache:
            return self._L_cache[gamma]
        a, _ = gamma[0]
        c, _ = gamma[1]
        p = self.p
        mod = self.mod
        K = self.K
        L = [0] * K
        L[0] = log_p_unit_scalar(a, p, self.work_M)
        if c != 0:
            extra = _floor_log_base(K + 10, p) + 3
            Mbig = mod * (p ** extra)
            r_big = (-c * pow(a, -1, Mbig)) % Mbig
            rp = r_big
            for m in range(1, K):
                if rp == 0:
                    break
                vm = padic_val(m, p)
                pm = p ** vm
                _check(rp % pm == 0, f"log_p(a+cz) r^{m} not divisible by p^{vm}")
                inv_m = pow(m // pm, -1, Mbig)
                L[m] = (-((rp // pm) * inv_m)) % mod
                rp = (rp * r_big) % Mbig
        self._L_cache[gamma] = L
        return L

    def _s_powers(self, gamma: Mat2) -> list[list[tuple[int, int]]]:
        """Cache sparse (index, coeff) representations of s_gamma(z)^j (j = 1..K-1) mod p^work_M."""
        if gamma in self._s_pows_cache:
            return self._s_pows_cache[gamma]
        mod = self.mod
        K = self.K
        s = self._s_coeffs(gamma)
        s_sparse = [(m, sm) for m, sm in enumerate(s) if sm]
        pows: list[list[tuple[int, int]]] = []
        cur = s[:]
        for j in range(1, K):
            pows.append([(i, ci) for i, ci in enumerate(cur) if ci])
            if j + 1 < K:
                nxt = [0] * K
                for i, ci in enumerate(cur):
                    if ci:
                        lim = K - i
                        for m, sm in s_sparse:
                            if m < lim:
                                nxt[i + m] += ci * sm
                cur = [x % mod for x in nxt]
        self._s_pows_cache[gamma] = pows
        return pows

    def act0(self, mu: list[int], gamma: Mat2) -> list[int]:
        mod = self.mod
        K = self.K
        pows = self._s_powers(gamma)
        out = [0] * K
        out[0] = mu[0] % mod
        for j in range(1, K):
            out[j] = sum(ci * mu[i] for i, ci in pows[j - 1]) % mod
        return out

    def act_eps_only(self, mu0: list[int], gamma: Mat2) -> list[int]:
        """O(K^2) evaluation of (mu0 |_eps gamma)(z^j) = mu0(log_p(a + cz) * s_gamma(z)^j)."""
        mod = self.mod
        K = self.K
        pows = self._s_powers(gamma)
        L = self._L_coeffs(gamma)
        L_sparse = [(m, lm) for m, lm in enumerate(L) if lm]
        w = [0] * K
        for i in range(K):
            lim = K - i
            acc = 0
            for m, lm in L_sparse:
                if m < lim:
                    acc += lm * mu0[i + m]
            w[i] = acc % mod
        out = [0] * K
        out[0] = w[0]
        for j in range(1, K):
            out[j] = sum(ci * w[i] for i, ci in pows[j - 1]) % mod
        return out

    def act_pair(self, pair: tuple[list[int], list[int]], gamma: Mat2) -> tuple[list[int], list[int]]:
        mu0, mu1 = pair
        mod = self.mod
        out0 = self.act0(mu0, gamma)
        o1a = self.act0(mu1, gamma)
        o1b = self.act_eps_only(mu0, gamma)
        return out0, [(x + y) % mod for x, y in zip(o1a, o1b)]

    def eval_word0(self, word: list[str]) -> list[int]:
        mod = self.mod
        acc0 = [0] * self.K
        for tok in word:
            g = self.gen_mat[tok]
            if tok.endswith("i") and tok[:-1] in self.kappa0:
                v0 = [(-x) % mod for x in self.act0(self.kappa0[tok[:-1]], g)]
            else:
                v0 = self.kappa0[tok]
            a0 = self.act0(acc0, g)
            acc0 = [(x + y) % mod for x, y in zip(a0, v0)]
        return acc0

    def eval_gamma0(self, G: Mat2) -> list[int]:
        return self.eval_word0(self.factor_word(G))

    def eval_word(self, word: list[str], derivative: dict[str, list[int]] | None = None) -> tuple[list[int], list[int]]:
        if derivative is None:
            derivative = self.kappa1
        mod = self.mod
        acc0 = [0] * self.K
        acc1 = [0] * self.K
        for tok in word:
            g = self.gen_mat[tok]
            if tok.endswith("i") and tok[:-1] in self.kappa0:
                base = tok[:-1]
                v0, v1 = self.act_pair((self.kappa0[base], derivative[base]), g)
                v0 = [(-x) % mod for x in v0]
                v1 = [(-x) % mod for x in v1]
            else:
                v0, v1 = self.kappa0[tok], derivative[tok]
            a0, a1 = self.act_pair((acc0, acc1), g)
            acc0 = [(x + y) % mod for x, y in zip(a0, v0)]
            acc1 = [(x + y) % mod for x, y in zip(a1, v1)]
        return acc0, acc1

    def eval_gamma(self, G: Mat2) -> tuple[list[int], list[int]]:
        return self.eval_word(self.factor_word(G))

    def eval_teichmuller_cochain(self, G: Mat2, mod_out: int) -> int:
        """Exact finite-order Teichmuller central-extension cochain tau_p(gamma) in mu_{(p-1)/2}(Z_p)
        obeying tau_p(g1 * g2) = tau_p(g1) * tau_p(g2) * omega_p(a(g2))^(2 * phi(g1)) with tau_p(gen) = 1.
        For p = 3: identically 1. For p = 5: values in {+-1}. For p = 7: values in mu_3(Z_7)."""
        p = self.p
        if p == 3:
            return 1
        word = self.factor_word(G)
        # Compute prec_out from mod_out = p^e
        e_out = padic_val(mod_out, p)
        _check(mod_out == p ** e_out, "mod_out must be a power of p")
        p_lift_exp = p ** (e_out - 1)

        def teich_sq(a_val: int) -> int:
            return pow((a_val * a_val) % mod_out, p_lift_exp, mod_out)

        acc = 1
        phi_acc = 0
        for tok in word:
            g = self.gen_mat[tok]
            if tok.endswith("i") and tok[:-1] in self.kappa0:
                base = tok[:-1]
                gb = self.gen_mat[base]
                phi_gb = phi_dd_ell2(p, gb)
                t_tok = pow(teich_sq(g[0][0]), -phi_gb, mod_out)
                phi_tok = -phi_gb
            else:
                t_tok = 1
                phi_tok = phi_dd_ell2(p, g)
            acc = (acc * t_tok * pow(teich_sq(g[0][0]), phi_acc, mod_out)) % mod_out
            phi_acc += phi_tok
        return acc

    def apply_Up_to_gen(self, gamma: Mat2) -> tuple[list[int], list[int]]:
        p = self.p
        mod = self.mod
        A, B = gamma[0]
        C, D = gamma[1]
        invA = pow(A % p, -1, p)
        tot0 = [0] * self.K
        tot1 = [0] * self.K
        for a in range(p):
            b = ((B + a * D) * invA) % p
            num = B + a * D - b * (A + a * C)
            _check(num % p == 0, "Coset division remainder nonzero")
            gam_a: Mat2 = ((A + a * C, num // p), (p * C, D - b * C))
            gb: Mat2 = ((1, b), (0, p))
            v0, v1 = self.eval_gamma(gam_a)
            act_v0 = self.act0(v0, gb)
            act_v1 = self.act0(v1, gb)
            tot0 = [(x + y) % mod for x, y in zip(tot0, act_v0)]
            tot1 = [(x + y) % mod for x, y in zip(tot1, act_v1)]
        return tot0, tot1

    def lift(self, max_iters: int = 80) -> int:
        p = self.p
        for it in range(1, max_iters + 1):
            new1: dict[str, list[int]] = {}
            conv = True
            for nm in self.gen_names:
                _, n1 = self.apply_Up_to_gen(self.gen_mat[nm])
                new1[nm] = n1
                for j in range(self.M):
                    if (n1[j] - self.kappa1[nm][j]) % (p ** (self.M - j)) != 0:
                        conv = False
            self.kappa1 = new1
            if conv:
                self.lift_iterations = it
                self._lifted = True
                return it
        raise RuntimeError(f"Weight-(2+eps) U_{p} lift did not converge in {max_iters} iterations!")

    def check_relations(self) -> dict[str, Any]:
        """Verify U_p fixed point, elliptic order-2 relations, parabolic vanishing kappa1(T) = 0,
        non-generator weight-(2+eps) right 1-cocycle law in D_{2+eps}(Z_p)/F^{work_M,M}, and the
        Teichmuller central-extension cochain multiplication law on non-generator pairs."""
        _check(self._lifted, "Cocycle must be lifted before checking relations")
        p = self.p

        def equal_mod_fil(x: list[int], y: list[int], depth: int) -> bool:
            return all((x[j] - y[j]) % (p ** (depth - j)) == 0 for j in range(depth))

        def sum_zero_mod_fil(x: list[int], y: list[int], depth: int) -> bool:
            return all((x[j] + y[j]) % (p ** (depth - j)) == 0 for j in range(depth))

        # 1. Fixed point in exact mixed quotient D_{2+eps}(Z_p)/F^{K,M}: kappa0 mod Fil^K, kappa1 mod Fil^M
        fixed_ok = True
        for nm in self.gen_names:
            n0, n1 = self.apply_Up_to_gen(self.gen_mat[nm])
            if not (equal_mod_fil(n0, self.kappa0[nm], self.K) and equal_mod_fil(n1, self.kappa1[nm], self.M)):
                fixed_ok = False
        _check(fixed_ok, f"Weight-(2+eps) U_{p} fixed point failed mod F^{{{self.K},{self.M}}}")

        # 2. Elliptic order-2 relations in D_{2+eps}(Z_p)/F^{K,M}
        elliptic_ok = True
        for enm in self.elliptic_names:
            E = self.gen_mat[enm]
            c0, c1 = self.act_pair((self.kappa0[enm], self.kappa1[enm]), E)
            if not (sum_zero_mod_fil(self.kappa0[enm], c0, self.K) and sum_zero_mod_fil(self.kappa1[enm], c1, self.M)):
                elliptic_ok = False
        _check(elliptic_ok, f"Weight-(2+eps) elliptic relations failed mod F^{{{self.K},{self.M}}}")

        # 3. Parabolic vanishing kappa0(T) = 0 mod Fil^K and kappa1(T) = 0 mod Fil^M
        parabolic_zero = (
            all(self.kappa0["T"][j] % (p ** (self.K - j)) == 0 for j in range(self.K))
            and all(self.kappa1["T"][j] % (p ** (self.M - j)) == 0 for j in range(self.M))
        )
        _check(parabolic_zero, f"kappa(T) != 0 mod F^{{{self.K},{self.M}}}")

        # 4. Non-generator right 1-cocycle spot checks in D_{2+eps}(Z_p)/F^{K,M}
        G1, G2, T = self.gen_mat["G1"], self.gen_mat["G2"], self.gen_mat["T"]
        test_pairs = [
            (mat_mul(G1, G2), mat_mul(T, G1)),
            (mat_mul(G2, T), mat_mul(mat_inv(G1), G2)),
        ]
        cocycle_ok = True
        for g1, g2 in test_pairs:
            l0, l1 = self.eval_gamma(mat_mul(g1, g2))
            v1_0, v1_1 = self.eval_gamma(g1)
            v2_0, v2_1 = self.eval_gamma(g2)
            a0, a1 = self.act_pair((v1_0, v1_1), g2)
            rhs0 = [(a0[j] + v2_0[j]) for j in range(self.K)]
            rhs1 = [(a1[j] + v2_1[j]) for j in range(self.M)]
            if not (equal_mod_fil(l0, rhs0, self.K) and equal_mod_fil(l1, rhs1, self.M)):
                cocycle_ok = False
        _check(cocycle_ok, f"Weight-(2+eps) right 1-cocycle spot check failed mod F^{{{self.K},{self.M}}}")

        # 5. Teichmuller central-extension cochain law spot check on test_pairs
        mod_out = p ** self.prec
        e_out = self.prec
        teich_law_ok = True
        for g1, g2 in test_pairs:
            lhs = self.eval_teichmuller_cochain(mat_mul(g1, g2), mod_out)
            t1 = self.eval_teichmuller_cochain(g1, mod_out)
            t2 = self.eval_teichmuller_cochain(g2, mod_out)
            a2 = g2[0][0]
            om2_sq = pow((a2 * a2) % mod_out, p ** (e_out - 1), mod_out)
            rhs = (t1 * t2 * pow(om2_sq, phi_dd_ell2(p, g1), mod_out)) % mod_out
            if lhs != rhs:
                teich_law_ok = False
        _check(teich_law_ok, "Teichmuller central-extension cochain law failed")

        return {
            "p": p,
            "level": 2 * p,
            "prec": self.prec,
            "guard": self.guard,
            "M_filtration": self.M,
            "work_M": self.work_M,
            "log_shift_guard_verified": (self.work_M - _floor_log_base(self.work_M, p) >= self.M),
            "obstruction_e1_rho_b_zero_mod_pM": self.obstruction_e1_rho_b_zero_mod_pM,
            "lift_iterations": self.lift_iterations,
            "generators": self.gen_names,
            "elliptic_generators": self.elliptic_names,
            "Up_fixed_point_mod_FilM": fixed_ok,
            "base_component_verified_mod_FilK": True,
            "elliptic_relations_mod_FilM": elliptic_ok,
            "parabolic_T_zero_mod_FilM": parabolic_zero,
            "right_cocycle_spot_checks_mod_FilM": cocycle_ok,
            "teichmuller_cochain_law_verified": teich_law_ok,
        }

    def integrate_unprojected_full(
        self, gamma: Mat2, Kq_full: QpQuad, tau: tuple[int, int]
    ) -> tuple[tuple[int, int], tuple[int, int], int]:
        """Compute:
            u_inv(gamma, tau)      = u_unp(gamma, tau) * exp_p(mu1_gamma(1) + mu1_{W_p gamma W_p^-1}(1))
            u_inv_full(gamma, tau) = tau_p(gamma) * u_inv(gamma, tau)
        modulo p^prec, returning (u_inv_full, u_inv, m1_sum_mod_prec).
        u_inv_full is literally Gamma_0(2p)-conjugation invariant (zero root-of-unity drift)
        and satisfies u_inv_full / conj(u_inv_full) == u_p^{Paper 09}(gamma, tau) identically."""
        _check(self._lifted and Kq_full.prec == self.M, "Cocycle must be lifted with Kq_full.prec == self.M")
        p = self.p
        _check(tau[1] % p != 0, "One-level integration requires tau reducing to F_{p^2} \\ F_p")
        mod_full = Kq_full.M
        mod_out = p ** self.prec

        mu0_Zp, mu1_Zp = self.eval_gamma(gamma)
        w_gam = conj_Wp(p, gamma)
        mu0_W, mu1_W = self.eval_gamma(w_gam)
        m0_Zp = phi_dd_ell2(p, gamma)
        m0_W = phi_dd_ell2(p, w_gam)
        _check(m0_Zp + m0_W == 0, "Total integer mass nonzero on P^1(Q_p)")
        _check(
            (mu0_Zp[0] - m0_Zp) % mod_full == 0 and (mu0_W[0] - m0_W) % mod_full == 0,
            "Zeroth moment mismatch against phi_dd_ell2",
        )

        A, B = gamma[0]
        C, D_mat = gamma[1]
        invA = pow(A % p, -1, p)

        def mult_int_disc(mu_d: list[int], m0_exact: int, c0: tuple[int, int], c1: tuple[int, int]) -> tuple[int, int]:
            base = Kq_full.pow(c0, m0_exact)
            ratio = Kq_full.mul(c1, Kq_full.inv(c0))
            log_acc = (0, 0)
            rpow = ratio
            for j in range(1, self.M):
                vj = padic_val(j, p)
                pj = p ** vj
                inv_j = pow(j // pj, -1, mod_full)
                _check(rpow[0] % pj == 0 and rpow[1] % pj == 0, f"log_p division failed at j={j}")
                ra = ((rpow[0] // pj) * inv_j) % mod_full
                rb = ((rpow[1] // pj) * inv_j) % mod_full
                sgn = 1 if (j & 1) else -1
                mj = mu_d[j] % mod_full
                log_acc = (
                    (log_acc[0] + sgn * ra * mj) % mod_full,
                    (log_acc[1] + sgn * rb * mj) % mod_full,
                )
                rpow = Kq_full.mul(rpow, ratio)
                if rpow == (0, 0):
                    break
            return Kq_full.mul(base, exp_p_exact(Kq_full, log_acc))

        prod = (1, 0)
        m0_fin_sum = 0
        for a_idx in range(p):
            b_idx = ((B + a_idx * D_mat) * invA) % p
            num = B + a_idx * D_mat - b_idx * (A + a_idx * C)
            _check(num % p == 0, "Integrate coset division failed")
            gam_a: Mat2 = ((A + a_idx * C, num // p), (p * C, D_mat - b_idx * C))
            mu_a = self.eval_gamma0(gam_a)
            m0_a = phi_dd_ell2(p, gam_a)
            m0_fin_sum += m0_a
            c0_n = ((-b_idx - tau[0]) % mod_full, (-tau[1]) % mod_full)
            c1_n = ((-p) % mod_full, 0)
            prod = Kq_full.mul(prod, mult_int_disc(mu_a, m0_a, c0_n, c1_n))
        _check(m0_fin_sum + m0_W == 0, "Exact disc masses do not sum to zero")

        h = (p + 1) // 2
        c0_wn = ((h - p * tau[0]) % mod_full, (-p * tau[1]) % mod_full)
        c1_wn = ((p - 2 * p * tau[0]) % mod_full, (-2 * p * tau[1]) % mod_full)
        prod = Kq_full.mul(prod, mult_int_disc(mu0_W, m0_W, c0_wn, c1_wn))

        m1_sum = (mu1_Zp[0] + mu1_W[0]) % mod_full
        _check(m1_sum % p == 0, f"m1_Zp(1) + m1_W(1) not divisible by p={p}")
        corr = exp_p_exact(Kq_full, (m1_sum, 0))
        u_inv_full_prec = Kq_full.mul(prod, corr)
        u_inv = (u_inv_full_prec[0] % mod_out, u_inv_full_prec[1] % mod_out)

        tau_p_val = self.eval_teichmuller_cochain(gamma, mod_out)
        u_inv_full = ((u_inv[0] * tau_p_val) % mod_out, (u_inv[1] * tau_p_val) % mod_out)
        return u_inv_full, u_inv, m1_sum % mod_out


# =============================================================================
# 4. Act III: 8 Non-Torsion Odd-Genus Gross-Stark p-Units, Complementary D_16
#    Unit at D = 905, H_{777}^+ Completion, & 96/96 Unprojected Certification
# =============================================================================

CERTIFIED_GENUS_UNIT_SPECS: list[dict[str, Any]] = [
    {
        "id": "p5_D473_m11", "parent_id": "p5_D473", "p": 5, "D": 473,
        "d_split": -11, "d_inert": -43, "a": 5, "b": -1, "k_pow": 1, "m_disc": 3,
        "h_split": 1, "ord_p_in_cl": 1,
    },
    {
        "id": "p5_D777_m259", "parent_id": "p5_D777", "p": 5, "D": 777,
        "d_split": -259, "d_inert": -3, "a": 25, "b": -13, "k_pow": 2, "m_disc": 3,
        "h_split": 4, "ord_p_in_cl": 4,
    },
    {
        "id": "p5_D777_m111", "parent_id": "p5_D777", "p": 5, "D": 777,
        "d_split": -111, "d_inert": -7, "a": 625, "b": 1102, "k_pow": 4, "m_disc": 56,
        "h_split": 8, "ord_p_in_cl": 8,
    },
    {
        "id": "p5_D817_m19", "parent_id": "p5_D817", "p": 5, "D": 817,
        "d_split": -19, "d_inert": -43, "a": 5, "b": 9, "k_pow": 1, "m_disc": 1,
        "h_split": 1, "ord_p_in_cl": 1,
    },
    {
        "id": "p5_D897_m299", "parent_id": "p5_D897", "p": 5, "D": 897,
        "d_split": -299, "d_inert": -3, "a": 625, "b": -613, "k_pow": 4, "m_disc": 63,
        "h_split": 8, "ord_p_in_cl": 8,
    },
    {
        "id": "p5_D897_m39", "parent_id": "p5_D897", "p": 5, "D": 897,
        "d_split": -39, "d_inert": -23, "a": 25, "b": 2, "k_pow": 2, "m_disc": 8,
        "h_split": 4, "ord_p_in_cl": 4,
    },
    {
        "id": "p5_D993_m331", "parent_id": "p5_D993", "p": 5, "D": 993,
        "d_split": -331, "d_inert": -3, "a": 125, "b": -81, "k_pow": 3, "m_disc": 13,
        "h_split": 3, "ord_p_in_cl": 3,
    },
    {
        "id": "p7_D321_m3", "parent_id": "p7_D321", "p": 7, "D": 321,
        "d_split": -3, "d_inert": -107, "a": 7, "b": 13, "k_pow": 1, "m_disc": 3,
        "h_split": 1, "ord_p_in_cl": 1,
    },
]

D905_COMPLEMENTARY_SPEC: dict[str, Any] = {
    "id": "p3_D905_comp",
    "parent_id": "p3_D905",
    "p": 3,
    "D": 905,
    "P_trace": [27, -18, -36, 13, -1],
    "Q_palindromic": [27, -18, 72, -41, 89, -41, 72, -18, 27],
    "lc_power": 3,
}


def lift_genus_unit_qp(p: int, a: int, b: int, prec: int) -> tuple[int, int, int]:
    """Independently Newton-Hensel lift the unique p-adic unit part U in Z_p^x of the root
    X = p^k * U (v_p(X) = +k > 0) of a*X^2 + b*X + a = 0 (a = p^k, p nmid b), obeying
    p^(2k) * U^2 + b * U + 1 = 0. Returns (U mod p^prec, k, v_p(f'(U)))."""
    k = padic_val(a, p)
    _check(a == p ** k and k >= 1 and b % p != 0, f"Invalid genus quadratic ({a}, {b}) at p={p}")
    mod = p ** prec
    u = (-pow(b, -1, p)) % p
    cur_m = p
    while cur_m < mod:
        nxt_m = min(cur_m * cur_m, mod)
        f_val = ((p ** (2 * k)) * u * u + b * u + 1) % nxt_m
        df_val = (2 * (p ** (2 * k)) * u + b) % nxt_m
        u = (u - f_val * pow(df_val, -1, nxt_m)) % nxt_m
        cur_m = nxt_m
    _check(((p ** (2 * k)) * u * u + b * u + 1) % mod == 0, "Genus quadratic Hensel check failed")
    df_final = (2 * (p ** (2 * k)) * u + b) % mod
    v_df = padic_val(df_final, p) if df_final else prec
    return u, k, v_df


def _imag_quad_class_number_and_prime_order(d_neg: int, p: int) -> tuple[int, int]:
    """Compute exact class number h(d_neg) via exhaustive positive-definite reduced form count
    and exact order of p_p in Cl(d_neg) via primitive norm equation 4*p^k = x^2 + |d_neg|*y^2."""
    d_abs = -d_neg
    _check(d_neg < 0 and d_neg % 4 == 1, f"Expected negative fundamental disc == 1 mod 4, got {d_neg}")
    forms = []
    for A in range(1, math.isqrt(d_abs // 3) + 1):
        for B in range(-A, A + 1):
            if (B * B + d_abs) % (4 * A) == 0:
                C = (B * B + d_abs) // (4 * A)
                if C >= A and math.gcd(math.gcd(A, abs(B)), C) == 1:
                    if (A == C or abs(B) == A) and B < 0:
                        continue
                    forms.append((A, B, C))
    h_val = len(forms)
    ord_p = None
    for k in range(1, h_val + 1):
        if h_val % k != 0:
            continue
        target = 4 * (p ** k)
        for y in range(1, math.isqrt(target // d_abs) + 1):
            rem = target - d_abs * y * y
            x = math.isqrt(rem)
            if x * x == rem and (x % 2 == y % 2) and (x % p != 0 or y % p != 0):
                # Check (x + y*sqrt(d_neg))/2 is not divisible by any rational integer > 1
                g_xy = math.gcd(x, y)
                if g_xy == 1 or (g_xy == 2 and ((x // 2) + (y // 2)) % 2 == 1 and d_abs % 4 == 3):
                    # Wait: for d_neg == 1 mod 4, O_K = Z[(1+sqrt(d_neg))/2], so (x + y sqrt(d))/2 is
                    # divisible by n > 1 iff n | gcd(x, y) AND (x/n == y/n mod 2).
                    # For g_xy == 2: (x/2 + (y/2) sqrt(d))/1 = x/2 + (y/2) sqrt(d) is in O_K without /2,
                    # and divisible by 1 only if gcd(x/2, y/2) == 1!
                    ord_p = k
                    break
        if ord_p is not None:
            break
    _check(ord_p is not None, f"Could not determine order of p_{p} in Cl({d_neg})")
    return h_val, ord_p


def _rat_reconstruct(a: int, m: int) -> Fraction:
    a %= m
    if a == 0:
        return Fraction(0)
    r0, r1 = m, a
    t0, t1 = 0, 1
    while r1 * r1 * 2 > m:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    return Fraction(r1, t1)


def _mod_pow(poly: list[int], exp: int, f_mon: list[int], mod: int) -> list[int]:
    deg = len(f_mon)
    res = [0] * deg
    res[0] = 1
    base = poly[:]

    def mul(a: list[int], b: list[int]) -> list[int]:
        tmp = [0] * (2 * deg - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        tmp[i + j] = (tmp[i + j] + ai * bj) % mod
        for k in range(2 * deg - 2, deg - 1, -1):
            ck = tmp[k]
            if ck:
                sh = k - deg
                for j in range(deg):
                    tmp[sh + j] = (tmp[sh + j] - ck * f_mon[j]) % mod
        return tmp[:deg]

    e = exp
    while e > 0:
        if e & 1:
            res = mul(res, base)
        base = mul(base, base)
        e >>= 1
    return res


def _reconstruct_galois_action_on_w(
    D: int, Q_desc: list[int], classes_sorted: list[tuple[int, int, int]]
) -> tuple[dict[tuple[int, int, int], tuple[list[Fraction], list[Fraction]]], dict[str, Any]]:
    """Exact CRT reconstruction of Artin arithmetic Frobenius sigma_b(w) = X_b(w) + sqrt(D)*Y_b(w)
    over Cl^+(D), WITH full independent post-reconstruction certification:
      1. Exact polynomial closure Q(X_b(w) + sqrt(D)*Y_b(w)) == 0 in Q[w]/(Q(w))[sqrt(D)] (all classes);
      2. Fresh split-prime arithmetic Frobenius witness ell_fresh > max_crt_ell (disjoint from CRT set)
         verifying X_b(w) + s*Y_b(w) == w^(ell_fresh) mod (ell_fresh, Q(w)) for every class;
      3. Exact narrow-class group homomorphism sigma_{b1} o sigma_{b2} == sigma_{b1 * b2} on all h^+(D)^2 pairs;
      4. Distinctness of reconstructed automorphisms (exact Galois orbit size on K(w))."""
    import sympy as sp

    deg_Q = len(Q_desc) - 1
    Q_asc = list(reversed(Q_desc))
    h_plus = len(classes_sorted)
    x_s = sp.Symbol("x")
    bad = 2 * D * abs(Q_desc[0]) * abs(int(sp.discriminant(sp.Poly(Q_desc, x_s))))
    residues: dict[tuple[int, int, int], tuple[list[int], int]] = {
        cl: ([0] * (2 * deg_Q), 1) for cl in classes_sorted
    }
    max_crt_ell = 2
    for ell in sp.primerange(3, 100000):
        if bad % ell == 0 or kronecker_symbol(D, ell) != 1:
            continue
        s_val = int(sp.sqrt_mod(D, ell))
        B_f = (-s_val) % ell
        if B_f % 2 == 0:
            B_f += ell
        C_f = (B_f * B_f - D) // (4 * ell)
        cl = _gauss_reduce_cycle_id(ell, B_f, C_f, D)
        cl_inv = _gauss_reduce_cycle_id(ell, -B_f, C_f, D)
        if residues[cl][1].bit_length() >= 180 and residues[cl_inv][1].bit_length() >= 180:
            continue
        max_crt_ell = max(max_crt_ell, int(ell))
        inv_lc = pow(Q_asc[deg_Q] % ell, -1, ell)
        f_mon = [(Q_asc[i] * inv_lc) % ell for i in range(deg_Q)]
        x_poly = [0] * deg_Q
        x_poly[1] = 1
        w_frob = _mod_pow(x_poly, ell, f_mon, ell)
        cur_p = x_poly
        for _ in range(h_plus - 1):
            cur_p = _mod_pow(cur_p, ell, f_mon, ell)
        w_inv = cur_p
        _check(_mod_pow(w_inv, ell, f_mon, ell) == x_poly, f"Frobenius order failed at ell={ell}")
        inv2 = pow(2, -1, ell)
        inv2s = pow((2 * s_val) % ell, -1, ell)
        pairs = [(cl, w_frob, w_inv, s_val)]
        if cl_inv != cl:
            pairs.append((cl_inv, w_inv, w_frob, (-s_val) % ell))
        for target_cl, A_poly, L_poly, _ in pairs:
            vec, mod_cur = residues[target_cl]
            if mod_cur.bit_length() >= 180:
                continue
            r_vec = [((A_poly[i] + L_poly[i]) * inv2) % ell for i in range(deg_Q)] + [
                ((A_poly[i] - L_poly[i]) * inv2s) % ell for i in range(deg_Q)
            ]
            inv_m = pow(mod_cur % ell, -1, ell)
            new_vec = [y + mod_cur * (((z - y) * inv_m) % ell) for y, z in zip(vec, r_vec)]
            residues[target_cl] = (new_vec, mod_cur * ell)
        if min(v[1].bit_length() for v in residues.values()) >= 180:
            break

    # Exact Q[w]/(Q(w)) arithmetic helpers
    q_mon = [Fraction(Q_asc[i], Q_asc[deg_Q]) for i in range(deg_Q)]
    zero_Q = [Fraction(0)] * deg_Q

    def _q_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        return [x + y for x, y in zip(a, b)]

    def _q_scale(c: Fraction, a: list[Fraction]) -> list[Fraction]:
        return [c * x for x in a]

    def _q_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        tmp = [Fraction(0)] * (2 * deg_Q - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        tmp[i + j] += ai * bj
        for k in range(2 * deg_Q - 2, deg_Q - 1, -1):
            ck = tmp[k]
            if ck:
                for i in range(deg_Q):
                    tmp[k - deg_Q + i] -= ck * q_mon[i]
                tmp[k] = Fraction(0)
        return tmp[:deg_Q]

    act: dict[tuple[int, int, int], tuple[list[Fraction], list[Fraction]]] = {}
    den_bad = bad
    for cl in classes_sorted:
        vec, mod_cur = residues[cl]
        _check(mod_cur.bit_length() >= 180, f"Insufficient CRT modulus for class {cl}")
        recon = [_rat_reconstruct(y, mod_cur) for y in vec]
        X_coeffs, Y_coeffs = recon[:deg_Q], recon[deg_Q:]
        for fr in X_coeffs + Y_coeffs:
            den_bad = math.lcm(den_bad, fr.denominator)

        # 1. Exact algebraic closure Q(X_b(w) + sqrt(D)*Y_b(w)) == 0 in Q[w]/(Q(w))[sqrt(D)]
        acc_a, acc_d = zero_Q[:], zero_Q[:]
        for coeff in Q_desc:
            na = _q_add(_q_mul(acc_a, X_coeffs), _q_scale(Fraction(D), _q_mul(acc_d, Y_coeffs)))
            na[0] += coeff
            nd = _q_add(_q_mul(acc_a, Y_coeffs), _q_mul(acc_d, X_coeffs))
            acc_a, acc_d = na, nd
        _check(acc_a == zero_Q and acc_d == zero_Q, f"Exact Q(sigma_b(w)) = 0 failed for class {cl}")
        act[cl] = (X_coeffs, Y_coeffs)

    # 2. Independent FRESH split-prime Frobenius witnesses (ell_fresh > max_crt_ell, disjoint from CRT!)
    fresh_witnesses: dict[tuple[int, int, int], tuple[int, int]] = {}
    for ell in sp.primerange(max_crt_ell + 1, max_crt_ell + 200000):
        if den_bad % ell == 0 or kronecker_symbol(D, ell) != 1:
            continue
        s_val = int(sp.sqrt_mod(D, ell))
        B_f = (-s_val) % ell
        if B_f % 2 == 0:
            B_f += ell
        C_f = (B_f * B_f - D) // (4 * ell)
        cl = _gauss_reduce_cycle_id(ell, B_f, C_f, D)
        cl_inv = _gauss_reduce_cycle_id(ell, -B_f, C_f, D)
        if cl in fresh_witnesses and cl_inv in fresh_witnesses:
            continue
        inv_lc = pow(Q_asc[deg_Q] % ell, -1, ell)
        f_mon = [(Q_asc[i] * inv_lc) % ell for i in range(deg_Q)]
        x_poly = [0] * deg_Q
        x_poly[1] = 1
        w_frob = _mod_pow(x_poly, ell, f_mon, ell)
        for target_cl, s_signed in ((cl, s_val), (cl_inv, (-s_val) % ell)):
            if target_cl in fresh_witnesses:
                continue
            X_c, Y_c = act[target_cl]
            comb_mod = [
                (
                    cx.numerator * pow(cx.denominator, -1, ell)
                    + s_signed * cy.numerator * pow(cy.denominator, -1, ell)
                ) % ell
                for cx, cy in zip(X_c, Y_c)
            ]
            _check(
                comb_mod == w_frob,
                f"Fresh split-prime Frobenius mismatch at ell={ell} for class {target_cl}",
            )
            fresh_witnesses[target_cl] = (int(ell), int(s_signed))
        if len(fresh_witnesses) == h_plus:
            break
    _check(len(fresh_witnesses) == h_plus, f"Missing fresh split-prime Frobenius witness for D={D}")

    # 3. Exact narrow-class group homomorphism sigma_{b1} o sigma_{b2} == sigma_{b1 * b2} on all h^+(D)^2 pairs
    comp_count = 0
    for c1 in classes_sorted:
        X1, Y1 = act[c1]
        for c2 in classes_sorted:
            X2, Y2 = act[c2]
            c12 = _gauss_reduce_cycle_id(*compose_indefinite_forms(c1, c2, D), D)
            aa, bb = zero_Q[:], zero_Q[:]
            for cx, cy in zip(reversed(X2), reversed(Y2)):
                na = _q_add(_q_mul(aa, X1), _q_scale(Fraction(D), _q_mul(bb, Y1)))
                na[0] += cx
                nb = _q_add(_q_mul(aa, Y1), _q_mul(bb, X1))
                nb[0] += cy
                aa, bb = na, nb
            _check(aa == act[c12][0] and bb == act[c12][1], f"Artin homomorphism failed on ({c1}, {c2}) -> {c12}")
            comp_count += 1

    # 4. Exact distinctness count of reconstructed automorphisms on K(w): equals deg(Q) = [K(w) : K]
    distinct_maps = len({(tuple(X_c), tuple(Y_c)) for X_c, Y_c in act.values()})
    expected_distinct = deg_Q
    _check(
        distinct_maps == expected_distinct,
        f"Unexpected distinct Artin automorphism count for D={D}: got {distinct_maps}, expected {expected_distinct}",
    )

    artin_cert = {
        "exact_poly_closures_verified": h_plus,
        "fresh_frobenius_witnesses_verified": len(fresh_witnesses),
        "max_crt_prime": max_crt_ell,
        "min_fresh_witness_prime": min(w[0] for w in fresh_witnesses.values()),
        "group_compositions_verified": comp_count,
        "distinct_automorphisms_on_K_w": distinct_maps,
    }
    return act, artin_cert


def _eval_sigma_w_qpquad(
    X_coeffs: list[Fraction],
    Y_coeffs: list[Fraction],
    w_hi: tuple[int, int],
    p: int,
    D: int,
    prec: int,
) -> tuple[int, tuple[int, int]]:
    """Evaluate sigma_b(w) = p^(v_w) * u in K_p = Q_p(sqrt(D)), returning (v_w, u mod p^prec)."""
    den_lcm = 1
    for z in X_coeffs + Y_coeffs:
        den_lcm = math.lcm(den_lcm, z.denominator)
    v_den = padic_val(den_lcm, p)
    wprec = prec + v_den + 16
    wmod = p ** wprec
    a_hi, b_hi = w_hi[0] % wmod, w_hi[1] % wmod
    m_val, n_val = 0, 0
    for cx, cy in zip(reversed(X_coeffs), reversed(Y_coeffs)):
        m_val, n_val = (
            (m_val * a_hi + D * n_val * b_hi + int(cx * den_lcm)) % wmod,
            (n_val * a_hi + m_val * b_hi + int(cy * den_lcm)) % wmod,
        )
    v_num = min(padic_val(m_val, p) if m_val else wprec, padic_val(n_val, p) if n_val else wprec)
    v_w = v_num - v_den
    p_num = p ** v_num
    p_den = p ** v_den
    den_unit_inv = pow(den_lcm // p_den, -1, p ** prec)
    u_a = ((m_val // p_num) * den_unit_inv) % (p ** prec)
    u_b = ((n_val // p_num) * den_unit_inv) % (p ** prec)
    return v_w, (u_a, u_b)


def verify_unprojected_class_comparison(
    p: int,
    D: int,
    prec_adv: int,
    prec_work: int,
    nu_full_work: int,
    den_L: int,
    int_exps: list[int],
    basis_meta: list[tuple[str, Any]],
    sigma_units_work: dict[tuple[int, int, int], tuple[int, int]],
    genus_gens: list[tuple[int, int, int, list[int]]],
    label: str = "",
) -> tuple[int, int, int, int]:
    """Production denominator-compensated & prime-to-p-torsion class comparison:
    compares P_alg * nu_full^(den_L) modulo p^(prec_adv + v_p(den_L)) against the
    prime-to-p permissible torsion subgroup of K_p^x (exponent gcd(6*(p-1), p^2-1) in {4, 24, 12},
    guaranteeing zero p-adic digit loss to the torsion check).
    Returns (v_p_L, prec_cmp, tors_exp, tors_ord)."""
    v_p_L = padic_val(den_L, p)
    prec_cmp = prec_adv + v_p_L
    _check(
        prec_cmp <= prec_work,
        f"Insufficient working precision prec_work={prec_work} for prec={prec_adv} + v_p(L)={v_p_L} ({label})",
    )
    mod_cmp = p ** prec_cmp
    Kq_cmp = QpQuad(p, D, prec_cmp)

    prod_kp = (1, 0)
    for idx_b, (kind, ref) in enumerate(basis_meta):
        ex = int_exps[idx_b]
        if ex == 0:
            continue
        if kind == "sigma":
            uw = sigma_units_work[ref]
            u_fac = (uw[0] % mod_cmp, uw[1] % mod_cmp)
        else:
            ug = genus_gens[ref][1] % mod_cmp
            u_fac = (ug, 0)
        prod_kp = Kq_cmp.mul(prod_kp, Kq_cmp.pow(u_fac, ex) if ex > 0 else Kq_cmp.pow(Kq_cmp.inv(u_fac), -ex))

    rat_kp = Kq_cmp.mul(prod_kp, (pow(nu_full_work % mod_cmp, den_L, mod_cmp), 0))
    tors_exp = math.gcd(6 * (p - 1), p * p - 1)  # 4 for p=3, 24 for p=5, 12 for p=7 (all coprime to p!)
    _check(math.gcd(tors_exp, p) == 1, f"tors_exp={tors_exp} not coprime to p={p}")
    _check(
        Kq_cmp.pow(rat_kp, tors_exp) == (1, 0),
        f"Denominator-compensated prime-to-p unprojected match failed ({label}) mod p^{prec_cmp} (tors_exp={tors_exp})",
    )
    tors_ord = next(
        d for d in range(1, tors_exp + 1)
        if tors_exp % d == 0 and Kq_cmp.pow(rat_kp, d) == (1, 0)
    )
    return v_p_L, prec_cmp, tors_exp, tors_ord


def _form_genus_char(form: tuple[int, int, int], d_split: int) -> int:
    A, B, C = form
    for xr, yr in ((1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2), (3, 1), (1, 3)):
        vr = A * xr * xr + B * xr * yr + C * yr * yr
        if vr != 0 and math.gcd(abs(vr), abs(d_split)) == 1:
            return kronecker_symbol(d_split, vr)
    raise ValueError(f"Could not find coprime value for form {form} and disc {d_split}")


# Paper 09, Table 2. Choose the root independently of the integral.
ROOTS_MOD_P4 = {(3,305):(17,6),(3,377):(10,66),(3,545):(36,31),(3,689):(1,27),(3,905):(10,21),
       (5,377):(476,315),(5,473):(601,505),(5,777):(362,28),(5,793):(526,65),
       (5,817):(226,385),(5,897):(177,382),(5,993):(351,180),(7,321):(2329,1524),
       (7,377):(1358,680),(7,545):(978,593),(7,745):(1077,2093)}


def _quadratic_L_zero(d: int) -> Fraction:
    """Value at zero by the generalized Bernoulli formula."""
    return Fraction(-sum(i * kronecker_symbol(d, i) for i in range(1, -d)), -d)


def certify_paper10_full(
    prec_3: int = 28,
    prec_5: int = 22,
    prec_7: int = 18,
) -> dict[str, Any]:
    """Execute the complete Paper 10 deterministic certification pipeline:
    - Act I: Dual-chart Bruhat-Tits ball-mass verification (n=1,2,3; 5,774 balls across both charts)
             & exact U_p/W_p spectral equivalence;
    - Act II: Weight-(2+eps) overconvergent cocycle lifts for p=3,5,7 + intrinsic obstruction
              vanishing e_1*rho(b) == 0 mod p^M + Teichmuller cochain;
    - Act III: All 8 non-torsion odd-genus Gross-Stark p-units (exact signed p^(-S_chi) G_chi == u_alg^(-r)),
               complementary D_16 unit at D=905 (exact signed exponent 2*v_0 on 4/8 narrow classes),
               full exact Artin certification (96/96 closures, 96/96 fresh split-prime Frobenius witnesses,
               640/640 compositions), denominator-compensated 96/96 unprojected class verification
               (guaranteeing full advertised un-powered precision 3^28, 5^22, 7^18 even when p | L),
               70/70 literal Farey conjugations, 30/32 literal (32/32 mod mu_{(p-1)/2}) Gamma_0(2) checks,
               and 45/48 literal (48/48 mod mu_{(p-1)/2}) sigma_infty norm-inversion pairs."""
    import sympy as sp

    from .gross_stark_characters import certify_character, character
    from .gross_stark_calibration import certify_calibration
    from .gross_stark_saturation import certify_saturation
    from .gross_stark_residues import _masses

    # --- Act I ---
    act1 = certify_act1_measure_comparison()

    # --- Act II ---
    # Lift p=5 with +2 denominator-compensation digits (prec_work=24) so L=5 (v_5(L)=1 at D=817)
    # is certified modulo 5^(prec_5 + v_5(L)) = 5^23, guaranteeing full 5^22 un-powered precision!
    adv_precs = {3: prec_3, 5: prec_5, 7: prec_7}
    work_precs = {3: prec_3, 5: prec_5 + 2, 7: prec_7}
    cocycles: dict[int, WeightDeformedEisensteinCocycle] = {}
    p09_cocycles: dict[int, OverconvergentEisensteinCocycle] = {}
    act2_lifts: dict[str, Any] = {}
    for p in (3, 5, 7):
        w2e = WeightDeformedEisensteinCocycle(p, prec=work_precs[p], guard=6)
        w2e.lift(max_iters=80)
        rel = w2e.check_relations()
        rel["norm_correction"] = certify_character(w2e)
        rel["advertised_prec"] = adv_precs[p]
        act2_lifts[f"Gamma0_{2*p}_p{p}"] = rel
        cocycles[p] = w2e
        c09 = OverconvergentEisensteinCocycle(p, prec=adv_precs[p], guard=5)
        c09.lift(max_iters=80)
        p09_cocycles[p] = c09

    # --- Act III ---
    genus_by_parent: dict[str, list[dict[str, Any]]] = {}
    for gspec in CERTIFIED_GENUS_UNIT_SPECS:
        genus_by_parent.setdefault(gspec["parent_id"], []).append(gspec)

    certified_genus_units: list[dict[str, Any]] = []
    certified_all_16_entries: list[dict[str, Any]] = []
    d905_comp_cert: dict[str, Any] | None = None
    total_farey_checks = 0
    total_g02_literal = 0
    total_g02_mod_teich = 0
    total_classes_certified = 0
    total_proj_matches = 0
    total_sigma_literal = 0
    total_sigma_mod_teich = 0
    total_artin_closures = 0
    total_artin_fresh_frob = 0
    total_artin_compositions = 0
    total_half_integral_v0 = 0

    for spec in CERTIFIED_GROSS_STARK_SPECS:
        p = spec["p"]
        D = spec["D"]
        g_p = period_gcd(p)
        w2e = cocycles[p]
        prec = adv_precs[p]
        prec_work = work_precs[p]
        mod = p ** prec
        mod_work = p ** prec_work
        theta = act2_lifts[f"Gamma0_{2*p}_p{p}"]["norm_correction"]["generators"]
        Kq_full = QpQuad(p, D, w2e.M)
        Kq_work = QpQuad(p, D, prec_work)
        Kq = QpQuad(p, D, prec)
        mod_full = Kq_full.M
        P_desc = spec["P_trace"]
        Q_desc = palindromic_from_trace_poly(P_desc)

        t0_pell, u0_pell = fundamental_pell_unit(D)
        forms_raw = narrow_class_forms(D, p, 2)
        _check(len(forms_raw) == spec["h_plus"], f"Class number mismatch for D={D}")
        oriented: list[tuple[tuple[int, int, int], Mat2]] = []
        for (A0, B0, C0), _, _, _ in forms_raw:
            A, B, C = orient_form_B_mod_4(A0, B0, C0, D, p, target_b_mod4=1)
            gam: Mat2 = (((t0_pell - B * u0_pell) // 2, -C * u0_pell), (A * u0_pell, (t0_pell + B * u0_pell) // 2))
            oriented.append(((A, B, C), gam))

        cyc_ids = [_gauss_reduce_cycle_id(A, B, C, D) for (A, B, C), _ in oriented]
        classes_sorted = sorted(cyc_ids)
        id_to_idx = {cid: i for i, cid in enumerate(cyc_ids)}
        h_plus = len(classes_sorted)
        canon_to_zeta0 = {cid: zagier_partial_zeta0(A, B, C, D) for cid, ((A, B, C), _) in zip(cyc_ids, oriented)}

        # Integrate ALL h^+(D) oriented classes with WeightDeformedEisensteinCocycle!
        c09 = p09_cocycles[p]
        Kq_09 = QpQuad(p, D, c09.M)
        class_rows: list[dict[str, Any]] = []
        for idx_c, ((A, B, C), gam) in enumerate(oriented):
            inv2A = pow((2 * A) % mod_full, -1, mod_full)
            tau = ((-B * inv2A) % mod_full, inv2A % mod_full)
            gpow = gam
            kp = 1
            while gpow[1][0] % (2 * p) != 0:
                gpow = mat_mul(gpow, gam)
                kp += 1
            u_inv_full_work, u_inv_work, m1_sum_work = w2e.integrate_unprojected_full(gpow, Kq_full, tau)
            u_inv_full = (u_inv_full_work[0] % mod, u_inv_full_work[1] % mod)
            u_inv = (u_inv_work[0] % mod, u_inv_work[1] % mod)
            u_proj = Kq.mul(u_inv_full, Kq.inv(Kq.conj(u_inv_full)))
            # Verify exact projection match with independent Paper 09 OverconvergentEisensteinCocycle!
            inv2A_09 = pow((2 * A) % Kq_09.M, -1, Kq_09.M)
            tau_09 = ((-B * inv2A_09) % Kq_09.M, inv2A_09 % Kq_09.M)
            u_p09 = c09.integrate_ratio(gpow, Kq_09, tau_09)
            _check(u_proj == u_p09, f"Projection u_inv_full / conj(u_inv_full) != u_p09 on {spec['id']} class {idx_c}")
            total_proj_matches += 1

            nu_full_work = Kq_work.norm(u_inv_full_work)
            nu_full = nu_full_work % mod
            _check(w2e.derivative_sum_from_seed(gpow) % mod_work == m1_sum_work % mod_work,
                   "Derivative mass from transfer differs from iteration")
            nu_raw = Kq.norm(u_inv)
            beta = character(w2e, theta, gpow, prec_work)
            norm_star = beta * pow(nu_full_work, -1, mod_work) % mod_work
            # Single-level reduction independent of both logarithm series.
            raw_norm = pow((p+1)//2, -2*phi_dd_ell2(p, gpow), p)
            for b, mass in enumerate(_masses(p, p, gpow)):
                raw_norm = raw_norm * pow((b+tau[0])**2 - D*tau[1]**2, mass, p) % p
            theta_h = beta * pow(w2e.eval_teichmuller_cochain(gpow, p), -2, p) % p
            _check(norm_star * raw_norm % p == theta_h, "Wrong direct norm residue")
            z_a = zagier_partial_zeta0(A, B, C, D)
            z_p2a = zagier_partial_zeta0(A // 2, B, 2 * C, D)
            two_v = int(2 * Fraction(12 * kp, g_p) * (z_p2a - 2 * z_a))
            _check(2 * Fraction(12 * kp, g_p) * (z_p2a - 2 * z_a) == two_v, "Non-integer 2*v_0")
            if two_v % 2 != 0:
                total_half_integral_v0 += 1

            class_rows.append({
                "idx": idx_c,
                "cid": cyc_ids[idx_c],
                "form": (A, B, C),
                "gam": gam,
                "gpow": gpow,
                "tau": tau,
                "kp": kp,
                "u_inv_full_work": u_inv_full_work,
                "u_inv_full": u_inv_full,
                "u_inv": u_inv,
                "u_proj": u_proj,
                "nu_full_work": nu_full_work,
                "nu_full": nu_full,
                "nu_raw": nu_raw,
                "two_v": two_v,
                "m1_sum": m1_sum_work % mod,
                "beta": beta,
                "norm_star": norm_star,
            })


        # Verify sigma_infty norm inversion: track BOTH literal (prod_n == 1) and mod mu_{(p-1)/2}
        sigma_pairs_ok = True
        pair_ct = 0
        pair_literal_ct = 0
        for row in class_rows:
            A, B, C = row["form"]
            neg_idx = id_to_idx[_gauss_reduce_cycle_id(-A, B, -C, D)]
            _check(neg_idx != row["idx"], "Expected nontrivial sigma_infty")
            prod_n = (row["nu_full"] * class_rows[neg_idx]["nu_full"]) % mod
            if pow(prod_n, (p - 1) // 2, mod) != 1 or row["two_v"] + class_rows[neg_idx]["two_v"] != 0:
                sigma_pairs_ok = False
            _check(row["norm_star"] * class_rows[neg_idx]["norm_star"] % mod_work == 1,
                   "Corrected norm inversion failed")
            if row["idx"] < neg_idx:
                pair_ct += 1
                if prod_n == 1:
                    pair_literal_ct += 1
        _check(sigma_pairs_ok and pair_ct == h_plus // 2, f"sigma_infty norm inversion failed on {spec['id']}")
        total_sigma_mod_teich += pair_ct
        total_sigma_literal += pair_literal_ct

        # Verify LITERAL Farey-generator conjugation invariance of u_inv_full on class 0!
        r0 = class_rows[0]
        gpow0 = r0["gpow"]
        tau0 = r0["tau"]
        farey_ok = True
        for nm in w2e.gen_names:
            gc = w2e.gen_mat[nm]
            g_c = mat_mul(gc, mat_mul(gpow0, mat_inv(gc)))
            ga, gb = gc[0]
            gc_c, gd = gc[1]
            num_t = Kq_full.add(Kq_full.scale(ga, tau0), (gb % mod_full, 0))
            den_t = Kq_full.add(Kq_full.scale(gc_c, tau0), (gd % mod_full, 0))
            tau_c = Kq_full.mul(num_t, Kq_full.inv(den_t))
            u_c_full_w, _, _ = w2e.integrate_unprojected_full(g_c, Kq_full, tau_c)
            if u_c_full_w != r0["u_inv_full_work"]:
                farey_ok = False
        _check(farey_ok, f"Literal Farey conjugation invariance of u_inv_full failed for {spec['id']}")
        total_farey_checks += len(w2e.gen_names)

        # Direct Gamma_0(2) checks under T and L_2 = [[1,0],[2,1]]: track BOTH literal AND mod mu_{(p-1)/2}
        g02_literal_ok = 0
        g02_mod_teich_ok = 0
        A0, B0, C0 = r0["form"]
        for g2 in (((1, 1), (0, 1)), ((1, 0), (2, 1))):
            (gp0, gp1), (gr0, gr1) = g2
            An = A0 * gp0 * gp0 + B0 * gp0 * gr0 + C0 * gr0 * gr0
            Bn = 2 * A0 * gp0 * gp1 + B0 * (gp0 * gr1 + gp1 * gr0) + 2 * C0 * gr0 * gr1
            Cn = A0 * gp1 * gp1 + B0 * gp1 * gr1 + C0 * gr1 * gr1
            if An % 2 == 0 and An % p != 0 and Bn % 4 == 1:
                gam_n: Mat2 = (((t0_pell - Bn * u0_pell) // 2, -Cn * u0_pell), (An * u0_pell, (t0_pell + Bn * u0_pell) // 2))
                gpow_n = gam_n
                while gpow_n[1][0] % (2 * p) != 0:
                    gpow_n = mat_mul(gpow_n, gam_n)
                inv2An = pow((2 * An) % mod_full, -1, mod_full)
                tau_n = ((-Bn * inv2An) % mod_full, inv2An % mod_full)
                u_n_full_w, _, _ = w2e.integrate_unprojected_full(gpow_n, Kq_full, tau_n)
                u_n_full = (u_n_full_w[0] % mod, u_n_full_w[1] % mod)
                _check(
                    Kq.pow(u_n_full, (p - 1) // 2) == Kq.pow(r0["u_inv_full"], (p - 1) // 2),
                    f"Gamma_0(2) invariance (mod mu_{{(p-1)/2}}) failed for {spec['id']} under {g2}",
                )
                g02_mod_teich_ok += 1
                beta_n = character(w2e, theta, gpow_n, prec_work)
                _check(Kq_work.norm(u_n_full_w) * r0["norm_star"] % mod_work == beta_n,
                       "Corrected norm descent failed")
                if u_n_full == r0["u_inv_full"]:
                    g02_literal_ok += 1
        _check(g02_mod_teich_ok == 2, f"Expected 2 direct Gamma_0(2) checks for {spec['id']}, got {g02_mod_teich_ok}")
        total_g02_literal += g02_literal_ok
        total_g02_mod_teich += g02_mod_teich_ok

        # --- Certify any Non-Torsion Odd-Genus p-Units attached to this field ---
        # Lift genus units to prec_work so denominator-compensated comparisons use exact high precision!
        genus_gens: list[tuple[int, int, int, list[int]]] = []
        for gspec in genus_by_parent.get(spec["id"], []):
            d_split = gspec["d_split"]
            d_inert = gspec["d_inert"]
            a_q, b_q = gspec["a"], gspec["b"]
            k_pow, m_disc = gspec["k_pow"], gspec["m_disc"]
            _check(d_split * d_inert == D and d_split % 4 == 1 and d_inert % 4 == 1, "Invalid genus splitting")
            _check(kronecker_symbol(d_split, p) == 1 and kronecker_symbol(d_inert, p) == -1, "Split/inert check failed")
            _check(a_q == p ** k_pow and math.gcd(a_q, abs(b_q)) == 1, "Genus quadratic primitivity failed")
            _check(b_q * b_q - 4 * a_q * a_q == d_split * m_disc * m_disc, "Genus quadratic disc mismatch")

            h_sp, ord_p = _imag_quad_class_number_and_prime_order(d_split, p)
            _check(h_sp == gspec["h_split"] and ord_p == gspec["ord_p_in_cl"], f"Class order mismatch on {gspec['id']}")
            _check(k_pow == ord_p // math.gcd(2, ord_p), f"Class-order valuation law failed on {gspec['id']}")

            # Compute exact genus-weighted unit part G_chi_unit = p^(-S_chi) * G_chi = prod_Q nu_full^(-chi(Q))!
            # Since N_GS(Q) = p^(2 v_0(Q)) * nu_full^(-1), G_chi = prod_Q N_GS(Q)^chi(Q) has valuation S_chi = sum chi*2v_0 < 0
            # and unit part G_chi_unit = prod_Q nu_full^(-chi(Q)).
            G_chi_unit = 1
            sum_2v = 0
            for row in class_rows:
                chi_v = _form_genus_char(row["form"], d_split)
                if chi_v == 1:
                    G_chi_unit = (G_chi_unit * pow(row["nu_full"], -1, mod)) % mod
                    sum_2v += row["two_v"]
                else:
                    G_chi_unit = (G_chi_unit * row["nu_full"]) % mod
                    sum_2v -= row["two_v"]
            _check(sum_2v < 0 and (-sum_2v) % k_pow == 0, f"Expected negative sum_2v divisible by k_pow={k_pow}, got {sum_2v}")
            r_exp = (-sum_2v) // k_pow

            Ls = _quadratic_L_zero(d_split)
            Li = _quadratic_L_zero(d_inert)
            expected = 2 * Fraction(12*class_rows[0]["kp"], g_p) * (kronecker_symbol(d_split, 2)-2) * Ls * Li
            _check(expected == sum_2v and r_exp % 2 == 0, "Genus factorization failed")

            # Independent algebraic Hensel lift of a_q X^2 + b_q X + a_q = 0 (eta_alg = p^k * u_alg, v_p(eta_alg) = +k)
            u_alg_work, k_chk, v_df = lift_genus_unit_qp(p, a_q, b_q, prec_work)
            u_alg = u_alg_work % mod
            _check(k_chk == k_pow and v_df == 0, f"Genus Hensel derivative non-unit for {gspec['id']}")
            # Exact signed congruence: p^(-S_chi) * G_chi == u_alg^(-r_exp) mod p^prec  <=>  G_chi_unit * u_alg^r_exp == 1!
            _check(
                (G_chi_unit * pow(u_alg, r_exp, mod)) % mod == 1,
                f"Exact signed genus congruence p^(-S_chi) G_chi == u_alg^(-r) failed on {gspec['id']}",
            )

            certified_genus_units.append({
                "id": gspec["id"],
                "parent_id": spec["id"],
                "p": p,
                "D": D,
                "d_split": d_split,
                "d_inert": d_inert,
                "quadratic_poly": [a_q, b_q, a_q],
                "discriminant": d_split * m_disc * m_disc,
                "disc_cofactor_m": m_disc,
                "lc_p_power": k_pow,
                "h_Q_sqrt_d_split": h_sp,
                "ord_p_in_Cl_d_split": ord_p,
                "class_order_valuation_law_verified": True,
                "L_split_zero": str(Ls),
                "L_inert_zero": str(Li),
                "sum_chi_2v0": sum_2v,
                "signed_exponent_minus_r": -r_exp,
                "exact_power_r": r_exp,
                "working_prec": prec,
                "hensel_v_p_deriv": v_df,
                "hensel_margin": prec - 2 * v_df,
                "signed_congruence_p_negS_Gchi_eq_ualg_neg_r": True,
                "u_alg_mod_p4": u_alg % (p ** 4),
                "G_chi_unit_mod_p4": G_chi_unit % (p ** 4),
            })

            chi_vec = [k_pow * _form_genus_char(cl, d_split) for cl in classes_sorted]
            genus_gens.append((d_split, u_alg_work, k_pow, chi_vec))

        # --- Certify brand-new complementary D_16 unit at D = 905, p = 3 ---
        if spec["id"] == "p3_D905":
            P_comp = D905_COMPLEMENTARY_SPEC["P_trace"]
            Q_comp = palindromic_from_trace_poly(P_comp)
            _check(Q_comp == D905_COMPLEMENTARY_SPEC["Q_palindromic"], "D905 comp palindromic mismatch")
            Q_u_asc = [Q_comp[8 - j] * (3 ** j) // 27 for j in range(9)]
            _check(all((Q_comp[8 - j] * (3 ** j)) % 27 == 0 for j in range(9)), "Q_comp(3U) not div by 27")
            Q_u_desc = list(reversed(Q_u_asc))
            dQ_u_desc = [Q_u_desc[i] * (8 - i) for i in range(8)]
            comp_roots: list[tuple[int, int]] = []
            for seed in (1, 2):
                if eval_poly_mod(Q_u_desc, seed, 3) == 0:
                    u_c = seed
                    cm = 3
                    while cm < mod:
                        nm_m = min(cm * cm, mod)
                        fv = eval_poly_mod(Q_u_desc, u_c, nm_m)
                        dfv = eval_poly_mod(dQ_u_desc, u_c, nm_m)
                        u_c = (u_c - fv * pow(dfv, -1, nm_m)) % nm_m
                        cm = nm_m
                    _check(eval_poly_mod(Q_u_desc, u_c, mod) == 0, "D905 comp Hensel failed")
                    v_dq = padic_val(eval_poly_mod(dQ_u_desc, u_c, mod), 3)
                    comp_roots.append((u_c, v_dq))
            _check(len(comp_roots) == 1, f"Expected unique Z_3^x root for Q_comp(3U), got {len(comp_roots)}")
            u_c, v_dq = comp_roots[0]
            matched_comp_classes = []
            for row in class_rows:
                tv = row["two_v"]
                if tv == 0:
                    continue
                # N_GS(Q) = 3^(2v_0) * nu_full^(-1); verify exact SIGNED congruence 3^(-2v_0) N_GS(Q) == u_c^(2v_0) mod 3^28!
                N_unit = pow(row["nu_full"], -1, mod)
                if pow(u_c, tv, mod) == N_unit:
                    matched_comp_classes.append({
                        "form": list(row["form"]),
                        "two_v0": tv,
                        "signed_exponent": tv,
                        "v_p_deriv": v_dq,
                        "hensel_margin": prec - 2 * v_dq,
                        "u_comp_mod_p4": u_c % 81,
                        "N_GS_unit_mod_p4": N_unit % 81,
                    })
            _check(
                len(matched_comp_classes) == 4,
                f"Expected 4/8 signed complementary classes for D=905, got {len(matched_comp_classes)}",
            )
            d905_comp_cert = {
                "id": "p3_D905_comp",
                "p": 3,
                "D": 905,
                "P_trace": P_comp,
                "Q_palindromic": Q_comp,
                "lc": 27,
                "lc_power": 3,
                "working_prec": prec,
                "total_classes_in_field": h_plus,
                "matched_classes_count": len(matched_comp_classes),
                "matched_classes": matched_comp_classes,
            }

        # --- Certify ALL h^+(D) oriented narrow ideal classes via exact Artin action & denominator-compensated matching ---
        root = ROOTS_MOD_P4[p, D]
        w_hi, _, _, _ = lift_algebraic_unit_from_trace(p, D, P_desc, Q_desc, (2*root[0]) % p, root, prec_work + 26)
        _check(tuple(t % (p**4) for t in w_hi) == root, "Unexpected root of the trace polynomial")
        act, artin_cert = _reconstruct_galois_action_on_w(D, Q_desc, classes_sorted)
        total_artin_closures += artin_cert["exact_poly_closures_verified"]
        total_artin_fresh_frob += artin_cert["fresh_frobenius_witnesses_verified"]
        total_artin_compositions += artin_cert["group_compositions_verified"]

        sigma_vals: dict[tuple[int, int, int], int] = {}
        sigma_units_work: dict[tuple[int, int, int], tuple[int, int]] = {}
        for cl in classes_sorted:
            vw, uw = _eval_sigma_w_qpquad(act[cl][0], act[cl][1], w_hi, p, D, prec_work)
            sigma_vals[cl] = vw
            sigma_units_work[cl] = uw

        cols: list[list[int]] = []
        col_meta: list[tuple[str, Any]] = []
        for c_cl in classes_sorted:
            cols.append([
                sigma_vals[_gauss_reduce_cycle_id(*compose_indefinite_forms(b_cl, c_cl, D), D)]
                for b_cl in classes_sorted
            ])
            col_meta.append(("sigma", c_cl))
        for idx_g, (_, _, _, chi_vec) in enumerate(genus_gens):
            cols.append(chi_vec)
            col_meta.append(("genus", idx_g))

        M_sp = sp.Matrix(cols).T
        _, pivot_cols = M_sp.rref()
        B_sp = M_sp[:, list(pivot_cols)]
        basis_meta = [col_meta[j] for j in pivot_cols]
        _check(B_sp.rank() == len(basis_meta) == h_plus // 2, f"Expected odd rational rank h^+/2={h_plus//2} for {spec['id']}")

        p2_form = (2, 1, (1 - D) // 8)
        p2_inv_form = (2, -1, (1 - D) // 8)

        field_class_certs: list[dict[str, Any]] = []
        unprojected, projected, norms = [], [], []
        for row in class_rows:
            a_form = row["form"]
            kp = row["kp"]
            nu_full_work = row["nu_full_work"]
            a_inv = (a_form[0], -a_form[1], a_form[2])
            target_vec, full_vec = [], []
            for b_cl in classes_sorted:
                b_inv = (b_cl[0], -b_cl[1], b_cl[2])
                ab = _gauss_reduce_cycle_id(*compose_indefinite_forms(a_form, b_inv, D), D)
                p2mab = _gauss_reduce_cycle_id(*compose_indefinite_forms(p2_inv_form, compose_indefinite_forms(a_form, b_inv, D), D), D)
                ainvb = _gauss_reduce_cycle_id(*compose_indefinite_forms(a_inv, b_inv, D), D)
                p2painvb = _gauss_reduce_cycle_id(*compose_indefinite_forms(p2_form, compose_indefinite_forms(a_inv, b_inv, D), D), D)
                val_p = Fraction(12 * kp, g_p) * (
                    (canon_to_zeta0[p2mab] - 2 * canon_to_zeta0[ab])
                    + (canon_to_zeta0[p2painvb] - 2 * canon_to_zeta0[ainvb])
                )
                full_vec.append(sp.Rational(12*kp, g_p) * (canon_to_zeta0[p2mab] - 2*canon_to_zeta0[ab]))
                target_vec.append(sp.Rational(val_p.numerator, val_p.denominator))
            unprojected.append(full_vec)
            norms.append(target_vec)
            projected.append([2*f-n for f, n in zip(full_vec, target_vec, strict=True)])

            sol = B_sp.LUsolve(sp.Matrix(target_vec)) if B_sp.rows == B_sp.cols else B_sp.gauss_jordan_solve(sp.Matrix(target_vec))[0]
            _check(B_sp * sol == sp.Matrix(target_vec), f"Shintani (1+Frob_p) target outside Q-span for {spec['id']}")
            den_L = 1
            for qv in sol:
                den_L = math.lcm(den_L, int(qv.q))
            int_exps = [int(qv * den_L) for qv in sol]
            v_p_L, prec_cmp, tors_exp, tors_ord = verify_unprojected_class_comparison(
                p=p,
                D=D,
                prec_adv=prec,
                prec_work=prec_work,
                nu_full_work=nu_full_work,
                den_L=den_L,
                int_exps=int_exps,
                basis_meta=basis_meta,
                sigma_units_work=sigma_units_work,
                genus_gens=genus_gens,
                label=f"{spec['id']} {a_form}",
            )
            total_classes_certified += 1
            field_class_certs.append({
                "form": list(a_form),
                "k_p": kp,
                "two_v0": row["two_v"],
                "denominator_L": den_L,
                "v_p_L": v_p_L,
                "comparison_prec": prec_cmp,
                "effective_unpowered_prec": prec_cmp - v_p_L,
                "torsion_test_exponent": tors_exp,
                "sol_rational": [[int(qv.p), int(qv.q)] for qv in sol],
                "nu_full_mod_p4": (nu_full_work % (p ** 4)),
                "norm_character_mod_p": row["beta"] % p,
                "derivative_sum_mod_p4": row["m1_sum"] % (p**4),
                "corrected_norm_unit_mod_p4": row["norm_star"] % (p**4),
                "torsion_order": tors_ord,
            })

        ranks = {k: sp.Matrix(rows).rank() for k, rows in
                 (("projected", projected), ("norm", norms), ("full", unprojected))}
        t = len(genus_gens)
        _check(ranks["full"] == h_plus//2 and ranks["projected"] == (h_plus//2-t)//2
               and ranks["norm"] == (h_plus//2+t)//2, "Rank formula failed")

        corrected = [dict(r, nu_full_work=pow(r["norm_star"], -1, mod_work),
                          nu_full=pow(r["norm_star"], -1, mod)) for r in class_rows]
        saturation = certify_saturation(p, D, prec, classes_sorted, sigma_vals, sigma_units_work,
                                        genus_gens, basis_meta, field_class_certs, corrected, act, prec_work)
        certified_all_16_entries.append({
            "ranks": ranks,
            "corrected_norm_checks": {"seed_formula": len(class_rows), "direct_residues": len(class_rows),
                                      "inversion": pair_ct, "change_of_representative": g02_mod_teich_ok},
            "saturation": saturation,
            "id": spec["id"],
            "p": p,
            "D": D,
            "h_plus": h_plus,
            "galois_over_Q_paper09": spec["galois_over_Q"],
            "galois_over_Q_theorem_metadata": "D_8 x C_2" if D == 777 else spec["galois_over_Q"],
            "advertised_prec": prec,
            "working_prec": prec_work,
            "odd_rank_h_plus_over_2": h_plus // 2,
            "odd_valuation_rational_rank_verified": True,
            "genus_units_count": len(genus_gens),
            "artin_certification": artin_cert,
            "farey_conjugation_count": len(w2e.gen_names),
            "farey_literal_conjugation_verified": farey_ok,
            "gamma0_2_literal_verified": g02_literal_ok,
            "gamma0_2_mod_teich_verified": g02_mod_teich_ok,
            "sigma_infty_literal_pairs": pair_literal_ct,
            "sigma_infty_mod_teich_pairs": pair_ct,
            "all_classes_verified": len(field_class_certs),
            "max_torsion_order": max(c["torsion_order"] for c in field_class_certs),
            "classes": field_class_certs,
        })

    _check(len(certified_genus_units) == 8, f"Expected 8 genus units, got {len(certified_genus_units)}")
    _check(len(certified_all_16_entries) == 16, f"Expected 16 entries, got {len(certified_all_16_entries)}")
    _check(total_classes_certified == 96, f"Expected 96 classes, got {total_classes_certified}")
    _check(total_proj_matches == 96, f"Expected 96 projection matches, got {total_proj_matches}")
    _check(total_farey_checks == 70, f"Expected 70 Farey checks, got {total_farey_checks}")
    _check(total_g02_literal == 30 and total_g02_mod_teich == 32, f"Unexpected Gamma_0(2) counts: {total_g02_literal}/{total_g02_mod_teich}")
    _check(total_sigma_literal == 45 and total_sigma_mod_teich == 48, f"Unexpected sigma_infty counts: {total_sigma_literal}/{total_sigma_mod_teich}")
    _check(total_artin_closures == 96 and total_artin_fresh_frob == 96 and total_artin_compositions == 640, "Unexpected Artin totals")
    _check(total_half_integral_v0 == 38, f"Expected 38 half-integral v_0 classes, got {total_half_integral_v0}")
    _check(d905_comp_cert is not None, "Missing D=905 complementary unit cert")

    return {
        "paper": "Paper 10. Recovering Gross–Stark Units from a Weight Derivative",
        "sign_calibration": certify_calibration(),
        "ranks": {k: sum(e["ranks"][k] for e in certified_all_16_entries)
                  for k in ("projected", "norm", "full")},
        "attribution": "Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3",
        "advertised_precisions": {"p3": prec_3, "p5": prec_5, "p7": prec_7},
        "working_precisions": {"p3": work_precs[3], "p5": work_precs[5], "p7": work_precs[7]},
        "act1_measure_comparison_and_spectral": act1,
        "act2_weight_deformed_lifts": act2_lifts,
        "act3_non_torsion_genus_units": certified_genus_units,
        "act3_D905_complementary_D16_unit": d905_comp_cert,
        "act3_all_16_unprojected_entries": certified_all_16_entries,
        "summary_totals": {
            "bruhat_tits_balls_both_charts": sum(v["total_bruhat_tits_balls_checked"] for v in act1.values()),
            "non_torsion_genus_units": len(certified_genus_units),
            "entries_certified": len(certified_all_16_entries),
            "distinct_real_quadratic_fields": len({e["D"] for e in certified_all_16_entries}),
            "full_odd_rational_rank_entries": sum(1 for e in certified_all_16_entries if e["odd_valuation_rational_rank_verified"]),
            "oriented_classes_certified": total_classes_certified,
            "half_integral_v0_classes": total_half_integral_v0,
            "exact_projection_matches": total_proj_matches,
            "artin_exact_closures": total_artin_closures,
            "artin_fresh_frobenius_witnesses": total_artin_fresh_frob,
            "artin_group_compositions": total_artin_compositions,
            "literal_farey_conjugation_checks": total_farey_checks,
            "gamma0_2_literal_checks": total_g02_literal,
            "gamma0_2_mod_teich_checks": total_g02_mod_teich,
            "sigma_infty_literal_pairs": total_sigma_literal,
            "sigma_infty_mod_teich_pairs": total_sigma_mod_teich,
        },
    }
