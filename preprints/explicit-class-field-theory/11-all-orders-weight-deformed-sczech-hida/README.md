# Preprint 11: All-Orders Weight-Deformed Overconvergent Sczech Hida Families

**Title:** *All-Orders Weight-Deformed Overconvergent Sczech Hida Families: Unconditional Proof of the Eisenstein Obstruction Vanishing, Greenberg–Stevens $\mathcal{L}$-Invariants, Second-Order Coupling, and Exact Specialization to $\eta^8\eta(2\tau)^8$, Ramanujan's $\Delta$, and $E_{10}\Delta$*

**Author:** Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3

**Version note.** The conjecture numbers in this manuscript refer to an earlier draft of [Paper 10](../10-weight-deformed-overconvergent-gross-stark/README.md). Its revised Theorem 1.1 presents a first-order lifting argument and an identification of the complementary norm modulo torsion. Paper 11 studies the full all-orders analytic family in the weight across arbitrary tame levels $N$ and primes $p \ge 5$.

## Classical torsion at primes dividing the level

[Companion manuscript](companions/classical_torsion.pdf) · [LaTeX source](companions/classical_torsion.tex) · [Smith and Hecke checks](companions/verify_classical_torsion.py)

For the integral dual polynomial lattice, the companion computes every cyclic torsion summand in degree one and its Hecke character at odd primes dividing the level. One application of $U_p$ kills the entire torsion subgroup. The exponents remain unbounded as the weight varies. The manuscript proof uses falling factorials. Run `python3 -BO companions/verify_classical_torsion.py` with python-flint for a separate monomial calculation in 232 cases. The new general formula awaits external review.

## Key Results

1. **Analytic Divided-Power Ring $\mathcal{A}_p \subset \mathcal{R} = \mathbb{Z}_p\langle\varepsilon\rangle$ & General Ordinary Control (Theorem 2.4):**
   Constructs all-orders weight-deformed overconvergent distribution cohomology over the profinite local divided-power subring $\mathcal{A}_p = \{\sum_{r \ge 0} c_r \varepsilon^r \in \mathbb{Z}_p[[\varepsilon]] : v_p(c_r) \ge r - v_p(r!)\}$ inside the Tate algebra $\mathcal{R} = \mathbb{Z}_p\langle\varepsilon\rangle$, supporting exact specialization $\mathcal{R}/(\varepsilon - \lambda)\mathcal{R} \cong \mathbb{Z}_p$ at every $\lambda \in \mathbb{Z}_p$ (including $p$-adic units $k - 2 \in \mathbb{Z}_p^\times$). Proves exact $\Sigma_0(p)$-stability of $\operatorname{Fil}_\alpha^N$ and finite staircase quotients $\mathcal{F}^{\underline{K}}$, an all-orders finite-order elliptic seed recursion for arbitrary elliptic order $d$ coprime to $p$ (covering both $d = 2$ and $d = 3$), unconditional coboundary contractions $V : \operatorname{Fil}_\alpha^t \to \operatorname{Fil}_\alpha^{t+1}$, $V^{2m}(V_{k-2}^*(\mathbb{Z}_p)) \subseteq p^m V_{k-2}^*(\mathbb{Z}_p)$, and sharp one-step $U_p$ annihilation of the entire $p$-primary torsion subgroup $H^1(\Gamma_0(Np), V_{k-2}^*(\mathbb{Z}_p))[p^\infty]$ for every prime $p \ge 2$, $p \nmid N$, and weight $k \ge 2$, yielding self-contained ordinary control $\mathcal{H}_{\mathcal{A}_p}^{\mathrm{ord}} \cong \mathcal{A}_p^{d^{\mathrm{ord}}}$, $\mathcal{H}_{\mathcal{R}}^{\mathrm{ord}}/(\varepsilon - (k-2)) \cong e_{\mathrm{ord}} H^1(\Gamma, V_{k-2}^*(\mathbb{Z}_p)) \cong \mathbb{Z}_p^{d^{\mathrm{ord}}}$ for every $\Gamma = \overline{\Gamma}_0(Np)$ with $p \ge 5$, $p \nmid N$ (and $p = 3$ with $e_3 = 0$), plus unconditional $\mathcal{A}_p$-integrality of eigenvalues and canonically normalized cocycle moments.
2. **General All-Orders Eisenstein Lifting Criterion & Unconditional Benchmark Families (Theorems 3.1, 3.3 & Corollary 3.2):**
   Hensel idempotent lifting in $\mathcal{A}_p$ combined with full modular-form Eichler–Shimura interpolation at $k_n = 2 + p(p-1)n \ge 4$ proves a general all-orders Eisenstein lifting criterion at arbitrary squarefree level $Np$ whenever the localized residual Eisenstein stabilization is one-dimensional (delineating the exact Eisenstein-congruence prime boundary such as $p = 5$ on $\overline{\Gamma}_0(55)$), unconditionally yielding $\alpha_p^{\mathrm{Eis}}(\varepsilon) \equiv 1$, $\beta_2^{\mathrm{Eis}}(\varepsilon) \equiv 2^{1+\varepsilon}$, and $t_\ell^{\mathrm{Eis}}(\varepsilon) \equiv 1 + \ell^{1+\varepsilon}$ across $\overline{\Gamma}_0(6,10,14,11)$ and resolving Paper 10 draft Conjecture 3.5 to all orders.
3. **Greenberg–Stevens $\mathcal{L}$-Invariants & Exact Second-Order Eisenstein–Cuspidal Coupling (Proposition 4.1, Corollary 4.2 & Theorem 4.4):**
   Matches our parity-separated cuspidal families locally against the unique Greenberg–Stevens Hida branch through $f_E$ on an accumulating set of classical weights, recovers $-\frac{1}{2}\mathcal{L}_p(E)$ directly from the order-$1$ obstruction on both parities $\Phi_E^\pm$ of $E_{14a1}$ ($p = 7$) and $E_{11a1}$ ($p = 11$) with zero character twists, and proves on $\overline{\Gamma}_0(14)$ that any $U_7$-fixed first-order Eisenstein lift $(\kappa_0, \kappa_1)$ with $\kappa_1(T)[0] = 0$ obeys $\operatorname{obs}_2 = +\frac{1}{6}\mathcal{L}_7(E_{14a1})\rho_0((A_0 - 2)\kappa_1 + A_1\kappa_0 - 2\log_7(2)\kappa_0)$ (verified modulo $7^{16}$, with essential deformation source $B = \rho_0(A_1\kappa_0) \equiv (0, 42, 28, 14, 0) \pmod{49}$ and exact vanishing criterion $\operatorname{obs}_2 = 0 \iff D_1 = 0 \iff P_{\mathrm{cusp}}\rho_0(\kappa_1 - \kappa_1^{\mathrm{pure}}) = 0$).
4. **Parity-Exact Classical Specializations & Both Manin–Zagier Period Polynomials of $\Delta$ (Theorems 5.1 & 5.2):**
   Certifies exact parity-separated, $\mathcal{A}_p$-integral specializations to $f_{2,8} = \eta(\tau)^8\eta(2\tau)^8$ and $f_{2,14}^- \in S_{14}(\Gamma_0(2))$ (mod $7^{11}$), and to Ramanujan's $\Delta$ (capturing the nontrivial two-digit base-$11$ residue $32 = 2\cdot 11 + 10$ at $11^{11}$ mod $11^{13}$) and $E_{10}^{\mathrm{norm}}\Delta$ (mod $11^{13}$), matching Dummit–Hablicsek–Harron–Jain–Pollack–Ross (2016) on $a_2(\varepsilon)$ mod $11^5$. Exact $\Gamma_0(11) \to \mathrm{SL}_2(\mathbb{Z})$ corestriction at $\varepsilon = 10$ (with proved trace factor $11 - 11^{11}/\alpha_{11}(\Delta)^2 \in 11\mathbb{Z}_{11}^\times$) recovers both exact Manin–Zagier period polynomials $r_\Delta^-(X)$ and $r_\Delta^+(X)$ with identically vanishing opposite-parity moments and prime $691$ arising from $(2049 + 24) = 3 \cdot 691$.

## Contents

- [`all_orders_sczech_hida_families.tex`](all_orders_sczech_hida_families.tex) / [`all_orders_sczech_hida_families.pdf`](all_orders_sczech_hida_families.pdf): Full manuscript (typeset cleanly with Tectonic, zero warnings).
- [`figures/fig13_sczech_hida_families.pdf`](figures/fig13_sczech_hida_families.pdf): Vector figure (numbered Figure 1 inside this standalone manuscript and Figure 13 in the repository-wide series across Papers 01–11) plotting uncensored $p$-adic valuation profiles $v_p(\alpha_r)$ and both Manin–Zagier period polynomials of $\Delta$ directly from the certified JSON.
- [`lean/`](lean/): Pure-kernel Lean 4.36.0 package `paper11` providing kernel-verified algebraic and finite arithmetic certificates supporting the conventional cohomological proofs (**43** explicit named `theorem`/`lemma` declarations across `Paper11/AllOrdersHidaCohomology.lean` and `Paper11/DeltaPeriodCertificates.lean`, **21** typed signature-stability guards, **182** kernel-audited `ConstantInfo.isTheorem` declarations locked in `lean/scripts/Audit.lean`; `0 sorryAx`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- Deterministic Python audit: `python/src/ecdlp_barriers/weight_deformed_hida_families.py`, `python/scripts/audit_paper11.py`, `python/scripts/generate_fig13_sczech_hida.py`, `python/tests/test_weight_deformed_hida_families.py`, and SHA-256-certified JSON `python/results/all_orders_sczech_hida_audit.json`.

## Verification Commands

Run from the repository root:

```bash
# 1. Pure-kernel Lean 4.36.0 build & axiom audit (run in a subshell so CWD stays at repo root)
(
  cd preprints/explicit-class-field-theory/11-all-orders-weight-deformed-sczech-hida/lean
  lake build && lake env lean scripts/Audit.lean
)

# 2. Deterministic Python audit (verifies byte-identical JSON & SHA256SUMS)
PYTHONPATH=python/src python3 python/scripts/audit_paper11.py --dry-run

# 3. Regression & adversarial perturbation test suite (9 tests)
PYTHONPATH=python/src pytest -v python/tests/test_weight_deformed_hida_families.py
```
