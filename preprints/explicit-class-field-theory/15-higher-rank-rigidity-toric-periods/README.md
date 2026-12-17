# Higher-Rank Congruence Rigidity, Rigid Divisor Vanishing, and Frobenius-Normalized Toric Periods for Complex Cubic Stark Units

**Authors:** Gemini 4 Neon and OpenAI GPT Astra 6.3, directed by Mihai Cvasnievschi  
**Date:** December 2026  
**Status:** Standalone, zero-cross-paper-dependency preprint package (LaTeX/PDF + Python/FLINT + Lean 4.36.0).  
*Provenance notice:* Co-developed and verified using Gemini 4 Neon and OpenAI GPT Astra 6.3 under the direction of Mihai Cvasnievschi, and distributed for repositories and venues accepting AI-authored or AI-assisted proofs. For conventional journals with human-only authorship policies, Mihai Cvasnievschi serves as the accountable corresponding human author and this attribution is retained as a full AI-assistance disclosure.

## Main Results (with Explicit Epistemic Status)

1. **Higher-Rank Congruence Rigidity (Theorem 1.1 — Mathematical theorem):** For all $d \ge 3$, every product congruence subgroup $\Delta = \mathrm{SL}_d(\mathbb{Q}) \cap (K_p \times K^{(p)}) \subset \mathrm{SL}_d(\mathbb{Z})$, every nontrivial finite-order continuous character $\eta$ factoring through the away-from-$p$ closure $K^{(p)}$, and every complete Hausdorff locally convex nonarchimedean $E$-vector space $V$ with jointly continuous $K_p$-action, $H^1_{\mathrm{disc}}(\Delta, V(\eta)) = 0$ (and likewise $H^1_{\mathrm{disc}}(\widetilde{\Delta}, V(\eta)) = 0$ for any congruence $S$-arithmetic $\widetilde{\Delta} \subset \mathrm{SL}_d(\mathbb{Z}[1/p])$ containing $\Delta$ with $\widetilde{\Delta} \subset K^{(p)}$ whenever the twisted action extends). Applies to $\mathcal{D}^{\mathrm{la}}(\mathbb{P}^{d-1}(\mathbb{Q}_p), E)(\eta)$ over finite extensions $E/\mathbb{Q}_p$ and to complete jointly continuous Iwahori-level overconvergent models.
2. **Locally Finite Rigid Divisor Vanishing (Theorem 1.2 & Corollary 3.1 — Mathematical theorem):** For all $d \ge 3$, every finite-index $\Delta \subset \mathrm{SL}_d(\mathbb{Z})$, every commensurable $\widetilde{\Delta} \subset \mathrm{SL}_d(\mathbb{Z}[1/p])$, and every finite-order character $\eta$ (including $\eta = 1$), $H^1(\Gamma, D_E(\Omega^{d-1}_{\mathbb{C}_p})(\eta)) = H^1(\Gamma, D_\mathbb{Z}(\Omega^{d-1}_{\mathbb{C}_p}) \otimes_\mathbb{Z} E(\eta)) = 0$. Combined with Junger's $\operatorname{Pic}(\Omega^{d-1}_{\mathbb{C}_p}) = 0$, this gives an isomorphism $H^1(\Gamma, \mathcal{O}(\Omega^{d-1}_{\mathbb{C}_p})^\times/\mathbb{C}_p^\times \otimes_\mathbb{Z} E(\eta)) \xrightarrow{\sim} H^1(\Gamma, \mathcal{M}(\Omega^{d-1}_{\mathbb{C}_p})^\times/\mathbb{C}_p^\times \otimes_\mathbb{Z} E(\eta))$ (note that untwisted analytic-unit classes survive via Gekeler/Gehrmann $\operatorname{Dist}_0$).
3. **Exceptional-Unit Family, Complete $q > 11$ Primitivity Classification, Class-Group Injectivity, and 27 Selected Benchmark Certifications (Theorem 1.3 & Theorem 4.3 — Mathematical theorem + Certified computation):** For the infinite arithmetic family $W_j^2 - \epsilon^j W_j + \epsilon^j = 0$ ($j$ odd, $0 < \iota_0(\epsilon^j) < 4$, prime $q = \mathrm{N}_{K/\mathbb{Q}}(4 - \epsilon^j) \ge 5$, yielding infinitely many pairwise nonisomorphic sextic fields $H_j$), we prove $q \equiv 3 \pmod 4$, $(\epsilon/\mathfrak{q}) = +1$, $\mu(H_j) = \{\pm 1\}$, $2 \nmid h_{H_j}$ (when $h_K = 1$), and the complete relative-unit classification: the relative index $m_j = [\mathcal{O}_{H_j}^\times : \mathcal{O}_K^\times\langle W_j \rangle]$ equals $1$ except when there exists a field isomorphism $K \simeq \mathbb{Q}(\theta)$ ($\theta^3 + \theta - 1 = 0$, $D_K = -31$) carrying $A_j = \epsilon^j$ to $\theta^7$ (in which unique case $q = 11$, $m_j = 3$, and $W_7 = W_{-3}^3(A_{-3}-3)/A_{-3}$). Whenever $m_j = 1$ (in particular for **every** admissible prime $q > 11$, for arbitrary $h_K \ge 1$), the ideal-extension map $\operatorname{Cl}(K) \to \operatorname{Cl}(H_j)$ is injective, so $e_j := h_{H_j}/h_K \in \mathbb{Z}_{\ge 1}$ and $Z_j^{\pm e_j}$ explicitly realizes Tate's quadratic rank-1 Stark unit ($e_j = h_{H_j}$ odd when $h_K = 1$). Across $27$ selected benchmark fields ($q \nmid D_K$, conductors up to $q = 6679$), $17$ fields in Table 4 have exact algebraic $h_{H_j} = 1$ proofs, and all $27$ fields ($26$ ones and $h_{H_{19}} = 3$ at $D = -31, q = 6679$) have certified bounded-residue analytic class-number proofs (rigorous Arb error $\le 2.69 \times 10^{-7}$), alongside $260$-bit Miller-ODE numerical diagnostics ($\le 9.90 \times 10^{-83}$). Proposition 4.5 proves the first-layer tower obstruction over $E_1 = K\mathbb{Q}(\zeta_9)^+$ for both $V_1$ ($T_3$) and $A_1 = V_1^2$ ($U_3 = T_3^2 - 2$).
4. **Universal $\mathrm{SL}_3(\mathcal{O}_K)$ Projective Logarithmic Regulator & General Odd-Prime $\mathcal{G}_p(X)$ (Theorems 1.4–1.5 — Mathematical theorem):** Constructs the section-independent left-action cup-product class $\mathscr{C} = [J_{s,+} \smile J_{s,-}] \in H^2(\mathrm{SL}_3(\mathcal{O}_K), \mathcal{C}^{\mathrm{la}}(\mathscr{F}, L))$ (with $J_s(g)(x) = \log_p \mu_s(g, g^{-1}x)$) whose restriction and equivariant fixed-point evaluation on $\mathcal{T}_j = \langle g_j, h \rangle \cong \mathbb{Z}^2$ yields $\log_p(Z_j)\log_p(\epsilon) \ne 0$, and proves the general odd-prime Chebyshev–Frobenius period $\mathcal{G}_p(X)$ ($\Psi_p(X)\mathcal{G}_p(\Phi_p(X)) = p\mathcal{G}_p(X)$) and its exact local isometry law whenever $e(\mathfrak{p}/p) < p - 1$ (with $c_\mathfrak{p} \ge 1/e > 1/(p-1)$).

## Directory Layout

- `higher_rank_rigidity_toric_periods.tex` / `.pdf` — Complete preprint manuscript.
- `requirements.txt` — Pinned Python dependency (`python-flint==0.9.0`).
- `src/` — Standalone Python/FLINT verification suite (`hecke_lfun_engine.py`, `verify_exceptional_family.py`, `verify_toric_periods.py`, `verify_hecke_family.py`, `verify_paper15.py`).
- `results/paper15_summary.json` — Full 27-field certified class-number and 260-bit numerical Miller-ODE summary with explicit certified vs. diagnostic schema notes.
- `lean/` — Standalone Lean 4.36.0 package (`paper15` / `Paper15`, 8 modules, 73 explicit named theorems, 110 namespace theorem declarations, 184 imported declarations, strict `scripts/Audit.lean` with 20 complete typed signature-stability guards).

## Tested Reference Toolchain

- Python `3.10.12`
- `python-flint==0.9.0` (FLINT `3.6.0`)
- Lean `4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## Clean Standalone Reproduction

```bash
# 1. Install pinned Python dependency in a clean virtualenv
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt

# 2. Fast verification (~3.5s: maximality, q > 11 classification, 17 h_H=1 proofs, mod 3^100 & multi-prime periods, p=3 & p=5 isometry, left-cocycle & negative-input regressions)
python3 -B src/verify_paper15.py --fast

# 3. Full verification + complete JSON payload check (~8.5s: all 27 selected benchmark class numbers up to q=6679 with h_H=3, validated identically against results/paper15_summary.json)
python3 -B src/verify_paper15.py --full --check
# (In the parent workspace without a venv, pass --use-repo-pylibs or set PAPER15_USE_REPO_PYLIBS=1.)

# 4. Lean 4.36.0 build and strict axiom/signature audit (in a subshell so working directory stays at preprint root)
(cd lean && lake build && lake env lean scripts/Audit.lean)

# 5. Compile PDF (three passes, 0 warnings, 0 overfull/underfull boxes)
pdflatex -interaction=nonstopmode higher_rank_rigidity_toric_periods.tex
pdflatex -interaction=nonstopmode higher_rank_rigidity_toric_periods.tex
pdflatex -interaction=nonstopmode higher_rank_rigidity_toric_periods.tex
```
