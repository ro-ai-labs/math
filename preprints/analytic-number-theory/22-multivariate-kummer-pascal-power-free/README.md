# Paper 22 — Power-Free Values of Multivariate Norm Forms and Decomposable Forms via Kummer–Schubert–Pascal Multidegrees

**Author:** Mihai Cvasnievschi  
*(Mathematical research and formal-verification assistance by Gemini 4 Neon and OpenAI GPT Astra 6.3. Extends the binary $r = 2$ balanced-polarization framework of Paper 21 to arbitrary rank $r \ge 2$.)*

## Epistemic Scope

This repository strictly separates **unconditional analytic proofs**, **machine-checked algebraic cores**, and **empirical finite-box statistics**:

### Unconditional Theorems (0 Gaps)
1. **Theorem A (`V_{m,k}^{(r)}` Kummer–Schubert–Pascal Multidegrees):** Proves biprojective Chow multidegree lower bounds on irreducible subvarieties $A \subset V_{d,k}^{(r)}$ via Kummer reduction to $k=1$, blowup at coordinate centres (`E(H+E)=0`), Vandermonde–Pascal identities, and Kummer-theoretic $\pi_2$-fibre irreducibility of degree $k^{d-r}$.
2. **Theorem 1 (Ideal $k$-Free Values for $d \le r k$):** Proves positive-density power-saving asymptotics for $\mu_K^{(k)}(L(\mathbf{x})\OO_K) = 1$ ($\mathbf{x} \in [-W,W]^r \cap \ZZ^r$, $L(\mathbf{x}) = \sum_{j=1}^r x_j \omega_j$ in general position, with $\QQ(\omega_2/\omega_1) = K$ for $r=2$) for all $k \ge 2$ and $d \le r k$, via First-Minimum Lattice Covolume, quadratic-subfield rank bounds, rational-prime CRT inclusion--exclusion truncation ($\delta_0 = \frac{1}{8rk}$, $\delta_1 = \frac{1}{4rk}$), and Bombieri–Pila Theorem 5 line slicing.
3. **Theorem 2 (Prime-Tuple Ideal $k$-Free Values):** Lifts any power-saving ideal $k$-free tail bound (hence unconditionally for all $d \le r k$) to prime tuples $\mathbf{p} \in \mathcal{P}(W)^r$ via $r$-fold Siegel–Walfisz, Brun--Titchmarsh ($\delta_0 < \frac{1}{2k}$), and a Pairing Lemma over the rational-prime Euler product $\mathfrak{S}_{K,k}^{\mathrm{prim}}(L)$.
4. **Theorem 3 (Rational Norm $k$-Free Values via General-Position Pigeonhole):** For every unramified good prime $p \nmid C_0$ and $p \nmid \mathbf{x}$, $\sum_{\fp \mid L(\mathbf{x})} f_\fp \le r - 1$, forcing $\max_{\fp \mid p} \ord_\fp(L(\mathbf{x})) \ge k' = \lceil k / (r - 1) \rceil$. Whenever $\mathfrak{S}_{\ZZ,k}(F) > 0$ and $k \ge r$, every power-saving ideal $k'$-free asymptotic yields rational norm $k$-free asymptotics for $F(\mathbf{x}) = \Nm_{K/\QQ}(L(\mathbf{x}))$ (unconditionally for $d \le r \lceil k/(r-1)\rceil$), together with Way-2 rational-prime splitting comparisons.
5. **Theorem 4 (Inhomogeneous Norm Forms for $d \le r k$):** Proves positive-density ideal $k$-free asymptotics for $1 + \sum_{j=1}^r x_j \omega_j$ unconditionally for $d \le r k$ whenever both $(1,\omega_1,\dots,\omega_r)$ and $(\omega_1,\dots,\omega_r)$ are in general position ($d \ge r + 1$).

6. **Theorem 4.2 (Unconditional Multi-Step Salberger Determinant Descent):** Proves $\mathcal{H}_{\mathrm{desc}}$ unconditionally for arbitrary rank $r \ge 2$ and cutoff $s_{\mathrm{cut}} \in [r-1, d-2]$ via incremental telescoping prime blocks $\mathcal{B}_H,\dots,\mathcal{B}_{h_{\min}}$ of bounded-degree determinant cuts ($D_j = O_{r,d,k,\varepsilon}(1)$), Schwartz--Zippel effective Noether normalization preserving $a_0(X) = L_1^{O(1)}$, and composite-$Q_{\mathrm{term}}$ projective congruence lattice bounds (Lemma 4.1).
7. **Theorem 5 (Unconditional Certified & Analytic Thresholds via Theorem A + Theorem 4.2):** Establishes ideal $k$-free (and via Theorem 3 for $k \ge r$ with $\mathfrak{S}_{\ZZ,k}(F) > 0$, rational norm $k$-free) asymptotics unconditionally across four regimes:
  1. **Table 1 (`75` records):** $r \in \{2,\dots,12\}$, $k \in \{2,\dots,10\}$ (every intermediate degree $r+2 \le d \le d_r(k)$ directly certified, reaching $d_3(10) = 77$ and $d_8(10) = 171$).
  2. **All-$r$ ideal squarefree $11r/5$ threshold:** Exhaustive verification across all $2{,}168$ intermediate pairs $(r, d)$ with $11 \le r \le 149$ and $2r+1 \le d \le \lfloor 11r/5 \rfloor$ via Theorem A(i) alone plus continuous $r \ge 150$ box majorant (`0.99493055 < 1`), exceeding the $2r+2$ degree threshold attained rationally by Xiao (2016) at $r = 12$ ($d \le 29$) and for all $r \ge 15$.
  3. **All-$d$ analytic bound (`4rk`):** For all $r \ge 3$ and $d \ge \max(288, 32 r^2)$ whenever $4 r k \ge d + (r - \frac{3}{4})(\log d)^2 + 5 r \log d$.
  4. **Ternary zero-gap bridge:** $r = 3$, all $78 \le d \le 288$ ($\theta_{\mathrm{desc}} \le 2.55601801 < 3$, leaving zero gap above $d_3(10) = 77$).

## Verification Commands & Scope

```bash
# 1. Hardened zero-float AST audit + SHA-256 + reproducibility replay
python3 -BO verify_paper22.py

# 2. Independent 128-bit Arb check reading Table 1 directly from .tex (zero shared code)
PYTHONPATH=/home/mihai/ai-labs/math/.pylibs python3 -B check_paper22_arb.py

# 3. Independent complete-factorization finite-box sample check (python-flint)
PYTHONPATH=/home/mihai/ai-labs/math/.pylibs python3 -B check_paper22_samples.py results/paper22_certificates.json

# 4. RTX 4090 CUDA exact 8-term resultant norm + Hensel + Brent-rho + 12-base MR finite-box sieve
nvcc -O3 -arch=sm_89 src/gpu_sieve_benchmark.cu -o /tmp/gpu_sieve_benchmark && /tmp/gpu_sieve_benchmark

# 5. Zero-dependency Lean 4.36.0 formalization of 11 core theorems (-DwarningAsError=true)
(cd lean && bash scripts/run_audit.sh)
```

- **Pinned JSON SHA-256:** `68fc640efb44275032e8dfad0bd5caf4c44a773cbe60ffc168cf01a3ceca7ee2` (`results/paper22_certificates.json`).
- **Lean 4.36.0 scope (`lean/Paper22/KummerPascal.lean`):** Formalizes 11 universal theorems (`vandermonde_general`, `kummer_pascal_step`, `blowup_two_term_ideal`, `blowup_two_term_quot`, `binomial_theorem_nat`, `kummer_dominant_binom_sum`, `general_position_pigeonhole`, `pigeonhole_ceil_ge_two`, `projective_lattice_minima_lower`, `projective_lattice_endpoint_convexity`, `binomial_entropy_nat`) using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, and zero `native_decide`.
