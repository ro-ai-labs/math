# Preprint 12: Conditional Deterministic Subexponential Elliptic Curve Discrete Logarithms via Restricted-Table Tensor Contraction, Algebraic Twist-Lock Compression, and Model Crossover Thresholds

**Author:** Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3

**Standalone Isolation:** Zero dependencies on any other preprint in this repository (independent Lean 4.36.0 `paper12` package with zero cross-paper imports, standalone `verify_paper12.py`, standalone `test_paper12.py`, and standalone LaTeX/PDF manuscript). For offline build speed inside this repository, `lean/lakefile.toml` and `lean/lake-manifest.json` point `packagesDir` to the shared repository `mathlib` cache (`../../../../.lake/packages`). For a completely self-contained external export, copy `lean/` **without** `.lake/`, remove the `packagesDir` line from `lean/lakefile.toml`, set `"packagesDir": ".lake/packages"` in `lean/lake-manifest.json` (retaining all pinned revisions), and run `lake build`.

## Key Results

1. **Universal $S_3$ Twist-Lock Theorem & $\mu_6$ Factor-Base Compression (Theorem 2.1, Remarks 2.2–2.3 & Proposition 2.4 — Unconditional, Lean-Verified Algebraic Core):**
   Extending Bulgaru's finite-field odd-order $j=0$ twist-locking result, we give a $4$-line symmetric proof via $S_3 = (e_2 - a)^2 - 4(e_3 + b)e_1$ that over *any* field $K$ of characteristic $\neq 2$ and any $a, b \in K$, whenever $S_3(x_1, x_2, u) = 0$ and $f(u) \in (K^\times)^2$, *both* $f(x_1)$ and $f(x_2)$ are squares in $K$ (sharpness confirmed at both single-gate and depth-$2$ even-order $2$-torsion witnesses on $E_7/\mathbb{F}_{73}$). On $E_b : y^2 = x^3 + b$ ($p \equiv 1 \pmod 3$), the non-zero-$x$ small-$|y|$ factor base $\mathcal{F}_y^*(B)$ is strictly $\mu_6$-closed; when nonempty ($N_* > 0$), it boosts ordered $m$-tuple *candidate volume* by $3^m\times$ at fixed quotient table size $N_*$ (or $(3 - 2\varepsilon/N)^m$ for $N = N_* + \varepsilon > 0$ if $(0, \pm\sqrt{b})$ is included).
2. **Exact $m$-Step Affine-Interval Energy Contraction, Zero-Kernel Theorems, & $4m$-Tuple Corollary (Theorems 3.1–3.2, Corollary 3.3 & Remark 3.4 — Unconditional, Lean-Verified Cores):**
   Proves the exact linear contraction law $\frac{\mathbb{E}[E_{\mathrm{new}}]}{\mathbb{E}[M_{\mathrm{new}}^2]} - \frac{1}{n} = \gamma(\rho - \frac{1}{n})$ via the odd-order convolution identity $\sum_{P,g} r(g-P)r(g+P) = (\sum_g r(g))^2$, yielding deterministic $m$-step full covering ($|S_m| > n/2$, $S_m + S_m = E(\mathbb{F}_p)$) once $\gamma^m \le 1/n$ (e.g. $L \ge 1 + \frac{p-1}{n-3}n^{1/m}$). Whenever $m\mathcal{F} = G$, proves that every odd function on symmetric $\mathcal{F}$ into a $2$-torsion-free abelian group $A$ obeying all $2m$-tuple equality relations extends to a global group homomorphism (exact nullity $1$ over $\mathbb{F}_n$ for cyclic odd-prime $n$, and $0$ over $\mathbb{R}$), complemented for cyclic prime-order $n$ and proper nonempty bases by the local-ring unit theorem in $\mathbb{F}_n[X]/(X^n - 1)$ and a single-base $4m$-tuple corollary for $\mathcal{F} = \bigcup_{j=1}^m \mathcal{F}_j$.
3. **Exact $q$-adic Shifted Cauchy SNF Valuation Theorem (Theorem 4.1 — Unconditional, Lean-Verified Core):**
   For every prime $q$ and shift $t$ with $\gcd(t, q) = 1$, proves $v_q(d_r) = 2r + 2v_q(r!)$ and $(q-1)v_q(d_r) + 2s_q(r) = 2qr$ for shifted Cauchy blocks $C^{(q,t)}_{a,b} = t/(t + q(a-b)) \in M_S(\mathbb{Z}_{(q)})$, cutting effective truncation rank modulo $q^M$ to $\min\{S, \lceil\frac{q-1}{2q}M\rceil + O(1 + \log_q M)\}$ ($M/4$ at $q = 2$, $M/3$ at $q = 3$).
4. **Witness-Counting Factor-Graph $3$-Stage Linnik-NTT + Complete RCB Core, Open-Terminal Rank Obstruction, & Conditional Deterministic $2^{O(b/(\log b)^{1/4})}$ DLP (Proposition 5.1, Lemma 5.2, Theorem 5.3, Theorem 6.1, Proposition 6.3, Hypothesis 6.4, Theorem 6.6 & Corollary 6.7):**
   Proves a general parsimonious witness-counting circuit-to-bipartite-network compilation lemma (Lemma 5.2) and constructs a strictly bipartite verification network with canonical bit encodings, bounded carries ($c_i \le N(2^w - 1)$), $s = O(mb)$ wires, $\Delta = O(b^{1/3}(\log b)^{2/3}) \ll s^{1/2}$, $\mu \le D = O(\log b)$ (or $\mu = 1$ bitwise), and **exact functional multiplicity $1$** (using complete Karatsuba $12$-mul RCB Algorithm 7/1 with proved chord/doubling denominator nondegeneracy and canonical unique $Z_{\mathrm{fin}} W \equiv 1 \pmod p$). Proves unconditionally that for $B = \lceil n^{1/m}\rceil \ge 2m + 1$, base-$B$ mod-$3$ leftmost binary search recovers $k \in \{0, \dots, n-1\}$ in $\lceil\log_2 n\rceil + O(m)$ queries (with balanced left queries having multiplicity $\in \{0, 1\}$, Remark 6.2). Proves the **Open-Terminal Rank Obstruction** (Proposition 6.3, Lean-verified) ruling out table-independent $2^{o(s)}$ rank-$1$ open-terminal core decompositions, and isolates the scalar restricted-table contraction oracle $\mathrm{STCO}(C, 1/2)$ on indexed $\mathbb{F}_3$-weighted lists (not established by any cited theorem for the full input class), yielding conditional deterministic $2^{2\sqrt{Ca}\,b/(\log_2 b)^{1/4} + o(\cdot)}$ DLP on odd-order elliptic curves (handling small orders $B < 2m + 1$ by direct enumeration) and a group-generic corollary instantiated for $\mathbb{F}_p^\times$.
5. **Model-Specific Necessary Crossover Conditions (Theorem 7.1 & Remark 7.2 — Unconditional for the Specified Model, Lean-Verified Inequalities):**
   Proves for the additive exponent model $E(m; L) = b/m + Camb/\sqrt{L}$ that $E(m; L) < b/2 \implies L > 256\,C^2 a^2$ ($m = 4$) and $E(m; L) < b \implies L > 16\,C^2 a^2$ ($m = 2$). While explicitly model-specific rather than a universal complexity lower bound, illustrative $256$-bit NTT word-layer models (including Bulgaru's $3M+2S$ $S_3$ schedule at $49\,KD$, $21.65\times$ threshold gain, and our $4M+2S$ schedule at $60\,KD$, $14.44\times$ gain, distinguishing benchmark $q_{\mathrm{ntt}} = 4{,}161{,}793$ from Xylouris-form $q_{\mathrm{xyl}} = 104{,}857{,}601$) show no demonstrated practical improvement over Pollard's $\rho$ at $256$ bits.

## Contents

- [`deterministic_buffer_contracted_ecdlp.tex`](deterministic_buffer_contracted_ecdlp.tex) / [`deterministic_buffer_contracted_ecdlp.pdf`](deterministic_buffer_contracted_ecdlp.pdf): Full standalone manuscript.
- [`figures/fig1_snf_and_crossover.pdf`](figures/fig1_snf_and_crossover.pdf): Vector figure plotting exact $q$-adic SNF staircases ($q \in \{2,3,5,7\}$) and the asymptotic fixed-exponent crossover approximation across all four illustrative gate schedules ($a \in \{1254, 726, 330, 269.5\}$) and both unit-wire references.
- [`lean/`](lean/): Standalone Lean 4.36.0 package `paper12` (`55` public theorems + `4` public lemmas = `59` public explicit proof declarations, `60` total with `1` private lemma, `6` definitions, `193` kernel-audited `ConstantInfo.isTheorem` declarations locked in `lean/scripts/Audit.lean`, `0 sorryAx`, `0 native_decide`, standard axioms only, zero cross-paper imports).
- [`verify_paper12.py`](verify_paper12.py), [`test_paper12.py`](test_paper12.py), [`results/paper12_audit.json`](results/paper12_audit.json), [`results/SHA256SUMS`](results/SHA256SUMS): Deterministic 7-stage verification suite (mandatory `RuntimeError` checks active even under `python3 -O`; exhaustive small-curve RCB row-decomposition prototype + separate shifted-Cauchy SNF audit + exact-integer covering checks; does not implement asymptotic $\mathrm{STCO}$) and 7 regression/sharpness tests.

## Verification Commands

Run from the repository root:

```bash
# 1. Pure-kernel Lean 4.36.0 build & axiom audit
(
  cd preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/lean
  lake build && lake env lean scripts/Audit.lean
)

# 2. Deterministic Python verification (verifies byte-identical JSON & matching SHA256SUMS, even under -O)
python3 preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/verify_paper12.py --dry-run

# 3. Regression & adversarial sharpness test suite (7 tests)
python3 -m pytest -v preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/test_paper12.py
```
