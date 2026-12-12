# Program I ($\mathcal{C}_{p \to \infty}$): Technical Experiment Log (Historical Archive)

> **Superseded Technical Log (`v2.1.1`):** This document is retained as a detailed experimental archive. The authoritative, revised mathematical statements are in `holomorphic_elliptic_reciprocity.tex` and `secp256k1_classical_barriers.tex`. In particular: (1) the positive branch $\mathcal{J}_+(k, \alpha) := \mathcal{J}_{-3}(a, \alpha)$ requires **both** $a \equiv k \pmod{\alpha}$ **and** $a \equiv 1 \pmod{1-\omega}$ ($aU = +U$); (2) global extremality $|\mathcal{J}_+(k, \alpha)| \le |\mathcal{J}_{-3}(2, \alpha)|$ and the uniform $\Omega(n/\ln^2 n)$ Fourier lower bound underlying the conditional $O(\log^3 n \log\log n)$-query Kitaev reduction are empirically supported conjectures, not unconditional theorems; (3) the $\tilde{O}(n^{2/3})$ trade-off applies strictly to dense bivariate BSGS and specific low-displacement-rank matrix-compression models (not general circuits); and (4) the Lean 4 declarations formalize supporting algebraic/combinatorial lemmas.

**Target Program:** *Program I* — Effective $\iota_p \to \iota_\infty$ comparison symbols bridging computable $p$-adic Deuring lifts $\iota_p(\widetilde{x}(R)) \in \mathbb{Z}_p$ to complex Abel–Jacobi coordinates $\iota_\infty(\widetilde{x}(R)) = \wp(k\Omega/(\pi_p - 1)) \in \mathbb{C}$ on the CM ray class field $H_{\pi_p - 1}$ of $E_7: y^2 = x^3 + 7$ (`secp256k1` family) and general CM elliptic curves.
**Status:** Archived technical log feeding the revised `v2.1.1` manuscripts.
**Formal Verification:** 42 `sorry`-free, standard-axiom Lean 4.36.0 supporting lemmas at the end of Wave 5 (expanded to 54 across the full package; exact coverage table in `README.md`).
**Experimental Artifacts:** `frontier_obj1_results.json`, `frontier_obj1_wave2b_results.json`, `frontier_obj1_wave3_results.json`, `frontier_obj1_wave4_results.json` (plus earlier certified datasets `universal_holomorphic_reciprocity_results.json`, `track3_evaluator_frontier_results.json`).

---

## 1. Executive Summary of Program I

Program I produced an explicit $\iota_p \to \iota_\infty$ symbol ladder from mod $p^4$ down to **pure $\mathbb{F}_p$ (mod $p^1$, zero $p$-adic lifts)**, universal zero-constant reciprocity, $X_0(3)$ modular rigidity, $N \ge 7$ residue-jump expansions, exact evaluation at $a=2$, and finite-Fourier duality observations on $\ker[\alpha] \leftrightarrow \ker[\bar\alpha]$.

Within our studied models, Waves 1–5 also isolated four specific obstructions and conditional reductions:

| Program I Frontier | Question | Final Result | Status |
| :--- | :--- | :--- | :--- |
| **1. Precision / Height** | Can $\iota_p \to \iota_\infty$ work with minimal $p$-adic precision? | **YES (finite census to mod $p^1$):** $p^4$ ($\mathcal{T}_y$) $\to p^3$ ($\mathcal{T}_x$) $\to p^2$ ($M_k$, Chowla–Selberg RMS $0.5326\sqrt{n}\ln n$) $\to$ **pure $\mathbb{F}_p$ mod $p^1$** ($\mathcal{J}_+$ on the positive branch $a \equiv 1 \pmod{1-\omega}$, $\mathcal{K}_{-4}$, `100%` unique lifts across `109,638` / `21,912` census labels; global extremality conjectural). | **Positive (Census + Conjecture)** |
| **2. Single-Point $O(\log p)$ Jet Tower** | Do higher $p$-adic deformations $\partial_\varepsilon^m \widetilde{x}_\varepsilon(P)$ on $y^2 = x^3 + \varepsilon x + b$ leak new algebraic invariants? | **NO — PICARD–FUCHS ALGEBRAIC CLOSURE:** Exact $O(\log p)$ Katz–Halphen value $Z(P) = -\frac{1}{n}\Lambda_{n-1}(P)$ satisfies $\delta x|_0 = (yZ + x^2)/(3b)$ and $\frac{1}{2}\delta^2 x|_0 = (y + xZ)^2/(12b^2)$ (`130/130` mod $p^4$); closed polynomial derivation $(D_\varepsilon x, D_\varepsilon y, D_\varepsilon Z)$ on $\mathbb{Q}(b, \Delta^{-1})[x,y,Z]$ forces every $m$-th order jet into $\mathbb{Q}(b)[x,y,Z]$ (algebraic steps in Lean 4). | **Proved (Algebraic)** |
| **3. Orbit-Sum Evaluator Trade-off** | Can dense bivariate BSGS / low-displacement-rank schemes evaluate $M_k \bmod p^2$, $K_Z(k)$, or $\mathcal{J}_+(k, \alpha) \bmod p$ below $n^{2/3}$? | **RESTRICTED $\tilde{O}(n^{2/3})$ TRADE-OFF:** Dense bivariate BSGS obeys $4(B^2 + n/B)^3 \ge 27 n^2$. On tested $E_7(\mathbb{F}_p)$ instances, $A = C_1 C_2^T$ has squarefree full-degree minimal polynomial (`40/40`) and full displacement rank (`40/40` vs `2/40` at $k = 1$; scalar identity in Lean 4), obstructing Krylov/Wiedemann and displacement-rank compression for those operators (not a general circuit lower bound). | **Restricted Model Barrier** |
| **4. Conditional Kitaev Reduction** | Does a fast oracle for $\mathcal{J}_+, \mathcal{K}_{-4}$ recover $k$? | **CONDITIONAL $O(\log^3 n \log\log n)$ REDUCTION:** Conditioned on a uniform $\Omega(n/\ln^2 n)$ dual-frequency Fourier lower bound (`Conjecture 5.3` in Paper 2), median-of-means Kitaev unwrapping recovers $k$ with probability $\ge 1-\delta$. Empirically corroborated through `n = 263,083` (`20/20` blind; `20/20` at `n = 64,879` from $\mathbf{1}[\mathcal{J}_+=0]$). | **Conditional Prop. + Conjecture** |

---

## 2. Theorem 1 — Exact All-Order $p$-Adic Deformation Jet Closure (Picard–Fuchs / Halphen)

On the first-order deformed curve $\mathcal{E}_\varepsilon: y^2 = x^3 + \varepsilon x + b$ ($g_2 = -4\varepsilon$, $g_3 = -4b$, $\Delta = 27b^2 + 4\varepsilon^3$), every $n$-torsion point $\widetilde{P} = (x_0, y_0) \in E_b(\mathbb{Z}_p)[n]$ lifts uniquely to $\widetilde{P}_\varepsilon = (x_\varepsilon, y_\varepsilon) \in \mathcal{E}_\varepsilon(\mathbb{Z}_p[[\varepsilon]])[n]$.

1. **$O(\log n)$ Katz–Eisenstein Chord-Slope Functor:** Defining $Z(P) := -\frac{1}{n}\Lambda_{n-1}(P) \pmod{p^M}$ by telescoping the chord/tangent slopes $\lambda(A, B)$ along the binary addition chain for $(n-1)P = -P$ computes the exact algebraic completed Weierstrass zeta value $E_1^*(P) \in H_{\pi_p - 1}$ in $O(\log n)$ $p$-adic operations (matching 60-digit complex $E_1^*$ with exact chord sign $+1$).
2. **Closed Polynomial Derivation on $\mathbb{Q}(b, \Delta^{-1})[x, y, Z]$:** Solving the Halphen–Picard–Fuchs system holding the torsion fraction $(a/n, b/n)$ fixed yields the exact closed derivation (`frontier_obj1_wave4_results.json`, Lean 4 `e7_halphen_picard_fuchs_curve_invariance`):
   $$\begin{aligned}
   D_\varepsilon(x) &\;=\; \frac{9 b y Z + 9 b x^2 + 6 b \varepsilon + 2\varepsilon^2 x}{27 b^2 + 4\varepsilon^3},\\
   D_\varepsilon(y) &\;=\; \frac{3\bigl(9 b x^2 Z + 9 b x y + 3 b \varepsilon Z + 2\varepsilon^2 y\bigr)}{2(27 b^2 + 4\varepsilon^3)},\\
   D_\varepsilon(Z) &\;=\; -\frac{9 b x Z + 9 b y - 2\varepsilon^2 Z}{2(27 b^2 + 4\varepsilon^3)},
   \end{aligned}$$
   which preserves the curve ideal $y^2 - (x^3 + \varepsilon x + b)$ identically.
3. **Exact Specializations at $\varepsilon = 0$ (Certified `130/130` mod $p^4$ across `p = 43, 67, 163`; Lean 4 `e7_halphen_jet2_perfect_square`):**
   $$x_1 \;=\; D_\varepsilon(x)\Big|_0 \;=\; \frac{y Z + x^2}{3 b}, \qquad x_2 \;=\; \frac{1}{2} D_\varepsilon^2(x)\Big|_0 \;=\; \frac{(y + x Z)^2}{12 b^2}$$
   (on `secp256k1` $b = 7$: $(y Z + x^2)/21$ and $(y + x Z)^2 / 588$), and by induction on $m$, **every $m$-th order deformation jet $\frac{1}{m!}D_\varepsilon^m(x)|_0$ lies in $\mathbb{Q}(b)[x_0, y_0, Z_0]$**. No higher jet creates any new algebraic generator beyond $(x_0, y_0, Z_0)$.

---

## 3. Conditional $O(\log^3 n \log\log n)$-Query Kitaev Reduction & Finite Fourier Evidence

Empirically, the normalized 1D DFT power of $\psi(k) = \log(1 + |\mathcal{J}_+(k, \alpha)|)$ over $\mathbb{Z}/n\mathbb{Z}$ at the **explicit public dual frequency**
$$f_1 \;=\; \frac{a - 2b}{6} \bmod n \qquad (\alpha = a + b\omega \text{ on } E_7), \qquad f_1 \;=\; 2a \bmod n \qquad (\alpha = a + bi \text{ on } E_{-4})$$
scales as $\Theta(n / \ln^2 n)$ across our finite benchmark range (`n = 199` to `n = 263,083` on $E_7$, and `n = 257` to `n = 16,433` on $E_{-4}$):

| Curve / Symbol | $n$ | `log1p` peak | `log1p` $\cdot\frac{\ln^2 n}{n}$ | `1-bit` ($\ge 2$ or $0$) $\cdot\frac{\ln^2 n}{n}$ | Unit phase / signed $\cdot\frac{\ln^2 n}{n}$ | Blind Kitaev Recovery |
| :--- |---:|---:|---:|---:|---:|:---|
| $E_7$, $\mathcal{J}_+$ | 829 | 23.82 | 1.2975 | 0.8081 (`ge2`) | 0.8942 (`phase`) | `10/10` |
| $E_7$, $\mathcal{J}_+$ | 2,089 | 41.07 | 1.1488 | 0.6226 (`ge2`) | 0.9870 (`phase`) | `10/10` |
| $E_7$, $\mathcal{J}_+$ | 8,563 | 93.35 | 0.8939 | 0.5648 (`ge2`) | 0.9192 (`phase`) | `10/10` |
| $E_7$, $\mathcal{J}_+$ | 32,839 | 294.07 | 0.9684 | 0.6577 (`ge2`) | 1.0380 (`phase`) | — |
| $E_7$, $\mathcal{J}_+$ | 64,879 | 500.40 | 0.9469 | 0.6713 (`ge2`) | 0.9970 (`phase`) | `20/20` (`log1p` $M=512$; **`0`-bit** $M=1024$) |
| $E_7$, $\mathcal{J}_+$ | 263,083 | 1,517.09 | 0.8982 | 0.6674 (`ge2`) | 1.1192 (`phase`) | `20/20` (`log1p` $M=1024$) |
| $E_{-4}$, $\mathcal{K}_{-4}$ | 1,453 | 21.86 | 0.7977 | — | 1.6360 (`signed`) | — |
| $E_{-4}$, $\mathcal{K}_{-4}$ | 4,177 | 38.06 | 0.6334 | — | 1.7181 (`signed`) | — |
| $E_{-4}$, $\mathcal{K}_{-4}$ | 16,433 | 137.80 | 0.7902 | — | 1.8716 (`signed`) | — |

**Conditional Consequence (proved in `Proposition 5.2` of `holomorphic_elliptic_reciprocity.tex`):** Assuming a uniform $\Omega(n / \ln^2 n)$ lower bound on the normalized DFT power at $f_1$ (`Conjecture 5.3`), median-of-means Kitaev phase unwrapping recovers $k$ with probability $\ge 1 - \delta$ in **$O(\log^3 n (\log\log n + \log(1/\delta)))$** adaptive oracle queries (no $L^\infty$ bound required). Proving the uniform asymptotic Fourier lower bound and a rigorous 1-bit error bound remains open.

---

## 4. Theorem 3 — Exact Analytic Proofs of the Remaining Object I Algebraic Laws

Both previously empirical core laws of $\mathcal{J}_{-3}$ and $\mathcal{J}_+$ in `PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md` (Theorem 3.1) are now completely proved:

### 4.1 Closed-Form Extremum $\mathcal{J}_{-3}(2, c) = -\epsilon_c^{-2}(c - \epsilon_c)/(2\sqrt{-3})$
*Proof (5 lines, verified to $3.5 \times 10^{-50}$, Lean 4 `e7_extremum_residue_balance`).*
Let $\gcd(c, 6) = 1$ in $\mathbb{Z}[\omega]$, and let $\epsilon_c = s \epsilon_2 \in \mu_6$ ($s \in \{\pm 1\}$, $\epsilon_2 \in \mu_3$) satisfy $c \equiv \epsilon_c \pmod{2(1-\omega)}$. Apply the Cauchy Residue Theorem to $H_2(z) = f(2z)f(cz)/f(z)$ on $E_7$:
- At $\{O, +U, -U\}$: residues sum to $-\frac{1}{2c} + \frac{1}{4c} + \frac{1}{4c} = 0$.
- At $\ker[c]^*$ and $\pm U + \ker[c]^*$: residues sum to $-\frac{1}{c}\mathcal{D}_{E_7, U}(2, c)$.
- At $T_1, T_2, T_3 \in E_7[2]^*$: the simple zeros of $f(z)$ and $f(cz)$ cancel, leaving simple poles of $f(2z)$ with residue $-\frac{c}{2}\frac{f'(c T_j)}{f'(T_j)} = -\frac{c}{2}\epsilon_2^{-2} = -\frac{c}{2}\epsilon_c^{-2}$ (total $-\frac{3}{2} c\,\epsilon_c^{-2}$).
- At the six points $T_j \pm U$: $2(T_j \pm U) = \mp U$ gives residue $+\frac{1}{4}\frac{f(c(T_j \pm U))}{f(T_j \pm U)}$; since $-T_j = T_j$, $c(T_j \pm U) = \epsilon_2 T_j \pm s U = \epsilon_c(T_j \pm U)$, so the ratio is $\epsilon_c^{-1}$ on all $6$ points (total $+\frac{3}{2}\epsilon_c^{-1}$).

Hence $\mathcal{D}_{E_7, U}(2, c)/c = -\frac{3}{2} c\,\epsilon_c^{-2} + \frac{3}{2}\epsilon_c^{-1} = -\frac{3}{2}\epsilon_c^{-2}(c - \epsilon_c)$, and dividing by $3\sqrt{-3}$ yields $\mathcal{J}_{-3}(2, c) = -\epsilon_c^{-2}(c - \epsilon_c)/(2\sqrt{-3})$. $\square$

### 4.2 Finite Fourier Self-Duality on $\ker[\alpha] \leftrightarrow \ker[\bar\alpha]$ and Proof of the Duplication-Conjugation Involution
Define the **Katz-over-$f$ cross-trace** $K_Z(k, \alpha) := \frac{1}{2}\sum_{P \in \ker[\alpha]^*} Z(kP)/f(P)$ (which satisfies $\bar\alpha K_Z(k, \alpha) \in \mathbb{Z}[\omega]$ and $\bar\alpha K_Z(k, \alpha) \equiv \operatorname{Tr}(\alpha)/(2k) \pmod{\alpha}$, verified `108/108` exact on `n = 31, 79`).

*Proof of $\mathcal{J}_+(2k^{-1}, \alpha) = \delta_\alpha\overline{\mathcal{J}_+(k, \alpha)}$ (verified term-by-term to $10^{-39}$–$10^{-41}$).*
1. **Kronecker–Eisenstein Finite Fourier Self-Duality:** Expanding $Z(u)$ over $\lambda \in \mathbb{Z}[\omega]^*$ and $1/f(u) = \frac{1}{3}\sum_{j=1}^3 x_j^{-1} Z(u - T_j)$ over odd $\mu \in \mathbb{Z}[\omega]$ ($2 \nmid \mu$) and applying finite Poisson summation on $\ker[\alpha]$ ($s_0 \equiv -b^{-1} \pmod n$ for $\alpha = a + b\omega$, $\delta_\alpha \in \mu_3$ with $\alpha \equiv \delta_\alpha \pmod 2$) gives the exact self-dualities (certified to $10^{-39}$):
   $$\widehat{Z}(r) = -\alpha\,Z_b\!\left(\frac{s_0 r}{\bar\alpha}\right), \qquad \widehat{(1/f)}(r) = -\delta_\alpha\,\alpha\,\frac{1}{f_b\!\left(\frac{s_0 r}{2\bar\alpha}\right)},$$
   $$\widehat{(1/x)}(r) = -\delta_\alpha\,\alpha\,\frac{1}{x_b\!\left(\frac{s_0 r}{\bar\theta\bar\alpha}\right)}, \qquad \widehat{h_2}(r) = +\alpha\,h_{2, b}\!\left(\frac{s_0 r}{2\bar\theta\bar\alpha}\right),$$
   where $\theta = 1 - \omega$, $\bar\theta = 1 - \omega^2$, and $h_2(P) = \frac{21 x(P)}{56 - x(P)^3}$.
2. **Plancherel Involution for $K_Z$ and $T_2$:** By Plancherel on $\mathbb{Z}/n\mathbb{Z}$ with substitution $s = s_0 r / 2$ (and $s = s_0 r / (2\bar\theta)$ for $T_2$), the factor-$2$ denominator in $\widehat{1/f}$ and $\widehat{h_2}$ produces exact involutions:
   $$\bar\alpha\, K_Z(2 m^{-1}, \alpha) \;=\; -\delta_\alpha\,\overline{\bar\alpha\, K_Z(m, \alpha)}, \qquad T_2(2 k^{-1}, \alpha) \;=\; \delta_\alpha\,\overline{T_2(k, \alpha)}.$$
3. **Exact $\theta$-Distribution Reduction of $T_1$ into $K_Z$ (Lean 4 `e7_inv_f_three_torsion_average_h1`, `e7_t1_katz_binomial_coefficients`):** Using the two exact $\theta$-distribution identities $f(z) = -\frac{3}{2}Z(z) + \frac{\theta}{2}Z(\theta z)$ and $h_1^{(21)}(z) = \frac{21 x(z)}{y(z)(56 - x(z)^3)} = \frac{1}{4}\frac{1}{f(z)} - \frac{\bar\theta}{12}\frac{1}{f(\theta z)}$ (both verified to $10^{-40}$), multiplying and re-indexing $Q = \theta P$ yields
   $$T_1(k, \alpha) \;=\; \frac{1}{\sqrt{-3}\,\alpha}\left(-K_Z(k, \alpha) + \frac{\theta}{4}K_Z(\theta k, \alpha) + \frac{\bar\theta}{4}K_Z(\theta^{-1} k, \alpha)\right)$$
   (verified to $6.18 \times 10^{-41}$ across all $k$). Under $k \mapsto 2k^{-1}$, the $K_Z$ involution maps the first term to $\delta_\alpha$ times its conjugate and swaps the second and third terms into $\delta_\alpha$ times each other's conjugates, yielding $T_1(2k^{-1}, \alpha) = \delta_\alpha\overline{T_1(k, \alpha)}$. Subtracting $T_2$ proves $\mathcal{J}_+(2k^{-1}, \alpha) = \delta_\alpha\overline{\mathcal{J}_+(k, \alpha)}$. $\square$

---

## 5. Restricted Evaluator Trade-off Synthesis ($\operatorname{Tr}(C_1 C_2^T)$)

Every Program I orbit trace ($M_k$, $K_Z$, $\mathcal{J}_+$) splits under BSGS ($m = a + bB$) into ratios of constant-rank ($\le 4$) matrices (`frontier_obj1_results.json`), linking dense bivariate / structured-matrix evaluation to the Bivariate Cauchy Trace $\operatorname{Tr}(C_1 C_2^T) = \sum_{b, a} \frac{1}{(x_b - y_a)(z_b - w_a)}$. Via the scalar identity formalized in Lean 4 (`cauchy_product_displacement_identity`), $D_x(C_1 C_2^T) - (C_1 C_2^T) D_z$ collapses to rank $\le 2$ when $y = w$ (`2/40` positive control at $k = 1$) while tested $E_7(\mathbb{F}_p)$ instances at $k \neq 1$ show full displacement rank (`40/40`) and squarefree degree-`40` minimal polynomial (`frontier_obj1_wave2b_results.json`), obstructing displacement-rank and Krylov/Wiedemann compression for those operators (without implying a general circuit lower bound).

---

## 6. Lean 4.36.0 Supporting Lemmas (Wave 5: 36 $\to$ 42 Lemmas)

| New Wave 5 Lemma (`ClassicalBarrierClosures.lean`) | Exact Formalized Role |
| :--- | :--- |
| `e7_halphen_picard_fuchs_curve_invariance` | Algebraic curve-invariance identity for $(D_\varepsilon x, D_\varepsilon y, D_\varepsilon Z)$ on $y^2 = x^3 + \varepsilon x + b$ |
| `e7_halphen_jet2_perfect_square` | Algebraic identity $\frac{1}{2}D_\varepsilon^2(x)|_0 = (y + x Z)^2 / (12 b^2)$ |
| `e7_inv_f_three_torsion_average_h1` | Algebraic $3$-torsion inverse-$f$ average yielding $h_1 = 63x / (y(56 - x^3))$ |
| `e7_t1_katz_binomial_coefficients` | Algebraic $\theta$-distribution coefficients $(-1, \theta/4, \bar\theta/4)$ |
| `cauchy_product_displacement_identity` | Scalar rational-function identity underlying the $C_1 C_2^T$ displacement operator |
| `e7_extremum_residue_balance` | Algebraic residue-sum cancellation for $\mathcal{J}_{-3}(2, c) = -\epsilon_c^{-2}(c - \epsilon_c)/(2\sqrt{-3})$ |

---

## 7. Archival Note

See `holomorphic_elliptic_reciprocity.tex` and `secp256k1_classical_barriers.tex` for the authoritative `v2.1.1` presentation, exact separation of proved theorems vs conjectures, and follow-up Programs II and III.
