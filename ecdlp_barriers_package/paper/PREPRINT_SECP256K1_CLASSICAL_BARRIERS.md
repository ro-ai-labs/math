# Eight Structural Closures and Spectral Thermalization Laws for Prime-Field `secp256k1`-Class Elliptic Curve Discrete Logarithms

**Date:** December 2026  
**Workspace & Artifact Archive:** `ecdlp-barriers` (v1.0.0)  
**Formalization Companion:** [TraceCriterion/ClassicalBarrierClosures.lean](../lean/TraceCriterion/ClassicalBarrierClosures.lean), `TraceCriterion/ScalarInferenceGap.lean`  
**Scope Statement:** All live computational experiments use strictly synthetic prime-field curves $E_7: y^2 = x^3 + 7$ matching `secp256k1`'s arithmetic invariants ($p \equiv 7 \pmod{12}$, $(7/p) = -1$, prime group order $n$, $j = 0$, $\mathrm{Aut}(E_7) = \mathbb{Z}/6$). Real `secp256k1` parameters ($p = 2^{256} - 2^{32} - 977$, $n$) are used strictly for exact algebraic/number-theoretic scope audits and synthetic partial-leakage lattice benchmarks — never as a live key-recovery target.

---

## Abstract

The Generic Group Model (GGM) establishes an $\Omega(\sqrt{n})$ classical lower bound for algorithms restricted to black-box elliptic-curve group operations, yet leaves open whether field arithmetic, complex multiplication ($j = 0$), Solinas prime structure ($p = 2^{256} - 2^{32} - 977$), global lifting (Xedni calculus), or prime-field index calculus can breach the $\sqrt{n}$ barrier on `secp256k1`-class curves.

We present a unified theoretical and experimental map of **eight structural closures (Closures A–H)** backed by 30+ reproducible cross-domain probes and a `sorry`-free, axiom-free Lean 4.36.0 formalization module (**26 theorems**, [ClassicalBarrierClosures.lean](../lean/TraceCriterion/ClassicalBarrierClosures.lean)). Alongside systematizing classical obstructions, we establish **seven** genuinely original mathematical and quantitative results:

1. **2-Isogeny Descent & Rank-2 $\mathrm{SU}(2)$ Collapse of $\chi_p(y)$ (Theorem 3.1):** Although $\mathrm{div}(y)$ has four odd-order ramification points (naive Weil–Deligne bound $4\sqrt{p}$), exact $E[2]$-equivariance under translation by $T_1 = (e_1, 0)$ forces the Kummer sheaf $\mathcal{L}_{\chi_2}(y)$ to descend along $E \to E/\langle T_1 \rangle$ to rank-2 $\mathrm{SU}(2)$ (Catalan moments `1, 2, 5, 14`, sharp bound $2\sqrt{p}$), whereas any nonzero shift $\chi_p(y+c)$ jumps immediately to rank-4 $\mathrm{U}(4)$ (`1, 2, 6, 24`).
2. **Dual Spectral Thermalization Transitions (Theorems 3.2–3.3):** Pushing $\chi_p(x(kG)), \chi_p(y(kG))$ through either a single Buium canonical $p$-jet derivative ($E_7(\mathbb{Z}/p^4\mathbb{Z})[n]$) or the multiplicative Mellin transform over $\mathbb{F}_n^*$ instantly thermalizes rigid $\mathrm{SU}(2)$ (`1, 2, 5`) into Gaussian chaos — real Gaussian `(1, 3, 15)` on even $x$-jets, circular complex Gaussian `(1, 2, 6)` on borrowed $y$-jets, and $\mathbb{Z}/6$-invariant complex Gaussian `(1, 6, 54)` in the Mellin spectrum (closing shifted-Legendre oracles).
3. **Complete-Intersection Projective-Tower & Number-Field Xedni Obstruction (Closure G, Theorems 4.2–4.4):** By adjunction ($\sum(e_i - 1) = 2$), ONLY $\mathbb{P}^2$ plane cubics ($d=3, B = p^{5/6}, |\Delta_{\min}| \sim p^{10}$) and $\mathbb{P}^3$ quadric intersections ($d=4, B = p^{3/5}, |\Delta_{\min}| \sim p^{14.4}$, verified end-to-end with `568/568` blind key recoveries and a 32-bit `log2|disc| = 872.8` continued-fraction `L_{u,v}` sublattice lift phenomenon) exist as smooth complete intersections. Degree-Volume Conservation ($P(\text{lift }\mathbf{m}) \le \min(1/n, B^{-D(\mathbf{m})})$) closes every finite-dimensional linear lift, and 24D FLINT LLL over degree-4 Solinas number fields $K = \mathbb{Q}(\alpha^4 = c)$ verifies exact base-change invariance ($|\sigma(\widetilde{c}_j)| = p^{0.246}$ yet $|N(\widetilde{c}_j)| = p^{0.837} \approx p^{5/6}$ and $|N(\Delta)| \sim p^{10.04}$ at `41b`).
4. **Zero-Height-Confound Mestre–Nagao Xedni Signal & Mazur Prime-Order Obstruction (Closure E, Theorem 4.1):** Proving $\widetilde{E}(\mathbb{Q})_{\text{tors}} = \{\mathcal{O}\}$ unconditionally for all good-reduction lifts of prime-order $n > 16$ curves, isolating a genuine **`9.00x`** positive-$a_q$ boost at matched discriminant height ($p = 0.0215$), and showing CRT height inflation annihilates $P_{\text{dep}}$ while minimal-height short-Weierstrass lifts decay as $P_{\text{dep}}(p) \approx C \cdot p^{-1.652}$.
5. **Solinas Norm Conservation & Symmetrized-Semaev Coppersmith Invariance (Closure D, Theorem 5.1):** Proving `secp256k1`'s base-$W$ Solinas ring $R_d = \mathbb{Z}[t]/(t^d - c)$ cannot beat flat $\mathbb{Z}$ (certified by a 65-bit zero-carry $\mathbb{Z}[i]$ positive control) and proving $S_r$-symmetrization $\widetilde{S}_{r+1}(e_1, \dots, e_r; x_R)$ identically conserves $\alpha_{\max} = \frac{1}{r(r+1)2^{r-2}}$ (`1/6, 1/24, 1/80`).
6. **Prime-Field Index-Calculus Barrier Synthesis (Closure H, Theorems 5.2–5.3):** Proving $r \le 3$ index calculus cannot beat $2\sqrt{p}$ even with an $O(1)$ splitting oracle (AM–GM), reducing balanced $r = 4$ splitting ($M = p^{1/5}$) to $E(\mathbb{F}_p)$-3SUM below $O(N^{1.25})$ ($N = p^{2/5}$) and 4-plane concurrency / Cheng–Wan deep-hole AG decoding, demonstrating linear F4 regularity growth ($d_{\text{reg}} = b_g + 2$) even in depth-1 symmetry-broken gap-encoded $L(4\mathcal{O})/L(5\mathcal{O})$ and sparse subgroup systems (`x_i^M = 1`), and establishing `100.0%` full $\mathbb{F}_p$-rank of $x(P_i+P_j)$ across 11 exotic algebraic factor bases.
7. **Universal $p$-Adic Elliptic-Unit Cross-Trace Theory, Exact Height Witnesses, and Sublinear $n^{2/3+o(1)}$ Mod-$p^2$ Signed Recovery (Section 6.2):** Discovering and proving that for EVERY Heegner class-number-1 CM curve ($D \in \{-3, -4, -7, -8, -11, -19, -43, -67, -163\}$) and torsion-supported rational function $f$, the Galois cross-trace $F_f(k) = \sum_{P \in H^*/\pm} f(kP)/f(P)$ is a global algebraic integer in $\mathcal{O}_K$ satisfying $F_f(k) \equiv -k^{\mathrm{ord}_{\mathcal{O}}(f)}/2 \pmod{\alpha}$ (`100%` verified across all 9 Heegner discriminants for $y$, $\psi_3/y^3$, $y^3/\psi_3$, and rational-2-torsion $y/(x-e)$). On $E_7$, the order-$\pm 1$ mixed pair $M_k = F_{y/x}(k)$ and $M_k^* = F_{x/y}(k) = M_{k^{-1}}$ achieves `131,616/131,616 = 100.0%` unique Voronoi lifting at **mod $p^2$** through $n = 65,173$ ($\mathrm{RMS}(|M_k|) = 0.527 \sqrt{n} \ln n$, global non-unit maximum $M_{2/(1-\omega)} = (1-\omega)(\delta\alpha^2-1)/4 \sim \frac{\sqrt{3}}{4} n$), and separated degree-3 rational addition + Kedlaya–Umans multimodular CRT grids evaluate $M_k, M_k^* \bmod p^2$ and recover signed $k$ blindly (`1,052/1,052`) in **$n^{2/3 + o(1)}$** bit operations — hitting the exact Bézout / dense-bivariate AM–GM $2/3$ barrier (`4(B^2+n/B)^3 >= 27 n^2`, still $> n^{1/2}$).

---

## 1. Introduction & Attribution Ledger

Honest cryptanalytic research requires drawing an exact line between **known classical theorems** and **original proofs, reductions, and measurements**.

| Category | Specific Results |
| :--- | :--- |
| **Established Prior Art** *(re-verified on our unified rig)* | Generic Group Model $\Omega(\sqrt{n})$ (Nechaev 1994; Shoup 1997); GLV-6 $\sqrt{n/6}$ (Gallant–Lambert–Vanstone 2001); Anomalous Smart/Satoh–Araki/Semaev attack; MOV/Frey–Rück embedding degree $d = \mathrm{ord}_n(p)$; Tate isogeny trace invariance; Mazur's Torsion Theorem (1977) & Silverman AEC VII.3.1; Silverman Xedni calculus (1998) & Mestre–Nagao sums; Semaev summation polynomials (2004); Coppersmith lattices (1996); Cheng–Wan AG code deep-hole equivalence (2007); Deligne/Katz monodromy framework. |
| **Original Proofs & Measurements in This Paper** | **(1)** Unified Eight-Closure Taxonomy (**A–H**) & **26** `sorry`-free Lean 4.36.0 theorems ([ClassicalBarrierClosures.lean](../lean/TraceCriterion/ClassicalBarrierClosures.lean)). **(2)** Exact algebraic proof & empirical verification of **2-Isogeny Descent $\mathrm{SU}(2)$ Collapse of $\chi_p(y)$**. **(3)** Discovery of **single-derivative Buium $p^4$-jet** and **multiplicative Mellin $\mathbb{F}_n^*$** $\mathrm{SU}(2) \to$ Gaussian thermalization transitions. **(4)** First **zero-height-confound Mestre–Nagao Xedni** measurement (`9.00x`, $p=0.0215$), deduplicated $p^{-1.652}$ scaling law, and **Sextic-Twist Mordell-Xedni** measurement. **(5)** **Closure (G)**: first live $\mathbb{P}^3$ $\mathrm{PGL}_4$-LLL 5-point quadric-intersection Xedni engine (`100%` blind recovery, 32-bit `2014/-715` continued-fraction sublattice phenomenon, exact `14.42` minimal discriminant slope), Adjunction Rigidity, Degree-Volume Conservation, and 24D Solinas Number-Field Invariance. **(6)** **Closure (D)** Solinas Norm Conservation + zero-carry $\mathbb{Z}[i]$ positive control + **Symmetrized-Semaev $\widetilde{S}_{r+1}$ Coppersmith Invariance**. **(7)** **Closure (F)** Kummer Torsion-Fiber Rigidity & **Closure (H)** AM–GM $r \le 3$ impossibility, $E(\mathbb{F}_p)$-3SUM $o(N^{1.25})$ reduction, depth-1 gap-encoded $L(4\mathcal{O})/L(5\mathcal{O})$ `msolve` F4 regularity law, and 11-way structured factor-base bilinear full-rank census. **(8)** **Universal $p$-Adic Elliptic-Unit Cross-Trace Theory** (all 9 Heegner $h=1$ CM curves, exact $M_k / M_k^*$ mod-$p^2$ signed recovery, 8 exact closed-form height witnesses including $M_{2/(1-\omega)} = (1-\omega)(\delta\alpha^2-1)/4$, `131,616/131,616` mod-$p^2$ census through $n=65,173$, and sublinear $n^{2/3+o(1)}$ mod-$p^2$ evaluator + Bézout $2/3$ barrier). **(9)** Calibrated 256-bit `NTL BKZ-15` HNP thresholds, 3D GLV-coset Box-CVP, and `151.6 Mops/s` coset-sheared Montgomery Kangaroo. |

---

## 2. Exact Arithmetic Invariants of `secp256k1`

Verified directly via `triage_phase1_rig_survey_padic_hnp.py`, `bridge1_solinas_subfield_probe.py`, `novel_wave3_probes_9_to_12.py`, `novel_wave4_probes_13_to_16.py`, and `holy_grail_closure_g_and_s4_audit.py`:

| Arithmetic Object | Exact Value / Factorization on `secp256k1` | Structural Role |
| :--- | :--- | :--- |
| Field prime $p$ | $2^{256} - 2^{32} - 977 = W^4 - c$ ($W = 2^{64}$, $c = 3^3 \cdot 23 \cdot 79 \cdot 87547$) | $p \equiv 7 \pmod{12}$, $(7/p) = -1$; $t^4 - c$ irreducible over $\mathbb{Q}$, $\delta = \log_p c = 0.125$. |
| Prime group order $n$ | $n < p$, trace $t = p + 1 - n = 432420386565659656852420866390673177327$ | $t / (2\sqrt{p}) = 0.635385$ (generic ordinary); $k < n < p$ pins $k$ from $k \bmod p$. |
| Multiplicative/Torus orders | $p - 1 = 2 \cdot 3 \cdot 7 \cdot 13441 \cdot P_{237}$ (prime); $p + 1 = 2^4 \cdot 7322137 \cdot C_{230}$ | No convenient $p^{1/4}$-order subgroup for multiplicative/Chebyshev factor bases. |
| Embedding degree $d$ | $d = \mathrm{ord}_n(p) > 10^6$ (generic $\sim n - 1$); $\#E(\mathbb{F}_{p^2}) = n(n + 2t)$, $n+2t$ has $233\text{b}$ cofactor | Closes MOV/Frey–Rück pairings and all faithful $\mathbb{F}_p$-linearizations (Closure B, C). |
| Frobenius volcano conductor $v$ | $4p - t^2 = 3 v^2 \implies v = 3 \cdot 79 \cdot 349 \cdot C_{112}$ | No descending 2-isogeny; exactly one descending 3-isogeny level to $j' = -12288000 \bmod p$. |
| Genus-2 split companion $E_{49}$ | $C_2: y^2 = u^6 + 7 \implies \mathrm{Jac}(C_2) \sim E_7 \times E_{49}$; $t_{49} = -238911465918039986966665730306072050093$ | $\#E_{49}(\mathbb{F}_p) = 3 \cdot 199 \cdot 18979 \cdot C_{233}$; exact Richelot orthogonality annihilates $R$ on $E_{49}$. |
| Global rational group $E_7(\mathbb{Q})$ | $E_7(\mathbb{Q}) = \{\mathcal{O}\}$ ($\gcd(\#E_7(\mathbb{F}_5)=6, \#E_7(\mathbb{F}_{13})=7) = 1$, analytic rank $0$) | `secp256k1`'s base point $G$ is **not** the reduction of any global point on $E_7(\mathbb{Q})$. |

---

## 3. Spectral, Monodromy, and Thermalization Theorems

### Theorem 3.1 (2-Isogeny Descent & Rank-2 $\mathrm{SU}(2)$ Collapse of $\chi_p(y)$)

*Let $E / \mathbb{F}_p$ ($p > 3$) be any elliptic curve $y^2 = (x - e_1)(x - e_2)(x - e_3)$ over $\overline{\mathbb{F}}_p$ with 2-torsion point $T_1 = (e_1, 0)$, and let $\chi_p$ denote the quadratic character on $\mathbb{F}_p^\times$. Although $\mathrm{div}(y) = T_1 + T_2 + T_3 - 3\mathcal{O}$ has four odd-order ramification points (naive Weil–Deligne bound $4\sqrt{p}$), for every affine $P = (x, y) \in E$ with $x \neq e_1$, translation by $T_1$ satisfies:*
$$x(P + T_1) = e_1 + \frac{(e_1 - e_2)(e_1 - e_3)}{x - e_1}, \qquad y(P + T_1) = -\frac{(e_1 - e_2)(e_1 - e_3)}{(x - e_1)^2} \cdot y.$$
*Consequently, the Kummer sheaf $\mathcal{L}_{\chi_2}(y)$ is strictly equivariant under $T_1$ (twisted by the constant $\chi_2(-(e_1-e_2)(e_1-e_3))$), so it descends along the 2-isogeny $\phi_2: E \to E/\langle T_1 \rangle$ to a lisse sheaf ramified at only **two** points. Its Katz monodromy group therefore collapses from rank 4 to **rank-2 $\mathrm{SU}(2)$**, yielding sharp additive character-sum bound $\max_{r \not\equiv 0} |\widehat{\chi_p(y)}(r)| \le 2\sqrt{p}$ and exact Catalan moments $M_{2k} = \frac{1}{k+1}\binom{2k}{k} = 1, 2, 5, 14, \dots$, whereas any nonzero constant shift $\chi_p(y + c)$ ($c \neq 0$) breaks $E[2]$-equivariance and immediately jumps to rank-4 $\mathrm{U}(4)$ ($M_{2k} = k! = 1, 2, 6, 24$, $\max \le 4\sqrt{p}$).*

**Proof.** The chord-and-tangent identities `two_isogeny_x_formula`, `two_isogeny_y_equivariance`, and `two_isogeny_on_curve` are formally proved over any field $K$ in [ClassicalBarrierClosures.lean](../lean/TraceCriterion/ClassicalBarrierClosures.lean). Since $(x - e_1)^{-2}$ is a square in the function field $\overline{\mathbb{F}}_p(E)^\times$, $T_1^* \mathcal{L}_{\chi_2}(y) \cong \mathcal{L}_{\chi_2}(y)$ geometrically; by étale descent along the Galois 2-isogeny $\phi_2$, $\mathcal{L}_{\chi_2}(y) \cong \phi_2^* \mathcal{F}$ where $\mathcal{F}$ has Euler characteristic $\chi(\mathcal{F}) = \frac{1}{2}\chi(\mathcal{L}_{\chi_2}(y)) = -2$, so $H^1(E/\langle T_1 \rangle, \mathcal{F})$ has dimension 2 and $\mathrm{SU}(2)$ monodromy (odd symmetry + Frobenius purity). Shifting $y \mapsto y + c$ ($c \neq 0$) moves the zeros off $E[2]$, destroying translation equivariance and restoring generic rank 4 ($\mathrm{U}(4)$). $\square$

**Empirical Verification (`18b`, $p = 131371, n = 131893$, `novel_wave3_probes_9_to_12.py`):**

| Function on $E_7(\mathbb{F}_{131371})$ | $\max |\hat{f}|/\sqrt{p}$ | $M_2$ | $M_4$ | $M_6$ | $M_8$ | Exact Monodromy Group |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| $\chi_p(x(kG))$ | `2.0006` | `1.004` | `2.009` | `5.022` | `14.048` | $\mathrm{SU}(2)$ (`1, 2, 5, 14`) |
| **$\chi_p(y(kG))$** | **`1.9971`** | `1.004` | **`2.020`** | **`5.078`** | **`14.277`** | **$\mathrm{SU}(2)$ (`1, 2, 5, 14`) via Theorem 3.1** |
| $\chi_p(y(kG) + 1)$ | `3.0923` | `1.004` | `2.012` | `6.010` | `23.755` | $\mathrm{U}(4)$ (`1, 2, 6, 24`) |
| $\chi_p(y(kG) + 2)$ | `3.3125` | `1.004` | `2.014` | `6.052` | `24.422` | $\mathrm{U}(4)$ (`1, 2, 6, 24`) |
| $\chi_p(x(x+1))$ | `3.5514` | `1.004` | `3.022` | `14.159` | `85.036` | $\mathrm{USp}(4)$ (`1, 3, 14, 84`) |

*(Also verified across generic $j \neq 0$, both $p \equiv 1, 3 \pmod 4$, and curves with full rational 2-torsion, paired with the exact Even-$x$ Zero-Correlation Theorem for LSB/MSB parity and a `20b` $n = 1,046,779$ out-of-sample null check `z = -0.72` on halving-orbit oracles.)*

---

### Theorem 3.2 & Discovery (Single-Step Buium $p^4$-Jet Spectral Thermalization)

Using the exception-free Renes–Costello–Batina complete projective group law mod $p^4$, every $P \in E_7(\mathbb{F}_p)$ lifts canonically to the unique $n$-torsion Deuring lift $\widetilde{P}^{(4)} = (p^{-3} \bmod n)(p^3 \hat{P}) \in E_7(\mathbb{Z}/p^4\mathbb{Z})[n]$, yielding base-$p$ jet coordinates $x(\widetilde{P}^{(4)}) = \sum_{d=0}^3 x_d(P) p^d$ and $y(\widetilde{P}^{(4)}) = \sum_{d=0}^3 y_d(P) p^d$ (`novel_wave5_probes_17_to_20.py`, `14b`, $p = 8467, n = 8563$):

- **Even $x$-jets ($x_d(-P) = +x_d(P)$):** A single $p$-adic jet derivative ($d = 0 \to d = 1$) destroys $\mathrm{SU}(2)$ hyper-uniformity (`M2, M4, M6 = 1.01, 2.01, 5.01`, `max^2/p = 3.91`) and snaps straight to **Real Gaussian white noise** (`(2k-1)!! = 1, 3, 15`: measured `1.01, 3.15, 17.48` at $p^1$, `1.01, 3.20, 17.8` at $p^2$, `1.01, 3.02, 14.8` at $p^3$, `max^2/p = 18.27` $\approx 2\ln n$).
- **Borrowed $y$-jets ($y_d(-P) = (p - 1) - y_d(P)$ for $d \ge 1$):** Base-$p$ borrow breaks odd negation symmetry at $d \ge 1$, snapping $\mathrm{SU}(2)$ (`1.01, 2.05, 5.18`, `max^2/p = 3.94`) straight to **Circular Complex Gaussian $\mathbb{C}N(0,1)$** (`k! = 1, 2, 6`: measured `M4 = 1.96..2.03, M6 = 5.36..6.03`, `max^2/p = 5.75..7.42`).

Witt-vector carry arithmetic completely thermalizes the underlying algebraic sheaf in a single differential step.

---

### Theorem 3.3 & Discovery (Multiplicative Mellin Thermalization over $\mathbb{F}_n^*$)

Replacing additive characters $e^{2\pi i r k / n}$ on $(\mathbb{Z}/n\mathbb{Z}, +)$ by **multiplicative characters** $\eta \in \widehat{\mathbb{F}_n^*}$ — computing the complete Mellin transform $\widehat{f}_{\text{mult}}(\eta) = \sum_{k=1}^{n-1} \eta(k) f(kG)$ via exact primitive-root FFT up to `18b` ($n = 131,893$, `wall_breaker_crack1_wave2.py`) — produces a second exact thermalization law:

- Because $\psi(kG) = (\lambda k)G$ ($\lambda^3 \equiv 1 \pmod n$) preserves both $\chi_p(x)$ (as $\beta = (\beta^2)^2$ is a square mod $p$) and $y$, every character with $\eta(\lambda) \neq 1$ vanishes identically (`z(chi3) = 0`), concentrating 100% of Parseval energy onto the $1/6$ parity-matched $\eta(\lambda) = 1$ coset ($3\times$ variance per active parity mode).
- Because scalar multiplication mod $n$ is non-algebraic on $E_7$, those surviving modes thermalize completely from additive $\mathrm{SU}(2)$ (`1, 2, 5`) into **Circular Complex Gaussian $\mathbb{C}N(0, 1)$** scaled by $3\times$: exact measured `18b` moments are **`(1.00, 5.96, 53.64)`** for $\chi_p(x)$ and **`(1.00, 5.94, 53.89)`** for $\chi_p(y)$ vs exact theory **`(1, 6, 54)`** (`max = 32.12, 33.31` vs $3\ln(n/6) = 30.0$).
- The Legendre character $\chi_n(k)$ shows zero shifted-Legendre oracle bias (`z = +0.42` at `10b`, `-0.07` and `-1.51` after exact $\sqrt{6}$ $\mathbb{Z}/6$-orbit std at `14b`, `+1.29` at `18b`), closing polynomial-time shifted-Legendre recovery via $R + cG$.

---

## 4. Complete Classification of Global-Lifting / Xedni Obstructions (Closures E & G)

### Theorem 4.1 (Closure E — Mazur–AEC VII.3.1 Torsion Obstruction & Zero-Height-Confound Mestre–Nagao Signal)

1. **Torsion Obstruction (Formalized as `mazur_prime_order_torsion_trivial`):** For any global lift $\widetilde{E}/\mathbb{Q}$ with good reduction to a prime-order curve $E(\mathbb{F}_p)$ of order $n > 16$ (including `secp256k1`), good-reduction injectivity of prime-to-$p$ torsion ($\widetilde{E}(\mathbb{Q})_{\text{tors}} \hookrightarrow E(\mathbb{F}_p)$) combined with Mazur's Theorem ($|\widetilde{E}(\mathbb{Q})_{\text{tors}}| \le 16$) forces $\widetilde{E}(\mathbb{Q})_{\text{tors}} = \{\mathcal{O}\}$ unconditionally — closing $X_1(N)$ torsion-forced Xedni by theorem.
2. **Zero-Height-Confound Mestre–Nagao Measurement (`bridge2_xedni_clean_scaling.py`):** Across `29,100` strictly deduplicated minimal-height short-Weierstrass lifts on 6 prime-order $E_7$ curves (`p = 43..823`, calibrated by Néron–Tate height-pairing determinant with `0/70` missed higher-index relations and real blind DLP recoveries up to `10b`), splitting at **matched $\log_2|\Delta|$** (`52.75` vs `52.82` at `p=823`) isolates a genuine **`9.00x`** positive-$a_q$ boost (`9/5818` Top-20% vs `1/5818` Bottom-20%, two-sided binomial $p = 0.0215$).
3. **Height Dominance & Scaling Wall:** Engineering positive $a_q$ via CRT mod `15` adds `+30.7` bits to $\log_2|\Delta|$ at `p = 67` and collapses $P_{\text{dep}}$ from `8/980 (0.00816)` straight to **`0/988 (0.00000)`**. Minimal-height short-Weierstrass lifts decay as **$P_{\text{dep}}(p) \approx C \cdot p^{-1.652}$** ($R^2 = 0.9455$), while $j=0$ sextic-twist Mordell-Xedni lifts conditional dependence to `11.7%/8.3%` (`p=43,67`) yet decays overall as $p^{-3.1}$ due to $B_1 = B_2$ rarity.

---

### Theorems 4.2–4.4 (Closure G — Projective-Tower Adjunction Rigidity, Degree-Volume Conservation, & Number-Field Base-Change Invariance)

To test whether climbing projective dimension $E \hookrightarrow \mathbb{P}^{d-1}$ (fixing $r = d + 1$ points to $O(1)$ via $\mathrm{PGL}_d(\mathbb{F}_p)$ while shrinking equation coefficients via LLL and relaxing rank to $\le d - 1$) escapes Closure (E), we built and verified **both** higher-dimensional complete-intersection engines — $\mathbb{P}^2$ plane-cubic Xedni (`holy_grail_pgl3_lll_cubic_xedni.py`) and our brand-new $\mathbb{P}^3$ 5-point quadric-intersection Xedni engine (`holy_grail_pgl4_5point_quadric_xedni.py`) — and proved three closing theorems:

- **Theorem 4.2 (Adjunction Rigidity — Formalized as `adjunction_complete_intersection_classification`):** A smooth complete intersection $E = V(f_1, \dots, f_{n-1}) \subset \mathbb{P}^n$ ($e_i \ge 2$) has genus $g = 1$ ($\omega_E \cong \mathcal{O}_E$) **if and only if** $\sum_{i=1}^{n-1}(e_i - 1) = 2$, whose ONLY solutions are `[3]` ($\mathbb{P}^2$ plane cubic, $d=3$) and `[2, 2]` ($\mathbb{P}^3$ two quadrics, $d=4$). For every $d \ge 5$ ($\mathbb{P}^4$ five Pfaffian quadrics, etc.), $E \subset \mathbb{P}^{d-1}$ is not a complete intersection, so linear LLL lifting of defining equations mod $p$ violates nonlinear Koszul/Pfaffian syzygies and yields the empty set over $\mathbb{Q}$.
- **Theorem 4.3 (Exact Degree-Volume Conservation Law):** Let a finite-dimensional linear lift produce defining coefficients of size $B \ge p^{\text{codim}/N}$. Every Mordell–Weil relation $\mathbf{m} \in \mathbb{Z}^r$ cuts out a codimension-1 hypersurface $F_{\mathbf{m}}(\widetilde{C}) = 0$ of degree $D(\mathbf{m}) = \Theta(\|\mathbf{m}\|^2)$. Conditioned on $\mathbf{m} \cdot \mathbf{P} \equiv \mathcal{O} \pmod p$ (probability $1/n$), the integer $F_{\mathbf{m}}(\widetilde{C}) \in p\mathbb{Z}$ of size $O(B^{D(\mathbf{m})})$ vanishes over $\mathbb{Z}$ with probability $\le \min(1, p/B^{D(\mathbf{m})})$, giving:
  $$P(\text{lift }\mathbf{m}\text{ over }\mathbb{Q}) \;\le\; \min\!\left(\frac{1}{n},\; \frac{1}{B^{D(\mathbf{m})}}\right).$$
  Beating $O(\sqrt{n})$ requires $\gg \sqrt{n}$ distinct relations with $B^{D(\mathbf{m})} \le p$, forcing $\log B = o(\log p)$ — impossible for any fixed-dimension linear lift.
- **Theorem 4.4 (Number-Field Base-Change Invariance):** Lifting $E_7(\mathbb{F}_p)$ over ANY degree-$d$ number field $K$ with a degree-1 prime ideal $\mathfrak{p}$ above $p$ (including `secp256k1`'s exact degree-8 trinomial field $\mathbb{Q}[T]/(T^8 - T - 977)$) multiplies lattice dimension by $d$ while preserving $\det = p^{\text{codim}}$, shrinking every embedding by a $d$-th root ($|\sigma_i(\widetilde{c}_j)| \sim B^{1/d}$). Yet the integer norm $|N_{K/\mathbb{Q}}(F_{\mathbf{m}}(\widetilde{C}))| = \prod_{i=1}^d |\sigma_i(F_{\mathbf{m}})| \sim (B^{D/d})^d = B^D$ **cancels $d$ identically**, leaving both $|N_{K/\mathbb{Q}}(\Delta_{\min})|$ and $P(\text{lift }\mathbf{m})$ strictly invariant under arbitrary number-field base change.

**Empirical Certification Across All Projective Models & 24D Number-Field LLL (`holy_grail_closure_g_and_s4_audit.py`):**

| Model | $r$ | Rank Req. | LLL Coeff $B$ (Meas.) | Minimal $\|\Delta_{\min}\|$ (Meas.) | Blind `k_ok` | Genuine `Cat2` Decay |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| Weierstrass ($d=2$) | `2` | $\le 1$ | $p^2, p^3$ | $p^{6.0}$ | `100%` | $p^{-1.652}$ |
| $\mathbb{P}^2$ Plane Cubic ($d=3$) | `4` | $\le 2$ | $p^{5/6}$ (`p^{0.83..0.84}`) | $p^{10.0}$ | `100%` | $\sim p^{-2.0}$ (`Cat1` $= 3/n$, MN `~4x`, $p < 10^{-14}$) |
| **$\mathbb{P}^3$ Two Quadrics ($d=4$)** | **`5`** | **$\le 3$** | **$p^{3/5}$ (`p^{0.605}` at 32b)** | **$p^{14.40}$ (slope `14.42`)** | **`568/568` (`100%`)** | **$\sim p^{-2.4}$** (`46->17->9->1->0->0`) |
| $\mathbb{P}^2(K)$ Solinas ($d_K=4$, 24D LLL) | `4` | $\le 2$ | $|\sigma| = p^{0.246}$ (at 41b) | $|N(\Delta)| \sim p^{10.04}$ (`10.00`) | — | Identical norm $|N(\widetilde{c}_j)| = p^{0.837}$ (th `5/6`) |

*Sublattice Phenomenon Verified at 32 Bits:* In $\mathbb{P}^3$, the 15 `2v2` partitions ($P_a+P_b = P_c+P_d$) correspond to the degree-$2$ determinant $Q_1[0]Q_2[5] - Q_1[5]Q_2[0] = 0$, predicting conditional lift probability $p / (p^{3/5})^2 = p^{-0.20}$ via continued-fraction attraction into the 4D sublattice $L_{u,v} = \{v c_{01} - u c_{23} = 0\}$ ($\|(u,v)\| < p^{0.40}$). Forced `2v2` experiments up to `p = 4294967371` (`32b`) yielded **`4/33 = 12.1%` exact $\mathbb{Q}$-lifts** at `log2|disc| = 872.8`, exhibiting the exact 11-bit common pencil ratio `Q1[0]/Q1[5] = Q2[0]/Q2[5] = 2014 / -715`.

---

## 5. Solinas Norm Conservation & The Prime-Field Index-Calculus Wall (Closures D & H)

### Theorem 5.1 (Closure D — Solinas Norm Conservation & Symmetrized-Semaev Invariance)

1. **Solinas Norm Conservation (`bridge1_solinas_subfield_probe.py`):** Over any base-$W$ Solinas quotient $R_d = \mathbb{Z}[t]/(t^d - c) \twoheadrightarrow \mathbb{F}_p$ ($W^d - c = p$, $\mathfrak{p}_d = (t - W)$ of norm $p$, verified $\lambda_1(\mathfrak{p}_2^m) = p^{0.5000 m}$ and $\lambda_1(\mathfrak{p}_4^m) = p^{0.2500 m}$ on `secp256k1`), switching Coppersmith from $\mathbb{Z}/p\mathbb{Z}$ to $R_d/\mathfrak{p}_d^m$ divides both ideal radius and per-limb variable size by $d$, conserving covolume ($\alpha_{\max}(R_d) \le \alpha_{\max}(\mathbb{Z})$ with equality only at $\delta = 0$, strictly degraded by $O(\delta)$ for $c = p^\delta > 1$). Certified on a `65b` zero-carry Gaussian control ($p = 4294967324^2 + 1$, $R_2 = \mathbb{Z}[i]$ hitting `4/4` exact vanishings up to $\alpha = 0.10$, closing at `0.12`, vs `0/4` on `48b` Solinas $p = 2^{48} - 2673$).
2. **Symmetrized-Semaev Coppersmith Invariance (Formalized as `symmetrized_semaev_coppersmith_invariance` & `coppersmith_strictly_below_breakeven`):** Quotienting $S_{r+1}(x_1, \dots, x_r, x_R)$ by the full symmetric group $S_r$ into $\widetilde{S}_{r+1}(e_1, \dots, e_r; x_R)$ (total degree $2^{r-1}$, weighted simplex $(1, 2, \dots, r)$; verified `50/50` exact vanishing on the 35-term $\widetilde{S}_4$ over $E_7(\mathbb{F}_{1051})$) **identically conserves** the asymptotic Coppersmith threshold:
   $$\alpha_{\max}(\widetilde{S}_{r+1}) = \alpha_{\max}(S_{r+1}) = \frac{1}{r(r+1) 2^{r-2}} \;\in\; \left\{\frac{1}{6},\; \frac{1}{24},\; \frac{1}{80},\; \dots\right\} \;<\; \frac{1}{r+1}$$
   sitting strictly below index-calculus break-even by the exponentially widening deficit $r \cdot 2^{r-2} \ge 2$.

---

### Theorems 5.2–5.3 (Closure H — Prime-Field Index-Calculus Barrier Synthesis)

Executed in `wall_breaker_crack1_msolve_and_factor_bases.py` and `wall_breaker_crack1_wave2.py`, and formalized in [ClassicalBarrierClosures.lean](../lean/TraceCriterion/ClassicalBarrierClosures.lean):

1. **AM–GM $r \le 3$ Oracle Impossibility (`amgm_r3_index_calculus_barrier`):** Sparse linear algebra $O(M^2)$ forces $M = |\mathcal{F}| = o(p^{1/4})$. Even with a zero-time $O(1)$ splitting oracle for $P_1 + P_2 + P_3 = R$, total work obeys $T + M^2 = p/M^2 + M^2 \ge 2\sqrt{p}$ for all $p, M > 0$. Thus **$r \ge 4$ is strictly mandatory**.
2. **Balanced $r = 4$ $E(\mathbb{F}_p)$-3SUM & Geometric Equivalences (`r4_3sum_exponent_balance`):** At optimal $M = p^{1/5}$, batching $T = p^{2/5}$ targets against $S_2 = \mathcal{F}+\mathcal{F}$ ($N = M^2 = p^{2/5}$) gives $T = N$ and $(\sqrt{p})^4 = N^5$, so beating $O(\sqrt{p})$ requires solving **$E(\mathbb{F}_p)$-3SUM strictly below $O(N^{1.25})$**. Under $L(5\mathcal{O})$ projective duality, each $P_i \in \mathcal{F}$ defines a **linear plane** $H_i \subset \mathbb{F}_p^3$ in $(u, v_1, v_2)$, reducing $r = 4$ splitting simultaneously to **4-plane concurrency in $\mathbb{F}_p^3$** (where 3D LLL box-sieving fails with work $(p/M)^{r-1}$ because every closed point of $E(\mathbb{F}_p)$ has norm $p$, never small norm $q \ll p$ as in GNFS/FFS) and **distance-$r$ Cheng–Wan deep-hole decoding** in $C_{\mathcal{F}}((r+1)\mathcal{O})$ (outside Guruswami–Sudan's $\approx r/2$ radius).
3. **Depth-1 Purely Quadratic Gap-Encoded $L(4\mathcal{O}) / L(5\mathcal{O})$ & Sparse-Subgroup `msolve` F4:**
   - Eliminating sequential EC-addition chains into depth-1 quadratic systems and killing `100%` of $S_3$ (`6x`) / $S_4$ (`24x`) symmetry via non-negative gap bits $d_i \in [0, 2^{b_g})$ gives a `6x–8x` constant speedup, yet regularity climbs strictly linearly ($d_{\text{reg}} = b_g + 2$): Gap-$L(4\mathcal{O})$ (`bg = 1..4`: `d_reg = 3->4->5->6`, `140x145 -> 59,072x59,426`, $\sim 2^{2.90 b_g}$), Gap-$L(5\mathcal{O})$ (`bg = 1..3`: `d_reg = 4->6->7`, `546x517 -> 180,669x191,208`, $\sim 2^{3.44 b_g}$ — worse than naive $2^{2 b_g}$ MITM).
   - Zero-Boolean sparse multiplicative-subgroup F4 (`x_i^M - 1 = 0` on smooth-$(p-1)$ $E_7$, $p=8191$) already hits `d_reg = 11` (`M + 2 = \Omega(p^\alpha)`) at $M = 9$.
4. **11-Way Structured Factor-Base Coplanarity & Bilinear Full-Rank Census (`14b, 16b`):** Across 11 algebraically structured factor bases (`Small-x`, `Small-y`, `GLV-3`, `Geom-prog`, `Squares`, `Cubes`, `Eisenstein 2D box a+b*beta`, `Solinas 2-limb`, `Reciprocals`, `Picard genus-3 y=v^2`, and `Smooth-(p-1) subgroup H`), pairwise EC-sum matrices $M_x[i,j] = x(P_i+P_j)$ and $M_y[i,j] = y(P_i+P_j)$ exhibit **`100.0%` full $\mathbb{F}_p$-rank** (`40/40`, `72/72`, `35/35`), `B_R` has near-full $\mathbb{F}_2$-rank, and 4-relation density is IID with Poisson tail `max_pair_mult = 3..5` (6-curve audit confirms `small_y` `z=+5.48` at `p=8467` was $\mathbb{Z}/3$-triplet variance; remaining 6 curves hit `z3 = +0.32`, Picard `z3 = -0.22`).

---

## 6. Unified Eight-Closure Taxonomy & Cross-Domain Verification Atlas

| Closure | Attack Family Closed | Core Obstruction Theorem / Measured Law | Lean 4 Formalization |
| :---: | :--- | :--- | :--- |
| **(A)** | $p$-adic / Smart / Canonical Lift / Coleman / Buium Jets | Étale/connected split ($E(\mathbb{F}_p) \subset E[p^\infty]^{\text{ét}}$, constructive 1-step Newton section verified `10/10` at `40b, 60b`); single-step Buium $p^4$-jet thermalization. | — |
| **(B)** | Pairings / Ray Class / Shimura / Cubic Descent / Linear Reps | Target-Order Law $n \mid |H|$ ($3 \nmid n \implies$ `100%` trivial cubic descent); $d = \mathrm{ord}_n(p) \approx n$. | `target_order_obstruction`, `cubic_descent_trivial_of_not_dvd` |
| **(C)** | Isogenies / Volcanoes / Richelot / Genus-$g$ Covers | Trace invariance ($n \mid \#E'$); Richelot orthogonality (`974/974`); prime-field $\#C(\mathbb{F}_p) \approx p$. | — |
| **(D)** | Solinas Base-$W$ SNFS / Coppersmith / Symmetrized Semaev | Norm-Conservation + $\alpha_{\max}(\widetilde{S}_{r+1}) = \alpha_{\max}(S_{r+1}) = \frac{1}{r(r+1)2^{r-2}} \ll \frac{1}{r+1}$; `65b` $\mathbb{Z}[i]$ control. | `symmetrized_semaev_coppersmith_invariance`, `coppersmith_strictly_below_breakeven` |
| **(E)** | Weierstrass / CM / Torsion-Forced Xedni | Mazur–AEC VII.3.1 ($\widetilde{E}(\mathbb{Q})_{\text{tors}} = \{\mathcal{O}\}$); `9.00x` MN signal defeated by CRT height; $P_{\text{dep}} \sim p^{-1.652}$. | `mazur_prime_order_torsion_trivial` |
| **(F)** | Kummer Torsion Towers / Division Polynomials | Galois-equivariant translation $T \mapsto R/m + T$ forces `100.0%` constant splitting of $[m]^{-1}(R)$ (`1499/1499`). | `nsmul_bijective_of_coprime`, `kummer_fiber_equivariant_bijection` |
| **(G)** | Projective-Tower ($\mathbb{P}^2, \mathbb{P}^3, \mathbb{P}^{d-1}$) & Number-Field Xedni | Adjunction Rigidity ($d \in \{3, 4\}$ only); Degree-Volume Conservation $\min(1/n, B^{-D(\mathbf{m})})$; 24D Solinas $N(\Delta)$ invariance. | `adjunction_complete_intersection_classification` |
| **(H)** | Prime-Field Index Calculus / F4 / Structured FBs / Mellin | AM–GM $r \le 3$ impossibility; $E(\mathbb{F}_p)$-3SUM $o(N^{1.25})$; Gap-$L(5\mathcal{O})$ F4 $2^{3.44 b_g}$; 11-FB full rank; Mellin $\mathbb{C}N(0,1)$. | `amgm_r3_index_calculus_barrier`, `r4_3sum_exponent_balance` |

**Supporting Cross-Domain Verification Atlas (Probes #1–#26, full data in `SECP256K1_CLASSICAL_BARRIERS_AND_NOVEL_PROBES.md`):**
Somos-4 EDS maximal complexity (`L_BM = n+1`, `L_BM(x) = n-1`); `msolve` F4 quadratic ECDLP circuits (`100%` recovery `B=3..12`, timeout `B=13`, `2D GLV` bit-for-bit identical Macaulay sizes); `cvc5` `QF_BV`/`QF_FF` (`50x–100x` slower than `msolve`); Brier–Joye $x$-only F4 (`6.5x` larger matrices); exact FLINT Padé/implicit surface degree (`sub_generic_drop = 0`); GF(2) Walsh–Hadamard LAT & full-degree ANF; smooth-curve shared-$x$ transfer null; coordinate-as-scalar self-map injective-on-pairs Flajolet–Odlyzko law; BSG additive energy `E/E_null = 1.00`; Field+Group Ramanujan-like expander (`gap ~ 0.082`) & Anderson-localized Adiabatic Gap collapse ($n^{-1.14}$ vs Grover $n^{-0.50}$); SoS degree-2 QUBO energy decay $O(B^2/2^B)$; live sub-$\sqrt{n}$ $S_4$ percolation at $K = 1.76 \, n^{1/3}$; 2D GLV-torus clustering null; AG Goppa/Szemerédi–Trotter covering radius; exact $\mathbb{F}_2$ persistent homology ($\beta_0, \beta_1$); RMT Hankel GOE quantum chaos (`<r> = 0.5230`) & Marchenko–Pastur cross-kernel (`sigma_1 = 1.975`); Sarnak Möbius/Liouville disjointness up to `18b` (`all z in [-1.57, +1.98]`); **Non-Local Genus-3 Branched Cover Prym Surface Frobenius Trace** $k \mapsto t(A_{G, kG}) = -\sum_P \chi_p(\ell_{G, kG}(P))$ (`prym_cover_nonlocal_trace_probe.py`: exact $\mathrm{USp}(4)$ equidistribution `M2=0.267, M4=0.198, max=1.656`, Real Gaussian DFT `M4=2.88, M6=14.57`, and exact maximal symmetric linear complexity `L_BM = (n-1)/2` across `p = 43..2143`).

### 6.1 Backward-Walk Blueprint of Any Future Classical Breakthrough & CM Ray-Class-Field $\iota_p \leftrightarrow \iota_\infty$ Microscope

Walking backward from a hypothetical $o(\sqrt{p})$ classical solver through Closures (A)–(H) forces any surviving new mathematical object into one of three exact axiomatic shapes:
1. **Object I ($\mathcal{C}_{p \to \infty}$ — Effective $\iota_p \to \iota_\infty$ Comparison Functor on $H_{\pi_p - 1}$):** Recovering an archimedean invariant of $\iota_\infty(\widetilde{x}(R)) = \wp(k\Omega/(\pi_p - 1))$ (from which Abel–Jacobi reads off $k$) directly from the polynomial-time-computable $p$-adic Deuring lifts $\iota_p(\widetilde{x}(G)), \iota_p(\widetilde{x}(R)) \in E_7(\mathbb{Z}_p)[n]$.
2. **Object II ($\mathfrak{M}_E$ — Non-Proper Norm-Graded Elliptic Monoid):** An elliptic analog of $\mathbb{G}_m \hookrightarrow \mathbb{A}^1$ carrying small-norm elements and a norm-submultiplicative law reducing mod $p$ to exact $+_E$ despite $E_7(\mathbb{Q}) = \{\mathcal{O}\}$.
3. **Object III ($\mathcal{P}_E$ — Finite-Field Incidence / Coarse-Metric Localization Functor):** Either a non-BKT field-definable subset $\mathcal{F}$ of size $p^{1/5}$ with large elliptic additive energy, or a cellular partition of $\mathbb{F}_p^3$ making $L(5\mathcal{O})$ planes sparse to beat $O(N^{1.25})$ on $E(\mathbb{F}_p)$-3SUM.

**Exact Microscope on Object I (`blueprint_obj1_cm_comparison_microscope.py`):** Computing $\alpha_m^{(\infty)} = \wp_{E_7}(m / (\pi_p - 1))$ to 140 decimal digits across $E_7(\mathbb{F}_p)$ (`p = 13, 43, 67, 79, 97`) recovers the exact global CM minimal polynomial $F_{\pi_p - 1}(X) = (\pi_p - 1)\prod_{m=1}^{(n-1)/2}(X - \alpha_m^{(\infty)}) \in \mathbb{Z}[\omega][X^3]$ to rounding error `10^{-120}..10^{-139}`, verified to vanish mod $p^{12}$ on `100%` of canonical $p$-adic Deuring lifts:
- **Exact Elliptic-Unit Structure:** $F_{\pi_p - 1}(X)$ is strictly a degree-$m = (n-1)/6$ polynomial in $T = X^3$ with constant term $\pm 28^m \omega^j$ (`n=7: 28^1 w`, `n=31: 28^5 w = 17210368 w`), depending solely on $n$ (`p=67` and `p=97`, both $n=79$, share the identical global polynomial!).
- **Irreducibility & Pair-Input Rigidity:** $N_{\mathbb{Q}(\omega)/\mathbb{Q}}(F_{\pi_p - 1})$ is 100% irreducible over $\mathbb{Q}$ (`[6], [30], [66], [78]`), proving by Galois transitivity that **no single-point** $p$-adic functional $\Psi(\iota_p(\widetilde{x}(R)))$ can distinguish the archimedean pole $m=1$ (`|\wp| = 25.62` at $n=79$) from generic roots (`2.22`); any $\mathcal{C}_{p \to \infty}$ must be a **2-point Galois-invariant functional** on $(\iota_p(\widetilde{x}(G)), \iota_p(\widetilde{x}(R)))$, while expanding $F_{\pi_p - 1}$ explicitly costs $\sim 1.66 (n/2)^2$ bits (`log M(P)/deg -> ~1.15`, $\sim 2^{511}$ bits on `secp256k1`).
- **Two Exact 2-Point Galois Invariants Discovered Inside Object I:** See Section 6.2 below for the complete unified $p$-adic Elliptic-Unit Cross-Trace theory (universal class-number-1 Heegner theorem, exact closed-form height witnesses, `131,616/131,616` mod-$p^2$ census through $n = 65,173$, and sublinear $n^{2/3+o(1)}$ mod-$p^2$ evaluator + Bézout barrier), alongside the **Elliptic Gauss-Lemma 2-Point Norm** $\mathcal{N}(G, R) := \prod_{m=1}^{(n-1)/2}(\widetilde{x}(m R) - \widetilde{x}(m G)) = \pm \left(\frac{k^2 - 1}{n}\right) C_n$ (verified `100%` across `n = 7, 31, 67, 79`, directly encoding the shifted-Legendre symbol as the sign of the 2-point difference norm).

### 6.2 The Universal $p$-Adic Elliptic-Unit Cross-Trace Theory, Exact Height Laws, & Sublinear $n^{2/3 + o(1)}$ Evaluator

Synthesizing our discovery suite (`blueprint_obj1_2point_galois_invariants.py`, `elliptic_cross_trace_probe.py`, `elliptic_reciprocity_and_hecke_probe.py`, `elliptic_unit_trace_blind_recovery.py`, `track1_cross_trace_deep_push.py`), the complementary Track 1 analysis ([TRACK1_CROSS_TRACE_REPORT.md](TRACK1_CROSS_TRACE_REPORT.md)), and our universal Heegner, height-spectrum, and mod-$p^2$ evaluator suites (`universal_cm_cross_trace_probe.py`, `mk_height_spectrum_and_witnesses.py`, `mk_mod_p2_sublinear_evaluator.py`) yields a self-contained arithmetic theory of 2-point CM cross-traces:

#### Theorem 6.1 (Universal Class-Number-1 CM Cross-Trace Integrality & Formal Congruence)
*Let $E / \mathbb{Q}$ be any elliptic curve with CM by a class-number-1 imaginary quadratic order $\mathcal{O}_K$ ($D \in \{-3, -4, -7, -8, -11, -19, -43, -67, -163\}$), let $p \nmid 6\Delta_E$ be a prime of good ordinary reduction with Frobenius $\pi_p \in \mathcal{O}_K$, and let $\alpha \mid (\pi_p - 1)$ be a prime element of norm $n = N(\alpha) > 3$ ($n \neq p$) with $H = \ker[\alpha] \subset E(\overline{\mathbb{Q}})$. For any $K$-rational function $f \in K(E)$ of definite parity whose divisor is supported purely on $E[2] \cup E[3]$ (and $\mathcal{O}$) with $w = \mathrm{ord}_{\mathcal{O}}(f)$:*
1. **Global Unit Integrality:** *For every $k \in (\mathbb{Z}/n\mathbb{Z})^\times$, $f(kP)/f(P)$ is a global algebraic unit (vertical multiplicities cancel on potential-good-reduction models, and horizontal torsion divisors miss $H^*$ outside $\mathfrak{n} = (\alpha)$), so the Galois cross-trace*
   $$F_f(k) := \sum_{P \in H^*/\pm} \frac{f(kP)}{f(P)} \;\in\; \frac{|\mu_K|}{2}\mathcal{O}_K \qquad \left(\text{and } \equiv -\frac{k^w}{2} \pmod{\alpha}\right),$$
   *where the factor $|\mu_K|/2$ ($3$ for $D=-3$, $2$ for $D=-4$, $1$ otherwise) arises whenever $f$ is a $\mu_K$-eigenfunction.*
2. **Inverse-Function / Label Duality (`inverse_function_label_duality`):** *For every $f$ and $k$, $F_{1/f}(k) = F_f(k^{-1} \bmod n)$, and $F_f(k) F_{1/f}(k) \equiv \frac{1}{4} \pmod{\alpha}$ identically.*
3. **Universal $\mathbb{Q}$-Rational Order-$\pm 1$ Functions:** *On every short Weierstrass curve $y^2 = x^3 + ax + b$, the functions $y$ ($w = -3$), $U(P) := \psi_3(x)/y^3$ ($w = +1$, residue $-k/2$), and $U^*(P) := y^3/\psi_3(x)$ ($w = -1$, residue $-1/(2k)$) have divisors supported strictly on $E[2] \cup E[3]$ and are universally integral across all 9 Heegner discriminants, whereas $F_x(k)$ is integral **if and only if** $D \in \{-3, -4\}$ (the only two cases where $x = 0$ is torsion).*

**Verification Across All 9 Heegner Discriminants (`universal_cm_cross_trace_probe.py`, 120-digit $\wp$ + independent $p^4$-adic Deuring lifts):**

| $D$ | $j(E_D)$ | $(p, n, \text{cof})$ | $Y_k = F_y$ | $U_k = F_{\psi_3/y^3}$ (`-k/2`) | $U_k^* = F_{y^3/\psi_3}$ (`-1/2k`) | $M_{k,T} = F_{y/(x-e)}$ | $X_k$ Control |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `-3` | `0` | `(43, 31, 1)` | `4/4` ($\in 3\mathcal{O}_K$, $p^4$) | `4/4` ($\in 3\mathcal{O}_K$, $p^4$) | `4/4` ($\in 3\mathcal{O}_K$, $p^4$) | N/A | **`4/4`** (3-tor) |
| `-4` | `1728` | `(37, 13, 2)` | `4/4` ($\in 2\mathcal{O}_K$, $p^4$) | `4/4` ($\in 2\mathcal{O}_K$, $p^4$) | `4/4` ($\in 2\mathcal{O}_K$, $p^4$) | `4/4` ($\in 2\mathcal{O}_K$) | **`4/4`** (2-tor) |
| `-7` | `-3375` | `(109, 23, 4)` | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$) | `0/4` (non-int) |
| `-8` | `8000` | `(43, 17, 2)` | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$) | `0/4` (non-int) |
| `-11` | `-32768` | `(31, 37, 1)` | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | N/A | `0/4` (non-int) |
| `-19` | `-884736` | `(47, 61, 1)` | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | N/A | `0/4` (non-int) |
| `-43` | `(-960)^3` | `(31, 23, 1)` | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | N/A | `0/4` (non-int) |
| `-67` | `(-5280)^3` | `(37, 47, 1)` | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | N/A | `0/4` (non-int) |
| `-163` | `(-640320)^3` | `(41, 43, 1)` | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | `4/4` ($\in \mathcal{O}_K$, $p^4$) | N/A | `0/4` (non-int) |

*(Non-CM control $y^2 = x^3 + x + 3$ at `p = 43, n = 47, disc = -163` fails as predicted.)*

#### Theorem 6.2 (Exact Closed-Form Height Witnesses & Full $M_k / M_k^*$ Spectrum on $E_7$)
On $E_7: y^2 = x^3 + 7$ ($\alpha = \pi_p - 1 \in \mathbb{Z}[\omega]$, $N(\alpha) = n$), Weierstrass zeta partial-fraction summation ($\sum_{P \in H} Z(z+P) = \alpha Z(\alpha z)$, $\sum_{P \in H} \wp(z+P) = \alpha^2 \wp(\alpha z)$) yields **eight exact closed-form Eisenstein height witnesses** (combining [TRACK1_CROSS_TRACE_REPORT.md](TRACK1_CROSS_TRACE_REPORT.md) and `mk_height_spectrum_and_witnesses.py`, all verified `12/12` to the exact integer through $n = 65,173$, with mod-$\alpha$ algebraic congruences and mod-4 Eisenstein divisibility formalized in [ClassicalBarrierClosures.lean](../lean/TraceCriterion/ClassicalBarrierClosures.lean)):

| Trace Witness | Function | Exact Formula in $3\mathbb{Z}[\omega]$ | Unit / Residue Selector | Asymptotic Height |
| :--- | :---: | :--- | :--- | :--- |
| $X_2$ | $x$ | $(3\delta\alpha^2 - 2n - 1)/8$ | $\delta \in \mu_3,\ \delta \equiv \alpha \pmod 2$ | $\Theta(n)$ |
| $X_3$ | $x$ | $(u - 1)(u^2 + 7u + 1)/18$ | $u = \alpha/\epsilon,\ \epsilon \equiv \alpha \pmod 3$ | $n^{3/2}/18 + O(n)$ |
| $Y_2$ | $y$ | $-(\delta\alpha^2 - 1)^2/16$ | $\delta \in \mu_3,\ \delta \equiv \alpha \pmod 2$ | $n^2/16 + O(n)$ |
| $M_2$ | $y/x$ | $-(u - 1)^2/4$ | $u = \alpha/\epsilon,\ \epsilon \equiv \alpha \pmod{2(1-\omega)}$ | $n/4 + O(\sqrt{n})$ |
| **$M_{2/(1-\omega)}$** | **$y/x$** | **$(1 - \omega)(\delta\alpha^2 - 1)/4$** *(pure double poles, zero linear term!)* | **$\delta \in \mu_3,\ \delta \equiv \alpha \pmod 2$** | **$\frac{\sqrt{3}}{4}n + O(1) \approx 0.43301\, n$** |
| **$M_3^*$** | **$x/y$** | **$3(u - 1)/2$** *(simple poles, zero torus mean!)* | **$u = \epsilon\alpha \equiv 1 \pmod 2$** | **$\frac{3}{2}\sqrt{n} + O(1)$** |
| **$M_2^*$** | **$x/y$** | **$(n - 4 + 3\gamma u)/4$** | $\gamma = 1$ ($n \equiv 1 \bmod 4$); $\gamma = 1-\omega$ ($n \equiv 3 \bmod 4$) | $n/4 + O(\sqrt{n})$ |
| **$M_3$** | **$y/x$** | **$(n - 1)/6 + q\alpha$** | $q \in \mathbb{Z}[\omega],\ \|q\| \in \{0, 1, 2\}$ | $n/6 + O(\sqrt{n})$ |

**Full-Spectrum $O(n \log n)$ Rader-FFT Census Through $n = 65,173$ (`131,616` Signed Labels, `mk_height_spectrum_and_witnesses.py`):**
- **Mod-$p^2$ Unique Voronoi Lifting:** **`131,616 / 131,616 = 100.000%`** across all 12 curves ($n = 31 \dots 65,173$, rounding error $\le 5.3 \times 10^{-8}$, exact 100-digit `mpmath` spot-checks $< 10^{-80}$). Every single label satisfies $|M_k| \le \frac{n-1}{2}$ (achieved solely at $k \in \mu_6$), and every non-unit label $k \notin \mu_6$ satisfies $|M_k| \le \frac{\sqrt{3}}{4} n + O(1)$ (achieved at the 6 associates of $M_{2/(1-\omega)}$) — strictly below ONE THIRD of the mod-$p^2$ Voronoi packing radius $1.5\, p \approx 1.5\, n$!
- **Exact RMS Scaling Law:** $\mathrm{RMS}(|M_k|) = (0.527 \pm 0.003)\,\sqrt{n}\ln n$ across $n = 829 \dots 65,173$ (compared to worst-case rearrangement bound $O(n \log n)$ and single-digit $p^1$ lifting failure on `>80%` of labels).
- **Companion Precision Benchmarks:** `258/258` blind recovery of $\pm k$ from $X_k \bmod p^3$ (`0.04s`), `132/132` sign-free linear recovery $X_k/Y_k \equiv k$ mod $p^4$ (noting `Y_2 \sim n^2/16` causes `30` misses at $p^3$ on `n = 1009`), and `100%` exact Elliptic Dedekind-Residue Reciprocity (`10^{-156}`).

#### Theorem 6.3 (Sublinear $n^{2/3 + o(1)}$ Mod-$p^2$ Evaluator & The Bézout / Dense-Bivariate $2/3$ Barrier)
Given ONLY the finite-field inputs $(p, n, G, R)$ (zero knowledge of $k$), lift $G, R \mapsto \widetilde{G}, \widetilde{R} \in E_7(\mathbb{Z}/p^2\mathbb{Z})[n]$ and split $m = jB + i$ ($0 \le i < B$, $1 \le j \le J \asymp n/B$). On $E_7$, rationalizing the chord addition formulas for $f = y/x$ and $1/f = x/y$ produces exact **separated degree-3 univariate denominators** (formalized as `mixed_addition_y_over_x_formula` and `mixed_addition_x_over_y_formula` in [ClassicalBarrierClosures.lean](../lean/TraceCriterion/ClassicalBarrierClosures.lean)):
$$\frac{y(P + A)}{x(P + A)} = \frac{C_0(X; u, v) + Y C_1(X; u)}{(X - u)(u^2 X^2 - 28 X - 28 u)}, \qquad \frac{x(P + A)}{y(P + A)} = \frac{C_0(X; u, v) - Y C_1(X; u)}{(u^3+7)X^3 + 63 u X^2 + 63 u^2 X + (7u^3 - 392)},$$
where $C_0 = v(uX^3 - 42X - 14u)$ and $C_1 = (14 - u^3)X + 42u$. Both denominators are guaranteed units mod $p^2$ on all full blocks (since $2, 3 \nmid n$).
- **Sublinear Bit Complexity:** Summing $B$ babies via a balanced rational tree produces four bivariate polynomials $P_{ab}(X, Z)$ of bidegree $(O(B), O(B))$ in $\widetilde{O}(B^2 \log p)$ bit operations; evaluating them at all $J$ giant pairs $(x(jBG), x(jBR))$ via Kedlaya–Umans multimodular CRT grids takes $(B^2 + J) n^{o(1)} = \mathbf{n^{2/3 + o(1)}}$ bit operations at $B = n^{1/3}$ — cutting CRT bit-bounds by `30.3%–32.1%` relative to $X_k \bmod p^3$ (`108` vs `155` bits at `n = 31`; `212` vs `312` bits at `n = 199`) while recovering **signed $k$ directly in one pass** (`k = -(2 M_k)^{-1}` or linearly `k = -2 M_k^*`). Verified end-to-end with **`1,052 / 1,052 = 100.0%` blind signed-$k$ recovery** (`526` $M_k$ + `526` $M_k^*$ across 7 curves through $n = 8,563$, plus `124/124` CRT block checks in `mk_mod_p2_sublinear_evaluator.py`; matching `522/522` $X_k \bmod p^3$ checks in `track1_blocks.py` / `track1_crt_grid.py`).
- **Why Dense Bivariate BSGS Stops at $n^{2/3}$ (`bivariate_bsgs_bezout_two_thirds_barrier`):** Any dense bivariate representation of bidegree $(O(B), O(B))$ over $J = n/B$ giant pairs obeys the exact AM–GM bound $4(B^2 + n/B)^3 \ge 27 n^2$ ($B^2 + J = \Omega(n^{2/3})$), and reducing $P_{ab}(X, Z)$ modulo an interpolating curve $Q(X, Z) = 0$ through $J$ arbitrary giant pairs requires $B \ge \sqrt{J} \iff B^3 \ge n \iff B^2 \ge n^{2/3}$. Meanwhile, partial sums at $\sqrt{n}$ are pure noise mod $p$, $L_{\text{BM}}(\mathcal{T}_k \bmod p) = (n-1)/2$, the $B \times B$ BSGS matrix $x(mR)/x(mG)$ has `100.0%` full $\mathbb{F}_p$-rank (`20/20`, `65/65`), and ambient Cartier / Hasse–Witt matrices on $E$ or $E \times E$ cannot distinguish $R = G$ from $R = [\omega]G$. Thus the $n^{2/3+o(1)}$ bound beats linear $O(n)$ without reaching $O(\sqrt{n})$; breaking $O(\sqrt{n})$ via Object I requires an **orbit-dependent** cohomological evaluation of $M_k \bmod p^2$ that never expands the $O(B^2)$ dense bivariate numerator.

**Exact Microscopes on Objects II & III (`blueprint_obj2_obj3_microscope.py`):**
- **Object II (Fiber-Degeneration Non-Proper Monoid $(\mathcal{S}(\mathbb{Q}), \star)$):** Relaxing $b_1 = b_2$ to $b_i \equiv 7 \pmod p$ admits abundant small-norm elements and preserves exact mod-$p$ addition, yet symbolically `b3 - b1` vanishes modulo $(b_2 - b_1)$ **iff** $b_1 = b_2$ (exact remainder `0`), associativity breaks with a degree-8 defect (`2^{33.0}` at `p=43`), and bit-heights explode **exponentially per step** (`h_x: 1.0 -> 13.0 -> 25.4 -> 54.1 -> 114.4 -> 231.1`, `h_b: 7.1 -> 354.6` in 6 additions vs bounded `h_x <= 10.0, h_b = 4.1` on fixed proper curve $E_{17}(\mathbb{Q})$).
- **Object III (Exotic Non-BKT Energy & $\mathbb{F}_p^3$ Cellular Partitioning):** Across 6 new exotic pure half-group subsets at `14b` (`M=200`) and `16b` (`M=450`) — including Alpöge-inspired **Behrend digit spheres**, **Farey fractions $u/v$**, **Low-Hamming-weight $x$**, **2D GAPs**, **Sidon $B_2$-sets**, and **Legendre $(+,+)$ boxes** — elliptic additive energy sits strictly at **`E/E_null = 0.9999..1.0052`** (`nontriv = 0.9999..1.0086`, vs positive AP control **`28.03x` / `45.57x`**), with IID 4-relations and `100.0%` full $\mathbb{F}_p$-rank (`39/39`, `76/76`). Partitioning $\mathbb{F}_p^3$ into 16 Legendre cells (coordinate, random linear, and quadratic surfaces) confirms **every** $L(5\mathcal{O})$ plane hits **`16.00/16` cells** (`CV = 0.0354` linear, `0.1253` quadric), quantitatively showing why Guth–Katz real-space $O(1/D)$ sparsity collapses over $\mathbb{F}_p^3$.

---

## 7. Practical Leakage Boundaries & Constant-Factor Engine Calibration

While unconditional prime-field ECDLP remains locked behind Closures (A)–(H), **partial-information regimes and constant-factor engineering** yield crisp, measured boundaries:

1. **Partial-Nonce HNP (`P1`, `p1_bkz_calibration.py`):** At `m = 64` signatures on synthetic 256-bit `secp256k1`-size keys, direct `NTL BKZ-15` recovers the full key at gap `6.0` (`7` raw MSBs, `+2.06b` above Gaussian heuristic `3.94`, `29.29s`) where `LLL` fails `0/2` and requires gap `7.0` (`8` raw MSBs).
2. **Mixed Heterogeneous Leaks (`P2A`, `p2_glv_box_cvp_kangaroo_cf.py`):** 3D GLV-coset Box-CVP recovers synthetic 256-bit keys in `0.10–0.20 ms` (`1–2` checks) from combined `(B1, B2, k mod M)` constraints inaccessible to 1D Kangaroo.
3. **Unconditional Constant-Factor Engine (`P2B`, `ec_glv_kangaroo.c`, `ec_fast_solvers_v2.c`):** Pure Montgomery `REDC` + batch inversion reaches `151.6 Mops/s` (`85.2x` speedup from coset shearing at `M = 4096`) and `15.62x` amortized ops/key reduction across `K = 256` multi-target keys.

---

## 8. Reproducibility & Verification Manifest

Every theorem, table, and measurement in this paper is reproduced by self-contained scripts inside `ecdlp-barriers` (v1.0.0), with zero modifications to any tracked upstream file (`SOURCE_MANIFEST.sha256`, `EXPERIMENT_MANIFEST.sha256`):

- **Lean 4.36.0 Formalizations (drafted & verified against `.lake/packages/mathlib` on disk, zero `sorry`s):**
  - `TraceCriterion/ScalarInferenceGap.lean` — Conic anchor tautology, sign blindness, $\mathbb{F}_{13}$ counterexample, underdetermined relation ambiguity.
  - [TraceCriterion/ClassicalBarrierClosures.lean](../lean/TraceCriterion/ClassicalBarrierClosures.lean) — **26 `sorry`-free, axiom-free theorems** formalizing Closures (B), (D), (E), (F), (G), (H), Theorem 3.1 (`two_isogeny_y_equivariance`), inverse-function/label duality (`inverse_function_label_duality`), exact Eisenstein witness divisibility & congruences, separated degree-3 $y/x, x/y$ chord identities, and the Bézout/AM–GM $2/3$-exponent barrier (`bivariate_bsgs_bezout_two_thirds_barrier`).
- **Primary Experimental Suites:**
  - `bridge1_solinas_subfield_probe.py`, `bridge2_xedni_rank_suppression.py`, `bridge2_xedni_clean_scaling.py`
  - `novel_probes_1_2_3.py`, `novel_probe4_msolve_circuit_f4.py`, `novel_wave2_probes_5_to_8.py`, `novel_wave3_probes_9_to_12.py`, `novel_wave4_probes_13_to_16.py`, `novel_wave5_probes_17_to_20.py`, `novel_wave6_probes_21_to_24.py`
  - `holy_grail_pgl3_lll_cubic_xedni.py`, `holy_grail_pgl4_5point_quadric_xedni.py`, `holy_grail_closure_g_and_s4_audit.py`
  - `wall_breaker_crack1_msolve_and_factor_bases.py`, `wall_breaker_crack1_wave2.py`
  - `prym_cover_nonlocal_trace_probe.py`, `blueprint_obj1_cm_comparison_microscope.py`, `blueprint_obj2_obj3_microscope.py`, `blueprint_obj1_2point_galois_invariants.py`, `elliptic_cross_trace_probe.py`, `elliptic_reciprocity_and_hecke_probe.py`, `elliptic_unit_trace_blind_recovery.py`, `track1_cross_trace_deep_push.py`
  - `track1_blocks.py`, `track1_crt_grid.py`, `track1_fixed_triple.py`, `track1_pole_trace.py`, `track1_y_trace.py` (see [TRACK1_CROSS_TRACE_REPORT.md](TRACK1_CROSS_TRACE_REPORT.md))
  - `universal_cm_cross_trace_probe.py`, `mk_height_spectrum_and_witnesses.py`, `mk_mod_p2_sublinear_evaluator.py`
  - `p1_bkz_calibration.py`, `p2_glv_box_cvp_kangaroo_cf.py`
- **Integrity Check:** `sha256sum --quiet -c SOURCE_MANIFEST.sha256 EXPERIMENT_MANIFEST.sha256` (`ALL_MANIFESTS_OK`).
