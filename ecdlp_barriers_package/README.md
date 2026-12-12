# `ecdlp-barriers`: Holomorphic Elliptic-Unit Reciprocity & Structural Obstructions for Selected Classical ECDLP Approaches

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](pyproject.toml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](lean/lean-toolchain)

A self-contained, reproducible research package (`v2.4.2`) accompanying two companion manuscripts, **3 publication-quality vector figures**, and **76 formalized Lean 4.36.0 supporting lemmas**:

> 1. **Holomorphic Elliptic-Unit Reciprocity Symbols and Modular Rigidity** *(primary pure-mathematics contribution, arXiv-ready `math.NT`)* — LaTeX: [`paper/holomorphic_elliptic_reciprocity.tex`](paper/holomorphic_elliptic_reciprocity.tex) | Figures: [`paper/figures/`](paper/figures/) | Notes: [`paper/PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md`](paper/PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md), [`paper/NOTE_MODULAR_RIGIDITY_AND_RESIDUE_JUMPS.md`](paper/NOTE_MODULAR_RIGIDITY_AND_RESIDUE_JUMPS.md)
> 2. **Structural Obstructions for Selected Classical Approaches to Prime-Field `secp256k1`-Class Elliptic Curve Discrete Logarithms** — LaTeX: [`paper/secp256k1_classical_barriers.tex`](paper/secp256k1_classical_barriers.tex) | Detailed research logs: [`paper/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md`](paper/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md), [`paper/OBJECT_I_COMPLETE_CLOSURE.md`](paper/OBJECT_I_COMPLETE_CLOSURE.md), [`paper/OBJECT_II_COMPLETE_CLOSURE.md`](paper/OBJECT_II_COMPLETE_CLOSURE.md), [`paper/OBJECT_III_COMPLETE_CLOSURE.md`](paper/OBJECT_III_COMPLETE_CLOSURE.md)

**Honest Scope & Non-Exhaustiveness Statement:**
- All live computational experiments run strictly on **synthetic toy curves** ($E_7: y^2 = x^3 + 7$ and CM curves). Real `secp256k1` parameters ($p = 2^{256} - 2^{32} - 977$, $n$) are used exclusively for exact arithmetic and partial-leakage scope audits.
- This package **does not** prove an unconditional classical lower bound for prime-field ECDLP, nor does it prove that the three studied research programs (Programs I–III) exhaust all conceivable classical algorithms. Every obstruction applies strictly to its stated algebraic structure or computational model, and finite numerical evidence is explicitly separated from proved theorems.
- Section 1.2 of Paper 2 contrasts our weight-$0$ meromorphic translate-defect symbol against Sczech (1984), Ito (1987), Bayad (2001), Fukuhara–Yui (2004), Ishii–Kobayashi (2011, `arXiv:0903.3862`), and Bayad–Simsek (2011); a complete symbolic check against all specialized identities in that literature remains welcome from external referees.

---

## Summary of Contents (`v2.4.2`)

### 1. Pure Mathematics: Holomorphic Elliptic-Unit Reciprocity & Modular Rigidity
- **Universal Zero-Constant Reciprocity (Proved, Theorem 2.1):** On any elliptic curve $E/\mathbb{C}$ with a non-$2$-torsion point $U \in E[N]$ ($N \ge 3$) and $f_U(z) = y(z)/(x(z)-x_U)$, coprime odd endomorphisms $a, c \in \mathrm{End}(E)$ preserving $\{\pm U\}$ obey $\mathcal{D}_{E,U}(a,c)/c + \mathcal{D}_{E,U}(c,a)/a = 0$.
- **Exact Positive-Branch Normalization & Closed Form at $a = 2$ (Proved, Theorem 3.2):** Because $\mathcal{D}_{E_7,U}(a,c)$ depends on $a \bmod (1-\omega)c$, the positive branch $\mathcal{J}_+(k,c) := \mathcal{J}_{-3}(a,c)$ is unambiguously defined by $a \equiv k \pmod{c}$ and $a \equiv 1 \pmod{1-\omega}$ ($aU = +U$; unique mod $\theta c$, with three coprime-to-$2$ lifts mod $2\theta c$). At $a = 2$, $\mathcal{J}_{-3}(2,c) = -\epsilon_c^{-2}(c-\epsilon_c)/(2\sqrt{-3}) \in \mathbb{Z}[\omega]$.
- **Unconditional $\mathbb{Z}[\omega]$-Integrality (NEW Proved Theorem 3.3 + Corollary 3.4):** For **all** coprime $a, c \in \mathbb{Z}[\omega]$ with $\gcd(ac, 6) = 1$, $\mathcal{J}_{-3}(a,c) \in \mathbb{Z}[\omega]$ — proved across all finite places $v \mid \ell \ge 5$ (including the $\mathfrak{q} \mid c$ formal-group case), $v \mid 2$ (via $y_0^2 + y_0 = x_0^3$ and $\{P,-P\}$ pairing), and $v \mid 3$ (via $y'^2 = x'^3 - \sqrt{3}\,x'^2 + x'$ and $\mu_3$-orbit grouping), plus Bézout $c$-divisibility. Rational $9\mathbb{Z}$-integrality $\mathcal{I}_3(a,c) \in \mathbb{Z}$ follows as a one-line corollary.
- **Unconditional Duplication-Conjugation Involution (NEW Proved Lemma 3.5 + Theorem 3.6):** For **all** $c \in \mathbb{Z}[\omega]$ with $\gcd(c, 6) = 1$ (prime or composite) and **all** $k \in (\mathbb{Z}[\omega]/c)^\times$, $\mathcal{J}_+(2k^{-1}, c) = \delta_c \overline{\mathcal{J}_+(k, c)}$ ($\delta_c \in \mu_3$ with $c \equiv \delta_c \pmod 2$) — proved cleanly via the Liouville-exact twisted distribution $\Phi_Q(w)$, finite Fourier self-duality of $Z$ and $1/f$ on $\ker[c]$ and $\ker[\theta c]$ using the exact $E_1$ duplication square-root factorization, finite Parseval, and the exact three-term $K_Z$ decomposition.
- **Universal Even & Diagonal Quasi-Periodicity, Provably $O(\log N(c))$ Eisenstein–Euclidean Algorithm, and Unconditional Global Extremality (NEW Proved Theorems 3.7–3.10 + Corollary 3.11):**
  - *Even & Diagonal Quasi-Periodicity (Theorem 3.7):* $\mathcal{J}_{-3}(a, c + a\theta q) = \mathcal{J}_{-3}(a, c) - \epsilon_c^{-2}\omega^2 q$ ($2 \mid a$) and $\mathcal{J}_{-3}(\eta(c + 2\theta r q) + r, c + 2\theta r q) = \mathcal{J}_{-3}(\eta c + r, c) - \omega\,\chi_2(r)\,\bar{q}$ ($\eta \in \mu_6$), proved via Cauchy residue cancellation on $E_1$ and Theorem 3.6.
  - *Provably $O(\log N(c))$ Euclidean Algorithm & Elementary Integrality (Theorem 3.9):* Using the exact hexagonal Voronoi corner threshold $19/25$ (Lemma 3.8, Lean 4 `hexagonal_voronoi_corner_two_fifths`), every non-terminating iteration shrinks $N(c)$ by at most $19/25$ (at most $\lfloor \log_{25/19} N(c) \rfloor + 1 \le 2.53 \log_2 N(c) + 1$ recursive iterations and at most $5.06 \log_2 N(c) + 1$ nearest-quotient divisions in $\mathbb{Z}[\omega]$), yielding a self-contained proof of $\mathcal{J}_{-3}(a, c) \in \mathbb{Z}[\omega]$ for **all** even or odd $a$ and enabling exact millisecond evaluation on **256-bit `secp256k1`** (`10,000` random keys, `avg = 102.63`, `max = 134` iterations, `200/200` exact 256-bit Theorem 3.6 involution cross-checks; `frontier_euclidean_extremality_audit.json`).
  - *Unconditional Global Extremality, Strict Uniqueness & Mod-$p^1$ Lifting (Theorem 3.10 + Corollary 3.11):* Resolves the former open Conjecture 3.7 completely — proving $|\mathcal{J}_{-3}(a,c)| \le |\mathcal{J}_{-3}(2,c)| = |c - \epsilon_c|/(2\sqrt{3}) \le (\sqrt{N(c)}+1)/(2\sqrt{3})$ for **every** $c \in \mathbb{Z}[\omega]$ with $\gcd(c, 6) = 1$, with strict uniqueness of the six extremal classes $\{-\eta, -2\eta : \eta \in \mu_3\} \pmod c$ for all $N(c) > 19$ (`752` canonical moduli / `875,772` pairs exhaustively certified for $1 < N(c) \le 2,500$, `0` violations, $N(c) = 19$ the unique exceptional norm — realized by the two conjugate nonassociate primary moduli $3 - 2\omega$ and $5 + 2\omega$, each admitting six additional ties — closed above $|c| \ge 50$ by strong induction with Lean-verified step inequalities), and yielding **unconditional single-residue pure-$\mathbb{F}_p$ unique lifting** for every prime-order curve $E_7(\mathbb{F}_p)$ with $p \ge 11$.
- **Modular Rigidity Dichotomy & Exact $N \ge 7$ Residue-Jump Theorem (Proved, Theorem 4.3 + Figure 2):** Complete classification across $N \ge 3$: $X_0(3)$ constancy + sharp $9\mathbb{Z}$-integrality ($\mathcal{I}_3(11,5) = +1$), $X_0(4)$ identical vanishing, non-constancy for $N \ge 5$, and an exact three-term residue-jump expansion for all $N \ge 7$ with arithmetic resonances at $N = 7, 8$ (verified by exact formal-series arithmetic for $7 \le N \le 24$).
- **Unconditional Chowla–Selberg Fourier Asymptotics, $L^4$ Moment Upper Bounds & Kitaev Oracle Reduction (NEW Proved Theorems 5.2–5.3, Proposition 5.4, Corollary 5.5, Figure 3):** Using Weil's Kloosterman bound (1948), a $\Lambda$-periodic cubic-character shift decomposition of $\Phi_Q(\pm U_1)$, and **multiplicative smooth pole excision** $g_{\mathrm{reg}} = g(1 - \sum_j \phi(\mathrm{dist}_\Lambda(z, z_j)/\delta)) \in C^\infty(\mathbb{C}/\Lambda)$ (with exact PDE $\Delta^m H_\pm = (\mp 4 B U_1)^m M_\pm^{(m)} e^{\mp B U_1 \bar{z}}$), we prove exact Chowla–Selberg asymptotics at all twelve dominant frequencies $\pm\eta_n r_0$ ($r_0 = 2^{-1}b \bmod n$, limit $\pm\eta\frac{2i\delta_\alpha}{\sqrt{3}|s|^2} + O_\varepsilon(n^{-1/6+\varepsilon})$) and $\pm\eta_n f_1$ ($f_1 = 6^{-1}(a-2b) \bmod n$, limit $\mp\eta\frac{\omega^{1\mp\varepsilon_\alpha}\delta_\alpha}{|s|^2} + O_\varepsilon(n^{-1/6+\varepsilon})$) together with a peak-preserving real projection $\psi_\R(k) = \operatorname{Re}(\delta_\alpha^{-1}\mathcal{J}_+(k,\alpha))$; via an elementary dyadic-shell $L^4$ argument, we prove the fourth-moment upper bound $O(\sqrt{n}\ln n)$ (numerical evidence through $n = 32,839$ suggests tightness in order of magnitude; no asymptotic lower bound is proved here) and deduce $\sigma^2(\mathcal{J}_+) = O(\ln^4 n)$, establishing an unconditional $O(\log^5 n\,(\log\log n + \log(1/\delta)))$ non-adaptive Kitaev phase-unwrapping **oracle reduction** for raw $\mathcal{J}_+$ and $\psi_\R$ (`120/120` zero-calibration blind recoveries through $n = 263,083$; strictly an oracle reduction, as no classical $o(\sqrt{n})$ evaluator for $\mathcal{J}_+$ is known). Tightening $\sigma^2$ to $O(\ln^2 n)$ and proving uniformity for $\log(1+|\mathcal{J}_+|)$ and $1$-bit predicates remain open as Conjecture 5.6.

### 2. Selected Classical ECDLP Obstructions (Closures A–H & Programs I–III)
- **Closures A–H:** Étale/connected obstruction (A), target-order law (B), isogeny/cover constraints (C), Solinas & symmetrized-Semaev Coppersmith invariance (D), conditional Mazur torsion obstruction (E), Kummer fiber equivariance (F), projective complete-intersection adjunction rigidity (G), $r \le 3$ AM–GM bound (H), plus 2-isogeny $\mathrm{SU}(2)$ descent and Mellin thermalization.
- **Programs I–III:** Algebraic Picard–Fuchs jet closure & restricted $\widetilde{O}(n^{2/3})$ dense-BSGS/Cauchy trade-off (I); six concrete elliptic monoid obstructions including $\dim_{\mathbb{F}_p}(A) \ge \mathrm{ord}_n(p)$, multi-twist Galois orthogonality, quadratic Néron–Tate/Somos-4 growth, $X_0(27)$ Tate shattering, and contractible Berkovich skeleton (II); symbolic $S_3, S_4$ grading, live `msolve 0.11.0` F4 separation, amortized $r$-SUM exponent threshold, Parseval energy–bias bounds, real-lifted cube saturation, and prime-order Wagner $k$-tree obstructions (III).

- **Structured 2D Eisenstein Rational-Ratio Shortcuts (NEW):** Extending 1D continued-fraction attacks to $\mathbb{Z}[\omega]$, the $\mu_6$-invariant $x(P)^3$ meet-in-the-middle solver (`solve_eisenstein_rational_ratio_2d`) recovers keys $k \equiv u/v \pmod{\alpha}$ ($1 \le N(u), N(v) \le B \ll \sqrt{n}$, covering $|\mathcal{K}_B| \approx 1.706 B^2$ full-entropy-looking keys invisible to 1D CF) in $\approx 0.907 B$ group ops (`80/80` exact recoveries on 28b–40b synthetic $E_7(\mathbb{F}_p)$ curves, `316.4x` speedup vs $\mu_6$-Pollard rho at 40b).

### 3. Exact Audit of the 76 Formalized Lean 4.36.0 Supporting Lemmas
[`lean/TraceCriterion/ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean) compiles cleanly under Lean `v4.36.0` (`0 sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]`). The table below maps major claims to the **exact portion** formalized in Lean:

| Paper Claim | Formally Verified in Lean 4 (76 Lemmas) | Proved on Paper / Measured |
| :--- | :--- | :--- |
| Quasi-periodicity, extremality & $x^3$-ratio | Residue/conjugation algebra, double-pole balance, Voronoi $\frac{19}{25}\!\to\!\frac{2}{5}$, $|c|\ge 50$ step inequalities, $p\ge 11$ lifting, $x^3$ $\mu_6$-invariance | Cauchy pole lists, full strong-induction assembly, $N(c)\le 2{,}500$ base case, $256$-bit & $40$-bit benchmarks |
| Unconditional $\mathbb{Z}[\omega]$-integrality | $2$-adic & $3$-adic good-reduction models, $6$-torsion criterion, $W_\varepsilon$ symmetries, Bézout | Local valuation bounds across $\ell \ge 5, 2, 3$ |
| Duplication-conjugation involution | $E_1$ duplication square-root factorization, $2$-torsion residue sum, $\theta$-phase/branch-sum algebra | Liouville $\Phi_Q(w)$ identity & finite Parseval |
| Fourier asymptotics & $L^4$ variance | Algebraic frequency/phase collapse, prime-norm nondegeneracy, $6(e+1)^2 \le (e+3)(e+2)(e+1)$, $L^4$ Cauchy–Schwarz, zero-mean & real projection | $C^\infty$ excision regularity, IBP Fourier decay, Weil–Kloosterman & dyadic-shell $L^4$ bounds (not formalized in Lean) |
| Monoid dim $\dim A \ge \mathrm{ord}_n(p)$ | Idempotent $e = a^{rL}$, $u^L = e$, $n \mid L$, $L_u$-faithfulness, $(T-1)\Phi_n$ factorization | Linear algebra on $eA$ & degrees of the irreducible factors of $\Phi_n$ |
| Cauchy displacement jump | Scalar identity for $(x-z)/((x-y)(z-w))$ | Matrix ranks on $E_7(\mathbb{F}_p)$ BSGS instances |
| General-$r$ $k$-SUM threshold | Exact real-exponent inequalities in cost model | Algorithmic cost model & $r!$ scaling |
| Picard–Fuchs jet closure | Curve-invariance & jet-2 algebraic identities | $p$-adic ODE uniqueness & mod-$p^4$ lifts |
| Mazur torsion obstruction | Finite-group deduction given $|T| \le 16$ | Mazur's theorem & good-reduction injection |
| Reciprocity shifts & cancellations | Two-branch shift/cancellation, inverse-$f$ average, $\theta$-distribution binomial, residue balance | Complex residue theorems & modular cusps |
| $S_3, S_4$, Parseval, Wagner | Polynomial identities, finite-sum bounds, prime simplicity, $\delta k \ge p$ | Live `msolve` F4 & finite-curve statistics |

---

## Quickstart

```bash
# Install in a virtualenv
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"

# End-to-end verification (checksums + all 6 verification suites, ~1.5s)
./reproduce.sh

# Regenerate the 3 publication vector figures (requires matplotlib)
python3 scripts/generate_paper2_figures.py

# Individual CLI commands & 21 automated tests
ecdlp-barriers objects
pytest -v
```

### Verify the Lean 4 Supporting Lemmas (Lean `v4.36.0`)
```bash
cd lean
lake exe cache get
lake build TraceCriterion
```
