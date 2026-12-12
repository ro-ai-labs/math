# `ecdlp-barriers`: Holomorphic Elliptic-Unit Reciprocity & Structural Obstructions for Selected Classical ECDLP Approaches

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](pyproject.toml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](lean/lean-toolchain)

A self-contained, reproducible research package (`v2.1.1`) accompanying two revised companion manuscripts and **54 formalized Lean 4.36.0 supporting lemmas**:

> 1. **Holomorphic Elliptic-Unit Reciprocity Symbols and Modular Rigidity** *(primary pure-mathematics contribution)* — LaTeX: [`paper/holomorphic_elliptic_reciprocity.tex`](paper/holomorphic_elliptic_reciprocity.tex) | Notes: [`paper/PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md`](paper/PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md), [`paper/NOTE_MODULAR_RIGIDITY_AND_RESIDUE_JUMPS.md`](paper/NOTE_MODULAR_RIGIDITY_AND_RESIDUE_JUMPS.md)
> 2. **Structural Obstructions for Selected Classical Approaches to Prime-Field `secp256k1`-Class Elliptic Curve Discrete Logarithms** — LaTeX: [`paper/secp256k1_classical_barriers.tex`](paper/secp256k1_classical_barriers.tex) | Detailed research logs: [`paper/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md`](paper/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md), [`paper/OBJECT_I_COMPLETE_CLOSURE.md`](paper/OBJECT_I_COMPLETE_CLOSURE.md), [`paper/OBJECT_II_COMPLETE_CLOSURE.md`](paper/OBJECT_II_COMPLETE_CLOSURE.md), [`paper/OBJECT_III_COMPLETE_CLOSURE.md`](paper/OBJECT_III_COMPLETE_CLOSURE.md)

**Honest Scope & Non-Exhaustiveness Statement:**
- All live computational experiments run strictly on **synthetic toy curves** ($E_7: y^2 = x^3 + 7$ and CM curves). Real `secp256k1` parameters ($p = 2^{256} - 2^{32} - 977$, $n$) are used exclusively for exact arithmetic and partial-leakage scope audits.
- This package **does not** prove an unconditional classical lower bound for prime-field ECDLP, nor does it prove that the three studied research programs (Programs I–III) exhaust all conceivable classical algorithms. Every obstruction applies strictly to its stated algebraic structure or computational model, and finite numerical evidence is explicitly separated from proved theorems.
- Literature priority for the elliptic translate sums relative to Bayad (2001), Bayad–Simsek (2011), and Ishii–Kobayashi (`arXiv:0903.3862`) remains open pending a full reduction review.

---

## Summary of Contents (`v2.1.1`)

### 1. Pure Mathematics: Holomorphic Elliptic-Unit Reciprocity & Modular Rigidity
- **Universal Zero-Constant Reciprocity (Proved):** On any elliptic curve $E/\mathbb{C}$ with a non-$2$-torsion point $U \in E[N]$ ($N \ge 3$) and $f_U(z) = y(z)/(x(z)-x_U)$, coprime odd endomorphisms $a, c \in \mathrm{End}(E)$ preserving $\{\pm U\}$ obey $\mathcal{D}_{E,U}(a,c)/c + \mathcal{D}_{E,U}(c,a)/a = 0$.
- **Exact Positive-Branch Normalization on $E_7$ (`v2.1.0`/`v2.1.1` fix):** Because $\mathcal{D}_{E_7,U}(a,c)$ depends on $a \bmod (1-\omega)c$ (not merely mod $c$; e.g., at $p=43, n=31, \alpha=6+\omega$, $a=1$ gives $0 \bmod 43$ while $a=125 \equiv 1 \pmod{\alpha}$ with $125 \equiv -1 \pmod{1-\omega}$ gives $34 \bmod 43$), the positive branch $\mathcal{J}_+(k,\alpha) := \mathcal{J}_{-3}(a,\alpha)$ requires **both** $a \equiv k \pmod{\alpha}$ **and** $a \equiv 1 \pmod{1-\omega}$ ($aU = +U$; unique mod $(1-\omega)\alpha$, with three coprime-to-$2$ lifts mod $2(1-\omega)\alpha$ since $\mathbb{Z}[\omega]/(2) \cong \mathbb{F}_4$). The negative branch satisfies $\mathcal{J}_-(k,\alpha) = -\mathcal{J}_+(-k,\alpha)$.
- **Proved Value at $a=2$ vs Open Extremality Conjecture:** We prove $\mathcal{J}_{-3}(2,c) = -\epsilon_c^{-2}(c-\epsilon_c)/(2\sqrt{-3})$ (so $\mathcal{J}_+(-2,\alpha) = -\mathcal{J}_{-3}(2,\alpha)$ while $\mathcal{J}_+(1,\alpha) = \mathcal{J}_+(2,\alpha) = 0$). Global extremality $|\mathcal{J}_+(k,\alpha)| \le |\mathcal{J}_{-3}(2,\alpha)|$, full $\Z[\omega]$-integrality, and the exact $\delta_\alpha$ phase of the involution $\mathcal{J}_+(2k^{-1},\alpha) = \delta_\alpha\overline{\mathcal{J}_+(k,\alpha)}$ are stated as **conjectures** corroborated on all `109,638/109,638` finite-census labels through $n = 64,879$.
- **Modular Rigidity Dichotomy & Exact $N \ge 7$ Residue-Jump Theorem (Proved):** Complete classification across $N \ge 3$: $X_0(3)$ constancy + sharp $9\mathbb{Z}$-integrality ($\mathcal{I}_3(11,5) = +1$), $X_0(4)$ identical vanishing, non-constancy for $N \ge 5$, and an exact three-term residue-jump expansion for all $N \ge 7$ corroborated by exact formal-series arithmetic for $7 \le N \le 24$.
- **Conditional Kitaev Reduction & Finite Fourier Evidence:** Conditioned on a uniform $\Omega(n/\ln^2 n)$ dual-frequency Fourier lower bound (an open conjecture supported empirically through $n = 263,083$, including `20/20` blind trials and `20/20` at $n = 64,879$ from $\mathbf{1}[\mathcal{J}_+ = 0]$), classical Kitaev phase unwrapping recovers $k$ in $O(\log^3 n \log\log n)$ queries.

### 2. Selected Classical ECDLP Obstructions (Closures A–H & Programs I–III)
- **Closures A–H:** Étale/connected obstruction (A), target-order law (B), isogeny/cover constraints (C), Solinas & symmetrized-Semaev Coppersmith invariance (D), conditional Mazur torsion obstruction (E), Kummer fiber equivariance (F), projective complete-intersection adjunction rigidity (G), $r \le 3$ AM–GM bound (H), plus 2-isogeny $\mathrm{SU}(2)$ descent and Mellin thermalization.
- **Program I (CM Comparison Functors):** Algebraic Picard–Fuchs closure of single-point $p$-adic deformation jets inside $\mathbb{Q}(b)[x,y,Z]$; restricted $\widetilde{O}(n^{2/3})$ trade-off for dense bivariate BSGS and specific low-displacement-rank matrix-compression models (tested on genuine $E_7(\mathbb{F}_p)$ BSGS coordinates; not a general circuit lower bound).
- **Program II (Six Concrete Monoid Constructions):** Finite associative $\mathbb{F}_p$-algebras ($\dim_{\mathbb{F}_p} A \ge \mathrm{ord}_n(p)$), global quadratic twists ($E_{7,15}(\mathbb{Q})$ rank $\ge 2$, multi-twist Galois orthogonality, quadratic Néron–Tate/Somos-4 ellipsoid ball density), $X_0(27) \cong E_{27}$ Tate shattering & $\mathbb{Z}/3\mathbb{Z}$ moduli-trace invariance, Krull-dim-2 ideal monoid collapse, contractible Berkovich skeleton ($b_1 = 0$), and CM-ring $\mathbb{Z}[\omega]$ liftability equivalence.
- **Program III (Semaev $S_r$, Finite-Field Incidence, & $k$-SUM Cost Model):** Symbolic $S_3, S_4$ $\mathbb{Z}/3\mathbb{Z}$-grading & fixed-slice collapse; live `msolve 0.11.0` F4 separation (`d_reg = 11` constant on $E_7(\mathbb{F}_{q^3})$ vs `d_reg = M + 8` on prime $E_7(\mathbb{F}_{8467})$); amortized $r$-SUM exponent threshold ($\gamma < r/2 - 1$ for $r \ge 4$); fourth-moment Parseval energy–bias bounds; real-lifted $\mathbb{F}_p^3$ cube saturation; prime-order simplicity & 1-step modular-division height explosion obstructing Wagner $k$-trees.

### 3. Exact Audit of the 54 Formalized Lean 4.36.0 Supporting Lemmas
[`lean/TraceCriterion/ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean) compiles cleanly under Lean `v4.36.0` (`0 sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]`). The table below maps major claims to the **exact portion** formalized in Lean:

| Paper Claim | Formally Verified in Lean 4 | Proved on Paper / Measured |
| :--- | :--- | :--- |
| Monoid dim $\dim A \ge \mathrm{ord}_n(p)$ | Semigroup idempotent $e = a^{rL}$, $u^L = e$, $n \mid L$ | Linear algebra on $eA$ & $\Phi_n(T)$ |
| Cauchy displacement jump | Scalar identity for $(x-z)/((x-y)(z-w))$ | Matrix ranks on $E_7(\mathbb{F}_p)$ BSGS instances |
| General-$r$ $k$-SUM threshold | Exact real-exponent inequalities in cost model | Algorithmic cost model & $r!$ scaling |
| Picard–Fuchs jet closure | Curve-invariance & jet-2 algebraic identities | $p$-adic ODE uniqueness & mod-$p^4$ lifts |
| Mazur torsion obstruction | Finite-group deduction given $|T| \le 16$ | Mazur's theorem & good-reduction injection |
| Reciprocity shifts & cancellations | Field shift/cancellation, Bézout, residue-balance lemmas | Complex residue theorems & modular cusps |
| $S_3, S_4$, Parseval, Wagner | Polynomial identities, finite-sum bounds, prime simplicity, $\delta k \ge p$ | Live `msolve` F4 & finite-curve statistics |

---

## Quickstart

```bash
# Install in a virtualenv
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"

# End-to-end verification (checksums + all 6 verification suites, ~1.5s)
./reproduce.sh

# Individual CLI commands & 13 automated tests (including the a=1 vs a=125 branch test)
ecdlp-barriers objects
pytest -v
```

### Verify the Lean 4 Supporting Lemmas (Lean `v4.36.0`)
```bash
cd lean
lake exe cache get
lake build TraceCriterion
```
