# `ecdlp-barriers`: Classical ECDLP Barrier Closures, Three-Object Completeness, & Holomorphic Elliptic-Unit Reciprocity Suite

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](pyproject.toml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](lean/lean-toolchain)

A self-contained, reproducible research package (`v2.0.0`) accompanying two publication-ready arXiv LaTeX manuscripts and a **54-theorem** Lean 4.36.0 formalization:

> 1. **Classical Structural Barriers and Complete Three-Object Closure for Prime-Field `secp256k1`-Class Elliptic Curve Discrete Logarithms** (arXiv LaTeX: [`paper/secp256k1_classical_barriers.tex`](paper/secp256k1_classical_barriers.tex) | Full technical reports: [`paper/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md`](paper/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md), [`paper/OBJECT_I_COMPLETE_CLOSURE.md`](paper/OBJECT_I_COMPLETE_CLOSURE.md), [`paper/OBJECT_II_COMPLETE_CLOSURE.md`](paper/OBJECT_II_COMPLETE_CLOSURE.md), [`paper/OBJECT_III_COMPLETE_CLOSURE.md`](paper/OBJECT_III_COMPLETE_CLOSURE.md))
> 2. **Holomorphic Elliptic-Unit Reciprocity Symbols: Zero-Constant Reciprocity, Modular Rigidity, Residue-Jump Expansions, and Pure-$\mathbb{F}_p$ Lifting with Kitaev Equivalence** (arXiv LaTeX: [`paper/holomorphic_elliptic_reciprocity.tex`](paper/holomorphic_elliptic_reciprocity.tex) | Notes: [`paper/PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md`](paper/PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md), [`paper/NOTE_MODULAR_RIGIDITY_AND_RESIDUE_JUMPS.md`](paper/NOTE_MODULAR_RIGIDITY_AND_RESIDUE_JUMPS.md))

**Honest Scope Statement:** All live computational experiments run strictly on **synthetic toy curves** matching `secp256k1`'s arithmetic invariants ($E_7: y^2 = x^3 + 7$ and CM curves). Real `secp256k1` parameters ($p = 2^{256} - 2^{32} - 977$, $n$) are used exclusively for exact arithmetic/algebraic scope audits. Nothing in this package claims a classical $o(\sqrt{n})$ break of `secp256k1`; on the contrary, it closes Closures A–H and Blueprint Objects I–III by theorem and calibrated experiment while presenting the new pure mathematics discovered along the way. Literature priority on the elliptic translate sums relative to Bayad, Bayad–Simsek, and Ishii–Kobayashi (`arXiv:0903.3862`) remains open pending full reduction review.

---

## Key Results Included in `v2.0.0`

1. **54 `sorry`-Free, Standard-Axiom Lean 4.36.0 Theorems** ([`lean/TraceCriterion/ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean))
   - Verified with `lake build TraceCriterion.ClassicalBarrierClosures` (0 errors, 0 `sorry`s, strictly `[propext, Classical.choice, Quot.sound]`):
     - **Waves 1–2 (15 theorems):** Target-Order Obstruction (B), Mazur Prime-Order Torsion (E), Kummer Fiber Rigidity (F), 2-Isogeny $\mathrm{SU}(2)$ Descent, Adjunction Rigidity (G), Symmetrized-Semaev Invariance (D), $r \le 3$ AM–GM & 3SUM reduction (H), Cross-Trace Congruence.
     - **Wave 3 (13 theorems):** Function/Label Duality $F_{1/f}(k) = F_f(k^{-1})$, Eisenstein Mod-4 Divisibility, Separated Degree-3 Addition, Bézout / Dense-Bivariate $2/3$ Barrier, Rank-$B$ Lower Bound, Parseval $\sqrt{n}\ln n$ Law.
     - **Wave 4 (8 theorems):** Bézout Zero-Constant Divisibility, $E_7$ 3-Torsion Shift & Radical-Free Summand, Unconditional $56 - x^3 \neq 0$, $E_{-4}$ 4-Torsion & 2-Torsion Shift/Summand Cancellations.
     - **Wave 5 — Object I Closure (6 theorems):** Picard–Fuchs All-Order Curve Invariance & Jet-2 Perfect Square, Inverse-$f$ 3-Torsion Average $h_1$, $(1-\omega)$-Distribution Katz Binomial Coefficients, Cauchy Product Displacement Identity ($k=1$ rank 2 vs $k\neq 1$ full rank), Extremum Residue Balance.
     - **Wave 6 — Object II Closure (6 theorems):** Monoid Idempotent Cycle Obstruction ($\dim A \ge \mathrm{ord}_n(p)$), Multi-Twist Galois Orthogonality, Quadratic Twist Isomorphism $E_{7,D} \to E_7$, Néron–Tate & Somos-4 Quadratic Growth, $X_0(27) \cong E_{27}$ Birational Isomorphism & $\omega$-Invariance of $B$, Eisenstein CM Monoid Norm Multiplicativity.
     - **Wave 7 — Object III Closure (6 theorems):** General-$r$ $k$-SUM Index-Calculus Master Barrier ($\gamma < r/2 - 1$ for $r \ge 4$, ideal MITM $\ge 1/2 + 1/r$), Semaev $S_3$ $\mathbb{Z}/3\mathbb{Z}$-Grading & Fixed-Slice Factorization, $S_4$ Resultant Weight-0 $\mathbb{Z}/3\mathbb{Z}$-Invariance, Parseval Additive-Energy / Fourier-Bias Law, Prime-Order Wagner Quotient Simplicity Obstruction, and 1-Step Modular-Division Height Explosion.
2. **Holomorphic Elliptic-Unit Reciprocity, Modular Rigidity Dichotomy, & $N \ge 7$ Residue-Jump Theorem**
   - Universal zero-constant reciprocity $\mathcal{D}_{E,U}(a,c)/c + \mathcal{D}_{E,U}(c,a)/a = 0$; Eisenstein $\mathcal{J}_{-3}(a,c) \in \mathbb{Z}[\omega]$ (`109,638/109,638` mod-$p^1$ unique lifts, proved closed-form extremum $\mathcal{J}_{-3}(2,c)$, proved finite-Fourier self-duality involution $\mathcal{J}_+(2k^{-1},\alpha)=\delta_\alpha\overline{\mathcal{J}_+(k,\alpha)}$); integer Gaussian $\mathcal{K}_{-4} \in \mathbb{Z}$ (`21,912/21,912` mod-$p^1$ lifts); complete modular rigidity dichotomy across $N \ge 3$ ($X_0(3)$ constancy + sharp $9\mathbb{Z}$-integrality $\mathcal{I}_3(11,5)=+1$, $X_0(4)$ identical vanishing, exact three-term $N \ge 7$ residue-jump expansion corroborated for $7 \le N \le 24$).
3. **Complete Closure of Blueprint Objects I, II & III (NEW in `v2.0.0`)**
   - **Object I ($\mathcal{C}_{p \to \infty}$):** Pure-$\mathbb{F}_p$ mod-$p^1$ comparison symbols + all-order Picard–Fuchs jet closure + $O(\log^3 n)$-query classical Kitaev equivalence (`20/20` blind recovery through $n = 263,083$, even from the 1-bit zero oracle $\mathbf{1}[\mathcal{J}_+ = 0]$) + tight $\widetilde{O}(n^{2/3})$ Cauchy displacement-rank barrier.
   - **Object II ($\mathfrak{M}_E \twoheadrightarrow E_7(\mathbb{F}_p)$):** Six-pillar monoid classification (idempotent dim $\ge \mathrm{ord}_n(p)$, rank $\ge 2$ twist $E_{7,15}(\mathbb{Q})$ $10^{136}\times$ ellipsoid ball-density gap at $H=320$, $X_0(27) \cong E_{27}$ Tate shattering + $\mathbb{Z}/3\mathbb{Z}$ trace invariance + white-noise moduli-trace DFT, Krull-dim-2 ideal collapse, contractible Berkovich skeleton $b_1 = 0$, CM-ring constructive-section equivalence).
   - **Object III ($\mathcal{P}_E$):** Symbolic $S_3, S_4$ $\mathbb{Z}/3\mathbb{Z}$-grading & fixed-slice collapse, live `msolve 0.11.0` F4 separation (`d_reg = 11` constant on $E_7(\mathbb{F}_{q^3})$ through $q^3 = 4.33\times 10^6$ vs `d_reg = M + 8` on prime $E_7(\mathbb{F}_{8467})$), master general-$r$ $k$-SUM barrier ($\gamma < r/2 - 1$), Parseval energy–bias equivalence, `100%` real-lifted $\mathbb{F}_p^3$ cube saturation, and Wagner $k$-tree / coarse-metric destruction.
4. **Universal CM Cross-Traces ($h_K \in \{1, 2, 3\}$), Full $M_k$ Spectrum (`520,812` Labels), & Mod-$p^2$ Sublinear Recovery (`1,052/1,052`)**

---

## Quickstart

### 1. Install
```bash
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"
```

### 2. Run One-Command Verification
```bash
# Standard end-to-end verification (all 6 suites including Objects I-III, ~10 seconds):
ecdlp-barriers verify

# Extended full verification (all 12 curves through n=65,173 + 1,052 blind recoveries):
ecdlp-barriers verify --full

# Or run the standalone shell script (works without pip install):
./reproduce.sh
./reproduce.sh --full
```

### 3. Individual Subcommands & Automated Tests
```bash
ecdlp-barriers barriers          # secp256k1 invariants, SU(2) collapse, Mellin thermalization, closures
ecdlp-barriers heegner           # Universal CM cross-trace across all 9 Heegner class-number-1 discriminants
ecdlp-barriers spectrum --full   # Rader-FFT M_k spectrum & 4 exact Eisenstein witnesses through n=65,173
ecdlp-barriers recover --full    # Blocked Strassen + Kedlaya-Umans CRT blind signed-k recovery mod p^2
ecdlp-barriers reciprocity --full # Holomorphic J_{-3} mod-p^1 + involution + I_3 modular rigidity
ecdlp-barriers objects           # Blueprint Objects I, II & III structural closures with positive controls
pytest -v                        # Run all 12 automated unit & positive-control tests
```

### 4. Verify the Lean 4 Formalization (Lean `v4.36.0`)
```bash
cd lean
lake exe cache get
lake build TraceCriterion
```

---

## Repository Layout

```text
ecdlp_barriers_package/
├── README.md
├── LICENSE
├── CITATION.cff
├── pyproject.toml
├── reproduce.sh
├── paper/
│   ├── secp256k1_classical_barriers.tex               # Paper 1 (arXiv / IACR ePrint LaTeX)
│   ├── holomorphic_elliptic_reciprocity.tex           # Paper 2 (arXiv Pure-Math LaTeX)
│   ├── PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md
│   ├── PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md
│   ├── NOTE_MODULAR_RIGIDITY_AND_RESIDUE_JUMPS.md
│   ├── OBJECT_I_COMPLETE_CLOSURE.md
│   ├── OBJECT_II_COMPLETE_CLOSURE.md
│   ├── OBJECT_III_COMPLETE_CLOSURE.md
│   └── TRACK1_CROSS_TRACE_REPORT.md
├── lean/
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── TraceCriterion.lean
│   └── TraceCriterion/
│       └── ClassicalBarrierClosures.lean              # 54 sorry-free, standard-axiom theorems
├── src/ecdlp_barriers/
│   ├── __init__.py
│   ├── arithmetic.py
│   ├── barriers.py
│   ├── blueprint_closures.py                          # Objects I, II & III verifier + positive controls
│   ├── cross_trace.py
│   ├── reciprocity.py
│   ├── sublinear_eval.py
│   └── cli.py
├── tests/
│   └── test_all.py                                    # 12 automated tests
└── results/                                           # 21 certified JSON snapshots + SHA256SUMS
```

---

## Citation

See [`CITATION.cff`](CITATION.cff) or use:

```bibtex
@misc{cvasnievschi2026ecdlpbarriers,
  author       = {Cvasnievschi, Mihai},
  title        = {Classical Structural Barriers, Complete Three-Object Closure, and Holomorphic Elliptic-Unit Reciprocity for Prime-Field \texttt{secp256k1}-Class ECDLP},
  year         = {2026},
  month        = dec,
  note         = {Two arXiv LaTeX manuscripts, certified benchmark archive, and 54-theorem Lean 4.36.0 formalization (v2.0.0)}
}
```
