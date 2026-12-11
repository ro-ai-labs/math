# `ecdlp-barriers`: Classical ECDLP Barrier Closures & Universal $p$-Adic Elliptic-Unit Cross-Trace Suite

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](pyproject.toml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](lean/lean-toolchain)

A self-contained, reproducible research package (`v1.2.0`) accompanying two companion preprints:

> 1. **Eight Structural Closures and Spectral Thermalization Laws for Prime-Field `secp256k1`-Class Elliptic Curve Discrete Logarithms** ([`paper/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md`](paper/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md))
> 2. **Holomorphic Elliptic-Unit Reciprocity Symbols: Zero-Constant Reciprocity, Universal CM Cross-Traces, Modular Rigidity, and Pure-$\mathbb{F}_p$ Lifting** ([`paper/PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md`](paper/PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md) | arXiv LaTeX: [`paper/holomorphic_elliptic_reciprocity.tex`](paper/holomorphic_elliptic_reciprocity.tex))

**Honest Scope Statement:** All live computational experiments run strictly on **synthetic toy curves** matching `secp256k1`'s arithmetic invariants ($E_7: y^2 = x^3 + 7$ and class-number-1 CM curves). Real `secp256k1` parameters ($p = 2^{256} - 2^{32} - 977$, $n$) are used exclusively for exact arithmetic/algebraic scope audits. Nothing in this package claims a classical $o(\sqrt{n})$ break of `secp256k1`; on the contrary, it formalizes why classical attacks terminate at structural barriers while isolating the exact new arithmetic structure that survives.

---

## Key Results Included in This Package

1. **Eight Structural Closures (A–H) & 36 `sorry`-Free Lean 4.36.0 Theorems** ([`lean/TraceCriterion/ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean))
   - Formal proofs of the Target-Order Obstruction (B), Mazur Prime-Order Torsion Obstruction (E), Kummer Torsion-Fiber Rigidity (F), 2-Isogeny Descent $\mathrm{SU}(2)$ Collapse of $\chi_p(y)$ (Theorem 3.1), Projective-Tower Adjunction Rigidity (G), Symmetrized-Semaev Coppersmith Invariance (D), AM–GM $r \le 3$ Index-Calculus Impossibility & $E(\mathbb{F}_p)$-3SUM $o(N^{1.25})$ reduction (H), Inverse-Function/Label Duality $F_{1/f}(k) = F_f(k^{-1})$, Eisenstein Mod-4 Divisibility, Separated Degree-3 $y/x, x/y$ Addition Formulas, Bézout / Dense-Bivariate AM–GM $2/3$ Barrier, Rank-$B$ Factorized Evaluation Lower Bound, Parseval $\sqrt{n}\ln n$ Scaling Law, **plus 8 Wave 4 Holomorphic Reciprocity Theorems** (Bézout zero-constant divisibility, $E_7$ 3-torsion shift $f(P+U)=(3v-y)/(2x)$ & radical-free summand, unconditional $56 - x^3 \neq 0$ for $(7/p) = -1$, and $E_{-4}$ 4-torsion & 2-torsion shift/summand cancellations).
2. **Holomorphic Elliptic-Unit Reciprocity Symbols & Modular Rigidity Over $\mathbb{H}$ (NEW in `v1.2.0`)**
   - Purely meromorphic (weight-0) torsion-shift reciprocity symbols obeying **exact zero-constant reciprocity** $\mathcal{D}_{E,U}(a,c)/c + \mathcal{D}_{E,U}(c,a)/a = 0$ on every elliptic curve $E/\mathbb{C}$: Eisenstein $\mathcal{J}_{-3}(a,c) \in \mathbb{Z}[\omega]$ on $E_7$ (`109,638/109,638 = 100%` pure-$\mathbb{F}_p$ mod-$p^1$ unique lifting & exact duplication-conjugation involution $\mathcal{J}_+(2k^{-1},\alpha) = \delta_\alpha\overline{\mathcal{J}_+(k,\alpha)}$, $\mathrm{RMS} \sim 0.255\ln n$), simple-zero integer-valued Gaussian $\mathcal{K}_{-4}(a,c) \in \mathbb{Z}$ on $E_{-4}$ (`21,912/21,912 = 100%` mod-$p^1$ balanced-residue lifting, $\mathrm{RMS} \sim 0.219\ln n$) vs triple-zero $\mathcal{J}_{-4}(a,c) \in \mathbb{Z}[i]$ ($\Theta(n)$ height contrast), ramified $D = -7$ Galois-trace $\mathcal{J}_{-7} \in \mathcal{O}_{-7}$, and **modular-rigid** 3-torsion invariant $\mathcal{I}_3(a,c) \in \mathbb{Z}$ independent of $\tau \in \mathbb{H}$ (`< 1e-69`).
3. **Universal CM Cross-Trace Theorem Across Class Numbers $h_K \in \{1, 2, 3\}$ (13 Discriminants)**
   - Verified across all 9 Heegner class-number-1 discriminants ($D \in \{-3, -4, -7, -8, -11, -19, -43, -67, -163\}$) **and** higher class numbers $h_K = 2$ ($D = -15, -20, -24$, including non-principal prime ideals via the Principal Ideal Theorem) and $h_K = 3$ ($D = -23$, degree-6 plastic-number Hilbert class field $\mathbb{Q}(\sqrt{-23}, \rho)$): $Y_k, U_k = F_{\psi_3/y^3}(k), U_k^* = F_{y^3/\psi_3}(k)$ are exact algebraic integers in $\mathcal{O}_{H_K}$ matching canonical Deuring lifts (`100%` exact charpoly, mod-$\mathfrak{N}$ congruence, and $p^4/p^6/p^8$ lifts), plus live 4D-LLL blind key recovery on $h_K = 2$ (`7/7` at $p^6$) establishing the Class-Number Precision Law $s = \Theta(h_K)$.
4. **Full $M_k = F_{y/x}(k)$ Spectrum (`520,812` Labels), Exact Chowla–Selberg Parseval Constant, & Eight Exact Witnesses**
   - **`520,812 / 520,812 = 100.000%`** unique Voronoi lifting at **mod $p^2$** through $n = 263,083$, obeying the exact Chowla–Selberg Parseval law $\mathrm{RMS}(|M_k|) \sim \frac{2^{8/3}\pi^3}{\Gamma(1/3)^6}\sqrt{n}\ln n = 0.53262\sqrt{n}\ln n$ ($\kappa(n) \to 1.000$), with global non-unit maximum $M_{2/(1-\omega)} = \frac{(1-\omega)(\delta\alpha^2 - 1)}{4} \sim \frac{\sqrt{3}}{4}n$, $M_3^* = \frac{3(u-1)}{2}$, $M_2^* = \frac{n - 4 + 3\gamma u}{4}$, and $M_3 = \frac{n-1}{6} + q\alpha$.
5. **Sublinear $n^{2/3 + o(1)}$ Mod-$p^2$ Signed Key Recovery & Tight $2/3$ Frontier Barriers**
   - Separated degree-3 rational addition + balanced rational tree + Kedlaya–Umans multimodular CRT grids over $\mathbb{Z}/p^2\mathbb{Z}$ recover **signed** $k \in \{1, \dots, n-1\}$ blindly from $(p, n, G, R)$ alone (`1,052/1,052 = 100%` through $n = 8,563$; `30%–32%` smaller CRT bit-bounds than $X_k \bmod p^3$), while Bézout/AM–GM, full cyclic/Cauchy-$X$/Cauchy-$Z$/Hankel displacement rank, maximal BM complexity, and exact numerator coefficient-matrix rank $B/B$ tightly lock bivariate BSGS at $n^{2/3 + o(1)}$.

---

## Quickstart

### 1. Install
```bash
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"
```

### 2. Run One-Command Verification
```bash
# Fast end-to-end verification (~10 seconds):
ecdlp-barriers verify

# Extended full verification (all 12 curves through n=65,173 = 131,616 labels + 1,052 blind recoveries, ~20 seconds):
ecdlp-barriers verify --full

# Or run the standalone shell script (works even without pip install):
./reproduce.sh
./reproduce.sh --full
```

### 3. Individual Subcommands & Tests
```bash
ecdlp-barriers barriers          # secp256k1 invariants, SU(2) collapse, Mellin thermalization, algebraic identities
ecdlp-barriers heegner           # Theorem 6.1 across all 9 Heegner class-number-1 CM discriminants
ecdlp-barriers spectrum --full   # Rader-FFT M_k spectrum & 4 exact Eisenstein witnesses through n=65,173
ecdlp-barriers recover --full    # Blocked Strassen + Kedlaya-Umans CRT blind signed-k recovery mod p^2
ecdlp-barriers reciprocity --full # Holomorphic Eisenstein J_{-3} mod-p^1 + involution + I_3 modular rigidity
pytest -v                        # Run full automated test suite
```

### 4. Verify the Lean 4 Formalization (Requires `elan` / `lake` with Lean `v4.36.0`)
```bash
cd lean
lake exe cache get   # Optional: fetch prebuilt Mathlib oleans for commit fc4f59e5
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
│   ├── PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md
│   ├── PREPRINT_HOLOMORPHIC_ELLIPTIC_UNIT_RECIPROCITY.md
│   ├── holomorphic_elliptic_reciprocity.tex
│   └── TRACK1_CROSS_TRACE_REPORT.md
├── lean/
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── TraceCriterion.lean
│   └── TraceCriterion/
│       └── ClassicalBarrierClosures.lean   # 36 sorry-free, axiom-free theorems
├── src/ecdlp_barriers/
│   ├── __init__.py
│   ├── arithmetic.py       # RCB projective EC mod M, canonical Deuring lifts, Weierstrass theta
│   ├── cross_trace.py      # 9 Heegner curves, exact witnesses, O(n log n) Rader-FFT census
│   ├── reciprocity.py      # Pure-F_p mod-p^1 J_{-3} & K_{-4}, duplication involution, I_3 rigidity
│   ├── sublinear_eval.py   # Mod-p^2 n^{2/3+o(1)} blocked Strassen & Kedlaya-Umans CRT recovery
│   ├── barriers.py         # secp256k1 audit, 2-isogeny SU(2), Mellin thermalization, closures
│   └── cli.py              # `ecdlp-barriers` CLI
├── tests/
│   └── test_all.py
└── results/                # Certified JSON snapshots + SHA256SUMS
```

---

## Citation

See [`CITATION.cff`](CITATION.cff) or use:

```bibtex
@misc{cvasnievschi2026ecdlpbarriers,
  author       = {Cvasnievschi, Mihai},
  title        = {Eight Structural Closures, Spectral Thermalization Laws, and the Universal $p$-Adic Elliptic-Unit Cross-Trace Theory for Prime-Field \texttt{secp256k1}-Class ECDLP},
  year         = {2026},
  month        = dec,
  note         = {Software, certified benchmark archive, and Lean 4.36.0 formalization (v1.2.0)}
}
```
