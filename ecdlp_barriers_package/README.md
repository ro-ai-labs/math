# `ecdlp-barriers`: Classical ECDLP Barrier Closures & Universal $p$-Adic Elliptic-Unit Cross-Trace Suite

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](pyproject.toml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](lean/lean-toolchain)

A self-contained, reproducible research package accompanying the preprint:

> **Eight Structural Closures and Spectral Thermalization Laws for Prime-Field `secp256k1`-Class Elliptic Curve Discrete Logarithms** ([`paper/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md`](paper/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md))

**Honest Scope Statement:** All live computational experiments run strictly on **synthetic toy curves** matching `secp256k1`'s arithmetic invariants ($E_7: y^2 = x^3 + 7$ and class-number-1 CM curves). Real `secp256k1` parameters ($p = 2^{256} - 2^{32} - 977$, $n$) are used exclusively for exact arithmetic/algebraic scope audits. Nothing in this package claims a classical $o(\sqrt{n})$ break of `secp256k1`; on the contrary, it formalizes why classical attacks terminate at structural barriers while isolating the exact new arithmetic structure that survives.

---

## Key Results Included in This Package

1. **Eight Structural Closures (A–H) & 26 `sorry`-Free Lean 4.36.0 Theorems** ([`lean/TraceCriterion/ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean))
   - Formal proofs of the Target-Order Obstruction (B), Mazur Prime-Order Torsion Obstruction (E), Kummer Torsion-Fiber Rigidity (F), 2-Isogeny Descent $\mathrm{SU}(2)$ Collapse of $\chi_p(y)$ (Theorem 3.1), Projective-Tower Adjunction Rigidity (G), Symmetrized-Semaev Coppersmith Invariance (D), AM–GM $r \le 3$ Index-Calculus Impossibility & $E(\mathbb{F}_p)$-3SUM $o(N^{1.25})$ reduction (H), Inverse-Function/Label Duality $F_{1/f}(k) = F_f(k^{-1})$, Eisenstein Mod-4 Divisibility, Separated Degree-3 $y/x, x/y$ Addition Formulas, and the Bézout / Dense-Bivariate AM–GM $2/3$-Exponent Barrier.
2. **Universal Class-Number-1 CM Cross-Trace Theorem (All 9 Heegner Discriminants)**
   - For every Heegner discriminant $D \in \{-3, -4, -7, -8, -11, -19, -43, -67, -163\}$ and prime element $\alpha \mid (\pi_p - 1)$ of norm $n > 3$, the Galois cross-traces of $y$, $U = \psi_3/y^3$ ($\equiv -k/2 \pmod{\alpha}$), and $U^* = y^3/\psi_3$ ($\equiv -1/(2k) \pmod{\alpha}$) are global algebraic integers in $\frac{|\mu_K|}{2}\mathcal{O}_K$ matching independent canonical $p^4$-adic Deuring lifts (`36/36 = 100%`), whereas $F_x(k)$ is integral **iff** $D \in \{-3, -4\}$.
3. **Full $M_k = F_{y/x}(k)$ & $M_k^* = F_{x/y}(k)$ Spectrum and Eight Exact Closed-Form Height Witnesses**
   - `131,616 / 131,616 = 100.0%` unique Voronoi lifting at **mod $p^2$** through $n = 65,173$ ($\mathrm{RMS}(|M_k|) = 0.527\sqrt{n}\ln n$), with exact closed-form Eisenstein formulas including the global non-unit maximum $M_{2/(1-\omega)} = \frac{(1-\omega)(\delta\alpha^2 - 1)}{4} \sim \frac{\sqrt{3}}{4}n$, $M_3^* = \frac{3(u-1)}{2} \sim \frac{3}{2}\sqrt{n}$, $M_2^* = \frac{n - 4 + 3\gamma u}{4}$, and $M_3 = \frac{n-1}{6} + q\alpha$ ($|q| \in \{0, 1, 2\}$).
4. **Sublinear $n^{2/3 + o(1)}$ Mod-$p^2$ Signed Key Recovery & Bézout $2/3$ Barrier**
   - Separated degree-3 rational addition + balanced rational tree + Kedlaya–Umans multimodular CRT grids over $\mathbb{Z}/p^2\mathbb{Z}$ recover **signed** $k \in \{1, \dots, n-1\}$ blindly from $(p, n, G, R)$ alone (`1,052/1,052 = 100%` through $n = 8,563$; `30%–32%` smaller CRT bit-bounds than $X_k \bmod p^3$), proving that dense bivariate BSGS halts tightly at $n^{2/3 + o(1)}$ (`4(B^2 + n/B)^3 >= 27 n^2`, still above $O(\sqrt{n})$).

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
│   └── TRACK1_CROSS_TRACE_REPORT.md
├── lean/
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── TraceCriterion.lean
│   └── TraceCriterion/
│       └── ClassicalBarrierClosures.lean   # 26 sorry-free, axiom-free theorems
├── src/ecdlp_barriers/
│   ├── __init__.py
│   ├── arithmetic.py       # RCB projective EC mod M, canonical Deuring lifts, Weierstrass theta
│   ├── cross_trace.py      # 9 Heegner curves, exact witnesses, O(n log n) Rader-FFT census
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
  note         = {Software, certified benchmark archive, and Lean 4.36.0 formalization (v1.0.0)}
}
```
