# RO AI Labs — Mathematics Manuscripts, Lean 4 Formalizations & Computational Audits

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](lean/lean-toolchain)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](python/pyproject.toml)
[![CI](https://img.shields.io/badge/CI-Lean%204%20%2B%20Python%2033%20tests-brightgreen.svg)](.github/workflows/ci.yml)

This repository collects **six research manuscripts**, a unified **Lean 4.36.0 / Mathlib formalization library** (`3,763` kernel-checked theorem declarations across `118` proof modules, zero `sorry`s, standard axioms only), Palomar / [`comparator`](https://github.com/leanprover/comparator) challenge specifications, and a deterministic **Python verification suite** (`42` SHA-256-certified datasets, `33` automated tests, `7` publication vector figures) covering elliptic curves, genus-two trace families, holomorphic elliptic-unit reciprocity, Bianchi Sczech cup products, torsion Bianchi cohomology, hyperbolic link invariants, and structural obstructions for selected classical ECDLP approaches.

---

## Manuscript Map

See [`CONTENTS.md`](CONTENTS.md) for full abstracts, theorem summaries, and per-paper verification links.

| # | Manuscript | Format & Figures | Lean 4 Formalization | Python Verification |
| :-: | :--- | :--- | :--- | :--- |
| **00** | [**Counting mixed conic sections on elliptic curves and traces in a genus-two family**](preprints/00-mixed-conic-sections-genus-two/README.md) | [PDF](preprints/00-mixed-conic-sections-genus-two/paper.pdf) · [TeX](preprints/00-mixed-conic-sections-genus-two/paper.tex) · [HTML](preprints/00-mixed-conic-sections-genus-two/visual_explainer/index.html) | `116` modules (`3,473` kernel theorem decls) in [`TraceCriterion.lean`](lean/TraceCriterion.lean) | [`paper0_conic_sections/`](python/paper0_conic_sections/) (`7,398` models) |
| **01** | [**Structural Obstructions for Selected Classical Approaches to Prime-Field `secp256k1`-Class ECDLP**](preprints/01-secp256k1-classical-barriers/README.md) | [PDF](preprints/01-secp256k1-classical-barriers/secp256k1_classical_barriers.pdf) · [TeX](preprints/01-secp256k1-classical-barriers/secp256k1_classical_barriers.tex) | Supporting lemmas in [`ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean) | [`reproduce.sh`](python/reproduce.sh) & [`test_all.py`](python/tests/test_all.py) |
| **02** | [**Holomorphic Elliptic-Unit Reciprocity Symbols, Modular Rigidity, and Hyperbolic Link Invariants**](preprints/02-holomorphic-elliptic-reciprocity/README.md) | [PDF](preprints/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.pdf) · [TeX](preprints/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.tex) · Figs 1–4 | Waves 1–11 in [`ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean) | [`reciprocity.py`](python/src/ecdlp_barriers/reciprocity.py), [`bianchi_knots.py`](python/src/ecdlp_barriers/bianchi_knots.py) |
| **03** | [**Universal Elliptic Sczech $1$-Cocycles, Pure-Integer $D = -7$ Reciprocity, and Arithmetic Two-Bridge Links**](preprints/03-universal-bianchi-sczech-cocycles/README.md) | [PDF](preprints/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.pdf) · [TeX](preprints/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.tex) · Fig 5 | Wave 12 in [`ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean) | [`universal_sczech.py`](python/src/ecdlp_barriers/universal_sczech.py) |
| **04** | [**Cup Products of Pure-Integer Elliptic Sczech Cocycles into Cuspidal Bianchi Cohomology and Direct Hecke Extraction**](preprints/04-bianchi-sczech-cup-products-cuspidal/README.md) | [TeX](preprints/04-bianchi-sczech-cup-products-cuspidal/bianchi_sczech_cup_products_cuspidal.tex) · Fig 6 | Wave 13 in [`ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean) | [`bianchi_cup_products.py`](python/src/ecdlp_barriers/bianchi_cup_products.py) |
| **05** | [**Pure-Integer Sczech Cup Products in Torsion Bianchi Cohomology, Unliftable Mod-$q$ Eigenclasses, and Root-Number Selection**](preprints/05-bianchi-sczech-torsion-and-bsd/README.md) | [TeX](preprints/05-bianchi-sczech-torsion-and-bsd/bianchi_sczech_torsion_and_bsd.tex) · Fig 7 | **Palomar / Comparator**: [`Paper5.lean`](lean/ComparatorChallenges/Paper5.lean) + [`Paper5Solution.lean`](lean/TraceCriterion/Paper5Solution.lean) (`10` headline theorems) + Wave 14 | [`bianchi_torsion_and_lvalues.py`](python/src/ecdlp_barriers/bianchi_torsion_and_lvalues.py) |

---

## Repository Organization

```text
.
├── preprints/              # Dedicated per-paper folders (TeX, PDFs, figures, BibTeX READMEs)
├── lean/                   # Single canonical Lean v4.36.0 Lake project
│   ├── TraceCriterion/     # 118 zero-sorry proof modules (Paper 0 + Papers 1–5)
│   ├── ComparatorChallenges/ # Palomar / Comparator Mathlib-only specs & JSON configs
│   └── scripts/            # Kernel axiom audits (AuditPaper0, AuditPapers1To5) & spec verifier
├── python/                 # Installable Python verification package (ecdlp-barriers v4.0.0)
│   ├── paper0_conic_sections/ # Paper 0 census code & SHA-256 verified JSONs
│   ├── src/ecdlp_barriers/ # Core library (11 pure-Python modules)
│   ├── scripts/            # Deterministic audits (--dry-run) & figure generators (Figs 1–7)
│   ├── results/            # 28 SHA-256-certified JSON datasets + SHA256SUMS
│   └── tests/              # 33 automated pytest suites
├── formalization.yaml      # Machine-readable formalization catalog (v0.4 schema)
├── CONTENTS.md             # Full manuscript map with abstracts and theorem indices
├── HISTORY.md              # Release changelog (v1.0.0 – v4.0.0)
├── CITATION.cff            # Citation metadata
└── .github/workflows/      # Automated Python, Lean 4, and metadata CI
```

> **Legacy snapshot:** The pre-restructuring repository layout (including exploratory probes, build logs, and the original root Paper 0 manifests) is permanently preserved at Git tag [`v3.3.0-archive`](https://github.com/ro-ai-labs/math/tree/v3.3.0-archive).

---

## Quickstart

### 1. Verify Lean 4 Formalizations (`v4.36.0`)

Requires [`elan`](https://lean-lang.org/install/):

```bash
cd lean
lake exe cache get
lake build TraceCriterion TraceCriterion.ClassicalBarrierClosures TraceCriterion.Paper5Solution ComparatorChallenges.Paper5

# Kernel axiom audits (rejects sorryAx and any nonstandard axiom across all 118 proof modules)
lake env lean scripts/AuditPaper0.lean
lake env lean scripts/AuditPapers1To5.lean

# Statement-equality & zero-sorry verification for ComparatorChallenges/Paper5.json
python3 scripts/verify_comparator_spec.py
```

If [`leanprover/comparator`](https://github.com/leanprover/comparator) is installed, run `lake env comparator ComparatorChallenges/Paper5.json` from `lean/`.

### 2. Verify Python Checksums, Censuses & Automated Tests

```bash
cd python
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"

# Verify all 42 SHA-256 checksums + Paper 0 census + 6 CLI verification suites (~14s)
./reproduce.sh

# Run all 33 automated regression & theorem tests (~90s)
pytest -v
```

---

## Verification Scope & Epistemic Boundaries

To maintain strict transparency across manuscripts, formal proofs, and experiments:

- **Machine-checked Lean 4 proofs:** Every proof module under `lean/TraceCriterion/` compiles under Lean `v4.36.0` with **zero `sorry`s** and depends exclusively on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), audited by `AuditPaper0.lean` (`3,473` declarations across `116` modules) and `AuditPapers1To5.lean` (`290` kernel declarations covering `116 + 10 = 126` public theorems across `ClassicalBarrierClosures.lean` and `Paper5Solution.lean`). Deliberate `sorry`s exist solely in the trusted challenge specification [`lean/ComparatorChallenges/Paper5.lean`](lean/ComparatorChallenges/Paper5.lean).
- **Zero-floating-point algebraic audits:** All cohomology ranks, torsion surjections, mod-$q$ $2$-cycle boundaries, Berkowitz characteristic polynomials, Schreier integrality certificates, and $\mathbb{Q}(i)$ Mordell–Weil multiples are computed in exact integer/rational/finite-field arithmetic and pinned in [`python/results/SHA256SUMS`](python/results/SHA256SUMS) and [`python/paper0_conic_sections/SHA256SUMS`](python/paper0_conic_sections/SHA256SUMS).
- **Numerical checks & conjectures:** High-precision theta checks and IEEE-754 `float64` $K_1$-Bessel central $L$-value evaluations (functional-equation spread $\le 4.6 \times 10^{-12}$) are explicitly labeled as numerical evidence rather than formal interval-arithmetic proofs. Open theoretical explanations (such as the Rankin–Selberg / Ichino period mechanism in Paper 5 and nonlinear Fourier peaks in Paper 2) are isolated as explicit conjectures.
- **Cryptographic scope:** All live ECDLP experiments run exclusively on synthetic toy curves ($E_7: y^2 = x^3 + 7$ and CM curves). Paper 1 establishes model-specific obstructions for selected classical approaches and does **not** prove an unconditional classical lower bound for prime-field ECDLP.

---

## Citing & License

Use [`CITATION.cff`](CITATION.cff) to cite the repository as a whole, or the per-paper BibTeX blocks inside each [`preprints/`](preprints/) folder. All code, formalizations, and documentation are released under the [MIT License](LICENSE).
