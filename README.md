# RO AI Labs — Mathematics Research Repository

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/lean/lean-toolchain)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](python/pyproject.toml)
[![CI](https://img.shields.io/badge/CI-13%20Lean%20Packages%20%2B%2074%20Python%20Tests-brightgreen.svg)](.github/workflows/ci.yml)

This repository collects **eighteen mathematics research manuscripts** (`00`–`17`), grouped by **mathematical field** under [`preprints/`](preprints/), each in its own self-contained manuscript directory with LaTeX/PDF sources, an isolated **Lean 4.36.0 / Mathlib Lake package**, and deterministic exact-arithmetic verification suites:

- [`preprints/explicit-class-field-theory/`](preprints/explicit-class-field-theory/) — **Papers 07–11, 13–15, 17** (Hilbert's 12th problem, overconvergent $p$-adic cocycles, Gross–Stark / Stark–Heegner units, Coleman/elliptic-gamma reciprocity, higher-rank $\mathrm{SL}_3/\mathrm{SL}_4$ class fields, congruence rigidity)
- [`preprints/automorphic-cohomology/`](preprints/automorphic-cohomology/) — **Papers 02–06, 16** (Sczech Eisenstein cocycles, Bianchi cohomology cup products & BSD/torsion, higher-rank $\mathrm{SL}_3$ cocycles, Iwahori cohomology & unitary Galois towers)
- [`preprints/algebraic-geometry/`](preprints/algebraic-geometry/) — **Paper 00** (mixed conics, genus-two traces and their distributions)
- [`preprints/computational-cryptography/`](preprints/computational-cryptography/) — **Papers 01, 12** (classical ECDLP obstructions and conditional deterministic tensor-contraction reductions)

Across **Papers 00–12**, CI continuously audits `13` isolated Lean 4.36.0 packages (`145` zero-`sorry` proof modules, `8,031` kernel-checked theorem declarations, standard axioms only, zero `native_decide`), together with Palomar / [`comparator`](https://github.com/leanprover/comparator) specifications and deterministic Python verification suites (`49` SHA-256-certified datasets, `74` automated tests, `15` publication vector figures). **Papers 13–17** extend the research program with independent standalone Lean 4.36.0 formalizations, exact characteristic-$0$ / C+OpenMP / CUDA verification suites, and compact cryptographic witness bundles in each directory.

---

## Manuscript Map by Mathematical Field

See [`CONTENTS.md`](CONTENTS.md) for detailed abstracts and theorem summaries for Papers 00–12, and each directory's `README.md` for per-paper proofs, reproducibility steps, and open conjectures.

### Explicit Class Field Theory (`preprints/explicit-class-field-theory/`)

| # | Manuscript | Format & Figures | Isolated Lean 4 Package (`v4.36.0`) | Lake Dependency | Python / Native Verification |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **07** | [**Global Extremality for Gaussian Elliptic Reciprocity and the Modular-Curve Sczech Cocycle Tower**](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/README.md) | [PDF](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/modular_curve_reciprocity_tower.pdf) · [TeX](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/modular_curve_reciprocity_tower.tex) · Fig 9 | [`lean/`](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/lean/lakefile.toml) (`7` modules, `297` public / `3,075` kernel decls) | `paper03` | [`modular_tower.py`](python/src/ecdlp_barriers/modular_tower.py), [`symbolic_tower.py`](python/src/ecdlp_barriers/symbolic_tower.py) |
| **08** | [**Overconvergent $p$-adic Elliptic-Unit Sczech Cocycles, Exact $\mathcal{L}$-Invariants, and Non-Abelian Darmon Stark–Heegner Points**](preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/README.md) | [PDF](preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/overconvergent_sczech_stark_heegner.pdf) · [TeX](preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/overconvergent_sczech_stark_heegner.tex) · Fig 10 | [`lean/`](preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/lean/lakefile.toml) (`2` modules, `36` public / `120` kernel decls) | `paper07` | [`overconvergent_sczech.py`](python/src/ecdlp_barriers/overconvergent_sczech.py), [`audit_paper08.py`](python/scripts/audit_paper08.py) |
| **09** | [**Overconvergent $p$-adic Eisenstein Sczech Cocycles on $X_1(5), X_1(6), X_1(7)$, Nebentypus Splitting, and Explicit Non-Abelian Projected Gross–Stark $p$-Units**](preprints/explicit-class-field-theory/09-overconvergent-eisenstein-gross-stark/README.md) | [PDF](preprints/explicit-class-field-theory/09-overconvergent-eisenstein-gross-stark/overconvergent_sczech_gross_stark.pdf) · [TeX](preprints/explicit-class-field-theory/09-overconvergent-eisenstein-gross-stark/overconvergent_sczech_gross_stark.tex) · Fig 11 | [`lean/`](preprints/explicit-class-field-theory/09-overconvergent-eisenstein-gross-stark/lean/lakefile.toml) (`2` modules, `61` public / `127` kernel decls) | `paper07`, `paper08` | [`overconvergent_eisenstein_gs.py`](python/src/ecdlp_barriers/overconvergent_eisenstein_gs.py), [`audit_paper09.py`](python/scripts/audit_paper09.py) |
| **10** | [**First-Order Weight-$(2+\varepsilon)$ Overconvergent Eisenstein Sczech Cocycles, Bruhat–Tits Measure Comparison, and Unprojected Gross–Stark $p$-Units**](preprints/explicit-class-field-theory/10-weight-deformed-overconvergent-gross-stark/README.md) | [PDF](preprints/explicit-class-field-theory/10-weight-deformed-overconvergent-gross-stark/weight_deformed_overconvergent_gross_stark.pdf) · [TeX](preprints/explicit-class-field-theory/10-weight-deformed-overconvergent-gross-stark/weight_deformed_overconvergent_gross_stark.tex) · Fig 12 | [`lean/`](preprints/explicit-class-field-theory/10-weight-deformed-overconvergent-gross-stark/lean/lakefile.toml) (`2` modules, `65` public / `141` kernel decls) | `paper07`–`paper09` | [`weight_deformed_gross_stark.py`](python/src/ecdlp_barriers/weight_deformed_gross_stark.py), [`audit_paper10.py`](python/scripts/audit_paper10.py) |
| **11** | [**All-Orders Weight-Deformed Overconvergent Sczech Hida Families: Eisenstein Obstruction Vanishing, Greenberg–Stevens $\mathcal{L}$-Invariants, Second-Order Coupling & Ramanujan's $\Delta$**](preprints/explicit-class-field-theory/11-all-orders-weight-deformed-sczech-hida/README.md) | [PDF](preprints/explicit-class-field-theory/11-all-orders-weight-deformed-sczech-hida/all_orders_sczech_hida_families.pdf) · [TeX](preprints/explicit-class-field-theory/11-all-orders-weight-deformed-sczech-hida/all_orders_sczech_hida_families.tex) · Fig 13 | [`lean/`](preprints/explicit-class-field-theory/11-all-orders-weight-deformed-sczech-hida/lean/lakefile.toml) (`2` modules, `38` public / `141` kernel decls) | `paper07`–`paper10` | [`weight_deformed_hida_families.py`](python/src/ecdlp_barriers/weight_deformed_hida_families.py), [`audit_paper11.py`](python/scripts/audit_paper11.py) |
| **13** | [**Computational Construction of Overconvergent $3$-Adic $2$-Cocycles for Congruence Subgroups of $\mathrm{SL}_3(\mathbb{Z})$ and Explicit Quadratic and Cyclic-Quartic Class Fields of Non-Galois Cubic Fields**](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/README.md) | [PDF](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/sl3_overconvergent_cubic_class_fields.pdf) · [TeX](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/sl3_overconvergent_cubic_class_fields.tex) | [`lean/`](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/lean/lakefile.toml) (`4` modules) | `mathlib` *(standalone)* | [`verify_paper13.py`](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/verify_paper13.py), [`verify_spectra.py`](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/verify_spectra.py) |
| **14** | [**Phase-Free Reconstruction, Elliptic Gamma Reciprocity, and Norm-Compatible Units over Noncyclotomic Complex Cubic Fields**](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/README.md) | [PDF](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/complex_cubic_class_fields_coleman.pdf) · [TeX](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/complex_cubic_class_fields_coleman.tex) | [`lean/`](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/lean/lakefile.toml) (`8` modules, `63` explicit theorems) | `mathlib` *(standalone)* | [`verify_paper14.py`](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/src/verify_paper14.py) |
| **15** | [**Higher-Rank Congruence Rigidity, Rigid Divisor Vanishing, and Frobenius-Normalized Toric Periods for Complex Cubic Stark Units**](preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/README.md) | [PDF](preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/higher_rank_rigidity_toric_periods.pdf) · [TeX](preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/higher_rank_rigidity_toric_periods.tex) | [`lean/`](preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/lean/lakefile.toml) (`8` modules, `73` explicit theorems) | `mathlib` *(standalone)* | [`verify_paper15.py`](preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/src/verify_paper15.py) |
| **17** | [**Explicit Cellular Hecke Cohomology on $\mathrm{SL}_4(\mathbb{Z})$, Finite-Precision $3$-Adic Lifts, and Trace-Free Recognition of Quartic CM Units**](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/README.md) | [PDF](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/sl4_overconvergent_quartic_class_fields.pdf) · [TeX](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/sl4_overconvergent_quartic_class_fields.tex) | [`lean/`](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/lean/lakefile.toml) (`5` modules, `76` explicit theorems) | `mathlib` *(standalone)* | [`verify_paper17.py`](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/verify_paper17.py), C+OpenMP, CUDA |

### Automorphic Cohomology (`preprints/automorphic-cohomology/`)

| # | Manuscript | Format & Figures | Isolated Lean 4 Package (`v4.36.0`) | Lake Dependency | Python Verification |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **02** | [**Holomorphic Elliptic-Unit Reciprocity Symbols, Global Extremality, and Modular Rigidity**](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/README.md) | [PDF](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.pdf) · [TeX](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.tex) · Figs 1–4 | [`lean/`](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/lean/lakefile.toml) (`1` module, `61` public / `496` kernel decls) | `mathlib` *(standalone)* | [`verify_paper02.py`](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/verify_paper02.py) *(stdlib-only)*, [`reciprocity.py`](python/src/ecdlp_barriers/reciprocity.py) |
| **03** | [**Universal Elliptic Sczech $1$-Cocycles, Pure-Integer $D = -7$ Reciprocity, and Arithmetic Two-Bridge Links**](preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/README.md) | [PDF](preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.pdf) · [TeX](preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.tex) · Fig 5 | [`lean/`](preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/lean/lakefile.toml) (`1` module, `10` public / `10` kernel decls) | `paper02` | [`universal_sczech.py`](python/src/ecdlp_barriers/universal_sczech.py) |
| **04** | [**Cup Products of Pure-Integer Elliptic Sczech Cocycles into Cuspidal Bianchi Cohomology and Direct Hecke Extraction**](preprints/automorphic-cohomology/04-bianchi-sczech-cup-products-cuspidal/README.md) | [TeX](preprints/automorphic-cohomology/04-bianchi-sczech-cup-products-cuspidal/bianchi_sczech_cup_products_cuspidal.tex) · Fig 6 | [`lean/`](preprints/automorphic-cohomology/04-bianchi-sczech-cup-products-cuspidal/lean/lakefile.toml) (`1` module, `12` public / `16` kernel decls) | `paper03` | [`bianchi_cup_products.py`](python/src/ecdlp_barriers/bianchi_cup_products.py) |
| **05** | [**Pure-Integer Sczech Cup Products in Torsion Bianchi Cohomology, Unliftable Mod-$q$ Eigenclasses, and Root-Number Selection**](preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/README.md) | [TeX](preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/bianchi_sczech_torsion_and_bsd.tex) · Fig 7 | [`lean/`](preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/lean/lakefile.toml) (`2` modules, `16` public / `26` kernel decls + [**Palomar / Comparator**](preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/lean/ComparatorChallenges/Paper5.lean)) | `paper04` | [`bianchi_torsion_and_lvalues.py`](python/src/ecdlp_barriers/bianchi_torsion_and_lvalues.py) |
| **06** | [**Universal Infinitesimal-Flag Elliptic $\mathrm{SL}_3(\mathcal{O}_K)$ $2$-Cocycles, Complex Projective Shintani Telescoping, and Degree-6 $L$-Values**](preprints/automorphic-cohomology/06-higher-rank-elliptic-sczech-cocycles/README.md) | [TeX](preprints/automorphic-cohomology/06-higher-rank-elliptic-sczech-cocycles/higher_rank_elliptic_sczech_cocycles.tex) · Fig 8 | [`lean/`](preprints/automorphic-cohomology/06-higher-rank-elliptic-sczech-cocycles/lean/lakefile.toml) (`1` module, `17` public / `29` kernel decls) | `paper05` | [`higher_rank_sczech.py`](python/src/ecdlp_barriers/higher_rank_sczech.py) |
| **16** | [**A Full Special Unitary Galois Tower Ramified at One Finite Prime via the Iwahori Cohomology of $\mathrm{SL}_3(\mathbb{Z})$**](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/README.md) | [PDF](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/unitary_galois_tower_iwahori_sl3.pdf) · [TeX](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/unitary_galois_tower_iwahori_sl3.tex) | [`lean/`](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/lean/lakefile.toml) (`4` modules, `48` explicit theorems) | `mathlib` *(standalone)* | [`verify_paper16.py`](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/src/verify_paper16.py) |

### Algebraic Geometry (`preprints/algebraic-geometry/`)

| # | Manuscript | Format & Figures | Isolated Lean 4 Package (`v4.36.0`) | Lake Dependency | Python Verification |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **00** | [**From mixed conic sections to genus-two zeta functions**](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/README.md) | [PDF](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/paper.pdf) · [TeX](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/paper.tex) · [HTML](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/visual_explainer/index.html) · [Distributions](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/figures/trace_distributions.pdf) | [`lean/`](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/lean/lakefile.toml) (`119` modules, `3,513` kernel decls) | `mathlib` | [`paper0_conic_sections/`](python/paper0_conic_sections/) (`7,398` models) · [Class means](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/trace_statistics.py) |

### Computational Cryptography (`preprints/computational-cryptography/`)

| # | Manuscript | Format & Figures | Isolated Lean 4 Package (`v4.36.0`) | Lake Dependency | Python Verification |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **01** | [**Structural Obstructions for Selected Classical Approaches to Prime-Field `secp256k1`-Class ECDLP**](preprints/computational-cryptography/01-secp256k1-classical-barriers/README.md) | [PDF](preprints/computational-cryptography/01-secp256k1-classical-barriers/secp256k1_classical_barriers.pdf) · [TeX](preprints/computational-cryptography/01-secp256k1-classical-barriers/secp256k1_classical_barriers.tex) | [`lean/`](preprints/computational-cryptography/01-secp256k1-classical-barriers/lean/lakefile.toml) (`2` modules, `60` public / `144` kernel decls) | `paper00` | [`reproduce.sh`](python/reproduce.sh) & [`test_all.py`](python/tests/test_all.py) |
| **12** | [**Conditional Deterministic Subexponential Elliptic Curve Discrete Logarithms via Restricted-Table Tensor Contraction, Algebraic Twist-Lock Compression, and Model Crossover Thresholds**](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/README.md) | [PDF](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/deterministic_buffer_contracted_ecdlp.pdf) · [TeX](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/deterministic_buffer_contracted_ecdlp.tex) · Fig 1 | [`lean/`](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/lean/lakefile.toml) (`3` modules, `59` public / `193` kernel decls) | `mathlib` *(standalone)* | [`verify_paper12.py`](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/verify_paper12.py) & [`test_paper12.py`](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/test_paper12.py) |

---

## Repository Organization

```text
.
├── preprints/                          # Manuscripts grouped by mathematical field
│   ├── explicit-class-field-theory/    # Papers 07–11, 13–15, 17 (Hilbert 12, p-adic cocycles, Stark/Gross–Stark)
│   ├── automorphic-cohomology/         # Papers 02–06, 16 (Sczech/Bianchi cohomology, BSD, Iwahori towers)
│   ├── algebraic-geometry/             # Paper 00 (mixed conic sections & genus-two trace censuses)
│   └── computational-cryptography/     # Papers 01, 12 (ECDLP barriers & tensor-contraction reductions)
├── python/                             # Installable Python verification package (Papers 00–11)
│   ├── paper0_conic_sections/          # Paper 00 census code & SHA-256 verified JSONs
│   ├── src/ecdlp_barriers/             # Core verification library (18 modules + __init__.py)
│   ├── scripts/                        # Deterministic audits (--dry-run) & figure generators
│   ├── results/                        # 34 SHA-256-certified JSON datasets + SHA256SUMS
│   └── tests/                          # 67 automated pytest suites
├── formalization.yaml                  # Machine-readable formalization catalog (Papers 00–12, v0.4 schema)
├── CONTENTS.md                         # Detailed manuscript catalog for Papers 00–12
├── HISTORY.md                          # Release changelog
├── CITATION.cff                        # Citation metadata
└── .github/workflows/ci.yml            # Automated Python, metadata, and Lean 4 CI
```

> **Shared Mathlib Cache:** Every Lake configuration under `preprints/<field>/<paper>/lean/` points `packagesDir` to the shared root `.lake/packages/` (`../../../../.lake/packages`), so fetching Mathlib once reuses it across all paper packages without duplicating dependencies on disk.  
> **Legacy snapshot:** The pre-restructuring repository layout is permanently preserved at Git tag [`v3.3.0-archive`](https://github.com/ro-ai-labs/math/tree/v3.3.0-archive).

---

## Quickstart

### 1. Verify Per-Paper Lean 4 Formalizations (`v4.36.0`)

Requires [`elan`](https://lean-lang.org/install/). Fetch the shared Mathlib cache once, then build and audit any paper independently (Lake automatically builds upstream cross-paper dependencies on demand):

```bash
# Fetch prebuilt Mathlib oleans once into the shared .lake/packages cache
(cd preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/lean && lake exe cache get)

# Build & audit any paper independently (e.g. Paper 02 or Paper 17)
(cd preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/lean && lake build && lake env lean scripts/Audit.lean)
(cd preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/lean && bash scripts/run_audit.sh)

# Verify Paper 05 Comparator specification & zero-sorry gate across Papers 01-05
(cd preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/lean \
  && lake build ComparatorChallenges.Paper5 \
  && python3 scripts/verify_comparator_spec.py)
```

### 2. Verify Python Checksums, Censuses & Automated Tests

```bash
# Shared verification package (Papers 00–11)
cd python
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"
./reproduce.sh
pytest -v
cd ..

# Standalone paper verifiers (examples)
python3 -I preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/verify_paper02.py --quick
python3 preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/verify_paper12.py --dry-run
pytest -v preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/test_paper12.py
python3 -B preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/verify_paper17.py --check --use-repo-pylibs
```

---

## Verification Scope & Epistemic Boundaries

- **Machine-checked Lean 4 proofs:** Every proof module across all per-paper Lean packages compiles under Lean `v4.36.0` with **zero `sorry`s** and standard axioms (`propext`, `Classical.choice`, `Quot.sound`, zero `native_decide`). Deliberate `sorry`s exist solely in the trusted challenge specification [`ComparatorChallenges/Paper5.lean`](preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/lean/ComparatorChallenges/Paper5.lean).
- **Zero-floating-point algebraic audits & cryptographic certificates:** Cohomology ranks, torsion surjections, exact $p$-adic cocycle lifts, and local class-field recognitions are certified in exact integer/rational/finite-field arithmetic, pinned with SHA-256 manifests and companion verification scripts.
- **Explicit separation of proved theorems vs. open conjectures:** Computational evidence and unproved conjectures (e.g., analytic comparison / non-Galois trace-free algebraicity conjectures in Papers 09, 10, 13, 14, 17, or period/L-value conjectures in Papers 05–06) are explicitly labeled as conjectures rather than theorems.
- **Cryptographic scope:** All live ECDLP checks in Papers 01 & 12 run on synthetic toy curves; Paper 01 isolates model-specific obstructions, and Paper 12's subexponential reduction is explicitly conditional on Hypothesis 6.4 (`STCO`).

---

## Citing & License

Use [`CITATION.cff`](CITATION.cff) to cite the repository as a whole, or the per-paper citation metadata inside each directory under [`preprints/`](preprints/). All code, formalizations, and documentation are released under the [MIT License](LICENSE).
