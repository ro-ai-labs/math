# RO AI Labs — Mathematics Manuscripts, Per-Paper Lean 4 Formalizations & Computational Audits

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](preprints/00-mixed-conic-sections-genus-two/lean/lean-toolchain)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](python/pyproject.toml)
[![CI](https://img.shields.io/badge/CI-13%20Lean%20Packages%20%2B%2074%20Python%20Tests-brightgreen.svg)](.github/workflows/ci.yml)

This repository collects **thirteen research manuscripts**, each in its own **isolated directory** under [`preprints/`](preprints/) with its own standalone **Lean 4.36.0 / Mathlib Lake package** (`7,998` kernel-checked theorem declarations across `144` proof modules, zero `sorry`s, standard axioms only, zero `native_decide`), organized into three independent dependency roots (`paper00 → paper01` for genus-two / ECDLP barriers, standalone `paper02 → paper03 → {paper04 → paper05 → paper06, paper07 → paper08 → paper09 → paper10 → paper11}` for the pure number-theory Sczech reciprocity program, and standalone `paper12` for conditional deterministic buffer-contracted ECDLP, sharing a single `.lake/packages` Mathlib cache), together with Palomar / [`comparator`](https://github.com/leanprover/comparator) specifications and deterministic **Python verification suites** (`49` SHA-256-certified datasets: `48` in `python/` + `1` standalone in Paper 12; `74` automated tests: `67` in `python/tests/` + `7` standalone in Paper 12; `14` publication vector figures, including Paper 02's zero-dependency standalone verifier [`verify_paper02.py`](preprints/02-holomorphic-elliptic-reciprocity/verify_paper02.py) and Paper 12's standalone suite [`verify_paper12.py`](preprints/12-deterministic-buffer-contracted-ecdlp/verify_paper12.py) / [`test_paper12.py`](preprints/12-deterministic-buffer-contracted-ecdlp/test_paper12.py)).

---

## Manuscript Map & Cross-Paper Lean Dependency Graph

See [`CONTENTS.md`](CONTENTS.md) for full abstracts, theorem summaries, and per-paper verification links.

| # | Manuscript | Format & Figures | Isolated Lean 4 Package (`v4.36.0`) | Lake Dependency | Python Verification |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **00** | [**Counting mixed conic sections on elliptic curves and traces in a genus-two family**](preprints/00-mixed-conic-sections-genus-two/README.md) | [PDF](preprints/00-mixed-conic-sections-genus-two/paper.pdf) · [TeX](preprints/00-mixed-conic-sections-genus-two/paper.tex) · [HTML](preprints/00-mixed-conic-sections-genus-two/visual_explainer/index.html) | [`preprints/00-.../lean/`](preprints/00-mixed-conic-sections-genus-two/lean/lakefile.toml) (`118` modules, `3,480` kernel decls) | `mathlib` | [`paper0_conic_sections/`](python/paper0_conic_sections/) (`7,398` models) |
| **01** | [**Structural Obstructions for Selected Classical Approaches to Prime-Field `secp256k1`-Class ECDLP**](preprints/01-secp256k1-classical-barriers/README.md) | [PDF](preprints/01-secp256k1-classical-barriers/secp256k1_classical_barriers.pdf) · [TeX](preprints/01-secp256k1-classical-barriers/secp256k1_classical_barriers.tex) | [`preprints/01-.../lean/`](preprints/01-secp256k1-classical-barriers/lean/lakefile.toml) (`2` modules, `60` public / `144` kernel decls) | `paper00` (`RelationSoundness`) | [`reproduce.sh`](python/reproduce.sh) & [`test_all.py`](python/tests/test_all.py) |
| **02** | [**Holomorphic Elliptic-Unit Reciprocity Symbols, Global Extremality, and Modular Rigidity**](preprints/02-holomorphic-elliptic-reciprocity/README.md) | [PDF](preprints/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.pdf) · [TeX](preprints/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.tex) · [3 Companions](preprints/02-holomorphic-elliptic-reciprocity/README.md) · Figs 1–4 | [`preprints/02-.../lean/`](preprints/02-holomorphic-elliptic-reciprocity/lean/lakefile.toml) (`1` module, `61` public / `496` kernel decls) | `mathlib` *(standalone)* | [`verify_paper02.py`](preprints/02-holomorphic-elliptic-reciprocity/verify_paper02.py) *(stdlib-only)*, [`reciprocity.py`](python/src/ecdlp_barriers/reciprocity.py) |
| **03** | [**Universal Elliptic Sczech $1$-Cocycles, Pure-Integer $D = -7$ Reciprocity, and Arithmetic Two-Bridge Links**](preprints/03-universal-bianchi-sczech-cocycles/README.md) | [PDF](preprints/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.pdf) · [TeX](preprints/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.tex) · Fig 5 | [`preprints/03-.../lean/`](preprints/03-universal-bianchi-sczech-cocycles/lean/lakefile.toml) (`1` module, `10` public / `10` kernel decls) | `paper02` (`m2mul/inv/comm`) | [`universal_sczech.py`](python/src/ecdlp_barriers/universal_sczech.py) |
| **04** | [**Cup Products of Pure-Integer Elliptic Sczech Cocycles into Cuspidal Bianchi Cohomology and Direct Hecke Extraction**](preprints/04-bianchi-sczech-cup-products-cuspidal/README.md) | [TeX](preprints/04-bianchi-sczech-cup-products-cuspidal/bianchi_sczech_cup_products_cuspidal.tex) · Fig 6 | [`preprints/04-.../lean/`](preprints/04-bianchi-sczech-cup-products-cuspidal/lean/lakefile.toml) (`1` module, `12` public / `16` kernel decls) | `paper03` | [`bianchi_cup_products.py`](python/src/ecdlp_barriers/bianchi_cup_products.py) |
| **05** | [**Pure-Integer Sczech Cup Products in Torsion Bianchi Cohomology, Unliftable Mod-$q$ Eigenclasses, and Root-Number Selection**](preprints/05-bianchi-sczech-torsion-and-bsd/README.md) | [TeX](preprints/05-bianchi-sczech-torsion-and-bsd/bianchi_sczech_torsion_and_bsd.tex) · Fig 7 | [`preprints/05-.../lean/`](preprints/05-bianchi-sczech-torsion-and-bsd/lean/lakefile.toml) (`2` modules, `16` public / `26` kernel decls + [**Palomar / Comparator**](preprints/05-bianchi-sczech-torsion-and-bsd/lean/ComparatorChallenges/Paper5.lean)) | `paper04` | [`bianchi_torsion_and_lvalues.py`](python/src/ecdlp_barriers/bianchi_torsion_and_lvalues.py) |
| **06** | [**Universal Infinitesimal-Flag Elliptic $\mathrm{SL}_3(\mathcal{O}_K)$ $2$-Cocycles, Complex Projective Shintani Telescoping, and Degree-6 $L$-Values**](preprints/06-higher-rank-elliptic-sczech-cocycles/README.md) | [TeX](preprints/06-higher-rank-elliptic-sczech-cocycles/higher_rank_elliptic_sczech_cocycles.tex) · Fig 8 | [`preprints/06-.../lean/`](preprints/06-higher-rank-elliptic-sczech-cocycles/lean/lakefile.toml) (`1` module, `17` public / `29` kernel decls) | `paper05` | [`higher_rank_sczech.py`](python/src/ecdlp_barriers/higher_rank_sczech.py) |
| **07** | [**Global Extremality for Gaussian Elliptic Reciprocity and the Modular-Curve Sczech Cocycle Tower**](preprints/07-modular-curve-reciprocity-tower/README.md) | [PDF](preprints/07-modular-curve-reciprocity-tower/modular_curve_reciprocity_tower.pdf) · [TeX](preprints/07-modular-curve-reciprocity-tower/modular_curve_reciprocity_tower.tex) · Fig 9 | [`preprints/07-.../lean/`](preprints/07-modular-curve-reciprocity-tower/lean/lakefile.toml) (`7` modules, `297` public / `3,075` kernel decls, zero `native_decide`) | `paper03` (`UniversalSczech`) | [`modular_tower.py`](python/src/ecdlp_barriers/modular_tower.py), [`symbolic_tower.py`](python/src/ecdlp_barriers/symbolic_tower.py) |
| **08** | [**Overconvergent $p$-adic Elliptic-Unit Sczech Cocycles, Exact $\mathcal{L}$-Invariants, and Non-Abelian Darmon Stark–Heegner Points**](preprints/08-overconvergent-sczech-stark-heegner/README.md) | [PDF](preprints/08-overconvergent-sczech-stark-heegner/overconvergent_sczech_stark_heegner.pdf) · [TeX](preprints/08-overconvergent-sczech-stark-heegner/overconvergent_sczech_stark_heegner.tex) · Fig 10 | [`preprints/08-.../lean/`](preprints/08-overconvergent-sczech-stark-heegner/lean/lakefile.toml) (`2` modules, `36` public / `120` kernel decls, zero `native_decide`) | `paper07` (`ModularCurveTower`) | [`overconvergent_sczech.py`](python/src/ecdlp_barriers/overconvergent_sczech.py), [`audit_paper08.py`](python/scripts/audit_paper08.py) |
| **09** | [**Overconvergent $p$-adic Eisenstein Sczech Cocycles on $X_1(5), X_1(6), X_1(7)$, Nebentypus Splitting, and Explicit Non-Abelian Projected Gross–Stark $p$-Units**](preprints/09-overconvergent-eisenstein-gross-stark/README.md) | [PDF](preprints/09-overconvergent-eisenstein-gross-stark/overconvergent_sczech_gross_stark.pdf) · [TeX](preprints/09-overconvergent-eisenstein-gross-stark/overconvergent_sczech_gross_stark.tex) · Fig 11 | [`preprints/09-.../lean/`](preprints/09-overconvergent-eisenstein-gross-stark/lean/lakefile.toml) (`2` modules, `61` public / `127` kernel decls, zero `native_decide`) | `paper07`, `paper08` | [`overconvergent_eisenstein_gs.py`](python/src/ecdlp_barriers/overconvergent_eisenstein_gs.py), [`audit_paper09.py`](python/scripts/audit_paper09.py) |
| **10** | [**First-Order Weight-$(2+\varepsilon)$ Overconvergent Eisenstein Sczech Cocycles, Bruhat–Tits Measure Comparison, and Unprojected Gross–Stark $p$-Units**](preprints/10-weight-deformed-overconvergent-gross-stark/README.md) | [PDF](preprints/10-weight-deformed-overconvergent-gross-stark/weight_deformed_overconvergent_gross_stark.pdf) · [TeX](preprints/10-weight-deformed-overconvergent-gross-stark/weight_deformed_overconvergent_gross_stark.tex) · Fig 12 | [`preprints/10-.../lean/`](preprints/10-weight-deformed-overconvergent-gross-stark/lean/lakefile.toml) (`2` modules, `65` public / `141` kernel decls, zero `native_decide`) | `paper07`, `paper08`, `paper09` | [`weight_deformed_gross_stark.py`](python/src/ecdlp_barriers/weight_deformed_gross_stark.py), [`audit_paper10.py`](python/scripts/audit_paper10.py) |
| **11** | [**All-Orders Weight-Deformed Overconvergent Sczech Hida Families: Eisenstein Obstruction Vanishing, Greenberg–Stevens $\mathcal{L}$-Invariants, Second-Order Coupling & Ramanujan's $\Delta$**](preprints/11-all-orders-weight-deformed-sczech-hida/README.md) | [PDF](preprints/11-all-orders-weight-deformed-sczech-hida/all_orders_sczech_hida_families.pdf) · [TeX](preprints/11-all-orders-weight-deformed-sczech-hida/all_orders_sczech_hida_families.tex) · Fig 13 | [`preprints/11-.../lean/`](preprints/11-all-orders-weight-deformed-sczech-hida/lean/lakefile.toml) (`2` modules, `38` public / `141` kernel decls, zero `native_decide`) | `paper07`–`paper10` | [`weight_deformed_hida_families.py`](python/src/ecdlp_barriers/weight_deformed_hida_families.py), [`audit_paper11.py`](python/scripts/audit_paper11.py) |
| **12** | [**Conditional Deterministic Subexponential Elliptic Curve Discrete Logarithms via Restricted-Table Tensor Contraction, Algebraic Twist-Lock Compression, and Model Crossover Thresholds**](preprints/12-deterministic-buffer-contracted-ecdlp/README.md) | [PDF](preprints/12-deterministic-buffer-contracted-ecdlp/deterministic_buffer_contracted_ecdlp.pdf) · [TeX](preprints/12-deterministic-buffer-contracted-ecdlp/deterministic_buffer_contracted_ecdlp.tex) · Fig 1 | [`preprints/12-.../lean/`](preprints/12-deterministic-buffer-contracted-ecdlp/lean/lakefile.toml) (`3` modules, `59` public / `193` kernel decls, zero `native_decide`) | `mathlib` *(standalone)* | [`verify_paper12.py`](preprints/12-deterministic-buffer-contracted-ecdlp/verify_paper12.py) & [`test_paper12.py`](preprints/12-deterministic-buffer-contracted-ecdlp/test_paper12.py) *(standalone)* |

---

## Repository Organization

```text
.
├── preprints/                          # Thirteen isolated per-paper folders (TeX, PDF, figures, README & isolated Lean 4 package)
│   ├── 00-mixed-conic-sections-genus-two/
│   │   ├── paper.{tex,pdf}, visual_explainer/
│   │   └── lean/                       # Lake package `paper00` (lib `TraceCriterion`, 118 modules, Audit.lean)
│   ├── 01-secp256k1-classical-barriers/
│   │   ├── secp256k1_classical_barriers.{tex,pdf}
│   │   └── lean/                       # Lake package `paper01` (lib `Paper1`, requires `paper00`)
│   ├── 02-holomorphic-elliptic-reciprocity/
│   │   ├── holomorphic_elliptic_reciprocity.{tex,pdf}, verify_paper02.py, companions/, archive/, figures/
│   │   └── lean/                       # Standalone Lake package `paper02` (lib `Paper2`, requires only `mathlib`)
│   ├── 03-universal-bianchi-sczech-cocycles/
│   │   ├── universal_bianchi_sczech_cocycles.{tex,pdf}, figures/
│   │   └── lean/                       # Lake package `paper03` (lib `Paper3`, requires `paper02`)
│   ├── 04-bianchi-sczech-cup-products-cuspidal/
│   │   ├── bianchi_sczech_cup_products_cuspidal.tex, figures/
│   │   └── lean/                       # Lake package `paper04` (lib `Paper4`, requires `paper03`)
│   ├── 05-bianchi-sczech-torsion-and-bsd/
│   │   ├── bianchi_sczech_torsion_and_bsd.tex, figures/
│   │   └── lean/                       # Lake package `paper05` (lib `Paper5` + `ComparatorChallenges`, requires `paper04`)
│   ├── 06-higher-rank-elliptic-sczech-cocycles/
│   │   ├── higher_rank_elliptic_sczech_cocycles.tex, figures/
│   │   └── lean/                       # Lake package `paper06` (lib `Paper6`, requires `paper05`)
│   ├── 07-modular-curve-reciprocity-tower/
│   │   ├── modular_curve_reciprocity_tower.{tex,pdf}, figures/
│   │   └── lean/                       # Lake package `paper07` (lib `Paper7`, 7 pure-kernel modules, requires `paper03`)
│   ├── 08-overconvergent-sczech-stark-heegner/
│   │   ├── overconvergent_sczech_stark_heegner.{tex,pdf}, figures/
│   │   └── lean/                       # Lake package `paper08` (lib `Paper8`, 2 pure-kernel modules, requires `paper07`)
│   ├── 09-overconvergent-eisenstein-gross-stark/
│   │   ├── overconvergent_sczech_gross_stark.{tex,pdf}, figures/
│   │   └── lean/                       # Lake package `paper09` (lib `Paper9`, 2 pure-kernel modules, requires `paper07`, `paper08`)
│   ├── 10-weight-deformed-overconvergent-gross-stark/
│   │   ├── weight_deformed_overconvergent_gross_stark.{tex,pdf}, figures/
│   │   └── lean/                       # Lake package `paper10` (lib `Paper10`, 2 pure-kernel modules, requires `paper07`–`paper09`)
│   ├── 11-all-orders-weight-deformed-sczech-hida/
│   │   ├── all_orders_sczech_hida_families.{tex,pdf}, figures/
│   │   └── lean/                       # Lake package `paper11` (lib `Paper11`, 2 pure-kernel modules, requires `paper07`–`paper10`)
│   └── 12-deterministic-buffer-contracted-ecdlp/
│       ├── deterministic_buffer_contracted_ecdlp.{tex,pdf}, verify_paper12.py, test_paper12.py, results/, figures/
│       └── lean/                       # Standalone Lake package `paper12` (lib `Paper12`, 3 pure-kernel modules, requires only `mathlib`)
├── python/                             # Installable Python verification package (ecdlp-barriers)
│   ├── paper0_conic_sections/          # Paper 0 census code & SHA-256 verified JSONs
│   ├── src/ecdlp_barriers/             # Core library (18 modules + __init__.py)
│   ├── scripts/                        # Deterministic audits (--dry-run) & figure generators (Figs 1–13)
│   ├── results/                        # 34 SHA-256-certified JSON datasets + SHA256SUMS
│   └── tests/                          # 67 automated pytest suites
├── formalization.yaml                  # Machine-readable formalization catalog (v0.4 schema)
├── CONTENTS.md                         # Full manuscript map with abstracts and theorem indices
├── HISTORY.md                          # Release changelog (v1.0.0 – v4.10.2)
├── CITATION.cff                        # Citation metadata
└── .github/workflows/ci.yml            # Automated Python, metadata, and 13-package Lean 4 CI
```

> **Shared Mathlib Cache:** Every per-paper `lakefile.toml` sets `packagesDir = "../../../.lake/packages"`, so fetching Mathlib once populates the gitignored root `.lake/packages/` directory and all thirteen isolated paper packages reuse it without duplicating Mathlib on disk.  
> **Legacy snapshot:** The pre-restructuring repository layout is permanently preserved at Git tag [`v3.3.0-archive`](https://github.com/ro-ai-labs/math/tree/v3.3.0-archive).

---

## Quickstart

### 1. Verify Per-Paper Lean 4 Formalizations (`v4.36.0`)

Requires [`elan`](https://lean-lang.org/install/). Fetch the shared Mathlib cache once, then build and audit any paper independently (Lake automatically builds upstream cross-paper dependencies on demand):

```bash
# Fetch prebuilt Mathlib oleans once into the shared .lake/packages cache
(cd preprints/00-mixed-conic-sections-genus-two/lean && lake exe cache get)

# Example: build & audit Paper 02 standalone (depends ONLY on Mathlib, zero cross-paper deps)
(cd preprints/02-holomorphic-elliptic-reciprocity/lean && lake build && lake env lean scripts/Audit.lean)

# Example: build & audit Paper 03 (automatically resolves standalone Paper 02)
(cd preprints/03-universal-bianchi-sczech-cocycles/lean && lake build && lake env lean scripts/Audit.lean)

# Build & kernel-audit ALL thirteen isolated paper packages
(cd preprints/00-mixed-conic-sections-genus-two/lean \
  && lake build TraceCriterion TraceCriterion.NonsquareMarkedQuotient TraceCriterion.RotationPairAgreement \
  && lake env lean scripts/Audit.lean)
for d in \
  01-secp256k1-classical-barriers \
  02-holomorphic-elliptic-reciprocity \
  03-universal-bianchi-sczech-cocycles \
  04-bianchi-sczech-cup-products-cuspidal \
  05-bianchi-sczech-torsion-and-bsd \
  06-higher-rank-elliptic-sczech-cocycles \
  07-modular-curve-reciprocity-tower \
  08-overconvergent-sczech-stark-heegner \
  09-overconvergent-eisenstein-gross-stark \
  10-weight-deformed-overconvergent-gross-stark \
  11-all-orders-weight-deformed-sczech-hida \
  12-deterministic-buffer-contracted-ecdlp; do
  (cd "preprints/$d/lean" && lake build && lake env lean scripts/Audit.lean)
done

# Verify Paper 05 Comparator specification & zero-sorry gate across Papers 01-05
(cd preprints/05-bianchi-sczech-torsion-and-bsd/lean \
  && lake build ComparatorChallenges.Paper5 \
  && python3 scripts/verify_comparator_spec.py)
```

If [`leanprover/comparator`](https://github.com/leanprover/comparator) is installed, run `lake env comparator ComparatorChallenges/Paper5.json` from [`preprints/05-bianchi-sczech-torsion-and-bsd/lean/`](preprints/05-bianchi-sczech-torsion-and-bsd/lean/).

### 2. Verify Python Checksums, Censuses & Automated Tests

```bash
cd python
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"

# Verify all 48 shared SHA-256 checksums + Paper 0 census + 6 CLI suites + Papers 07–11 live audits (~360s)
./reproduce.sh

# Run all 67 shared automated regression & theorem tests (~220s)
pytest -v

# Verify standalone Paper 12 deterministic audit (SHA-256 manifest) & 7 standalone tests
cd ..
python3 preprints/12-deterministic-buffer-contracted-ecdlp/verify_paper12.py --dry-run
pytest -v preprints/12-deterministic-buffer-contracted-ecdlp/test_paper12.py
```

---

## Verification Scope & Epistemic Boundaries

To maintain strict transparency across manuscripts, formal proofs, and experiments:

- **Machine-checked Lean 4 proofs:** Every proof module across all thirteen isolated `preprints/XX-.../lean/` packages compiles under Lean `v4.36.0` with **zero `sorry`s** and depends exclusively on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, zero `native_decide`), audited by each paper's `scripts/Audit.lean` (`7,998` kernel theorem declarations across `144` proof modules). Deliberate `sorry`s exist solely in the trusted challenge specification [`preprints/05-bianchi-sczech-torsion-and-bsd/lean/ComparatorChallenges/Paper5.lean`](preprints/05-bianchi-sczech-torsion-and-bsd/lean/ComparatorChallenges/Paper5.lean). In Paper 02, Lean certifies all supporting algebraic identities, universal Weierstrass and $3$-torsion formulas, real-algebraic inequalities, the $D = -11$, $k = 2$ non-extremality witness, $E_1$ four-torsion cancellation, Steps 2–3 of Theorem 4.5 conditional on the classical Dedekind axioms and Step 1 elliptic symbol laws (totalizing $s(u, 0) := 0$ and $\mathcal{I}_3(a, c) := 0$ outside the sign-invariant admissible domain), and the unified $(a,b)$ involution-dual shift factorizations, Euclidean determinant-telescoping bound, hyperbolic quadratic-form lower bound, and Stage-2 inverse-theorem bootstrap & sharpness inequalities for Theorems 3.14–3.15 (`61` public / `496` kernel declarations), while complex-analytic, residue, modular, and Eisenstein induction arguments are proved on paper and base-case censuses are certified in exact-integer `verify_paper02.py`. In Paper 07, Lean certifies all cocycle, Voronoi, extremality, Manin-symbol, Schreier, minimal cusp widths, Atkin–Lehner divisibilities & conjugations, Hecke double-coset, and Birch–Stevens theorems from embedded exact generator tables, while deriving all `1,848` modular-curve generator entries in exact characteristic-$0$ function fields (zero modular interpolation) and independently deriving all Gaussian $E_{-4}$ lookup tables over $\mathbb{Q}(i)$ are verified by `symbolic_tower.py`. In Paper 08, Lean certifies the $\Gamma_0(22) \to \Gamma_0(11)$ corestriction descent, Farey/Atkin–Lehner/Pollack–Stevens identities, and supporting polynomial, resultant, monic-cubic substitution, reduced-$\beta_0$, finite-field order, and universal two-prime order-incompatibility certificates (`120` kernel declarations), while Kulkarni hyperbolic-area generation, Galois/class-field unramifiedness, and Hensel/good-reduction deductions are proved on paper and Pollack–Stevens $p$-adic lifts, $\mathcal{L}$-invariants, $17$ algebraic recognitions, and narrow-class orbits are certified deterministically in `overconvergent_sczech.py`. In Paper 09, Lean certifies the abstract right $1$-cocycle $U_p$/order-$2$ elliptic and twisted-$U_5$ theorems, universal $(V_2 - 2)$ and traceless $W_p$ algebra, Kulkarni Farey certificates for $\Gamma_0(6)$ and $\Gamma_0(10)$, universal $c_1 = 56\,\Phi_{E_{14a1}}^-$ and $\chi_5$ left-twisted cocycle laws, full-coordinate Schreier tables verified against kernel-computed `drHom`, Gauss's lemma infinite order, abstract Kummer–Dihedral $C_8/D_{16}$ relations, $D = 377$ orthogonal-leg equality, domain-guarded Rabin mod-$q$ witnesses, and supporting polynomial/`H4Vec`/quintic-splitting identities (`61` explicit / `127` kernel declarations), while Rabin soundness, Galois/local-ramification proofs, and Kronecker-theorem algebraic Gross–Stark identification are proved on paper (building on exact Sturm bounds and `96/96` class-indexed arithmetic Frobenius witnesses in `overconvergent_eisenstein_gs.py`) and the analytic integral comparison is stated explicitly as Conjecture 4.3 (certified to $3^{36}, 5^{28}, 7^{22}$). In Paper 10, Lean certifies the abstract coboundary $U_p$-identity, zero-moment and critical-slope contraction, $U_p$-fixed uniqueness mod $\mathrm{Fil}^M$, arbitrary-depth $q = p^n$ Bruhat–Tits intertwining, abstract modular-symbol basepoint-$\infty$ $U_p$-fixedness, Chart-2 coboundary shift, and $\epsilon$-odd vanishing, weight-$(2+\varepsilon)$ deformed right actions, componentwise $U_p$/elliptic preservation, and order-$2$ elliptic seed lifting, universal Möbius/chart/additive-cancellation/Teichmüller identities, end-to-end derivation of $U_p, W_p$ from $70$ $\mathrm{SL}_2(\mathbb{Z})$ relations up to $\pm I_2$ and exact spectral equivalence $\ker(U_p - I) = \ker(W_p + I)$, seed-independence of $(pI - U_p)b$, mod-$p$ divisibility of $v + W_p v$, $\mathbb{Q}$-irreducibility and infinite order of all $8$ non-torsion odd-genus $p$-units, $D = 777$ radical identities, $u^2 = (u/\bar{u})(u\bar{u})$, and $D = 905$ complementary $D_{16}$ palindromic/splitting/square-class/sign-change/Rabin witnesses (`65` explicit / `141` kernel declarations), while $\mathcal{A}(\mathbb{Z}_p)$ realization, dual-chart ball masses, the $\mathcal{C}$-partial modular-symbol bridge, logarithmic filtration shift $\mathrm{Fil}^K \to \mathrm{Fil}^{K - \lfloor\log_p K\rfloor}$ & $\Sigma_0(p)$-stable $\mathcal{F}^{K,M}$, Shapiro/transfer $\Gamma_0(2)$ descent (Proposition 3.8), and Galois/IVT completions ($H_{777}^+, H_{905}^+$) are proved on paper; external $\mathcal{C}$-partial symbol normalization (Corollary 2.3), all-orders $\mathrm{obs}(\kappa_p) = 0$ (Conjecture 3.5), and global unprojected norm realization (Conjecture 4.1) are isolated as explicit conjectures; and $5{,}774$ dual-chart Bruhat–Tits balls, exact `(K, M)` mixed-quotient lifts, all $8$ signed genus units, $D = 905$ complementary matching, exact Artin certification (`96/96`, `640/640`), and denominator-compensated prime-to-$p$-torsion `96/96` comparisons are certified in `weight_deformed_gross_stark.py`. In Paper 11, Lean certifies elementary Legendre valuation inequalities and divided-power subadditivity $w_p(i+j) \le w_p(i) + w_p(j)$, finite Boolean certification of all six staircase schedules, matrix automorphy composition, abstract order-$R$ jet right action and doubled order-$2$ elliptic recursion, integer moment contractions $V(\mathrm{Fil}^k) \subseteq \mathrm{Fil}^{k+1}$ and $V^2(\nu)_j \in p\mathbb{Z}$, $H^0(\langle T\rangle, \mathbb{N}\to R) = 0$, $U_p$-kernel moment divisibility, end-to-end derivation of $U_{11}, T_2, T_3, \epsilon$ on $\Gamma_0(11)$ and $U_2$ on $\Gamma_0(6,10,14)$ from $\mathrm{SL}_2(\mathbb{Z})$ double cosets, matrix spectral polynomials and explicit eigenvector equations, abstract two- and three-way orthogonal idempotent splittings, universal algebraic cancellation of the deformation source $B$ in the second-order coupling law together with a `ZMod 343` compatibility witness, universal $\mathbb{Q}$-algebraic Eichler–Shimura and Zagier-$T_2$ identities for both Manin–Zagier period polynomials $r_\Delta^\pm(X)$ (including $(T_2 + 24)(X^{10} - 1) = 3\cdot 691(X^{10} - 1)$), and classical specialization integer congruences (`38` explicit / `141` kernel declarations enforced by `Audit.lean`), while $\Sigma_0(p)$-stability of $\mathrm{Fil}_\alpha^N$ and staircase quotients $\mathcal{F}^{\underline{K}}$, exactness of $e_{\mathrm{ord}}\mathcal{Z}^1 \xrightarrow{\sim} e_{\mathrm{ord}} H^1$, Mittag–Leffler freeness over $\mathcal{A}_p \subset \mathcal{R} = \mathbb{Z}_p\langle\varepsilon\rangle$, admissibly seeded lifting & cusp-$\infty$ vanishing, Hensel splitting & Weierstrass interpolation proving Paper 10 Conjecture 3.5 unconditionally, local Greenberg–Stevens branch comparison, simultaneous eigenform proof for $f_{2,14}^-$ via Sturm's bound, and $\Gamma_0(11)\to\mathrm{SL}_2(\mathbb{Z})$ corestriction trace $11 - 11^{11}/\alpha_{11}(\Delta)^2 \in 11\mathbb{Z}_{11}^\times$ are proved on paper, and all four all-orders Eisenstein lifts, the $p = 7$ coupling law mod $7^{16}$, parity-exact $\mathcal{A}_p$-integral cuspidal lifts ($E_{14a1}$ mod $7^{11}$, $E_{11a1}$ mod $11^{13}$, matching Dummit–Hablicsek–Harron–Jain–Pollack–Ross 2016 mod $11^5$), all four classical specializations, and corestriction mod $11^8$ recovering $r_\Delta^\pm(X)$ with zero opposite-parity leak are certified deterministically in `weight_deformed_hida_families.py`. In Paper 12, Lean certifies the universal $S_3$ twist-lock identity over any field of characteristic $\neq 2$, the $\mu_6$ factor-base volume boost, the exact $m$-step affine-interval energy contraction and covering threshold, the $2m$-tuple zero-kernel extension theorem (over $2$-torsion-free abelian groups, $\mathbb{F}_n$, and $\mathbb{R}$) and $4m$-tuple single-base corollary, the local-ring unit theorem in $\mathbb{F}_n[X]/(X^n - 1)$, base-$B$ mod-$3$ leftmost binary search recovery and balanced left-query multiplicity $\in \{0, 1\}$, the Open-Terminal Rank Obstruction ($\operatorname{rank} = n$), the exact $q$-adic shifted Cauchy SNF valuation identities $v_q(d_r) = 2r + 2v_q(r!)$ and $(q-1)v_q(d_r) + 2s_q(r) = 2qr$, and the model-specific crossover threshold inequalities (`59` public / `60` explicit proof declarations, `6` defs, `193` kernel declarations enforced by `Audit.lean`), while the witness-counting bipartite Linnik-NTT + complete RCB circuit construction (Lemma 5.2, Theorem 5.3) and conditional deterministic $2^{O(b/(\log b)^{1/4})}$ reduction (Theorem 6.6, Corollary 6.7) are proved on paper explicitly conditional on Hypothesis 6.4 (`STCO`, which is not established by any cited theorem for the full input class) and supported by `verify_paper12.py` (mandatory `RuntimeError` checks active even under `python3 -O`) and `test_paper12.py`.
- **Zero-floating-point algebraic audits:** All cohomology ranks, torsion surjections, mod-$q$ $2$-cycle boundaries, Berkowitz characteristic polynomials, Schreier integrality certificates, and $\mathbb{Q}(i)$ Mordell–Weil multiples are computed in exact integer/rational/finite-field arithmetic and pinned in [`python/results/SHA256SUMS`](python/results/SHA256SUMS), [`python/paper0_conic_sections/SHA256SUMS`](python/paper0_conic_sections/SHA256SUMS), and [`preprints/12-deterministic-buffer-contracted-ecdlp/results/SHA256SUMS`](preprints/12-deterministic-buffer-contracted-ecdlp/results/SHA256SUMS).
- **Numerical checks & conjectures:** High-precision theta checks and IEEE-754 `float64` $K_1$-Bessel central $L$-value evaluations (functional-equation spread $\le 4.6 \times 10^{-12}$) are explicitly labeled as numerical evidence rather than formal interval-arithmetic proofs. Open theoretical explanations (such as the Rankin–Selberg / Ichino period mechanism in Paper 5 and nonlinear Fourier peaks in Paper 2) are isolated as explicit conjectures.
- **Cryptographic scope:** All live ECDLP experiments run exclusively on synthetic toy curves ($E_7: y^2 = x^3 + 7$ and CM curves). Paper 1 establishes model-specific obstructions for selected classical approaches and does **not** prove an unconditional classical lower bound for prime-field ECDLP; Paper 12's subexponential deterministic ECDLP theorem is strictly conditional on Hypothesis 6.4 (`STCO`) and shows no demonstrated practical improvement over Pollard's $\rho$ at $256$ bits under its illustrative word-layer gate models.

---

## Citing & License

Use [`CITATION.cff`](CITATION.cff) to cite the repository as a whole, or the per-paper BibTeX blocks inside each [`preprints/`](preprints/) folder. All code, formalizations, and documentation are released under the [MIT License](LICENSE).
