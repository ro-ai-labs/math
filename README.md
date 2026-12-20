# RO AI Labs — Mathematics Research Repository

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/lean/lean-toolchain)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](python/pyproject.toml)
[![CI](https://github.com/ro-ai-labs/math/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ro-ai-labs/math/actions/workflows/ci.yml)

<!-- begin manuscript inventory -->
**21 numbered papers** · **80 companion manuscripts**

Companions by paper — [02 (3)](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/companions/) · [07 (1)](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/companions/) · [11 (1)](preprints/explicit-class-field-theory/11-all-orders-weight-deformed-sczech-hida/companions/) · [14 (67)](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/) · [16 (1)](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/companions/) · [19 (7)](preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/companions/)
<!-- end manuscript inventory -->

Browse the [manuscripts by field](#manuscripts-by-field) or [run a verification](#quickstart). Each paper has a guide, LaTeX source and a Lean package. The guides distinguish the results proved in the manuscripts, the parts formalized in Lean, and the calculations readers can reproduce.

## Research highlights

**Elliptic gamma values and Hilbert’s twelfth problem.** Five [Paper 14](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/README.md) companions give proposed proofs of the Bergeron–Charollois–García unit and reciprocity conjecture for 20 distinct finite moduli over two complex cubic fields.

| Field discriminant | Norm of finite modulus | Result in the research draft |
| --- | --- | --- |
| [−31](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/cubic_gamma_value.pdf) | 11 | A gamma quotient generates the quadratic ray field over the cubic base. |
| [−23](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/sextic_gamma_units.pdf) | 19 and 133 | Three gamma quotients generate a cyclic sextic ray field and form a basis of its relative norm-one units modulo sign. The draft identifies Stark units for both moduli. |
| [−23](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_three_units.pdf) | 109 and 2,071 | The draft recovers 36 individual ratios from traces. The smoothed values generate ray fields of degrees 4 and 72 over the cubic base. |
| [−23](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_four_units.pdf) | 35, 95, 259, 665, 703, 1,295, 3,515, 4,921 and 24,605 | At the largest modulus each smoothed value generates a field of degree 432 over the cubic base. Including norms 19 and 133, [the eleven levels](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_four_units.pdf#page=18) give 216 independent units. Two auxiliary primes suffice to generate the smoothed subgroup. |
| [−23](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_five_units.pdf) | 61, 271, 1,159, 5,149, 16,531 and 314,089 | The largest ray field has degree 6,480 over the cubic base. At all six levels, the conjugates of every nonzero power of each smoothed value give a basis over every intermediate field. [Three factors from three levels](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_five_units.pdf#page=28) give a product whose conjugates have multiplicative rank 3,240. Its norms and quadratic traces yield generators for [all 756 intermediate fields](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_five_units.pdf#page=29), including both endpoints. |

A [cyclic trace formula](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/cyclic_gamma_traces.pdf) gives sums of products at growing moduli in a fixed sextic field. At period five, the [original triples](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_three_units.pdf#page=17) give at most 60 equations for 3,306 unknowns.

The [higher-rank trace draft](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/higher_gamma_traces.pdf) uses pairs of six-element sets to isolate individual values at periods four and five. It gives a proposed proof of **algebraicity** for all allowed auxiliary primes across [17 finite moduli and 7,666 narrow ray classes](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/higher_gamma_traces.pdf#page=12) over the field of discriminant −23. The period-four and period-five companions now propose proofs of the unit property and Artin action in the predicted ray fields at all 17 moduli.

The [period-six draft](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_six_algebraicity.pdf) proposes a proof of **algebraicity at eight further moduli covering 72,678 ray classes**. An [interpolation criterion over any odd prime field](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_six_algebraicity.pdf#page=2) reduces this example to 1,931 systems of at most 18 variables. [Orbit counts at every period](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_six_algebraicity.pdf#page=13) show why this approach eventually requires larger tests. The predicted ray fields, integrality and Artin action at these eight moduli remain open in the draft.

For any complex cubic base, [Section 10 of the period-five draft](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_five_units.pdf#page=21) shows that the logarithm matrix approaches full odd rank along growing unit periods. [Section 11](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_five_units.pdf#page=26) recovers every odd direction at once by combining values from several levels. The logarithm formulas do not assume algebraicity. The general field generators and index formulas require unit reciprocity. These drafts await external review and are outside the Lean formalizations. Hilbert’s twelfth problem remains open in general.

- [Paper 07’s note on two rank-two twists](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/companions/two_rank_twists.pdf) gives independent proofs of the analytic and rational ranks, bases modulo torsion and vanishing of the 2-primary Tate–Shafarevich groups. The [refined BSD calculation](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/companions/two_rank_twists.pdf#page=7) encloses both quotients within $10^{-22}$ of one. Exact equality remains open in the note.

- [Paper 00](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/README.md) connects mixed conics to genus-two zeta functions. The [trace distributions](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/figures/trace_distributions.pdf) compare variation within a field and across split primes.
- [Papers 17](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/README.md) and [18](preprints/explicit-class-field-theory/18-sl4-finite-certification-overconvergent-lifts/README.md) study quartic class fields and the finite certification of overconvergent Hecke lifts.
- [Paper 19](preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/README.md) studies primitive Eisenstein periods. Its [companions](preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/companions/README.md) compare integral lattices, denominators and distribution lifts.
- [Paper 20](preprints/explicit-class-field-theory/20-sharp-gaussian-extremality-maximizer-classification/README.md) classifies maximizers for Gaussian elliptic reciprocity symbols and establishes the sharp asymptotic $4/5$ gap. The guide details the scope of the Lean proof and the finite census.

## Manuscripts by field

The titles link to each paper’s guide. [CONTENTS.md](CONTENTS.md) and [formalization.yaml](formalization.yaml) give additional summaries for Papers 00–12. For later results, consult the linked guides and companion manuscripts.

### Explicit Class Field Theory (`preprints/explicit-class-field-theory/`)

| # | Manuscript and guide | Files | Lean package | Lake dependency | Selected checks |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **07** | [**Global Extremality for Gaussian Elliptic Reciprocity and the Modular-Curve Sczech Cocycle Tower**](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/README.md) | [PDF](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/modular_curve_reciprocity_tower.pdf) · [TeX](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/modular_curve_reciprocity_tower.tex) · Fig 9 | [Lean](preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/lean/lakefile.toml) | `paper03` | [`modular_tower.py`](python/src/ecdlp_barriers/modular_tower.py), [`symbolic_tower.py`](python/src/ecdlp_barriers/symbolic_tower.py) |
| **08** | [**Overconvergent $p$-adic Elliptic-Unit Sczech Cocycles, Exact $\mathcal{L}$-Invariants, and Non-Abelian Darmon Stark–Heegner Points**](preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/README.md) | [PDF](preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/overconvergent_sczech_stark_heegner.pdf) · [TeX](preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/overconvergent_sczech_stark_heegner.tex) · Fig 10 | [Lean](preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/lean/lakefile.toml) | `paper07` | [`overconvergent_sczech.py`](python/src/ecdlp_barriers/overconvergent_sczech.py), [`audit_paper08.py`](python/scripts/audit_paper08.py) |
| **09** | [**Overconvergent $p$-adic Eisenstein Sczech Cocycles on $X_1(5), X_1(6), X_1(7)$, Nebentypus Splitting, and Explicit Non-Abelian Projected Gross–Stark $p$-Units**](preprints/explicit-class-field-theory/09-overconvergent-eisenstein-gross-stark/README.md) | [PDF](preprints/explicit-class-field-theory/09-overconvergent-eisenstein-gross-stark/overconvergent_sczech_gross_stark.pdf) · [TeX](preprints/explicit-class-field-theory/09-overconvergent-eisenstein-gross-stark/overconvergent_sczech_gross_stark.tex) · Fig 11 | [Lean](preprints/explicit-class-field-theory/09-overconvergent-eisenstein-gross-stark/lean/lakefile.toml) | `paper07`, `paper08` | [`overconvergent_eisenstein_gs.py`](python/src/ecdlp_barriers/overconvergent_eisenstein_gs.py), [`audit_paper09.py`](python/scripts/audit_paper09.py) |
| **10** | [**First-Order Weight-$(2+\varepsilon)$ Overconvergent Eisenstein Sczech Cocycles, Bruhat–Tits Measure Comparison, and Unprojected Gross–Stark $p$-Units**](preprints/explicit-class-field-theory/10-weight-deformed-overconvergent-gross-stark/README.md) | [PDF](preprints/explicit-class-field-theory/10-weight-deformed-overconvergent-gross-stark/weight_deformed_overconvergent_gross_stark.pdf) · [TeX](preprints/explicit-class-field-theory/10-weight-deformed-overconvergent-gross-stark/weight_deformed_overconvergent_gross_stark.tex) · Fig 12 | [Lean](preprints/explicit-class-field-theory/10-weight-deformed-overconvergent-gross-stark/lean/lakefile.toml) | `paper07`–`paper09` | [`weight_deformed_gross_stark.py`](python/src/ecdlp_barriers/weight_deformed_gross_stark.py), [`audit_paper10.py`](python/scripts/audit_paper10.py) |
| **11** | [**All-Orders Weight-Deformed Overconvergent Sczech Hida Families: Eisenstein Obstruction Vanishing, Greenberg–Stevens $\mathcal{L}$-Invariants, Second-Order Coupling & Ramanujan's $\Delta$**](preprints/explicit-class-field-theory/11-all-orders-weight-deformed-sczech-hida/README.md) | [PDF](preprints/explicit-class-field-theory/11-all-orders-weight-deformed-sczech-hida/all_orders_sczech_hida_families.pdf) · [TeX](preprints/explicit-class-field-theory/11-all-orders-weight-deformed-sczech-hida/all_orders_sczech_hida_families.tex) · Fig 13 | [Lean](preprints/explicit-class-field-theory/11-all-orders-weight-deformed-sczech-hida/lean/lakefile.toml) | `paper07`–`paper10` | [`weight_deformed_hida_families.py`](python/src/ecdlp_barriers/weight_deformed_hida_families.py), [`audit_paper11.py`](python/scripts/audit_paper11.py) |
| **13** | [**Computational Construction of Overconvergent $3$-Adic $2$-Cocycles for Congruence Subgroups of $\mathrm{SL}_3(\mathbb{Z})$ and Explicit Quadratic and Cyclic-Quartic Class Fields of Non-Galois Cubic Fields**](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/README.md) | [PDF](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/sl3_overconvergent_cubic_class_fields.pdf) · [TeX](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/sl3_overconvergent_cubic_class_fields.tex) | [Lean](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/lean/lakefile.toml) | `mathlib` *(standalone)* | [`verify_paper13.py`](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/verify_paper13.py), [`verify_spectra.py`](preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/verify_spectra.py) |
| **14** | [**Phase-Free Reconstruction, Elliptic Gamma Reciprocity, and Norm-Compatible Units over Noncyclotomic Complex Cubic Fields**](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/README.md) | [PDF](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/complex_cubic_class_fields_coleman.pdf) · [TeX](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/complex_cubic_class_fields_coleman.tex) | [Lean](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/lean/lakefile.toml) | `mathlib` *(standalone)* | [Main verifier](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/src/verify_paper14.py) · [Gamma units](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/verify_sextic_field.py) · [Period three](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/verify_period_three_roots.py) · [Periods four and five](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/verify_rank_six.py) |
| **15** | [**Higher-Rank Congruence Rigidity, Rigid Divisor Vanishing, and Frobenius-Normalized Toric Periods for Complex Cubic Stark Units**](preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/README.md) | [PDF](preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/higher_rank_rigidity_toric_periods.pdf) · [TeX](preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/higher_rank_rigidity_toric_periods.tex) | [Lean](preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/lean/lakefile.toml) | `mathlib` *(standalone)* | [`verify_paper15.py`](preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/src/verify_paper15.py) |
| **17** | [**Explicit Cellular Hecke Cohomology on $\mathrm{SL}_4(\mathbb{Z})$, Finite-Precision $3$-Adic Lifts, and Trace-Free Recognition of Quartic CM Units**](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/README.md) | [PDF](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/sl4_overconvergent_quartic_class_fields.pdf) · [TeX](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/sl4_overconvergent_quartic_class_fields.tex) | [Lean](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/lean/lakefile.toml) | `mathlib` *(standalone)* | [`verify_paper17.py`](preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/verify_paper17.py), C+OpenMP, CUDA |
| **18** | [**Finite Certification of Infinite-Dimensional Overconvergent Hecke Lifts on $\mathrm{SL}_4(\mathbb{Z})$**](preprints/explicit-class-field-theory/18-sl4-finite-certification-overconvergent-lifts/README.md) | [PDF](preprints/explicit-class-field-theory/18-sl4-finite-certification-overconvergent-lifts/sl4_finite_certification_overconvergent_lifts.pdf) · [TeX](preprints/explicit-class-field-theory/18-sl4-finite-certification-overconvergent-lifts/sl4_finite_certification_overconvergent_lifts.tex) | [Lean](preprints/explicit-class-field-theory/18-sl4-finite-certification-overconvergent-lifts/lean/lakefile.toml) | `mathlib` | [`verify_paper18.py`](preprints/explicit-class-field-theory/18-sl4-finite-certification-overconvergent-lifts/verify_paper18.py) |
| **19** | [**Primitive Eisenstein periods and a Gaussian denominator on $\mathrm{SL}_3(\mathbb Z)$**](preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/README.md) | [PDF](preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/sl3_primitive_eisenstein_periods_gaussian_denominator.pdf) · [TeX](preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/sl3_primitive_eisenstein_periods_gaussian_denominator.tex) | [Lean](preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/lean/lakefile.toml) | `mathlib` | [Certificate verifier](preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/verify_paper19.py) |
| **20** | [**Sharp Extremality, Complete Maximizer Classification, and the $4/5$ Spectral Gap for Gaussian Elliptic Reciprocity Symbols**](preprints/explicit-class-field-theory/20-sharp-gaussian-extremality-maximizer-classification/README.md) | [PDF](preprints/explicit-class-field-theory/20-sharp-gaussian-extremality-maximizer-classification/sharp_gaussian_extremality_maximizer_classification.pdf) · [TeX](preprints/explicit-class-field-theory/20-sharp-gaussian-extremality-maximizer-classification/sharp_gaussian_extremality_maximizer_classification.tex) | [Lean](preprints/explicit-class-field-theory/20-sharp-gaussian-extremality-maximizer-classification/lean/lakefile.toml) | `paper07` | [`verify_paper20.py`](preprints/explicit-class-field-theory/20-sharp-gaussian-extremality-maximizer-classification/verify_paper20.py) |

### Automorphic Cohomology (`preprints/automorphic-cohomology/`)

| # | Manuscript and guide | Files | Lean package | Lake dependency | Selected checks |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **02** | [**Holomorphic Elliptic-Unit Reciprocity Symbols, Global Extremality, and Modular Rigidity**](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/README.md) | [PDF](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.pdf) · [TeX](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.tex) · Figs 1–4 | [Lean](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/lean/lakefile.toml) | `mathlib` *(standalone)* | [`verify_paper02.py`](preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/verify_paper02.py) *(stdlib-only)*, [`reciprocity.py`](python/src/ecdlp_barriers/reciprocity.py) |
| **03** | [**Universal Elliptic Sczech $1$-Cocycles, Pure-Integer $D = -7$ Reciprocity, and Arithmetic Two-Bridge Links**](preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/README.md) | [PDF](preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.pdf) · [TeX](preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.tex) · Fig 5 | [Lean](preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/lean/lakefile.toml) | `paper02` | [`universal_sczech.py`](python/src/ecdlp_barriers/universal_sczech.py) |
| **04** | [**Cup Products of Pure-Integer Elliptic Sczech Cocycles into Cuspidal Bianchi Cohomology and Direct Hecke Extraction**](preprints/automorphic-cohomology/04-bianchi-sczech-cup-products-cuspidal/README.md) | [TeX](preprints/automorphic-cohomology/04-bianchi-sczech-cup-products-cuspidal/bianchi_sczech_cup_products_cuspidal.tex) · Fig 6 | [Lean](preprints/automorphic-cohomology/04-bianchi-sczech-cup-products-cuspidal/lean/lakefile.toml) | `paper03` | [`bianchi_cup_products.py`](python/src/ecdlp_barriers/bianchi_cup_products.py) |
| **05** | [**Pure-Integer Sczech Cup Products in Torsion Bianchi Cohomology, Unliftable Mod-$q$ Eigenclasses, and Root-Number Selection**](preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/README.md) | [TeX](preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/bianchi_sczech_torsion_and_bsd.tex) · Fig 7 | [Lean](preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/lean/lakefile.toml) | `paper04` | [`bianchi_torsion_and_lvalues.py`](python/src/ecdlp_barriers/bianchi_torsion_and_lvalues.py) |
| **06** | [**Universal Infinitesimal-Flag Elliptic $\mathrm{SL}_3(\mathcal{O}_K)$ $2$-Cocycles, Complex Projective Shintani Telescoping, and Degree-6 $L$-Values**](preprints/automorphic-cohomology/06-higher-rank-elliptic-sczech-cocycles/README.md) | [TeX](preprints/automorphic-cohomology/06-higher-rank-elliptic-sczech-cocycles/higher_rank_elliptic_sczech_cocycles.tex) · Fig 8 | [Lean](preprints/automorphic-cohomology/06-higher-rank-elliptic-sczech-cocycles/lean/lakefile.toml) | `paper05` | [`higher_rank_sczech.py`](python/src/ecdlp_barriers/higher_rank_sczech.py) |
| **16** | [**A Full Special Unitary Galois Tower Ramified at One Finite Prime via the Iwahori Cohomology of $\mathrm{SL}_3(\mathbb{Z})$**](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/README.md) | [PDF](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/unitary_galois_tower_iwahori_sl3.pdf) · [TeX](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/unitary_galois_tower_iwahori_sl3.tex) | [Lean](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/lean/lakefile.toml) | `mathlib` *(standalone)* | [`verify_paper16.py`](preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/src/verify_paper16.py) |

### Algebraic Geometry (`preprints/algebraic-geometry/`)

| # | Manuscript and guide | Files | Lean package | Lake dependency | Selected checks |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **00** | [**From mixed conic sections to genus-two zeta functions**](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/README.md) | [PDF](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/paper.pdf) · [TeX](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/paper.tex) · [HTML](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/visual_explainer/index.html) · [Distributions](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/figures/trace_distributions.pdf) | [Lean](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/lean/lakefile.toml) | `mathlib` | [`paper0_conic_sections/`](python/paper0_conic_sections/) (`7,398` models) · [Class means](preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/trace_statistics.py) |

### Computational Cryptography (`preprints/computational-cryptography/`)

| # | Manuscript and guide | Files | Lean package | Lake dependency | Selected checks |
| :-: | :--- | :--- | :--- | :--- | :--- |
| **01** | [**Structural Obstructions for Selected Classical Approaches to Prime-Field `secp256k1`-Class ECDLP**](preprints/computational-cryptography/01-secp256k1-classical-barriers/README.md) | [PDF](preprints/computational-cryptography/01-secp256k1-classical-barriers/secp256k1_classical_barriers.pdf) · [TeX](preprints/computational-cryptography/01-secp256k1-classical-barriers/secp256k1_classical_barriers.tex) | [Lean](preprints/computational-cryptography/01-secp256k1-classical-barriers/lean/lakefile.toml) | `paper00` | [`reproduce.sh`](python/reproduce.sh) & [`test_all.py`](python/tests/test_all.py) |
| **12** | [**Conditional Deterministic Subexponential Elliptic Curve Discrete Logarithms via Restricted-Table Tensor Contraction, Algebraic Twist-Lock Compression, and Model Crossover Thresholds**](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/README.md) | [PDF](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/deterministic_buffer_contracted_ecdlp.pdf) · [TeX](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/deterministic_buffer_contracted_ecdlp.tex) · Fig 1 | [Lean](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/lean/lakefile.toml) | `mathlib` *(standalone)* | [`verify_paper12.py`](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/verify_paper12.py) & [`test_paper12.py`](preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/test_paper12.py) |

---

## Quickstart

From the repository root, try the exact elimination in Paper 14 and the default checks in Paper 20. Both use the Python standard library.

```bash
python3 -IBO preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/verify_sextic_elimination.py
python3 -BO preprints/explicit-class-field-theory/20-sharp-gaussian-extremality-maximizer-classification/verify_paper20.py
```

The [Paper 14 guide](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/README.md) lists the separate checks of the cone identities, the field arithmetic, the unit basis and the gamma values. Those checks use Python and python-flint. An optional PARI/GP comparison tests the partial zeta derivatives numerically. The period-four and period-five Jacobians also have an [optional CUDA check](preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/README.md#optional-cuda-comparison-for-both-jacobians) that compares every exact residual row sum with the CPU result.

### Lean 4

Install [elan](https://lean-lang.org/install/) first. Papers 00–14 share a Mathlib cache under `.lake/packages/`. Later packages use their own package directories by default. Lake builds upstream dependencies on demand.

```bash
# Fetch prebuilt Mathlib oleans once into the shared .lake/packages cache
(cd preprints/algebraic-geometry/00-mixed-conic-sections-genus-two/lean && lake exe cache get)

# Build & audit any paper independently (e.g. Paper 02 or Paper 17)
(cd preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/lean && lake build && lake env lean scripts/Audit.lean)
(cd preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/lean && bash scripts/run_audit.sh)
(cd preprints/explicit-class-field-theory/20-sharp-gaussian-extremality-maximizer-classification/lean && bash scripts/run_audit.sh)

# Verify Paper 05 Comparator specification & zero-sorry gate across Papers 01-05
(cd preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/lean \
  && lake build ComparatorChallenges.Paper5 \
  && python3 scripts/verify_comparator_spec.py)
```

### Python checks

```bash
# Shared verification package (Papers 00–11)
cd python
python3 -m venv .venv && source .venv/bin/activate
python3 -m pip install -e ".[dev]"
./reproduce.sh
pytest -v
cd ..

# Standalone paper verifiers (examples)
python3 -I preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/verify_paper02.py --quick
python3 preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/verify_paper12.py --dry-run
pytest -v preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/test_paper12.py
python3 -B preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/verify_paper17.py --check --use-repo-pylibs
```

## Verification scope

The [CI workflow](.github/workflows/ci.yml) builds and audits the Lean packages for Papers 00–12. It runs the shared Python suite, checks dataset hashes, and exercises selected standalone verifiers and companion calculations. Later Lean packages have paper-specific build instructions. A green run covers the listed checks only.

Lean checks the statements in the corresponding modules. For the Paper 05 comparator, the [challenge file](preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/lean/ComparatorChallenges/Paper5.lean) contains specification placeholders. The proofs are separate. Computational checks range from exact arithmetic and rigorous interval bounds to numerical comparisons. Each paper describes what its checks establish and which conjectures remain open.

Paper 01 treats restricted models. Paper 12’s main reduction is conditional on Hypothesis 6.4. Neither paper establishes a general break of deployed elliptic curve cryptography.

## Maintaining the index

When adding a numbered paper, include one row linking to its guide. Run `python3 .github/scripts/check_readme.py --write` after adding or removing manuscripts. It refreshes the counts and companion links from the source directories. CI runs the same [checker](.github/scripts/check_readme.py) without writing changes.

## Citation and license

See [CITATION.cff](CITATION.cff) for repository citation metadata and [HISTORY.md](HISTORY.md) for the release history. When citing a paper, include its title and the revision you used. The repository is distributed under the [MIT License](LICENSE).

The layout before the field reorganization is available at [v3.3.0-archive](https://github.com/ro-ai-labs/math/tree/v3.3.0-archive).
