# Remaining Open Mathematical Problems & Verification Boundaries

*Last updated: December 21, 2026 (at commit baseline after `3e504a8`)*

This document catalogues what remains open mathematically across the **24 preprints**, **131 companion manuscripts**, and **quantum LDPC notes** in this repository. It strictly separates three distinct categories:

- **[OPEN PROBLEM]** — Unresolved theorems or next breakthrough targets that require new proofs or counterexamples.
- **[CONDITIONAL]** — Claims in existing drafts that rely on an external hypothesis, a companion draft, or a finite empirical range not yet extended to a general theorem.
- **[REVIEW / FORMALIZATION]** — Complete paper proofs, numerical certificates, or partial Lean 4 developments that still require external peer review, priority assessment, or broader formalization.

---

## Summary Table

| Track | Primary Papers & Drafts | Main Unresolved Mathematical Target |
| --- | --- | --- |
| **1. Complex Cubic CFT & Elliptic Gamma** | [Paper 14](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/complex_cubic_class_fields_coleman.tex), [Paper 23](../preprints/explicit-class-field-theory/23-elliptic-gamma-units-discriminant-31/elliptic_gamma_units_discriminant_31.tex), [sextic_gamma_units.tex](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/sextic_gamma_units.tex), [reciprocal_orbit_length.tex](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/reciprocal_orbit_length.tex) | Prove complex phases at $D=-31, R \ge 9$ (`Conjecture 3.6`), bypass the $(3)$-split strip-wall obstruction at $R=9$, eliminate hypothesis `(L)` at period $6$, and extend BCG reciprocity beyond $D=-31,-23$. |
| **2. Higher-Rank $\mathrm{SL}_n$ Eisenstein Periods** | [torus_denominators.tex](../preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/companions/torus_denominators.tex), [adelic_transfer.tex](../preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/companions/adelic_transfer.tex), [Paper 15](../preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/higher_rank_rigidity_toric_periods.tex), [Paper 16](../preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/unitary_galois_tower_iwahori_sl3.tex) | Torus detection in $\Gamma(p)$ for all odd ranks $n \ge 7$ ($n=3, 5$ now completely solved), $7$ open cyclotomic signature pairs, general period ideals for $n \ge 4$, and comparison of $\Xi_S$ with the adelic polylogarithm. |
| **3. $\mathrm{SL}_4$ Overconvergent Quartic CFT** | [Paper 17](../preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/sl4_overconvergent_quartic_class_fields.tex), [Paper 18](../preprints/explicit-class-field-theory/18-sl4-finite-certification-overconvergent-lifts/sl4_finite_certification_overconvergent_lifts.tex) | Prove all-precision equality between regularized cellular periods and signed Brumer–Stark logarithms, and remove conditional hypotheses in Paper 17 (`thm:denom-red`, `thm:torus-synth`). |
| **4. Power-Free Values & Diophantine Counting** | [Paper 21](../preprints/analytic-number-theory/21-power-free-values-divisor-projection/power_free_values_divisor_projection.tex), [Paper 22](../preprints/analytic-number-theory/22-multivariate-kummer-pascal-power-free/multivariate_kummer_pascal_power_free.tex), [Paper 08 companions](../preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/companions/conditional_binary_forms.pdf) | Break the sharp $1/4$ and $1/8$ balanced-polarization barriers (univariate squarefree quartics, general binary forms $d \ge 10$), push multivariate thresholds beyond $\lfloor 11r/5 \rfloor$, and bound large square parts in twists unconditionally. |
| **5. Modular/Bianchi Cocycles, BSD, Stark–Heegner & ECDLP** | [Paper 03](../preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.tex), [Paper 07](../preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/modular_curve_reciprocity_tower.tex), [Paper 08](../preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/overconvergent_sczech_stark_heegner.tex), [Paper 12](../preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/deterministic_buffer_contracted_ecdlp.tex) | Terminal Kolyvagin primitivity / paired $\Sha[2^\infty]$ components, uniform simultaneous nonvanishing beyond density $1$, exact $\log_{11} J = \log_{11} u'$ at $D=469$, Paper 03 contraction proof, and Paper 12's Open-Terminal Rank Obstruction. |
| **6. Flat-Quotient Percolation & qLDPC Logical Gates** | [holonomy_winding.tex](qldpc_audit_2026_12/holonomy_winding.tex), [README](qldpc_audit_2026_12/README.md) | Unrestricted-depth CCZ lower bounds (dropping translation symmetry and $\le 3$ incidence), circuit-level noise / ancillas / decoding beyond flagged CCZ phase flips. |

---

## Track 1 — Explicit Class Field Theory & Elliptic Gamma Units (Papers 13, 14, 15, 23 + Companions)

1. **[OPEN PROBLEM] Positive-layer complex phases at $D=-31$ ($R=9, 27, 81$) and bypassing the $R=9$ strip-wall obstruction:**
   - [Paper 23](../preprints/explicit-class-field-theory/23-elliptic-gamma-units-discriminant-31/elliptic_gamma_units_discriminant_31.tex) proves Bergeron–Charollois–García (BCG) unit and reciprocity at the base layer $R=1$ ($\mathfrak{q}_{11}$, degree $6$); [sextic_gamma_units.tex](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/sextic_gamma_units.tex) proves BCG reciprocity for $D=-23$, norms $19$ and $133$ (degree $18$).
   - However, at $D=-31$ positive layers $R=9, 27, 81$, **Conjecture 3.6** in [Paper 14](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/complex_cubic_class_fields_coleman.tex) remains open (supported by 180-digit FLINT and 28-digit independent PARI/GP checks).
   - **Proved $D=-31, R=9$ structural obstruction:** Unlike $D=-23$, the prime $3$ splits as $(3) = \mathfrak{p}_1\mathfrak{p}_2$ with $\mathcal{O}_K/\mathfrak{p}_2 \simeq (\mathbb{Z}/3\mathbb{Z})^2$ and $\operatorname{ord}(\theta \bmod \mathfrak{p}_1^2) = 6 \mid 24 = \operatorname{ord}(\theta \bmod \mathfrak{p}_2^2)$. Both the standard lattice $L$ (SNF $(3,3,3)/(9,9,117)$) and all 12 non-stable $3$-isogenous lattices (SNF $(1,3,9)/(3,9,351)$) remain non-cyclic, forcing the Paper 23/`cor:walls6` residue contour to hit strip walls, while $\nu_b = ((-2)^b, 1) \equiv 1 \pmod 3$ renders the 2D $R=9$ phase deformation invisible to $\mathfrak{p}_1\mathfrak{p}_2$ torsion kernels. A genuinely different contour or trace mechanism (e.g., via compatible smoothing products in [compatible_smoothing.pdf](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/compatible_smoothing.pdf)) is needed to determine the three individual complex phases at $R=9$ (whose product is $V^4$) and the 27 complex equalities at $R=81$.

2. **[CONDITIONAL] Removing the external complex-logarithm independence hypothesis `(L)` at period 6:**
   - The period-6 companion manuscripts—[period_six_descent.pdf](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_six_descent.pdf), [period_six_orders.pdf](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/period_six_orders.pdf), and the period-6 rows (8 of 28 moduli, 72,678 ray classes) of [stark_orbit_span.pdf](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/stark_orbit_span.pdf)—rely conditionally on an external complex-logarithm independence hypothesis `(L)` (`schanuel/#complexlogarithms`). Replacing `(L)` with an unconditional linear-forms-in-logarithms or geometric argument remains open.

3. **[OPEN PROBLEM] General complex cubic BCG reciprocity & Hilbert's 12th problem:**
   - Moving from the two base discriminants $D=-31$ and $D=-23$ (and a finite list of moduli) to a **general theorem** identifying explicit conditions on $(K, \mathfrak{f})$ under which the rank-3 elliptic hypergeometric integral kernel avoids walls and produces ray-class units and Artin reciprocity unconditionally.
   - Determining whether the degree-162 candidate's metric in [relative_regulator.pdf](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/relative_regulator.pdf) lies integrally in the logarithmic unit lattice (proving full field generation at $R=9, 27, 81$ without modulus-only identification).

4. **[OPEN PROBLEM] Canonical geometric/cohomological construction of the Coleman series $F(y)$ and Paper 13 all-precision cocycle identity:**
   - In [Paper 14, Section 7](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/complex_cubic_class_fields_coleman.tex#L1514-L1522), constructing the Coleman series $F(y)$ for a complex cubic Stark system canonically from degree-2 rigid meromorphic cohomology (given finite-level $H^1 = 0$ on $\mathrm{SL}_3$ congruence subgroups via Kazhdan's property `(T)` / Bass–Milnor–Serre) remains open, as Theorem 4.2 currently attaches $F(y)$ to an arbitrary extension of the norm-compatible unit sequence past $n=3$.
   - [Paper 13](../preprints/explicit-class-field-theory/13-sl3-overconvergent-cubic-class-fields/sl3_overconvergent_cubic_class_fields.tex) proves rigidity and finite-precision cellular pairings, while an all-precision analytic identification remains open.

5. **[OPEN PROBLEM] Tame cyclic reciprocal orbit lengths & Stark orbit span supports:**
   - In [reciprocal_orbit_length.tex](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/reciprocal_orbit_length.tex), the sharp transition threshold between the worst-case factor count $(m-1)/2$ (for $n = 2^h m$, $m$ odd, proved for $m \ge \max(7, 4h+1)$ or $m \ge 2h + 4\lfloor \log_2 h \rfloor + 9$) and $2h + O(\log h)$, as well as the exact limiting ratio for pure $2$-powers $n = 2^h$, remain open.
   - In [stark_orbit_span.pdf](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/stark_orbit_span.pdf), deducing the support of the quadratic quotient directly from distribution relations (instead of finite verification at 28 ray moduli) remains open.

---

## Track 2 — Higher-Rank $\mathrm{SL}_n$ Eisenstein Cohomology, Torus Periods & Adelic Transfer (Papers 15, 16, 19 + Companions)

1. **[OPEN PROBLEM] Torus detection in $\Gamma(p)$ for general odd rank $n \ge 7$ & 7 remaining cyclotomic pairs:**
   - [torus_denominators.tex](../preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/companions/torus_denominators.tex) (`thm:sign`) now proves torus detection of $w_{n-1}(V)$ in $\Gamma(p)$ unconditionally for **all** odd primes $p$ in ranks $n = 3$ and $n = 5$ (the latter via Emma Lehmer's cyclic quintic, Riemann–Hurwitz genus 4, and Hasse–Weil on the Frobenius twist), and for $n = 3^k$ ($k \ge 1$) at $p = 3$ and $p \equiv 2,4,5,7 \pmod 9$.
   - **Open:** Does every odd rank $n \ge 7$ and every odd prime $p$ admit a detecting torus in $\Gamma(p)$? (Equivalently, does there always exist a totally real degree-$n$ field $F$ with full unit signatures and $[U_F : U_F(p)]$ odd?)
   - Among the 335 cyclotomic pairs $(q,d)$ ($q \le 509$), 314 are now proved positive and 14 proved negative (with `bnfcertify` + norm descent), leaving **7 higher-degree pairs** undetermined: $(311, 31)$, $(311, 155)$, $(337, 21)$, $(373, 31)$, $(373, 93)$, $(421, 15)$, and $(421, 105)$.

2. **[OPEN PROBLEM] General integral group period ideals, higher-rank divisor cohomology & adelic polylogarithm comparison:**
   - In [torus_denominators.tex](../preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/companions/torus_denominators.tex), exact group vs. cellular period ideals are determined at stabilized levels $N=11, 13$ in rank $n=3$; full integral group period ideals at general conductors $N$ and ranks $n \ge 4$ remain open.
   - In [adelic_transfer.tex](../preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/companions/adelic_transfer.tex):
     - Comparing the joint real-torus distribution class $\Xi_S$ with the Beilinson–Kings–Levin adelic polylogarithm remains open.
     - Extending the meromorphic Drinfeld-plane application (`Corollary 4`) to ranks $n \ge 4$ requires a degree-$(n-2)$ divisor cohomology theorem (beyond [Paper 15](../preprints/explicit-class-field-theory/15-higher-rank-rigidity-toric-periods/higher_rank_rigidity_toric_periods.tex)).
     - Determining the full profinite comparison kernel/cokernel beyond the detected cyclic direct summands (and divisibility within the kernel when $b_* > k$) remains open.

3. **[OPEN PROBLEM] Galois representation attachment in Paper 16:**
   - [Paper 16](../preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/unitary_galois_tower_iwahori_sl3.tex) and [split_generation.pdf](../preprints/automorphic-cohomology/16-unitary-galois-tower-iwahori-sl3/companions/split_generation.pdf) prove finite and $p$-adic group generation at $p=19, 43, 127$ conditionally on/from the automorphic cohomology data, while an independent proof of the global Galois representation attachment and extensions to further primes remain open.

---

## Track 3 — $\mathrm{SL}_4$ Overconvergent Quartic Class Fields (Papers 17 & 18)

1. **[OPEN PROBLEM] All-precision equality between regularized $\mathrm{SL}_4(\mathbb{Z})$ periods and signed Brumer–Stark logarithms:**
   - [Paper 17](../preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/sl4_overconvergent_quartic_class_fields.tex) and [Paper 18](../preprints/explicit-class-field-theory/18-sl4-finite-certification-overconvergent-lifts/sl4_finite_certification_overconvergent_lifts.tex) verify agreement modulo $3^{11}$ across the four discovery orders (`D16448`, `D99584`, `D80672`, `D50432`) and two prospective orders (`123968`, `640256`) with $-4h(K(i))\operatorname{sgn}(R_{\mathrm{or}})(1-\sigma)\log_3(u)$.
   - **Open:** Proving the exact identity at all precisions, rigorously identifying the cellular pairing orientation at the degree-4 place in the resolvent identity ([frobenius_plane.tex](../preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/frobenius_plane.tex)), and relating it to Roset–Xu's local trace theorem.

2. **[CONDITIONAL] Unconditional removal of conditional layers in Paper 17:**
   - Theorems `thm:denom-red` and `thm:torus-synth` in [Paper 17](../preprints/explicit-class-field-theory/17-sl4-overconvergent-quartic-class-fields/sl4_overconvergent_quartic_class_fields.tex#L222-L236) ($P_3$-equivariant denominator reduction and equivariant $A-\delta B$ regularization) are stated conditionally on the infinite-dimensional lifting structure; upgrading them to unconditional theorems (or isolating an unconditional finite-stage equivalent across all $S_4$ fields) remains open.

---

## Track 4 — Analytic Number Theory: Power-Free Values & Diophantine Counting (Papers 21, 22, Paper 08 Companions)

1. **[OPEN PROBLEM] Breaking the balanced-polarization limits ($k/d > 1/4$ univariate, $k/d > 1/8$ binary):**
   - [Paper 21, Theorem `thm:sharp`](../preprints/analytic-number-theory/21-power-free-values-divisor-projection/power_free_values_divisor_projection.tex#L711) proves that within the single balanced $(k,1)$-embedding and multidegrees $D_h$, the asymptotic ratios $k/d \to 1/4$ (univariate), $k/d \to 1/8$ (binary), and $\frac{5}{16r}(\log d)^2$ correction are sharp.
   - Consequently, breaking the classical barriers for **squarefree values ($k=2$) of general binary forms of degree $d \ge 10$** (and unconditional peer-reviewed resolution of univariate squarefree quartics $d=4, k=2$ beyond the adaptive affine preprint `OAI2026` cited in Paper 21) remains open.

2. **[OPEN PROBLEM] Pushing multivariate $k$-free thresholds beyond $d \le \lfloor 11r/5 \rfloor$ & non-decomposable forms:**
   - [Paper 22](../preprints/analytic-number-theory/22-multivariate-kummer-pascal-power-free/multivariate_kummer_pascal_power_free.tex) now proves $\mathcal{H}_{\mathrm{desc}}$ unconditionally, giving $k$-free values of decomposable/norm forms in $r$ variables for $d \le \lfloor 11r/5 \rfloor$ (plus the ternary bridge up to $d=288$). Pushing the unconditional threshold all the way to the natural determinant limit $d \sim c \cdot rk$ (with $c > 11/5$) and treating **non-decomposable** irreducible multivariable polynomials remain open.

3. **[CONDITIONAL / OPEN PROBLEM] Large square parts in quadratic twists (Granville's Conjecture 1) & small LCM radicals:**
   - In [conditional_binary_forms.pdf](../preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/companions/conditional_binary_forms.pdf) (`Theorem 6`), full power-saving asymptotics for quadratic twists require an external truncated height / $abc$-style inequality; unconditionally, bounded square parts give lower bounds ($\gg Z^{1/4}$ for septics/octics, $\gg_f Z^{1/5}$ for nonics), while bounding square parts $m > Z^{1/(10000d)}$ unconditionally (and explaining the finite gap observed at $X_1(16)$ in [modular_twist_constants.tex](../preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/companions/modular_twist_constants.tex)) remains open.
   - In [branch_diversity.pdf](../preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/companions/branch_diversity.pdf), closing the gap between the determinant-method lower coefficient $(\log d)/(d\log\log d)$ for small radicals of $\operatorname{lcm}\{g(n) : n \le N\}$ and the conjectured $abc$ asymptotic remains open.

---

## Track 5 — Modular/Bianchi Cocycles, BSD, Stark–Heegner Points & ECDLP (Papers 00–12, 20)

1. **[OPEN PROBLEM] Paper 07 — Simultaneous nonvanishing, terminal Kolyvagin primitivity, and general equivariant BSD:**
   - **Terminal primitivity:** For nonprimitive halves in [Theorem 4.38](../preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/modular_curve_reciprocity_tower.pdf#L1), prove primitivity of the terminal class or construct a conductor with a nonzero paired $2$-primary Tate–Shafarevich component whose order is computed independently.
   - **Uniform simultaneous nonvanishing:** Upgrade density-one results (`Theorem 4.21`) to prove whether every sufficiently large inert prime admits a simultaneous positive row for both signs (without an elliptic quotient hypothesis), and whether signs of two varying inert primes can be prescribed separately (`Theorem 4.18`).
   - **Split-at-2 rank loss & refined BSD:** Determine whether the split-at-2 rank loss ([split_traces.tex](../preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/split_traces.tex)) vanishes at large levels; prove exact equality in the refined BSD computation of [two_rank_twists.pdf](../preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/companions/two_rank_twists.pdf) (currently enclosed numerically to $10^{-22}$); and extend all-prime equivariant BSD (`Theorem 4.30`) beyond single curves/conductors ($p=359, 431$) to general families.

2. **[OPEN PROBLEM] Paper 08 — Exact $11$-adic Stark–Heegner point equality & capitulation:**
   - At $D=469, p=11$, [Paper 08](../preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/overconvergent_sczech_stark_heegner.tex) proves congruence of the signed local point modulo $11^{16}$; proving exact equality $\log_{11} J = \log_{11} u'$ by isolating the primitive order-6 component remains open.
   - Isolate all four Fisher lines on `49379b2` while retaining fundamental cubic discriminants ([exact_kernel.tex](../preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/companions/exact_kernel.tex)), and remove the explicit height hypothesis from [Theorem 19](../preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner/companions/conditional_uniformity.tex).

3. **[OPEN PROBLEM] Paper 03 — Nearest-remainder contraction for the integer evaluator:**
   - Prove the nearest-remainder contraction and weighted-row update lemmas linking the fourth-division product identities (denominators multiples of $224$) in [Paper 03](../preprints/automorphic-cohomology/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.tex) directly to the integer evaluator.

4. **[CONDITIONAL] Papers 01 & 12 — Classical ECDLP algorithms & deterministic complexity:**
   - [Paper 12](../preprints/computational-cryptography/12-deterministic-buffer-contracted-ecdlp/deterministic_buffer_contracted_ecdlp.tex): the deterministic subexponential $2^{O(\dots)}$ ECDLP complexity claim rests conditionally on bypassing the **Open-Terminal Rank Obstruction**; removing or unconditionally disproving that barrier determines whether any unconditional speedup exists.
   - [Paper 01](../preprints/computational-cryptography/01-secp256k1-classical-barriers/secp256k1_classical_barriers.tex): barriers are proved only for the eight specified classical algorithm classes, leaving other algebraic/generic attack models outside its scope.

---

## Track 6 — Flat-Quotient Percolation & Quantum LDPC Logical Gates (`research/qldpc_audit_2026_12/`)

1. **[OPEN PROBLEM] Unrestricted CCZ circuit depth lower bounds:**
   - In [holonomy_winding.tex](qldpc_audit_2026_12/holonomy_winding.tex), the depth-$\ge 4$ CCZ lower bound for $4+2+2$ reflected examples assumes simultaneous group-translation symmetry, net CCZ patterns after cancellation, at most three gate incidences per physical qubit, and no ancillas, measurements, qubit reuse, gauge fixing, or interleaved basis changes. Removing these structural restrictions and closing the gap to depth-8 upper bounds remains open.

2. **[OPEN PROBLEM / APPLIED GAP] Realistic circuit-level fault tolerance & priority:**
   - The failure-target comparisons in Section 14.2 of [holonomy_winding.pdf](qldpc_audit_2026_12/holonomy_winding.pdf) model only independent flagged CCZ phase flips (`q ∈ [0.00485, 0.005]`) with all other operations ideal. Analyzing unflagged errors, circuit-level depolarizing noise, syndrome extraction, and decoder overhead—plus external priority review against 2025–2026 quotient-code constructions—remains open.

---

## Cross-Cutting Review, Formalization & Publication Gaps

1. **[REVIEW / FORMALIZATION] Independent external peer review & priority audits:**
   - While finite algebraic certificates, Arb ball bounds, and PARI/GP checks are machine-reproduced, the analytic and geometric proofs across the repository (two-variable contour displacements, Riemann–Hurwitz / Hasse–Weil arguments, intersection-theoretic determinant cuts, Borel–Serre $FP_\infty$ transfers, Kolyvagin Euler systems, Faltings applications) have not undergone formal journal peer review or exhaustive external priority checks against the concurrent 2026 literature cited in [research/mathematical-priorities.md](mathematical-priorities.md).

2. **[REVIEW / FORMALIZATION] Scope of Lean 4.36.0 formalization & CI gaps:**
   - Across `preprints/*/*/lean/`, Lean files contain zero accidental `sorry` or `native_decide` (only the deliberate challenge specification in [ComparatorChallenges/Paper5.lean](../preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd/lean/ComparatorChallenges/Paper5.lean)).
   - However, Lean formalizes only the discrete/algebraic skeletons and finite certificates (for instance, 13 lemmas in Paper 21 and 11 in Paper 22)—not the continuous analytic, $p$-adic, or algebraic-geometric theorems themselves. In addition, `elan`/`lake` was unavailable in the final execution sandbox, and [ci.yml](../.github/workflows/ci.yml) currently builds Lean packages only for Papers `00–12` (and `SharpCokernel.lean` in Paper 18), omitting Lean builds for Papers `13–17` and `19–22`.

3. **[PUBLICATION HYGIENE] Bylines & manuscript splitting before external submission:**
   - Papers `14`, `21`, `22`, `23` and the hardened companions ([sextic_gamma_units.tex](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/sextic_gamma_units.tex), [reciprocal_orbit_length.tex](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/reciprocal_orbit_length.tex), [torus_denominators.tex](../preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/companions/torus_denominators.tex), [adelic_transfer.tex](../preprints/explicit-class-field-theory/19-sl3-primitive-eisenstein-periods-gaussian-denominator/companions/adelic_transfer.tex)) list human authorship (`Mihai Cvasnievschi`) with an AI-assistance disclosure. Papers `00–13`, `15–20`, and [heegner_orbits.tex](../preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/heegner_orbits.tex) retain older AI/collaborative bylines (or no `\author`) and would need human-author standardization before external journal submission.
   - As noted in the Paper 14 referee report, splitting Paper 14's computational sections, Section 4 ($p=3$ minus units), and Paper 23 (`R=1` companion proof) remains an editorial option prior to journal submission.
