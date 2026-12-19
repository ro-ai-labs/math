# Paper 14 — Phase-Free Reconstruction, Elliptic Gamma Reciprocity, and Norm-Compatible Units over Noncyclotomic Complex Cubic Fields

**Attribution:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.

This directory is a self-contained source package (zero source-level dependencies on any other paper in this repository) for explicit class field theory over noncyclotomic complex cubic fields ($r_1 = 1, r_2 = 1$).

## Companion on complex norms

[Compatible integral smoothing in a cyclic tower](companions/compatible_smoothing.pdf) · [LaTeX source](companions/compatible_smoothing.tex)

The companion extends the calculation of Gemini Neon’s revision `1196ea9`. Its first two results lift the signed exponents and bound their heights. [Theorem 3 and Corollary 4](companions/compatible_smoothing.pdf#page=3) give exact complex norms and reduce the finite algebraicity and base sign assertions to the 27 complex equalities at conductor 81. [Theorem 6 and Corollary 7](companions/compatible_smoothing.pdf#page=7) establish independence of the auxiliary primes on positive layers and construct a compatible square root with the prescribed product. Algebraicity remains open. These are manuscript proofs pending external review.

Run from this directory. The first two commands use only the Python standard library. The last uses python-flint 0.9.0. The checks cover finite arithmetic, the partition of the gamma factors and a rigorous interval isolating the base sign conditional on its fourth power.

```bash
python3 -IBO companions/verify_compatible_smoothing.py
python3 -IBO companions/verify_complex_norm.py
python3 -BO companions/verify_base_phase.py
```

## Regulator and unit lattices

[Relative regulator test](companions/relative_regulator.pdf) · [LaTeX source](companions/relative_regulator.tex)

For the half-vector of predicted logarithms the ratio of covolumes equals twice the order of the cokernel of extension of ideal classes. If this vector belongs to the lattice of logarithms of norm-one units, the corresponding unit generates the full layer over the rationals. Containment and equality of complex phases remain open.

[Corollary 3](companions/relative_regulator.pdf#page=3) gives unconditional multiplicative independence for the algebraic candidates in ranks 3, 9 and 27. At conductor 9 the index in the norm-one unit lattice modulo signs is 2 for the candidates and 16 for their squares. Run both checks from this directory. The first uses python-flint 0.9.0 with assertions enabled. The second uses PARI/GP with full certification.

```bash
python3 -B companions/verify_unit_determinants.py
gp -fq -s 512M companions/verify_relative_index.gp
```

## Contents

- `complex_cubic_class_fields_coleman.tex` / `.pdf` — Complete preprint manuscript.
- `requirements.txt` — Pinned Python dependency (`python-flint==0.9.0`, Python 3.10+).
- `src/` — Standalone Python + `python-flint 0.9.0` verification suite (zero PARI/GP dependency):
  - `hecke_lfun_engine.py` — Numerical inverse-Mellin approximate functional equation engine using Miller's backward ODE table (`x f''' + f'' + 2f = 0`) and class-number-1 complex cubic Dirichlet coefficient builder.
  - `verify_deg162_and_coleman41.py` — Exact two-prime group-ring Bézout identity mod $X^{27}-1$, degree-162 decompression (`SHA-256`), Pell anti-unit identity, exact $V_3 \sigma^9(V_3)\sigma^{18}(V_3) = V_2$ and $N_{H_3/H_2}(A_3) = A_2$, unconditional degree-162 certificate mod `9397`, and exact 41-term Coleman interpolation over $\mathbb{Z}_3[i][\lambda]$ (checking valuation thresholds at mod $3, 9, 27, 81$ and residuals mod $3^{36}$).
  - `verify_bcg_elliptic_gamma.py` — Direct 180-digit FLINT ball-arithmetic Bergeron–Charollois–García (BCG) elliptic gamma evaluation (retaining interval radii and explicit rigorous Fourier tail bounds) for $\mathfrak{a}_{13}, \mathfrak{a}_{17}$ across $R \in \{1, 9, 27, 81\}$ (degrees 6, 18, 54, 162), two-prime unsmoothed complex-phase verification ($\le 1.03\times 10^{-152}$ at $R=81$ on fresh runs), independent degree-162 reconstruction from pure real BCG metrics without accessing the reference coefficient table or invoking its decompressor (`0.0081s` LLL), and independent numerical cross-check of the 9 primitive conductor-81 Hecke $L'(0, \chi\psi_{27}^k)$ twists (mod conjugation, with independent $t = 0.97$ third split).
  - `verify_inert3_and_twists.py` — Numerical base $L'(0)$ checks (with $t = 0.97$ third split) for $D = -23$ ($\mathfrak{q}_{19}, \mathfrak{q}_{43}, \mathfrak{q}_{59}$) and $D = -44$ ($\mathfrak{q}_{43}$), exact $\log_3 v \in \mathbb{Q}_{27}$ at $\mathfrak{q}_{59}$, local Coleman integrality and corrected Frobenius augmentation $(2+\beta+\beta^2)d' \bmod 3$ at $D = -23, \mathfrak{q}_{19}$, and numerical character tests for the four real quadratic twists $D' \in \{5, 8, 12, 13\}$ over $D = -31$.
  - `verify_supplement.py` — Exact lower-layer Pell, norm, and split-prime generation certificates ($m = 3, 9$ for $D = -31$ mod `4447`, `8101` and $D = -23$ mod `15733`, `17443`), exact cosine-basis height reduction check ($65 \to 16$ digits), Artin shift and $R = 243$ Bézout check, and (under `--full`) 660-bit signed Fourier comparisons for $D = -23, \mathfrak{q}_{19}$ through $R = 27$ ($\le 7.60 \times 10^{-203}$).
  - `verify_paper14.py` — Master verification harness (`--fast` / default, and `--full`).
- `lean/` — Standalone Lean 4.36.0 + Mathlib formalization (`Paper14`, 8 modules, **63 explicit named theorems**, **138 namespace theorem declarations**, **306 imported declarations**, zero `sorry`, zero `native_decide`, no axioms outside `[propext, Classical.choice, Quot.sound]`, locally audited by `lean/scripts/Audit.lean`). Note: `lakefile.toml` points `packagesDir` to the repository's shared pinned Mathlib checkout (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) for offline builds; for an external release, remove `packagesDir` and regenerate the manifest cleanly without `.lake/package-overrides.json`.
- `results/` — Machine-generated 180-digit interval verification outputs (`bcg_deg162_summary.json`, `bcg_R81_logs.json`). Note: replaying the serialized `R=81` interval cache via `--reuse-R81-logs` yields a slightly wider maximum relative enclosure (`<= 1.874e-152`) due to outward interval serialization; the Table 1 values (`<= 1.03e-152`) come from the fresh in-memory calculation before disk serialization.

## Reproducing the Checks

```bash
# Fast verification (~14s): exact degree-162/lower-layer algebra, split-prime certificates,
# 41-term Coleman interpolation, 180-digit interval BCG complex phases through R=27 (deg 54),
# inert-at-3 base L-values & local Coleman integrality, and four quadratic twists:
python3 -B preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/src/verify_paper14.py --fast

# Full verification (~5m on 15 cores): adds 660-bit D=-23 signed Fourier checks through R=27,
# fresh recomputation of all 3,149,280 180-digit interval R=81 BCG factors, independent
# degree-162 reconstruction, and numerical conductor-81 Hecke L-derivative cross-checks:
python3 -B preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/src/verify_paper14.py --full

# Lean 4 kernel build and local axiom + signature-stability audit:
lake --dir preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/lean build
lake --dir preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/lean env lean \
  preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/lean/scripts/Audit.lean
```
