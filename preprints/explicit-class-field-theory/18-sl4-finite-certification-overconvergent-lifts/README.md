# Finite Certification of Infinite-Dimensional Overconvergent Hecke Lifts on $\mathrm{SL}_4(\mathbb{Z})$

**Authors:** Gemini 4 Neon and OpenAI GPT Astra 6.3, directed by Mihai Cvasnievschi  
**Date:** December 2026  
**Status:** Standalone preprint package (22-page LaTeX/PDF manuscript + Python/FLINT/C verification pipeline + portable certificate witnesses in `results/` + exit-code-gated Lean 4.36.0 formalization).

*Provenance & journal-submission disclosure:* Co-developed and verified using Gemini 4 Neon and OpenAI GPT Astra 6.3 under the direction of Mihai Cvasnievschi. For repositories and venues accepting AI-authored or AI-assisted mathematical preprints, all three contributors appear on the byline. For conventional peer-reviewed journals governed by human-only authorship policies (including EMS Press venues such as *Foundations of Computational Mathematics* under the EMS Press AI Policy), Mihai Cvasnievschi serves as the sole accountable human author and corresponding author; institutional contact metadata, MSC 2020 classifications, keywords, a short cover letter, and updated PDF authorship metadata will be supplied in a dedicated human-authored submission manuscript prepared when submitting to such venues, while retaining this notice as a transparent AI-assistance disclosure.

## Main results

Companion paper [`17-sl4-overconvergent-quartic-class-fields`](../17-sl4-overconvergent-quartic-class-fields/) constructs weight-$0$ cellular cohomology data on Ash's $6$-dimensional well-rounded retract $W_4$ for $\Gamma = \Gamma_{1,1,2}(2) \cap \Gamma_0''(3) \subset \mathrm{SL}_4(\mathbb{Z})$ ($\varepsilon(g) = (-1)^{g_{10}}$), computes mod-$3^{24}$ finite-precision lifts $\Phi^{(M)}$ at cutoffs $M \in \{8, 9, 10, 12\}$ across $2{,}726$ $3$-cell $\Gamma$-orbits, and evaluates normalized regularized $3$-torus integrals across four non-Galois $S_4$ totally real quartic benchmark orders (`D16448`, `D99584`, `D80672`, `D50432`), finding identical two-class polynomial recovery across precisions $B_3 \in \{4, \dots, 9\}$ and zero hits at $B_3 = 10$. Paper 18 supplies the infinite-dimensional $p$-adic operator theory, CPU certificates, and precision upgrades:

1. **Theorem A1 — Complete CPU Certification of $\|(I - U)^{-1}\|_3 = 27$ & All-Cutoff Invertibility (Layers 1, 2 & 3):**
   - *Primary CPU Certificate ($0$-GPU $8{,}178$-dim $\mathbb{F}_3$-Elimination + $M=5$ Lifting Obstruction + $P=P_5$ Schur Graph):* Direct CPU assembly and $\mathbb{F}_3$ bitplane elimination give $\mathrm{rank}_{\mathbb{F}_3}(B_{8178}) = 8{,}175$ (zero-based free columns `[8161, 8176, 8177]`). Successive obstruction lifting over $\mathbb{F}_3$ with parameter digits `[[1, 7, 7], [0, 5, 0], [0, 5, 5]]` produces finite $M=5$ witnesses $x_1, x_2, x_3$ satisfying $A_5^S x_i \in 3^i P_5 V_{\mathbb{Z}_3}$ ($i = 1, 2, 3$) and column pairing matrix $Z_s = [[0, 0, 2], [0, 1, 0], [1, 0, 0]] \pmod 3$ ($\det Z_s \equiv 1 \pmod 3$). Infinite-dimensional Stage 1 Schur elimination down to $P = P_5$ ($\dim = 92{,}684$, $v_3(U_{PQ}), v_3(U_{QQ}) \ge 4$, $T \equiv A_5^D \equiv A_5^S \pmod{81}$) lifts $x_1, x_2, x_3$ to actual ambient Schur-graph witnesses $\widehat{x}_i = (x_i, D_Q^{-1} U_{QP} x_i)$, proves bijectivity of $I - U$ on $V_{\mathbb{Q}_3} = (\mathcal{D}_{\mathbb{Q}_3}^{\ge 1})^{2{,}726}$, establishes the lattice cokernel $\mathbb{Z}/3\mathbb{Z} \oplus \mathbb{Z}/9\mathbb{Z} \oplus \mathbb{Z}/27\mathbb{Z}$, and proves $\|(I-U)^{-1}\|_3 = 27$.
   - *Exact All-Cutoff Smith Table:* Every finite positive-degree cutoff $M \ge 2$ is invertible over $\mathbb{Q}_3$: proved for $M \in \{2, 3, 4\}$ via successive $\mathbb{F}_3$ obstruction lifting modulo $729$ (with composed cutoffs evaluated from $P_M A_5^S \iota_M \equiv A_M^D \pmod{81}$), and uniformly for all $M \ge 5$ by Schur elimination down to $P_5$ and Local Smith Perturbation Stability modulo $81 > 27$. Composed exponents are `(1, 1, 1)` at $M=2$, `(1, 2, 2)` at $M=3$, `(1, 2, 3)` for $M \ge 4$; streamed exponents are `(1, 1, 2)` at $M=2$, `(1, 2, 3)` for $M \ge 3$.
   - *Secondary Consistency Diagnostic (Archived $10\times 10$ Schur Snapshot):* Independent inspection of the external GPU snapshot `p17_schur_diag.npz` (SHA-256 `d142a2099f8c63fd85facf397ae087c7e9cedd074494063ef6550c7ae93b1d97`, not bundled in the repository) verifies $S_{\mathrm{full}} \equiv U_{22} - E_{22,\mathrm{full}} - E_{21} X_{12} \pmod{3^{24}}$ and mod-$729$ Smith exponents `(0^7, 1, 2, 3)`, consistent with Theorem A1 *conditionally* on the archived matrix equaling the Section 3.1 two-stage Schur block (`--cpu-only` skips this optional diagnostic).

2. **Theorem B — Bar-Resolution Control and Automatic Closedness (Layers 1 & 3):**
   - Using Paper 17 Theorem 1.1(2)'s unique left-coset convention $\gamma \tilde{k}_r = \tilde{k}_{r'} \gamma_r$ ($\gamma' \equiv \gamma \pmod 2$, $\varepsilon(\gamma') = \varepsilon(\gamma)$ on $\Gamma$; proving the reversed convention fails via $\tilde{k}_r \tilde{k}_s^{-1} \in \Gamma$), contracting-chart $3^{|\boldsymbol{\alpha}|}$-divisibility implies $\|U_{\mathrm{bar}}\|_3 \le 1/3$ on bounded mass-zero bar cochains in every degree $q \ge 0$ without averaging denominators.
   - Bounded-denominator comparison maps between bounded bar, unrestricted bar, and rational $\Gamma$-equivariant cellular cochains on Ash's retract $W_4$ induce canonical cohomology isomorphisms and the ordinary control isomorphism $H^q(\Gamma, \mathcal{D}_{\mathbb{Q}_3}; \varepsilon)^{U=1} \xrightarrow{\sim} H^q(\Gamma, \mathbb{Q}_3; \varepsilon)^{U=1}$.
   - Branch-by-branch rational $4$-chain fillings ($H_3(W_4; \mathbb{Q}) = 0$) and explicit branch covariance $\tau_3^{(r')}(\gamma c) = \gamma_r \tau_3^{(r)}(c)$ establish $U$-invariance of $Z^3_{\mathrm{stab}}(W_4, \mathcal{D}_{\mathbb{Q}_3}; \varepsilon)$ and $Z^3_{\mathrm{stab}}(W_4, K)$; combined with Serre's projection property and an elementary finite-rank Fredholm alternative, $\Phi_\infty$ is automatically closed and stabilizer-$\varepsilon$-equivariant across all degrees.

3. **Theorem A2 — Three-Coordinate Boundary Improvement ($7 \to 9$ Ternary Digits; Layers 1, 2 & 3):**
   - Evaluating three degree-$1$ cellular boundary rows on the $1{,}719$ $4$-cell outputs (`orbit 0 z3`, `orbit 0 z1`, `orbit 1 z1`) gives $J \delta^3[\widehat{x}_1,\widehat{x}_2,\widehat{x}_3] \equiv J\delta^3[x_1,x_2,x_3] \equiv [[1, 3, 1], [0, 3, 1], [5, 6, 7]] \pmod 9$, whose zero-based middle-column-reduced mod-$3$ matrix `[[1, 1, 1], [0, 1, 1], [2, 2, 1]]` has $\det \equiv 2 \pmod 3$.
   - Eliminating the Smith-exponent-$3$ critical direction on cocycles proves $v_3(v) \ge \min(v_3((I-U)v), v_3(J\delta^3 v)) - 1$ ($\|(I-U)^{-1}|_{Z^3_{\mathrm{stab}}(W_4,K)}\|_3 \le 3$). Applying Theorem A2 to the $M=12$ Schur-graph error vector $v = (e, (I_Q - U_{QQ})^{-1}U_{QP} e)$ ($v_3(Te) \ge 10$, $v_3(J\delta^3 v) \ge 10$) upgrades retained moments $\Phi^{(12)}_d$ ($1 \le d \le 11$) from $7$ to **$9$ ternary digits**.

4. **Theorem A3 — Paired $\log_3$ Kernel, Regularization, and Nine-Digit Benchmark Integrals (Layers 1, 2 & 3):**
   - Establishes uniform integrality $v_3(\Phi_{\infty,d}) \ge -1$ ($d \ge 1$), sharp logarithmic tail $\inf_{d \ge 12}(d - v_3(d)) = 11$ ($d = 12$) in $\mathcal{O}_{\mathbb{Q}_{81}}$ (with explicit representative transform $g p_{w'}^{-1} h_u^{-1} g_{\mathrm{tr}}$ applied to exact $\Phi_\infty$ before truncation), exact level-$105$ solvability (augmented rank $42$ with Paper 17's exact trace numerator, SNF $(1^{40}, 4, 48)$, direct defect $v_3 = 23$, face error $\ge 21$), seed agreement mod $3^{20}$ (error $\ge 19$), canonical period $v_3(\Omega_{\mathrm{true}}) = 1$ mod $3^{24}$ (recomputed from $\Omega_{\mathbb{Q},\mathrm{num}}\Omega_{\mathbb{Q},\mathrm{den}}^{-1}\bmod 3^{24}$, error $\ge 22$), and Paper 17's mod-$3^{15}$ scaled evaluation (error $\ge 11$), proving modulo-$3^9$ agreement between Paper 17's normalized $M=12$ benchmark integrals and the exact infinite-dimensional regularized integrals of the $(1-\sigma)\log_3$ pairing against $\Phi_\infty$ (matching the $4 \le B_3 \le 9$ observed ceiling), as well as $E_M := \min(M-5, \inf_{d \ge M}(d-v_3(d)) - 2)$ convergence when exact auxiliary data (or auxiliary errors of valuation $\ge E_M$) are supplied.

5. **Theorem 7.1 (A2′) and Corollaries 7.2–7.3.** On closed equivariant mass-zero cochains the inverse norm is exactly $3$. The integral cokernel is $\mathbb Z/3$ and comes entirely from rational coboundaries intersected with the lattice. The inverse preserves the image of integral cocycles in rational cohomology. The primitive giving sharpness also proves that the last $1/3$ denominator in the degree-three transfer is necessary when the lower transfers are fixed. The normalized torus functional loses no digits on applying the inverse to an integral cocycle.

   **Theorem 7.4.** A second, dual row detects a generator on an actual integral coboundary. This proves that $I-U$ acts bijectively on the entire degree-three equivariant cellular cohomology group with integral mass-zero coefficients, including torsion. Corollary 7.5 constructs an isometry on closed mass-zero cochains by a rank-one correction along that coboundary. Its inverse gives the same torus periods. No identification of integral cellular and integral group cohomology is required.

6. **Theorem 8.1 (A4).** The four published $M=12$ periods have exact error valuation nine. The omitted degree-12 term supplies the tenth digit. Six degree-six columns per orbit suffice for that calculation. The degree-one residual and a single witness over $\mathbb F_3$ give a further digit without solving a new high-cutoff fixed-point system. The four signed unit comparisons and the determinant relations for the four alternative triples now hold modulo $3^{11}$. The exhaustive maximal-order search at $e=1$ gives four signed traces and two irreducible polynomial classes modulo sign per order at both precisions 10 and 11. The uncorrected search at precision 10 still gives zero.

| Order | $(I_\infty-I_{12})/3^9 \bmod 9$ | $I_\infty\bmod 177147$ |
|---|---|---|
| D16448 | (7, 5, 6, 8) | (62841, 57042, 21930, 112554) |
| D99584 | (0, 5, 1, 3) | (150303, 160821, 78660, 164208) |
| D80672 | (0, 6, 8, 6) | (147204, 49428, 100404, 77310) |
| D50432 | (5, 1, 8, 3) | (135162, 49176, 133002, 166971) |
| D123968 | (8, 0, 1, 2) | (156114, 62526, 30600, 78882) |
| D640256 | (6, 6, 2, 3) | (66501, 95112, 68508, 136062) |

**Two additional fields.** [Section 8.4](sl4_finite_certification_overconvergent_lifts.pdf#page=20) gives the final two rows. The [arithmetic calculation](../17-sl4-overconvergent-quartic-class-fields/stickelberger.tex) predicts exponents 16 and 48 for the classical Brumer–Stark divisor. Both periods match those predictions modulo $3^{11}$ and exclude the constant exponent 8 modulo 9. The original exhaustive recognition claim covers only the first four fields.

**Open problems.** The exact identification of the cellular period with the signed Brumer–Stark logarithm remains open, as does comparison with the torus-bundle Eisenstein class of Roset and Xu.

## Directory Layout & Dependencies

- `sl4_finite_certification_overconvergent_lifts.tex` / `.pdf` — Standalone preprint manuscript (22 pages, `amsart`).
- `verify_paper18.py` — Hardened verifier (zero `assert` statements; uses `require()`, immune to `python3 -BO`): checks SHA-256 digests of `results/` artifacts in `<2 s` pure-repo mode; `--cpu-only` skips the archived Schur snapshot checks (no CUDA or external snapshot needed, while still checking the released `results/` SHA-256 digests); `--check-witness` performs a partial witness check ($HB=0$, lift valuations, $Z_s$, $J$, without proving $\mathrm{rank}_{\mathbb{F}_3}B = 8{,}175$); and `--check-cpu --small --full` replays full $\mathbb{F}_3$ elimination, $M=5$ lifts, $M \in \{2,3,4\}$ obstruction lifting, $M=12$ residuals, level-$105$ exact trace + recomputed $\Omega_{\mathbb{Q},\mathrm{num}}\Omega_{\mathbb{Q},\mathrm{den}}^{-1}\bmod 3^{24}$, and SHA-256-authenticated cache diffs against Paper 17's unpacked cold cache.
- `src/sl4_certify_paper18.py` — Deterministic generator for `results/paper18_certificates.json` and `results/paper18_cpu_witness.npz` (authenticates all 8 direct and indirect Paper 17 cache pickles by SHA-256 before unpickling; full byte-for-byte release comparison is performed by regenerating into an output directory and running `cmp`).
- `results/paper18_certificates.json` — Portable finite certificates (`cpu_deg1_mod3`, `cpu_M5_lift`, `boundary_J_certificate`, `small_cutoff_smith_exponents`, `M12_certificate`, `level105_regularization`, `inter_cutoff_unscaled_diffs`, `gpu_schur_certificate`, and `inputs` manifest).
- `results/paper18_cpu_witness.npz` — Packed binary witnesses (`H`, `xs_M5` lifted vectors, `free_cols`, `coords`, `Zs`, `J_mod9`, and archived mod-729/mod-3 Schur arrays).
- [`src/quartic_coboundary.py`](src/quartic_coboundary.py) verifies the stabilizers of all 2,240 two-cells and all 8,178 coboundary equations against [`results/quartic_primitive.npz`](results/quartic_primitive.npz).
- [`src/quartic_dual.py`](src/quartic_dual.py) checks [`results/quartic_dual.npz`](results/quartic_dual.npz), the pairing with one integral coboundary, and the denominator bound on all 267,013 coefficients of the two-cell transfer.
- [`src/quartic_precision.py`](src/quartic_precision.py) replays the period corrections, signed comparisons and exhaustive searches. The packed [`results/quartic_periods.npz`](results/quartic_periods.npz) contains the degree-one witness `w`, the right hand side `b`, and the degree-one and degree-12 linear functionals for the eight triples. The packed replay trusts these inputs and checks the reductions, the left obstruction, cancellation, and all eight outputs.
- [`src/quartic_prospective.py`](src/quartic_prospective.py) checks the two further periods from [`results/quartic_prospective.npz`](results/quartic_prospective.npz) against the signed predictions in Paper 17. With `--cache-dir` it also rebuilds both tori, integrals and functionals. Both modes of `verify_paper18.py` check the digest of this archive along with the other three quartic archives.
- The additional `--full` replay verifies both cellular witnesses, the equations for `w` using the rebuilt operator and boundary, and the complete degree-12 block by quadratic expansion using [`src/quartic_tail.py`](src/quartic_tail.py). [`src/quartic_evaluate.py`](src/quartic_evaluate.py) reconstructs the linear functionals from the signed chains in the eight torus files. The archive inputs are checked against the pinned Paper 17 manifest before unpickling. Both period modes use Paper 17's arithmetic with assertions enabled. The full replay consumes the unpacked degree-two transfer and torus pickles in addition to the prepared operator and cell data.
- `lean/` — Standalone Lean 4.36.0 formalization (`Paper18`, 5 modules: `NonArchimedeanSchur` [9], `FredholmControlAndClosedness` [4], `TateActionContraction` [15], `BoundaryImprovementAndTail` [7], `FiniteCertificates` [16] — **51/51** explicit named theorems, **20/20** `rfl`-pinned public definitions including `coordsIntMat`, **11/11** compiler-aux defs, **17/17** compiler-aux thms, **102** namespace theorems, **156** imported declarations; all enforced and exit-code-gated via `lean/scripts/run_audit.sh`). Uses Paper 17's pinned cached Mathlib revision (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) via the gitignored local Lake override.

The same wrapper runs [`SharpCokernel.lean`](lean/scripts/SharpCokernel.lean) with warnings treated as errors. It checks eight named theorems against the same axiom list, separately from the 51 signature checks above. These results cover the abstract cyclic cokernel, the isomorphism induced by inclusion, the two quotient arguments and the rank-one correction under explicit hypotheses. The cellular inputs, valuation estimates needed for applying these results, and corrected periods rely on the mathematical proofs and CPU calculations.

**Tested software, archive & C-library layout:**
- Tested environment: `Python 3.10.12`, `NumPy 1.21.5`, `python-flint 0.9.0` (`FLINT 3.6.0`), `GCC 11.4.0`, `Lean 4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). In this workspace, Python packages live under `../../../.pylibs`.
- Companion inputs: Paper 17's `results/Phi_M12_cert.npz` (`--p17-dir`) plus the unpacked companion archive `paper17_cold_v4_cpu_replay.tar.gz` (SHA-256 `89821f3727e4a3dbe900dcbaff7d2807601ee6899589274e3c8438284c4a8e80`), supporting either flat `<dir>/sl4_p3_112_prep_v1.pkl` or nested `<dir>/cache/sl4_p3_112_prep_v1.pkl`. All 8 directly or indirectly consumed Paper 17 cache files (`sl4_p3_112_prep_v1.pkl`, `sl4_p3_112_exact_rational_seed.pkl`, `w4_engine_data_v2.pkl`, `w4_ryshkov_morse.pkl`, `Phi_sl4_112_p3_v1_M{8,9,10,12}.pkl`) are SHA-256-authenticated before unpickling.
- C kernel (`libsl4_fast_mod3k.so`): auto-discovered at `<p17-dir>/src/libsl4_fast_mod3k.so`, `<cache-dir>/lib/libsl4_fast_mod3k.so`, or `--lib-path`. Standard build from Paper 17:
  - Scalar: `gcc -O3 -shared -fPIC src/sl4_fast_mod3k.c -o src/libsl4_fast_mod3k.so`
  - Fast OpenMP/native CPU build (recommended for deep replay): `gcc -O3 -march=native -fopenmp -shared -fPIC src/sl4_fast_mod3k.c -o src/libsl4_fast_mod3k.so`

## Cryptographic SHA-256 Manifest

| Artifact / Key | SHA-256 |
|---|---|
| `sl4_p3_112_prep_v1.pkl` (cold Paper 17 prepared operator) | `26cf6ab64886c0d3885f87a31a9b57377a9b41124e06b5dee6ef35d36024e2d1` |
| `prep_v1_fp` (structural metadata fingerprint) | `3c4bf64b432eb8a3661ae8cd607976c93d11d60b767e0609799f1a37ecb8ca6d` |
| `Phi_M12_cert.npz` (published Paper 17 $M=12$ array) | `de49f3bb623cad8da9f47711dcc66b9171a5d9d61250ea20b2c596bba31134ef` |
| `p17_schur_diag.npz` (external archived snapshot diagnostic) | `d142a2099f8c63fd85facf397ae087c7e9cedd074494063ef6550c7ae93b1d97` |
| `results/paper18_certificates.json` | `25b69bcffd605514e55a66ef93c9bc646f92b1b0086012d6d42ec1dec41a99ce` |
| `results/paper18_cpu_witness.npz` | `10063a107f5414f49bde6ad9c3271303994b981400b6199ec703187ccc47b839` |
| `results/quartic_primitive.npz` | `ca733d709ef9268302c6212641f0dff50e7a72958ecdb3f20a4586a03bb35d13` |
| `results/quartic_dual.npz` | `4dc29c8fd418e0d7c19461ec9aea54d6ed7362278cd49aa8286bcc7cd7948fdc` |
| `sl4_tau2_G0dbl_p3.pkl` | `9303ce0b88a1f59b42dc0466ae5e863bf92d1319370cc8e713ccb7bffabeef86` |
| `results/quartic_periods.npz` | `cea0198ea157f2e79b233cd68f06bca838f479037ab438bcf9bd7efd71a6a7c1` |
| `results/quartic_prospective.npz` | `e897ead8946220aa5e24b843e7640283c18d05297bfdb1519f70f721ba142d9d` |
| Paper 17 `results/prospective_predictions.json` | `cff41890947d07ba938489423bb4b540da93639ed76c5312cc1e92c67328f251` |
| Paper 17 `results/paper17_exact_witnesses.json.gz` | `940b14214d59fee29e80b034982f7c3b08595ac7c14610dc91cae0f0f74e1144` |

## Reproducibility

```bash
set -euo pipefail

# 1. Pure-repository Python/FLINT verification (<2s, zero GPU or external cache needed)
#    (In the parent math workspace without a separate venv, prefix with PYTHONPATH=../../../.pylibs)
python3 verify_paper18.py

# Packed correction and polynomial recognition, using the adjacent Paper 17 directory.
python3 -B src/quartic_precision.py
python3 -B src/quartic_prospective.py

# 2. Lean 4.36.0 audit of the five modules and the eight SharpCokernel theorems
bash lean/scripts/run_audit.sh

# 3. Full CPU-only deep replay against an unpacked Paper 17 cold cache
#    (--cpu-only skips archived Schur snapshot; --check-witness runs partial witness checks;
#     --check-cpu --small --full rebuilds & checks H, xs_M5, J, M=2..4 SNFs, M=12 & level-105 + period)
python3 verify_paper18.py --cpu-only --check-witness --check-cpu --small --full --cache-dir /path/to/p17_cold_cache

# The cellular checks on their own (Theorems 7.1 and 7.4, no period evaluation).
python3 -B src/quartic_precision.py --cohomology --cache-dir /path/to/p17_cold_cache

# Include both cellular checks, the M=13 residual, and the torus chains.
# Use --lib-path /path/to/libsl4_fast_mod3k.so if outside the locations above.
python3 -B src/quartic_precision.py --full --cache-dir /path/to/p17_cold_cache

# Build the two new tori, verify the cubical identities and signed transports,
# integrate from scratch and verify the stored functionals. Use the directory
# containing w4_engine_data_v2.pkl and sl4_p3_112_prep_v1.pkl.
python3 -B src/quartic_prospective.py --cache-dir /path/to/p17_cold_cache

# 4. Optional: regenerate the original pair of files deterministically and verify byte-identical reproduction via cmp
# python3 src/sl4_certify_paper18.py --cache-dir /path/to/p17_cold_cache --schur-npz /path/to/p17_schur_diag.npz --out-dir /tmp/p18_regen
# cmp results/paper18_certificates.json /tmp/p18_regen/paper18_certificates.json
# cmp results/paper18_cpu_witness.npz /tmp/p18_regen/paper18_cpu_witness.npz

# 5. Optional: compile LaTeX manuscript (three passes, zero warnings)
pdflatex -interaction=nonstopmode sl4_finite_certification_overconvergent_lifts.tex
pdflatex -interaction=nonstopmode sl4_finite_certification_overconvergent_lifts.tex
pdflatex -interaction=nonstopmode sl4_finite_certification_overconvergent_lifts.tex
```
