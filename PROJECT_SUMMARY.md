# ECC Quintic Conic Relation Search: Verified Formalization & Empirical Scaling Summary

**Date:** 2026-12-04  
**Status:** Formal milestone complete; **formal STOP** on prime-field $\mathbb{F}_p$ algebraic relation-search optimization.

---

## 1. Executive Summary

This project rigorously resolved two distinct questions for the five-point conic relation encoding on $E: y^2 = x^3 + 7$ over prime fields $\mathbb{F}_p$:

1. **Mathematical correctness (Lean 4, live-verified):** Within the six-distinct-affine-abscissae chart ($C(r) \ne 0$, monic cubic $a$, $\deg b \le 1$), five-point projective elliptic-curve group relations $\sum_{i=1}^5 P_i = R$ correspond **bijectively** to normalized conic solutions of $a^2 - (X^3+7)b^2 = (X-r)C$ with signed anchor incidence $a(r) - y_R b(r) = 0$. For $C \mid H$ (split, squarefree, nonvanishing), the quadratic-character trace condition $\operatorname{Tr}(V)=5$ is equivalent to $V=1$ in $\mathbb{F}_p[X]/(C)$ and forces all five residual abscissae to lift to $\mathbb{F}_p$-points, descending both $C$ (even when supplied initially over an extension $L[X]$) and the normalized coefficients to $\mathbb{F}_p$.
2. **Algorithmic scaling (empirical + asymptotic):**
   - Adding the formally proved quadratic-character constraints ($\operatorname{Tr}(V)=5$ or $V=1$) to `cvc5-gpl 1.4.2` (`split`) causes a complete completion regression (**0/110** vs **70/110** for control Arm A in Stage 1; **0/24** in Stage 2).
   - Switching to a dedicated 4-variable F4+FGLM solver (`msolve 0.11.0`) gives a **10×–20× speedup** over `cvc5-gpl`, solves all 4/4 previously unresolved `p=8467` targets (`3.0 s` on 8 threads), and proves the solver cost is **$p$-invariant** across 7 orders of magnitude ($p = 433$ to 30-bit $p = 10^9+7$: flat `0.035 s` at $\deg H = 8$).
   - However, the 5 equations of $H \bmod C = 0$ obey the exact degree law $\deg_{\text{eq}} = 2(\deg H - 4)$, so F4 scales as $\sim O((\deg H - 4)^{11})$—losing by **~3,900×** to a matched distinct-abscissa 2+3 meet-in-the-middle baseline (`0.76 ms` vs `3,000 ms` at `p=8467`).
   - GLV-invariant factor bases $H(X) = \prod_j (X^3 - c_j)$ achieve **100% lifting density** ($B_x = \deg H$) and **3× fewer independent discrete-log variables** ($B_x/3$) at the same `msolve` cost, but obey the same $\deg_{\text{eq}} = 2(\deg H - 4)$ law and cannot overcome the prime-field Macaulay-width barrier $\Theta(D^{k-1}) \ge n^{2/3} \gg n^{1/2}$ (Pollard-rho).

**Decision:** Keep mathematical correctness, candidate existence, and algorithmic efficiency strictly separated. Declare a formal **STOP** on further prime-field $\mathbb{F}_p$ algebraic relation-search tuning.

3. **Extension-field Weil descent pivot ($E(\mathbb{F}_{p^n})$, $n = 3, 4$, live-verified + end-to-end scalar recovery):**
   - Applying the exact same conic norm method on **non-subfield** curves $E(\mathbb{F}_{p^n}): y^2 = x^3 + b$ ($b \notin \mathbb{F}_{p^{n/d}}$, $p \equiv 1 \pmod 3$) pins the Weil-descent system $C(X) \in \mathbb{F}_p[X]$ at **constant degree 2**, decoupled from $p$:
     - **$n = 3$ ($L(4O)$, `6×6` quadratic):** `4.1–4.8 ms` (`msolve -t 1`) completely flat from 21-bit to **90-bit** curves ($p = 10^9 + 9$), beating Symmetrized Semaev $S_4$ (`3×3` quartic) end-to-end (`6.2 ms` vs `10.6 ms`).
     - **$n = 4$ ($L(5O)$, `12×12` quadratic):** `19.8–25.4 s` (`msolve -t 8`) verified up to 67-bit $E(\mathbb{F}_{p^4})$.
   - **In-process `libmsolve` C wrapper ([msolve_inproc.c](msolve_inproc.c)) + 12-core parallel collection + GLV 3× folding + Double Large Prime (2-LP):**
     - Reached **1,394 calls/sec** across 12 cores (`3.67 ms/call` on 1 core on 90-bit $E(\mathbb{F}_{p^3})$).
     - **Recovered unknown private scalars ($Q = kG$) end-to-end** on prime-order non-subfield $E(\mathbb{F}_{p^3})$:
       - **25-bit** ($p=307$, $n=28,930,501$, `47` GLV orbits → `13×13` 2-LP matrix): `collect = 0.91 s`, `LA = 0.40 ms`, `target = 26.3 ms` → verified `k = 20806522`.
       - **31-bit** ($p=1051$, $n=1,160,938,423$, `171` GLV orbits → `31×31` 2-LP matrix): `collect = 2.02 s`, `LA = 1.8 ms`, `target = 35.3 ms` (`2.14 s` total vs. native C Pollard-rho `0.0254 s`) → verified `k = 963808665`.
       - **40-bit** ($p=10039$, $n=1,011,743,693,353$, `1,662` GLV orbits → `140×140` 2-LP matrix, `1,655 calls/s` on 14 cores): `collect = 24.36 s`, `LA = 181.5 ms`, `target = 38.9 ms` (`25.68 s` total vs. native C Pollard-rho `0.4058 s`, **10.4× faster per target amortized**!) → verified `k = 368459523124`.
   - **Lean 4 soundness & converse for $L(4O)$ Weil descent:** Added [TraceCriterion/WeilCubic.lean](TraceCriterion/WeilCubic.lean) (`four_point_cubic_uniqueness`, `weil_cubic_relation_soundness`, `weil_cubic_relation_converse`) and [AuditWeilCubic.lean](AuditWeilCubic.lean) (`4,398` build jobs, exit `0`, standard Lean axioms only).

---

## 2. Verified Lean 4 Formalization

- **Toolchain:** Lean `4.36.0` (`leanprover/lean4:v4.36.0`), Lake `5.0.0-src+611c117`, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0).
- **Build & audit status:** Clean `lake clean traceCriterion && lake build` (`4,396` jobs, exit `0`), all 8 `Audit*.lean` scripts passed with exit `0`, zero `sorry`/`admit`/`axiom`/`native_decide`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all 59 audited declarations.
- **Key modules & results** (full statements and axioms in [CLAIM_MAP.md](CLAIM_MAP.md), build log in [BUILD_LOG.txt](BUILD_LOG.txt)):
  - **Core trace & residue equivalence:** [Signs.lean](TraceCriterion/Signs.lean), [SplitTrace.lean](TraceCriterion/SplitTrace.lean), [RootFree.lean](TraceCriterion/RootFree.lean), [TraceResidue.lean](TraceCriterion/TraceResidue.lean) (`quotient_character_criterion_half`, `quintic_cubic_quotient_character_criterion`, `quintic_cubic_trace_eq_five_iff_remainder_coeffs`, plus formal guard counterexamples).
  - **Newton companion-matrix trace formulas:** [NewtonMatrix.lean](TraceCriterion/NewtonMatrix.lean), [Newton.lean](TraceCriterion/Newton.lean) (`quintic_quotient_trace_mk`, `quintic_cubic_trace_from_remainder`).
  - **Conic uniqueness, norm incidences, Frobenius & divisor descent:** [Conic.lean](TraceCriterion/Conic.lean), [Descent.lean](TraceCriterion/Descent.lean), [NormIncidence.lean](TraceCriterion/NormIncidence.lean), [NormDescent.lean](TraceCriterion/NormDescent.lean) (`six_point_normalized_uniqueness`, `six_point_frobenius_descent`, `monic_divisor_descends_of_splits`, `adjoinRoot_trace_map`, `norm_quintic_coefficients_descend_ext`).
  - **Elliptic-curve group soundness & supplied-relation converse:** [AffineZeros.lean](TraceCriterion/AffineZeros.lean), [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean), [ConicNormalize.lean](TraceCriterion/ConicNormalize.lean), [RelationConverse.lean](TraceCriterion/RelationConverse.lean) (`norm_residual_points_sum_target`, `norm_quintic_relation_soundness`, `norm_quintic_relation_soundness_ext`, `distinct_affine_relation_normalized_converse`).

---

## 3. Empirical Benchmarks & Artifacts

| Artifact | Purpose | Key Result |
|---|---|---|
| [CHARACTER_TRACE_EXPERIMENT.md](CHARACTER_TRACE_EXPERIMENT.md) | Pre-registered protocol (frozen before timings) | 22-target corpus (`SHA-256: 33e6cb92...`), strict `{p, target, d, constants}` worker boundary |
| [candidate_certificates.json](candidate_certificates.json) | Test-only certificates from [certify_candidates.py](certify_candidates.py) | 11/11 oracle-positive targets certified, 0 discrepancies |
| [CHARACTER_TRACE_RESULTS.md](CHARACTER_TRACE_RESULTS.md) | Matched A/B/C benchmark & cost ledger | 402/402 runs, 0 mismatches; Arm A 70/110 vs Arms B/C 0/110 (Stage 1), 0/24 all arms (Stage 2) |
| [character_trace_raw_results.jsonl](character_trace_raw_results.jsonl) | Append-only raw per-invocation log | Full timing, gate counts, RSS, and verification fields |
| [ALGEBRAIC_SOLVER_COMPARISON.md](ALGEBRAIC_SOLVER_COMPARISON.md) | `msolve` vs `cvc5-gpl` vs MITM & sweeps | `msolve` 10–20× faster & $p$-invariant (`0.035 s` up to 30-bit $p$); $\deg_{\text{eq}}=2(\deg H - 4)$; MITM 3,900× faster at `p=8467`; GLV 100% lifting & 3× fewer log vars |
| [algebraic_solver_results.json](algebraic_solver_results.json) | Raw JSON from [algebraic_solver_experiment.py](algebraic_solver_experiment.py) | Corpus MITM, `msolve` 1t/8t, Axis 1 ($p$), Axis 2 ($\deg H$), GLV $H(X^3)$ |

---

## 4. Integrity & Reproduction

- **Lean source manifest:** `sha256sum -c SOURCE_MANIFEST.sha256` (38 files).
- **Experiment artifact manifest:** `sha256sum -c EXPERIMENT_MANIFEST.sha256` (11 files).
- **Re-verify Lean:** `lake clean traceCriterion && lake build` followed by `lake env lean Audit*.lean`.
- **Re-run experiments:** `python3 certify_candidates.py`, `python3 character_trace_benchmark.py`, `python3 algebraic_solver_experiment.py` (using `.pylibs` and `.mamba_solvers`).
