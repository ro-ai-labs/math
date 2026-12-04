# Character-Trace Relation Search Benchmark Results

**Date:** 2026-12-04  
**Protocol:** [CHARACTER_TRACE_EXPERIMENT.md](CHARACTER_TRACE_EXPERIMENT.md) (frozen before timings)  
**Raw Data:** [character_trace_raw_results.jsonl](character_trace_raw_results.jsonl) (402 rows, append-only)  
**Certificates:** [candidate_certificates.json](candidate_certificates.json) (test-only metadata, 11/11 certified)

---

## 1. Executive Decision: **STOP / Disable Character-Trace Heuristics by Default**

Under the predeclared continuation criteria, **both quadratic-character additions (Arm B: $\operatorname{Tr}(V)=5$ and Arm C: $V=1$) are decisively rejected** for the inline `cvc5-gpl` `split` solver:

- **Stage 1 (2s internal / 2.5s external cap, 110 runs per arm):** Arm A (control) completed **70/110** runs (all 14 `p433`/`p823` targets × 5 reps, 100% oracle agreement, 35/35 independently verified SAT relations). Arm B completed **0/110** and Arm C completed **0/110** — every single B and C invocation hit the 2.5s external cap inside `solver.check()`.
- **Stage 2 (10s internal / 12s external cap, 24 runs per arm on `p8467`/`p131371`):** All three arms completed **0/24** runs (Arm A hit `UnknownExplanation.TIMEOUT` on `p8467` and external cap on `p131371`; Arms B and C hit external cap on all 24 runs).
- **Correctness:** Zero oracle mismatches and zero verification failures across all 402 invocations.

These constraints are mathematically sound and equivalent under the stated guards (formally proved in Lean via `quintic_cubic_trace_eq_five_iff_remainder_coeffs`), and both are redundant on valid prime-field normalized conic candidates. In `cvc5-gpl`'s `split` backend, however, the sequential squaring depth of $V = (X^3+7)^{(p-1)/2} \bmod C$ blows up the inline nonlinear gate count by 4.4×–20.5× and prevents the solver from finishing even the smallest `p=433` instances.

---

## 2. Environment & Provenance

- **Host:** `Linux-6.18.58.1-microsoft-standard-WSL2-x86_64-with-glibc2.35`, 16 logical CPUs, sequential single-worker execution.
- **Software:** Python `3.10.12`, `cvc5-gpl==1.4.2`, `python-flint==0.9.0`, `sympy==1.14.0`.
- **Solver flags:** `QF_FF`, `ff-solver=split`, `produce-models=true`, `seed=20261204`.
- **Corpus:** `solver_research/ecc_compact_solver_bundle/compact_solver_research/baseline/compact_solver_corpus.json` (`SHA-256: 33e6cb925d153c4e64200a1465fa589e20a229b39465b28b47d1972bdc11ca9b`).
- **Pre-timing certification:** [certify_candidates.py](certify_candidates.py) solved the 6-point linear incidence system for all **11/11** oracle-positive targets (`discrepancies = 0`), independently verifying the signed anchor and 5 residual incidences, full polynomial norm identity, monicity/degree/squarefreeness, $C(r) \ne 0$, nonzero denominators, reconstructed signs, factor-base membership, elliptic-curve group sum, and fixture splitting/squarefreeness/nonzero-cubic guards.
- **Historical note preserved:** The earlier independent solver review referenced in [ecc_compact_solver_results.md](ecc_compact_solver_results.md) was interrupted and never completed; this report covers only the newly executed matched A/B/C experiment.

---

## 3. Matched Completion & Cost Tables

### 3.1 Overall Summary by Stage and Arm

| Stage | Arm | Runs | Completed | SAT (Verified) | UNSAT | `unknown` (TIMEOUT) | External Timeout | Oracle Mismatches | Total Wall Time |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Stage 1 (2s / 2.5s) | **A (control)** | 110 | **70** | 35 (35) | 35 | 20 | 20 | 0 | 130.02 s |
| Stage 1 (2s / 2.5s) | **B (trace)** | 110 | **0** | 0 (0) | 0 | 0 | 110 | 0 | 275.57 s |
| Stage 1 (2s / 2.5s) | **C (residue)** | 110 | **0** | 0 (0) | 0 | 0 | 110 | 0 | 275.57 s |
| Stage 2 (10s / 12s) | **A (control)** | 24 | **0** | 0 (0) | 0 | 12 | 12 | 0 | 267.46 s |
| Stage 2 (10s / 12s) | **B (trace)** | 24 | **0** | 0 (0) | 0 | 0 | 24 | 0 | 288.33 s |
| Stage 2 (10s / 12s) | **C (residue)** | 24 | **0** | 0 (0) | 0 | 0 | 24 | 0 | 288.33 s |

Total sequential runtime for all 402 invocations: **1,525.3 s (25m 25s)**, within the 30-minute budget.

### 3.2 Stage 1 Breakdown by Fixture and Arm

All arms use 4 declared input variables and 0 named auxiliary variables (inline encoding). `cbuild` = Python DAG construction; `nbuild` = cvc5 native expression translation; `RSS` = worker `ru_maxrss` (measured on completed/non-killed runs; `—` when terminated at external cap).

| Fixture `p` | Arm | Outcomes (of runs) | Nodes | Muls | Eqs | `cbuild` med | `nbuild` med | `solve` med | `wall` med | Peak RSS med |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 433 | **A** | 30 SAT, 5 UNSAT | 50 | 18 | 5 | 0.50 ms | 2.60 ms | 0.0867 s | 0.3266 s | 88.4 MB |
| 433 | **B** | 35 timeout | 656 | 370 | 6 | 1.77 ms | 17.10 ms | — | 2.5052 s | — |
| 433 | **C** | 35 timeout | 645 | 363 | 10 | 1.74 ms | 16.81 ms | — | 2.5052 s | — |
| 823 | **A** | 5 SAT, 30 UNSAT | 58 | 23 | 5 | 0.59 ms | 2.87 ms | 0.4213 s | 0.6608 s | 90.2 MB |
| 823 | **B** | 35 timeout | 835 | 470 | 6 | 2.14 ms | 21.33 ms | — | 2.5051 s | — |
| 823 | **C** | 35 timeout | 824 | 463 | 10 | 2.13 ms | 20.94 ms | — | 2.5051 s | — |
| 8467 | **A** | 20 `unknown` | 113 | 43 | 5 | 0.69 ms | 4.37 ms | 2.0090 s | 2.2515 s | 116.0 MB |
| 8467 | **B** | 20 timeout | 994 | 540 | 6 | 2.43 ms | 24.91 ms | — | 2.5052 s | — |
| 8467 | **C** | 20 timeout | 983 | 533 | 10 | 2.39 ms | 24.58 ms | — | 2.5052 s | — |
| 131371 | **A** | 20 timeout | 373 | 198 | 5 | 1.43 ms | 11.13 ms | — | 2.5052 s | — |
| 131371 | **B** | 20 timeout | 1574 | 880 | 6 | 3.56 ms | 38.36 ms | — | 2.5052 s | — |
| 131371 | **C** | 20 timeout | 1563 | 873 | 10 | 3.54 ms | 38.46 ms | — | 2.5052 s | — |

### 3.3 Stage 1 Arm A: Uniform Targets vs. Positive Controls

| Target Subset | Expected | Runs | Completed | Unresolved | Completed `total` med | Completed `wall` med |
|---|---|---:|---:|---:|---:|---:|
| Uniform | SAT | 45 | 25 | 20 (10 `unknown`, 10 timeout) | 0.0911 s | 0.3281 s |
| Uniform | UNSAT | 55 | 35 | 20 (10 `unknown`, 10 timeout) | 0.4231 s | 0.6591 s |
| Selected positive control | SAT | 10 | 10 | 0 | 0.2648 s | 0.5108 s |

No paired SAT median comparison between A and B/C exists because B and C completed 0 SAT instances.

### 3.4 Stage 2 Breakdown (`p8467` and `p131371`, 10s internal / 12s external cap)

| Fixture `p` | Arm | Runs | Status | Reason | `wall` med |
|---:|---|---:|---|---|---:|
| 8467 | **A** | 12 | 12 `unknown` | `UnknownExplanation.TIMEOUT` | 10.2745 s |
| 8467 | **B** | 12 | 12 timeout | `external_cap_during_solve` | 12.0147 s |
| 8467 | **C** | 12 | 12 timeout | `external_cap_during_solve` | 12.0147 s |
| 131371 | **A** | 12 | 12 timeout | `external_cap_during_solve` | 12.0148 s |
| 131371 | **B** | 12 | 12 timeout | `external_cap_during_solve` | 12.0148 s |
| 131371 | **C** | 12 | 12 timeout | `external_cap_during_solve` | 12.0148 s |

---

## 4. Observed Bottleneck Diagnosis

1. **Construction/translation is not the bottleneck:** Even at `p=131371`, Arm B/C builds the DAG in `~3.6 ms` and translates it to `cvc5` finite-field terms in `~38.4 ms`. Every single timeout occurred **inside `solver.check()`** (`external_cap_during_solve`).
2. **Algebraic degree / multiplication-depth explosion in `cvc5`'s `split` backend:** Computing $V = (X^3+7)^{(p-1)/2} \bmod C$ requires $\lfloor \log_2((p-1)/2) \rfloor$ sequential quotient squarings plus multiplications (`363–880` scalar multiplications vs. `18–198` for Arm A). Inlining that chain into a 4-variable polynomial system causes the internal Gröbner/splitting engine to stall immediately — even on `p=433` where Arm A finishes in `87 ms`, and even preventing `cvc5`'s internal `tlimit-per` check from firing before the external process cap.
3. **Control Arm A itself hits a scaling wall by `p=8467`:** Even without character constraints, Arm A (`43` multiplications at `p=8467`, `198` at `p=131371`) cannot solve any of the 8 larger instances within 10s. Note that the four fixtures vary $p$ and $\deg H$ together (`8, 7, 12, 40`), so isolating $p$-scaling vs. $\deg H$-scaling requires a separate controlled sweep.

---

## 5. End-to-End Cost Ledger

Using the accounting identity:
$$\text{Total Cost} = \text{Setup} + \text{Relation Search / Collection} + \text{Linear Algebra} + \text{Target Handling}$$

| Component | What a compact $H$-circuit reduces | What remains unreduced / unmeasured |
|---|---|---|
| **Factor-base representation** | Avoids expanding $H = \prod_j (D_d - c_j)$ of degree $D = d \cdot |\text{constants}|$ into dense coefficients (reduces circuit size from $O(D)$ to $O(|\text{constants}| + \log d)$). | Does **not** reduce the number of lifting abscissae $B_x \le D$ or signed factor-base points $2 B_x$. Accounting for $P$ and $-P$, there are $B_x$ independent logarithm variables in the cyclic subgroup. |
| **Setup** | Eliminates explicit factor-base table construction for the solver worker. | Still requires choosing/verifying $H$ (splitting, squarefreeness, nonvanishing) if guarantees are needed. |
| **Relation search / collection** | Compresses the membership constraint into 5 polynomial equations in 4 unknowns `(a2, a1, s, t)`. | **Measured bottleneck:** Per-attempt solve cost already exceeds 10s at $p=8467$ ($B_x=8$, $D=12$) with 0% completion. Even if solved, each relation involves 5 points from $B_x$ variables; collecting $\ge B_x + O(1)$ independent relations requires enough reuse across relations (rank yield is **unmeasured** here). |
| **Linear algebra** | None. | Solving the sparse $B_x \times B_x$ linear system modulo the subgroup order $n$ costs $\tilde{O}(B_x^2)$ time and $O(B_x)$ memory (Wiedemann/Lanczos) — **unmeasured** here. |
| **Target handling** | Same 4-variable system applies to a target $R$. | Requires at least one valid 5-point decomposition of $R$ in the distinct-abscissa chart (existence/hit rate scales roughly as $\binom{B_x}{5} \cdot 2^5 / |E(\mathbb{F}_p)|$ heuristically, and is **not** guaranteed for arbitrary targets). |

---

## 6. Recommended Next Steps for Efficient Decomposition

1. **Keep Arms B and C disabled** for `cvc5-gpl` `split` solving.
2. **Isolate the Arm A bottleneck before changing constraints:** Sweep $p$ at fixed $\deg H$ and sweep $\deg H$ at fixed $p$, and compare `cvc5-gpl` against dedicated $\mathbb{F}_p$ Gröbner/F4 solvers (`msolve`, `Singular`, `Sage`) on both the 4-variable inline system and sparse auxiliary-variable formulations.
3. **Add a matched combinatorial baseline** (meet-in-the-middle 2+3 sum table on the exact distinct-abscissa objective, charging setup + query time) to establish the real performance bar any algebraic solver must beat.
