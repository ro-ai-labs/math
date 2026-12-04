# Character-Trace Relation Search Experiment Protocol

**Status:** Frozen pre-registration protocol recorded before any timed solver runs.
**Date:** 2026-12-04

## 1. Objective

Measure whether adding the formally proved quadratic-character condition (in either trace form or residue-identity form) improves unknown-input solving of the compact quintic Dickson circuit over the control membership-only encoding on the frozen 22-target corpus.

## 2. Environment Pins

- **Python:** 3.10.12
- **Platform:** `Linux-6.18.58.1-microsoft-standard-WSL2-x86_64-with-glibc2.35` (16 logical CPUs)
- **Packages:** `cvc5-gpl==1.4.2`, `python-flint==0.9.0`, `sympy==1.14.0` (isolated in `.pylibs`)
- **Backend:** `QF_FF`, `ff-solver=split`, `produce-models=true`, fixed `seed=20261204`, single-threaded sequential worker execution.

## 3. Frozen Corpus

- **File:** `solver_research/ecc_compact_solver_bundle/compact_solver_research/baseline/compact_solver_corpus.json`
- **SHA-256:** `33e6cb925d153c4e64200a1465fa589e20a229b39465b28b47d1972bdc11ca9b`
- **Size:** 22 targets across 4 fixtures (`p823`: 7, `p433`: 7, `p8467`: 4, `p131371`: 4), preserving the distinction between the 20 uniform targets and the 2 labelled positive controls (`p823` and `p433`).
- **Domain guard:** All 22 targets satisfy `H(x(R)) != 0`. Restricted distinct-abscissa oracle has 11 SAT and 11 UNSAT targets (complete five-sum objective has 17 positives and 5 negatives).
- **Pre-timing certification:** Before timing, all 11 oracle-positive witnesses will be independently certified as normalized conic candidates in `candidate_certificates.json` (test-only metadata, never passed to the solver).

## 4. Matched Solver Arms

All three arms share the exact same inline quotient-circuit representation over the 4 declared finite-field inputs `(a2, a1, s, t)` with `a0 = y_R*(s*r + t) - r^3 - a2*r^2 - a1*r`, monic quintic `C = (a^2 - (X^3 + 7)*b^2) / (X - r)`, and `H = prod_j (D_d - c_j)`. Arms B and C share the exact same binary-squaring `QuinticResidueRing` exponentiation for `V = (X^3 + 7)^((p-1)/2) mod C`.

| Arm | Name | Asserted Constraints | Equations |
|---|---|---|---:|
| **A** | Control | Five coefficients of `H mod C` equal `0` | 5 |
| **B** | Character trace | Arm A + `Tr(V) = 5` via shared Newton trace formulas | 6 |
| **C** | Residue identity | Arm A + `v_0 = 1, v_1 = v_2 = v_3 = v_4 = 0` (`V = 1`) | 10 |

## 5. Strict Worker Boundary & Verification

- Worker input is strictly `{p, target, d, constants}` (plus arm, timeout, seed). No point lists, root lists, oracle outcomes, witnesses, or candidate coefficients are passed to the worker.
- On `sat`, the worker extracts `(a2, a1, s, t)`, evaluates the circuit, factors only the returned degree-5 `C` via FLINT `nmod_poly.roots()`, reconstructs the 5 signed ordinates `y_i = -a(x_i)/b(x_i)`, and independently checks: norm identity, anchor incidence, monicity/degree/squarefreeness, `C(r) != 0`, nonzero denominators, `y_i^2 = x_i^3 + 7`, `D_d(x_i) in constants`, and original elliptic-curve group sum `sum P_i = R`.

## 6. Execution Schedule & Budgets

Workers run **sequentially** (one process at a time, no concurrent heavy CPU load). Arm execution order rotates deterministically across repetitions:
- Rep 0: `(A, B, C)`
- Rep 1: `(B, C, A)`
- Rep 2: `(C, A, B)`
- Rep 3: `(A, C, B)`
- Rep 4: `(B, A, C)`

1. **Stage 1:** All 22 targets × 3 arms × 5 paired repetitions = 330 invocations. Internal `tlimit-per = 2000 ms`, external worker cap = `2.5 s`.
2. **Stage 2:** All 8 targets from the previously unresolved larger fixtures (`p8467`, `p131371`) × 3 arms × 3 paired repetitions = 72 invocations. Internal `tlimit-per = 10000 ms`, external worker cap = `12.0 s`.
3. **Total wall-clock budget cap:** 30 minutes maximum; every finished row is flushed immediately to append-only JSONL (`character_trace_raw_results.jsonl`).

## 7. Recorded Per-Invocation Metrics

- `input_id`, `p`, `kind`, `arm`, `repetition`, `arm_order`, `seed`, `stage`, `tlimit_seconds`, `external_cap_seconds`
- `status` (`sat`, `unsat`, `unknown`, `timeout`, `error`, `worker_exit`), raw `reason_unknown`
- `circuit_build_seconds`, `native_expression_build_seconds`, `solve_seconds`, `lifting_verification_seconds`, `total_seconds`, `wall_seconds`
- `verification_before_cap` (bool), `verified_relation` (bool)
- `circuit_nodes`, `circuit_multiplications`, `equations`, `named_auxiliary_variables`
- `peak_rss_kb` (from worker `resource.getrusage(RUSAGE_SELF).ru_maxrss` when worker finishes before cap; `null` on external timeout)
- `parameters`, `quintic_coefficients`, `reconstructed_points` (on verified SAT)

## 8. Predeclared Continuation Criteria

- **Continue** to held-out testing if Arm B or C reproducibly completes more uniform instances at the same budget (especially on `p8467`/`p131371`) without correctness failures, OR achieves roughly 2× lower total verified-relation time on paired SAT instances with no material completion or memory regression.
- **Stop / disable by default** if both B and C are consistently slower or fail to improve completion, documenting the observed bottleneck.
- **Inconclusive** if confounded, naming the concrete confound and one bounded follow-up.
