# Compact quintic solver: executed continuation

**4 December 2026.** Read `ecc_mathematical_analysis.md` for the mathematical
continuation and proofs. This file records the completed computational
work, including unresolved cases and provenance limitations.

## Main result

The compact raw-Dickson formulation now has unknown-input toy solutions.
This closes the previous experiment's gap between tiny expanded actual-base
solving and known-assignment evaluation of a compact raw-fiber circuit.
The compact solver has not shown useful scaling or recovered a private
scalar.

## Fixed matched corpus

All 14 prior small targets were retained: the first six uniform targets
per fixture and one explicitly labelled positive control per fixture.
The unchanged first four uniform targets from each of two larger saved
streams were added. All 22 satisfy the generic guard `H(x(R))!=0`.

The exact restricted-domain oracle enumerates signed point tuples with five
distinct x coordinates. The complete baselines also allow repetition and
cancellation. Expected outcomes and oracle witnesses are benchmark metadata,
not inputs to the solver.

| Field | d / fibers | Actual points | Actual x values | Raw roots | Restricted SAT targets |
|---|---|---:|---:|---:|---:|
| 823 | 4 / 2 | 10 | 5 | 8 | 1/7 |
| 433 | 7 / 1 | 12 | 6 | 7 | 6/7 |
| 8467 | 4 / 3 | 16 | 8 | 12 | 2/4 |
| 131371 | 4 / 10 | 30 | 15 | 40 | 2/4 |

There are 11 restricted SAT and 11 restricted UNSAT target instances. The
complete five-sum objective has 17 positives and five negatives. The two
complete reference searches agree on every target.

## Inline compact circuit

The inline encoding declares only `(a2,a1,s,t)` to cvc5-gpl 1.4.2 and
translates all other wires into shared finite-field expressions. No huge
univariate membership polynomial is expanded before translation. The
solver's own internal polynomial processing is not controlled by this
representation and may expand expressions.

The matched run used the split finite-field backend, a two-second internal
limit and a 2.5-second external process cap per query.

| Field | Outcomes | Total recorded wall time |
|---|---|---:|
| 823 | 1 SAT, 6 UNSAT | 3.993 s |
| 433 | 6 SAT, 1 UNSAT | 0.881 s |
| 8467 | 4 UNKNOWN, reason TIMEOUT | 8.234 s |
| 131371 | 4 external timeouts | 10.029 s |

All 14 completed outcomes agree with the exact restricted-domain oracle.
All seven SAT models reconstruct valid signed points and pass original group
addition. Five of those models concern unchanged uniform targets; two
concern labelled positive controls. Every unresolved row remains unresolved,
including rows whose test oracle knows a valid decomposition.

These are one-pass measurements during concurrent work. Field size and raw
membership degree change together; this progression does not isolate a
scaling exponent or a causal source of the slowdown. The tiny baseline
timings include a scheduling outlier and should not support close ratios.

## Other encodings

Two root implementations keep either every active gate or only multiplication
gates as named auxiliary variables. Both prune unused diagnostic nodes and
omit the algebraically redundant norm-division remainder assertion. Their
worker input is exactly `{p,target,d,constants}`; the worker does not have
an explicit base or a root list. After SAT it factors only the returned
degree-five polynomial, reconstructs the signed points, and verifies raw
membership and original group addition. The harness separately checks the
actual base.

Sixteen bounded comparisons on four old targets produced eight SAT, two
UNSAT and six native UNKNOWN/TIMEOUT outcomes. All completed outcomes match
the reference. The split backend completed all eight of its comparisons;
the default backend completed only the two runs for the p433 selected
positive control. Naming fewer gates did not produce a material improvement
in this small sample.

The alternative implementation also compared inline expressions with
symbolically simplified output polynomials on six old targets. Both split
encodings completed all six. The raw-output degrees were eight at p823 and
six at p433, versus two and four for the previous actual-base equations.
Eight default-backend UNKNOWN outcomes were retained without historical
reason strings; they must not be relabelled UNSAT.

## The tested occupancy-trace constraint

For `W=D_d mod C`, multiplication by W in the quotient algebra has five
eigenvalues drawn from the fiber constants. With two fibers `c1,c2`, its
trace is `m*c1+(5-m)*c2` for some `m in {0,...,5}`. With one fiber the trace
is `5c`. This gives a valid redundant constraint without selecting any root.

Four paired products-only/split cases were run:

| Target | Without occupancy trace | With occupancy trace |
|---|---:|---:|
| p823 uniform index0, UNSAT | 0.559 s | 1.769 s |
| p823 selected positive | 0.567 s | 1.438 s |
| p433 uniform index0, SAT | 0.116 s | 0.145 s |
| p433 selected positive | 0.104 s | 0.116 s |

All results were correct, but the constraint was slower in this sample.
This tested occupancy trace is **different** from the later
quadratic-character trace in `ecc_mathematical_analysis.md`. The latter
was checked as a mathematical identity and was not benchmarked as an
unknown-input solver enhancement.

## Verification and incomplete review

Before an automated cybersecurity filter interrupted the independent-review
agent, it saved `review_arithmetic.py` and its result JSON. Those checks
cover 60 parameter assignments across six fields, including secp256k1,
comparing the Dickson quotient DAG against a separate matrix recurrence and
Newton traces against multiplication-matrix traces. Six saved positive
sums and six negative perturbations were checked. The saved arithmetic
result reports zero failures.

The agent also sent interim source-inspection findings, but its final
independent review did not complete and no final `REVIEW.md` was produced.
This record therefore does not claim a completed independent review for
the continuation. The blocked review was not retried through another agent.

The subsequent quadratic-character proof is supplied explicitly by the
primary assistant, accompanied by 941 finite-polynomial subset checks.
It has not been formally checked by Lean or independently reviewed in this
turn.

## Provenance of serialization fixes

Both native harnesses initially encountered a JSON serialization issue:
`reason_unknown()` returns an enum. New captures convert that enum with
`str(...)`. The inline matched run preserved its first 14 saved rows and
resumed the last eight; one additional unresolved p8467 invocation was not
retained and is excluded from timing aggregates. The root named-gate first
attempt failed after its first UNKNOWN result before saving a timing row;
the complete 16-row run was then executed after the serialization fix.
No mathematical mismatch was involved in either failure.

## Reproduction

The archive includes the prior dependency snapshot, new source/results,
the exact 22-target corpus, the mathematical note and a hash manifest.
Use the pinned requirements, which include `cvc5-gpl`, rather than the
ordinary cvc5 wheel.

```bash
python verify_manifest.py
python reproduce_compact_solver.py
```

The bounded reproducer checks the quadratic-character identity and performs
one unhinted compact SAT and one unhinted compact UNSAT solve. It saves fresh
results separately. It does not execute scalar extraction or claim a
full-size unknown-input solve.
