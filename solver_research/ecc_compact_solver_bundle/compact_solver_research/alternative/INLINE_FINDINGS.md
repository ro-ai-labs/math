# Four-input compact-circuit solving

## Result and scope

The compact raw-Dickson quintic formulation now has executed **unknown-input
solutions** on the two smallest existing fixtures. The alternative encoding
declares only `(a2,a1,s,t)` as field variables and translates the compact
arithmetic graph directly into shared native finite-field expressions. It
does not name each circuit wire as an auxiliary variable.

The solver receives no conic parameters, endpoint choices, decomposition
table, expected answer or expanded actual-base membership polynomial.
Only `p`, the target, `d` and the raw-fiber constants determine assertions.
The explicit small point base is consulted only after SAT to reconstruct
and independently verify the signed five-point witness.

This establishes solving of the compact **raw-fiber** condition on tiny
instances. It does not establish a performance improvement, a scaling law,
full-size unknown-input solving or any private-scalar recovery.

## Encoding

The source imports `build_quintic_circuit` from the preceding research and
topologically translates each node:

- Input node: one of four native field variables.
- Constant node: a native field constant.
- Product node: a multiplication of previously constructed expressions.
- Linear node: a native linear combination of previous expressions.

The five membership remainder expressions are asserted to equal zero.
Repeated native subexpressions remain shared. There are four **user-declared**
variables and five asserted equations. This is not a claim that the solver
internally works with four machine values or never expands polynomials.
Its internal normalization and elimination costs remain uncontrolled.

Every target satisfies the public chart precheck `H(x(R)) != 0`. Therefore
the previously reviewed converse applies: a monic quintic dividing the
squarefree split raw membership polynomial has five distinct rational roots;
the norm relation forces the signed lifts to actual curve points.

For a small-instance comparison, `expanded_remainder` evaluates the same
graph in a four-variable polynomial ring and simplifies its five outputs
before native translation. This permits symbolic cancellation; it does not
replace raw fibers by the smaller, explicitly enumerated actual-point base.

## Initial six-target encoding comparison

Targets were the first two unchanged uniform targets from each old fixture
plus their separately labelled previous positive controls. No new target
selection was conditioned on solver success.

Both modes were tested with the default and split native CVC5-GPL backends,
under a two-second internal limit and 2.5-second external process cap.

| Encoding / backend | SAT | UNSAT | UNKNOWN | Total wall time |
|---|---:|---:|---:|---:|
| Shared inline / default | 1 | 0 | 5 | 12.094 s |
| Shared inline / split | 3 | 3 | 0 | 1.984 s |
| Simplified output polynomials / default | 2 | 1 | 3 | 11.962 s |
| Simplified output polynomials / split | 3 | 3 | 0 | 1.720 s |

All 16 completed outcomes matched the independent primary-domain oracle.
Every SAT model passed original group-sum and actual-base checks. UNKNOWN
results remain unresolved; the initial run did not capture their native
reason. Current source adds reason reporting, with no change to assertions.

For `p=823`, `d=4`, two raw fibers give `deg(H)=8`. The simplified outputs
have maximum total degree 8 and approximately 467 monomials across the five
equations. For `p=433`, `d=7`, one raw fiber gives `deg(H)=7`; the output
degree is 6 with approximately 241 terms. Counts vary slightly by target
because a coefficient may vanish. These degrees are higher than the earlier
actual-base expansions, whose degrees were 2 and 4.

The native split backend returned the same valid model as earlier in the
first `p=433` uniform case:

```text
R = (366,79)
(a2,a1,s,t) = (299,242,248,128)
[(156,196),(159,357),(275,216),(304,201),(325,217)] sums to R.
```

Its parameters were solver outputs, not supplied hints.

Data: `inline_quintic_results.json`. Implementation:
`inline_quintic_solver.py`.

## Shared 22-target progression

The later matched run used the independent corpus from
`../baseline/compact_solver_corpus.json`, applying only the inline/split
mode. All prior first-six uniform targets and positive controls were
retained for the two smallest fixtures. Four unchanged uniform targets from
each larger existing fixture extended the progression.

| Field | d / fibers | Actual base size | Targets | Completed primary outcomes | Unresolved | Wall time |
|---|---|---:|---:|---|---:|---:|
| 823 | 4 / 2 | 10 | 7 | 1 SAT, 6 UNSAT | 0 | 3.993 s |
| 433 | 7 / 1 | 12 | 7 | 6 SAT, 1 UNSAT | 0 | 0.881 s |
| 8,467 | 4 / 3 | 16 | 4 | none | 4 native UNKNOWN, reason TIMEOUT | 8.234 s |
| 131,371 | 4 / 10 | 30 | 4 | none | 4 external timeouts | 10.029 s |

All 14 completed outcomes agree with the independent primary oracle. The
eight unresolved cases contain both SAT and UNSAT ground truths; none is
classified as a negative answer. Five of the seven recovered models come
from uniform targets; two come from labelled positive controls.

The native UNKNOWN reason for the four `p=8467` rows is
`UnknownExplanation.TIMEOUT`. At `p=131371`, the 2.5-second external cap
terminated the worker before a native result was returned. Timings include
graph construction, native expression construction, solving, any successful
lifting and verification, and process overhead.

Field size and raw membership degree change together in this progression.
It therefore does not isolate a cause for the performance decline. The run
was also conducted in a shared workspace where other agents could consume
CPU concurrently. These are one-pass bounded observations, not isolated
benchmark estimates.

### Run provenance

The first pass retained the 14 small-fixture rows, then stopped because the
native unknown-reason object was an enum and not JSON serializable. After
converting it to text, the remaining eight targets were resumed. The saved
14 rows were preserved. One additional unresolved invocation of
`p8467_uniform_0` was not retained and is explicitly disclosed in the JSON;
it is excluded from the per-row timing aggregates. Historical six-target
results were not rewritten.

Data: `compact_inline_matched_results.json`. Runner:
`run_matched_inline.py`.

## Reproduction

The previous bundle dependencies are reused: SymPy 1.14.0, python-flint
0.9.0, and **cvc5-gpl 1.4.2**. The ordinary cvc5 wheel alone is not the
tested finite-field backend.

```bash
python compact_solver_research/alternative/inline_quintic_solver.py \
  --timeout 2 --output inline_rerun.json

python compact_solver_research/alternative/run_matched_inline.py \
  --timeout 2 --output matched_inline_rerun.json
```

The native backend may allocate or expand intermediate polynomials even
though the frontend stays compact. No full-size unknown-parameter case was
run. The source invokes no scalar-extraction procedure.
