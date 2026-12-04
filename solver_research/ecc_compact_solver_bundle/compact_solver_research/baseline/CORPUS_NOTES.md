# Matched corpus for compact quotient-circuit solving

This corpus concerns point decomposition on `y²=x³+7`. It contains no
private-scalar challenge or extraction procedure.

## Selection

All 14 inputs from the previous native-conic benchmark are preserved:
six uniform targets and one separately labelled selected positive for each
of `p823` and `p433`. The progression adds the first four targets from each
previously saved uniform stream at `p8467` and `p131371`. No new target was
constructed by summing a preferred witness, and no existing target was
replaced to improve success rates.

| Field | d | Fibers | Actual points | Actual x values | Raw x roots | Targets |
|---|---:|---:|---:|---:|---:|---:|
| 823 | 4 | 2 | 10 | 5 | 8 | 7 |
| 433 | 7 | 1 | 12 | 6 | 7 | 7 |
| 8467 | 4 | 3 | 16 | 8 | 12 | 4 |
| 131371 | 4 | 10 | 30 | 15 | 40 | 4 |

All targets are affine curve points and satisfy `H(x(R)) != 0`, where
`H=product_j(D_d-c_j)`. There are therefore no primary-guard exclusions in
this corpus. Actual factor bases retain both signs of every lifting raw
coordinate. All raw roots are distinct, satisfy their membership condition,
and their count equals the monic membership polynomial's degree; thus the
recorded membership polynomials are split and squarefree.

## Independent expected outcomes

The test oracle enumerates all combinations of five distinct actual
x coordinates, with all 32 sign choices, and computes their elliptic-group
sums. This uses 32, 192, 1,792 and 96,096 tuples for the four fixtures.
Only sums that pass the target guard belong to the generic primary support.

| Field | Generic primary support size | Corpus primary SAT | Corpus complete positives |
|---|---:|---:|---:|
| 823 | 32 | 1 / 7 | 5 / 7 |
| 433 | 176 | 6 / 7 | 7 / 7 |
| 8467 | 1,698 | 2 / 4 | 3 / 4 |
| 131371 | 70,086 | 2 / 4 | 2 / 4 |

Total: **11 primary SAT and 11 primary UNSAT**. The complete point-sum
problem has **17 positive and 5 negative** targets. Primary UNSAT must not
be confused with a complete negative, since repeated-x decompositions are
outside the primary chart.

Both the pair-table and triple-table complete references are executed on
every target. Their outcomes agree. Every saved reference witness and every
saved primary-oracle witness is checked by the separate Fermat-inversion
group verifier.

## Input boundary and timing

The compact solver needs only `p`, `target`, `d`, and `constants`. Actual
points can separately be supplied to witness verification. Expected statuses,
oracle witnesses and complete-baseline witnesses must not be solver inputs.

Both complete reference methods record table construction, retained Python
object sizes, query arithmetic counts, query times, and separate witness
verification times. The recorded times are one pass, not medians. Agents ran
concurrently, so short timings may contain scheduling noise; the p823
triple-table sum includes a visible outlier. Do not infer small performance
differences from these values. Retained object sizes are not peak process
memory. Oracle work is test preparation, not solver preprocessing.

The added expanded actual-base systems may reach total degrees 8 and 22,
respectively. Expanded equation formation should be separately timed and
capped; compact graph construction does not perform that expansion.

## Files and reproduction

- `prepare_corpus.py`: deterministic generation and validation.
- `compact_solver_corpus.json`: full inputs and test metadata.

Run from the archive/workspace root:

```bash
SYMPY_GROUND_TYPES=python python compact_solver_research/baseline/prepare_corpus.py
```

The script imports the existing `Curve`, independent point-sum verifier and
complete `FiveSumIndex`. It reads the previous native input artifact and
the previously fixed baseline corpus, without modifying either.
