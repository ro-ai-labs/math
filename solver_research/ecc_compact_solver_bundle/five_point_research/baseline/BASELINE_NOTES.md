# Dickson factor bases and complete five-sum baselines

## Public API

Import from `five_sum_baseline.py`:

```python
base = FiveBase(fixture, d, fiber_parameters)
# Or use the deterministic size-selection rule:
base = FiveBase.auto(fixture)

index = FiveSumIndex(base, mode="pair_table", chunk_size=64)
witness, stats = index.query(target)
```

`FiveBase` exposes `p`, `n`, `curve`, `G`, `d`, `fiber_parameters`, `constants`
(`cs` alias), `points`, `pointset`, `negative_points`, `reps`, and `labels`.
Each representative is the point with the smaller y-coordinate; labels map
its two signs to `(representative_index, 1)` and `(representative_index, n-1)`.

The factor base is the actual set of curve points satisfying a union of
generic norm-one Dickson fibers. Coordinate roots are enumerated through
an exact-order torus kernel, then y-lifts are checked in the base field.
No point-to-scalar table or scalar-generated point labels are used.

`FiveBase.auto` selects the closest actual point count to `(120*n)^(1/5)`
among divisors `4 <= d <= min(256,ceil(2*target))` and up to twelve generic
fibers. Ties prefer fewer fibers, then smaller d. The resulting explicit
parameters are recorded; no claim that this family is uniformly optimal is made.

`make_instance(fixture,target_count=64)` returns `(base,targets,corpus)`.
Targets use seed `p+271` and uniform rejection sampling of nonidentity
curve points from coordinates. Their discrete logarithms are not generated.

## Exact benchmark problem

Find any five points of the same B satisfying

`R = P1+P2+P3+P4+P5`.

Repeated points, opposite pairs, and intermediate identity points are allowed.
Every reported witness is checked by independent chord/tangent arithmetic
using Fermat inversion. A negative answer is returned only after complete search.

### Pair-table method

Construct a hash table of all unordered pair sums, including repeated points.
Then enumerate every unordered triple `i<=j<=k` and look up its residual
`R-Pi-Pj-Pk` in that table. This uses O(M^2) stored entries and O(M^3)
worst-case query work. All residual levels use the shared batch-addition code.

The exposed generator

```python
triple_residual_batches(base, target, chunk_size=64, stats=stats)
```

yields lists of index triples and their residual points, allowing a dedicated
pair-membership oracle to use exactly the same outer search. It requires no
pair-sum table. Its statistics count arithmetic computed in a batch even if
the consumer finds a solution before inspecting the final batch fully.

### Triple-table method

Construct the full pair table and a table of every unordered triple sum.
For each distinct pair sum S, look up `R-S` in the triple table. This uses
O(M^3) setup/storage and O(M^2) worst-case online work. Keeping one witness
per sum is sufficient for the agreed one-solution objective.

Neither method has a separate direct-three-sum shortcut. They both retain
the cancelling-point cases required by the complete five-sum problem.

## Fixtures

| Group bits | d | Fibers | Actual points M | Coordinate roots |
|---:|---:|---:|---:|---:|
| 10 | 4 | 2 | 10 | 8 |
| 14 | 4 | 3 | 16 | 12 |
| 18 | 4 | 10 | 30 | 40 |
| 20 | 4 | 8 | 36 | 32 |
| 24 | 29 | 2 | 64 | 58 |
| 28 | 44 | 3 | 106 | 132 |

Exact coordinates and constants are in `five_base_fixtures.json` and in
the combined `five_sum_corpus.json`.

## Executed validation

Each of the six fixtures used 64 identical public targets and three timing
repetitions per method. Both complete methods agreed on all 384 targets;
every returned witness was independently verified. No timeout or incomplete
negative answer occurred.

On the smallest curve, an independent five-step reachability enumeration
was compared against both methods for all 829 group targets, including O.
Exactly 699 targets were reachable; both methods returned exactly those
targets, with zero correctness failures.

The results include all setup costs, query work, successes, complete negative
answers, and retained index-object memory. Memory is the retained Python
object graph, not process peak RSS. Timings are local shared-machine
measurements, with individual samples retained in the JSON.

## Reproduction

```bash
python five_sum_baseline.py --bits 10,14,18,20 --targets 64 --repeats 3 --output-prefix first_pass
python five_sum_baseline.py --bits 24,28 --targets 64 --repeats 3 --output-prefix larger_pass
```

Combined outputs are `five_sum_results.json` and `five_sum_corpus.json`.
These are complete reference relation finders, not new ECDLP algorithms.
No private scalar is recovered by these benchmarks. Repeated/cancelling
relations may fail to add matrix rank in a later index-calculus pipeline;
raw witness counts should not be equated with independent useful relations.
