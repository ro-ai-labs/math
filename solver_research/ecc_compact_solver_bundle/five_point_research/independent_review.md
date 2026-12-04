# Review of the five-point decomposition experiments

## Scope and conclusion

This review covers only the existing `baseline/`, `circuit/`, and `divisor/`
artifacts. It examines point-sum equations, their mathematical assumptions,
stored witnesses, completeness, and benchmark accounting. It does not
implement, run, or assess a private-scalar extraction procedure. The reviewer
implemented the reference baseline earlier, so the baseline portion is a
consistency review rather than an independent authorship review; the circuit
and divisor methods were written by other agents.

No algebraic or witness-correctness error was found. The complete reference
methods and the circuit candidate use the same actual factor bases and target
prefixes. The conic experiment clearly separates its restricted primary
solver from its complete fallback. The executed candidates lose to the
complete reference methods on their reported samples. These experiments do
not establish an improvement in the complexity of point decomposition.

Three reporting qualifications matter:

1. The circuit timing JSON does not retain every timed witness, although its
   harness verifies witnesses before accepting them. The current source adds
   witness serialization; that source revision is newer than those timing
   records. A separate concrete circuit witness is available and was checked.
2. The conic candidate's reported membership-polynomial memory is only one
   component. Its complete fallback also retains a pair table. It must not be
   presented as the candidate's total memory.
3. Timeouts are censored observations. Circuit timeout rows are not negative
   answers. Conic primary timeouts are followed by separately timed, complete
   fallback searches.

## Read-only artifact checks performed

Existing Python source and JSON files were read; no existing solver or
benchmark module was executed or modified for this review. A short independent
arithmetic checker was evaluated against the stored artifacts. Its affine
addition uses Fermat inversion, and its Dickson evaluation uses the ordinary
linear recurrence rather than the candidates' binary circuit.

The checker verified:

- All 262 distinct factor-base point entries across the six baseline
  fixtures are on their stated curves, sign-closed, and in the recorded
  Dickson fibers. Each recorded coordinate-root count equals degree times
  the number of disjoint fibers.
- All 384 saved public targets are curve points. Baseline success and complete
  negative counts agree with the saved existence flags.
- A fresh five-step point-sum reachability computation for the smallest
  saved factor base has exactly 699 targets. Its answers agree with all 64
  stored target flags. The existing all-target harness additionally records
  agreement of both baselines on all 829 group elements.
- All five circuit cases use the exact saved target prefixes and the same
  field, actual base size, degree, and fiber count. All 33 noncensored method
  answers agree with the reference existence flags; seven method-query
  observations are correctly marked as timeouts. Every completed circuit
  absence visits exactly `binomial(M+2,3)` outer triples.
- All 134 saved divisor witnesses, including baseline witnesses, selected
  mechanism controls, and overlap-probe witnesses, satisfy their original
  group equation and actual base membership.
- The separately saved 24-bit circuit witness satisfies the original
  five-point group equation and its recorded Dickson membership conditions.

The saved baseline timing JSON contains existence outcomes, not every
returned witness. The source checks every positive witness after timing.
Consequently this review independently checks stored witnesses where they
exist and reviews the verification code elsewhere; it does not pretend that
unrecorded historical witnesses were reconstructed.

## Baseline completeness and fairness

`FiveBase` constructs the actual affine point set by enumerating the norm-one
torus fibers and checking square roots on `y²=x³+7`. Coordinate roots that do
not lift to the curve are excluded. Both signs of each valid point are kept.
The order used by all shared searches is deterministic. The point set is not
generated from a table of point logarithms.

The pair-table method stores all unordered pairs, with repetitions, and
streams all unordered triples, with repetitions. Every five-point multiset
admits such a partition. Intermediate identity points and cancelling pairs
are retained. Keeping a single pair witness per sum is sufficient for the
one-witness objective. The triple-table method retains all unordered triple
sums and examines every distinct pair sum; it is complete for the same
reason. Neither method inserts a separate three-point shortcut.

The two memory/time tradeoffs are therefore correctly described as
`O(M²)` retained table size with `O(M³)` worst-case online search, and
`O(M³)` retained table size with `O(M²)` online search. These are bounds in
the factor-base size, with table collisions potentially reducing the number
of distinct retained sums.

The reference run has six fixtures, 64 shared targets per fixture, and three
repetitions per method. There are no reference timeouts. Setup, online, and
verification times are separately recorded, as is common factor-base
construction. The memory counter measures the retained Python table object
graph, not peak process memory. Arithmetic counters include values computed
in a final batch even when an early solution prevents all of them from being
inspected.

## Circuit translation oracle

Let `R=(r,s)` be a nonidentity target and `P=(x,y)`. For `x != r`, the formula
used by the source is

\[
x(R-P)=\frac{rx(x+r)+14+2sy}{(x-r)^2}.
\]

This follows by expanding the usual chord formula on `y²=x³+7`. The oracle
evaluates the translated membership polynomial in

\[
\mathbb F_p[X]/(f)[Y]/(Y^2-X^3-7),
\]

and takes the quadratic norm. The modulus `f` is a squarefree product of
selected Dickson fibers and splits completely over the base field.

The norm-gcd lift assertion is valid here. If a candidate coordinate `x`
did not lift to the curve, adjoining `Y` would give a quadratic field. A
zero norm would force the translated membership value to be zero in that
field. But its defining membership polynomial splits over the base field,
while the translated coordinate has a nonzero `Y` coefficient
`2s/(x-r)²`; it therefore cannot equal any of those base-field roots.
The odd prime-order group excludes nonidentity points with `s=0` and
excludes curve points with `y=0`. Thus every norm-gcd root has a valid lift;
the source still tests both signs and verifies actual point membership.

The exception handling is correct. If `x(P)=r`, then `P=R` leaves the
identity, which is outside the factor base, while `P=-R` leaves `2R`.
The latter case is tested explicitly before removing the root `X-r`
from a modulus. An identity target is handled by any opposite pair.

The subfiber split uses `D_(2j)(X)=D_j(X)²-2`. Since the selected polynomial
already splits and excludes critical fibers, the required square roots
exist and the two children partition the parent's roots. The parameter
`leaf_degree=2` is a stopping preference, not a guarantee of degree two:
odd remaining factors prevent further splitting. The saved 24-bit and
28-bit cases correctly record maximum modulus degrees 29 and 11.

Both circuit variants use the exact shared outer-triple iterator and batch
size 64. No hidden pair-sum table exists in the circuit oracle. However,
it retains an explicit point set and polynomial coefficients; it does not
demonstrate storage independent of the fiber-root count. The short binary
Dickson circuit has logarithmically many algebra operations, but those
operations are polynomial arithmetic modulo a degree-dependent modulus.
The implementation also expands its input moduli. Neither a logarithmic
field-operation bound nor a fast general polynomial solver follows.

The batched circuit benchmark uses two targets per size and one timing run,
not the baseline's 64-target/three-repeat design. Its internally measured
pair-table row is the appropriate direct timing comparison. The first
three sizes also have a prior four-target run, which is a separate run,
not an additional independent repetition of the later benchmark. The
829-target control tests the complete pair oracle for both variants.
Five-point completeness follows from that exact oracle and the complete
outer enumeration, but only completed searches justify a negative answer.

## Conic/divisor solver

The primary method fixes `P`, `Q`, and `-R` and constructs

\[
F=a(X)+(sX+t)Y,
\]

where `a` is monic of degree three. Its norm has degree six, contains the
three fixed coordinate factors, and leaves a monic residual cubic. Requiring
that residual cubic to divide the appropriate squarefree actual-coordinate
membership polynomial produces the three parameter equations in the code.
The sign convention is correct: the six zero points of this pole-order-six
function sum to the identity, so the two fixed base points and the three
remaining points sum to `R`. Final original-group verification is still
performed.

The strict primary search excludes an identity target, a target whose
coordinate lies in the base, and decompositions with repeated x coordinates.
Its denominator handling is consistent with those restrictions. The full
factor base is sign-closed, so opposite points can occur in the general
problem even when the primary search excludes them. The complete fallback
is essential and its time is correctly included.

The overlap probe permits residual roots to coincide with fixed roots but
still requires three distinct residual coordinates. Its special zero-
denominator branch correctly lifts a fixed coordinate to the opposite
point: a common factor of `a` and `sX+t` contributes both signs. The primary
solver remains restricted, and the fallback preserves completeness.

The strict shared 10-bit case succeeds primarily on 1 of 32 uniform targets;
the second, separately labelled `p=433` fixture succeeds primarily on 15
of 32. Both match their separately computed restricted-support controls.
Their complete totals are respectively 29 and 32 successes after fallback.
The selected positive mechanism tests are explicitly excluded from uniform
performance metrics.

The overlap probe uses the first six targets of each earlier stream without
conditioning. It records four and five primary successes, plus two and one
primary timeouts. These timeouts are not counted as primary failures proved
by exhaustion. Complete fallback answers still agree with the reference.
Observed maximum input degrees rise from 2 and 4 in the strict cases to 6
and 8 in the overlap cases. These small-fixture observations do not imply a
degree or complexity bound for full-size parameters. In particular, this
implementation forms an expanded membership polynomial over actual x
coordinates; it does not solve the compact full-size Dickson circuit.

Candidate setup includes its fallback table. Its reported
`candidate_membership_polynomial_bytes` counts only the polynomial list;
add the fallback table and other retained state before making a total-memory
comparison. Temporary Groebner memory and peak RSS are unmeasured. Component
timers interrupted by a timeout need not sum to wall time; the top-level
primary and total wall timers include that elapsed work. Candidate query
times include final witness verification, whereas the standalone baseline
query timer excludes its separately performed verification. This small
asymmetry favors the baseline but cannot explain the observed large losses.

## Blocked-subtask artifact status

No `five_sum_recovery.py`, recovery result JSON, or any file whose name
contains `recovery` exists under `five_point_research/` at review time.
This agent wrote or executed no private-scalar extraction artifact for that
subtask. Only this review report was written during the narrowed review.

## Follow-up review: global conic, compact quintic, and native toy solver

This appendix extends the review to `divisor/zero_fixed_conic.py`, its saved
results and exported systems, `quintic/quintic_circuit.py`, its saved results
and full-field DAG, and `native_conic_solver.py` with its initial results.
It also checks the fourteen-record matched native input export. These are
point-decomposition artifacts. No scalar-recovery procedure was run.

### The global chart is mathematically valid

For five summands with distinct x coordinates and a finite target whose x
coordinate is outside the factor base, the six points consisting of the
summands and `-R` are distinct finite points. Their divisor minus `6[O]` is
principal exactly when their group sum is the identity. The space `L(6O)`
has basis `1,x,y,x²,xy,x³`, so a witnessing function has the form

\[
F=a(X)+(sX+t)Y,\qquad
a(X)=X^3+a_2X^2+a_1X+a_0.
\]

The coefficient of `X³` cannot vanish for a function with six finite zeros:
that would leave pole order at most five. Monic normalization therefore does
not lose a witness in this chart. For `R=(r,y_R)`, imposing `F(-R)=0` gives

\[
a_0=y_R(sr+t)-r^3-a_2r^2-a_1r.
\]

The four remaining parameters and the norm

\[
N=a^2-(X^3+7)(sX+t)^2=(X-r)C
\]

are formed correctly in both implementations. The quotient `C` is monic of
degree five. A five-coefficient remainder condition therefore describes the
required divisibility by `C`. The global primary solver has no outer fixed-
point or fixed-pair search. Its complete fallback remains a separate cost.

The expanded toy systems use the polynomial whose roots are the actual
factor-base x coordinates. The compact circuit instead uses the raw fiber
polynomial

\[
L(X)=\prod_j(D_d(X)-c_j).
\]

These polynomials are different: some raw Dickson coordinates do not lift to
the elliptic curve. Nevertheless, the compact condition has the correct
converse in its stated chart. The selected fibers make `L` squarefree and
completely split over the base field. Thus `C|L` implies five distinct
base-field roots of `C`. If a root `x` also made `b(x)=sx+t=0`, the norm
equation would force `a(x)=0`; consequently `(X-x)²` would divide `N`.
For `x != r`, this contradicts squarefreeness of `C`. Hence

\[
y=-a(x)/(sx+t)
\]

exists in the base field, lies on the actual curve, and has the required
Dickson membership. The five lifted points, together with `-R`, are precisely
the six zeros of the function, giving the original group relation.

The exception `x=r` must be excluded explicitly. The exported graph now
records the guard `C(r) != 0`. A stronger and inexpensive target precheck is
`L(r) != 0`; this makes the guard follow automatically from `C|L`. Independent
scalar Dickson evaluation confirmed this stronger precheck for all six saved
circuit controls, including the full-field control. For other targets the
five remainder equations alone should not be advertised as the complete
guarded chart. The optional constraint `w*C(r)=1` supplies the guard with one
additional variable and a quadratic equation in the named coefficient wires.
It is not included in the published 6,909-variable count.

### The compact DAG actually avoids the enormous expanded polynomial

The source never constructs the degree-`10*d` polynomial in the full-field
case. It evaluates the Dickson binary recurrence in a quotient of fixed
degree five, then multiplies the ten residue factors. Residue arrays have
five coefficient wires, and multiplication uses nine-entry convolution
arrays before reduction. The norm is separately represented by seven
coefficient wires. Linear expressions and products refer to previously named
nodes rather than expanding into monomials in the four original parameters.

The full-field implicit membership degree is
`7,267,616,299,148,320`. Parsing the saved graph independently gives:

| Component | Count |
|---|---:|
| Original parameter inputs | 4 |
| Product gates | 4,029 |
| Linear gates | 2,876 |
| Constant nodes | 8 |
| All nodes | 6,917 |
| Variables when every nonconstant gate is named | 6,909 |
| Gate equations plus five zero-output equations | 6,910 |
| Quotient-ring multiplication requests | 107 |
| Of those requests, squarings | 49 |

All references in the exported graph point to earlier nodes. The equation for
each product gate has degree two in its named input/output wires; each linear
gate has degree one. This degree statement is correct. It is not a degree-two
claim after eliminating the 6,905 auxiliary variables, nor a bound on solving
the four-parameter problem.

For fixed quotient degree, graph construction and known-assignment evaluation
use a number of field operations proportional to `log(d)` plus the number of
fiber factors, with ordinary finite-field bit costs in addition. This is a
valid compact representation bound. It gives no corresponding bound for
finding an assignment that makes the output vanish.

The saved graph after guard metadata occupies 190,734 JSON bytes. Recorded
retained sizes are 1,201,329 bytes for the node object graph, 1,496,853 bytes
for nodes together with the interning cache, and 469,948 bytes for the numeric
evaluation value array. These are component object-graph measurements, not
peak RSS or complete process memory. The nodes-only count is already included
in the nodes-plus-cache count and must not be added to it again.

The recorded full-field construction time is approximately 0.0118 seconds and
known-assignment evaluation time approximately 0.00472 seconds. They are
single local measurements of those operations. They exclude finding the
unknown parameters, and they are not relation-search timings.

### Actual toy solving versus planted controls

The distinction is preserved in the code and saved results:

- The `p=823`, `R=(85,175)` parameters `(529,204,534,129)` were obtained by
  solving the global four-parameter equations. The compact-DAG experiment
  subsequently reused that solved witness as a verification control.
- The other four toy DAG cases deliberately choose five known base points,
  compute their target sum, and interpolate the parameters. They test the
  representation but do not recover an unknown decomposition.
- The full-field case takes one previously sampled curve point from each of
  five torus fibers, computes their sum, and obtains parameters from a 5-by-5
  linear interpolation. It is an explicitly planted full-size control.

Independent checking verified all six controls by original group addition,
actual curve membership, and scalar Dickson membership evaluated through
companion-matrix exponentiation. The reconstructed norm equals `(X-r)C` in
each case. The saved full graph was evaluated directly on its stored positive
and negative assignments: the positive membership remainder is zero; the
negative perturbation gives the exact recorded nonzero remainder while norm
division remains exact. No unknown-input search was performed during this
review.

The earlier SymPy global run recovered no primary witness on either fixture's
first six uniform targets. The `p=823` six cases were completed unsatisfiable
answers for the restricted chart; the `p=433` six cases timed out. Both
continued to their complete fallback. The selected `p=823` positive was an
actual primary success; the selected `p=433` positive timed out in SymPy.
All twelve stored final witnesses in these rows and controls were checked
against their actual point sets and original group equations.

### Native backend adds genuine unknown-input toy recoveries

The later native finite-field backend changes the observed toy-solver result.
Its initial eight rows run two backends on four systems. Both backends return
the expected unsatisfiable result for the first `p=823` uniform target and
recover its selected positive. Both also recover the first unconditioned
`p=433` uniform target and its separately labelled selected positive.

For example, the native solver obtains

\[
(a_2,a_1,s,t)=(299,242,248,128)
\]

for `p=433`, `R=(366,79)`, giving the verified relation

\[
(156,196)+(159,357)+(275,216)+(304,201)+(325,217)=(366,79).
\]

This is an unknown-input solve of the toy system. It is distinct from the
planted full-field circuit control. The source passes only each exported
`system` dictionary to the worker. Its keys contain the target, actual base
x coordinates, parameter variable names, and polynomial coefficients; there
are no witness parameters or endpoint hints. The test expectations and
baseline witnesses in the matched benchmark export are outside that
dictionary and are not passed to the solver.

Every one of the six initial native SAT models was independently substituted
into all five portable equations. Its evaluated quintic matches the saved
coefficients, and its five output points are in the same actual sign-closed
base and sum to the stated target. Although the native extractor checks x
membership and the curve equation rather than looking up a point set, this
is sufficient here because the supplied bases contain both signs for every
listed coordinate.

The fourteen-record follow-up export has exactly the unchanged first six
uniform targets for each fixture plus one separately labelled positive
control per fixture. Its input systems agree with the earlier four exported
systems where they overlap. It records equation-formation and encoding costs,
the common base and baseline setup, and matched baseline query costs.

Native timing excludes the prior symbolic equation formation, as its metadata
states. End-to-end comparisons must include that formation cost and use
`wall_seconds` if process-launch overhead matters. Repeated common setup
fields in the fourteen records represent shared setup, not fourteen separate
constructions. Restricted-chart `unsat` answers are not complete five-sum
negatives. Native results do not solve the full-field DAG and do not establish
an asymptotic improvement.

In particular, the native unknown-input toy solve uses the expanded
actual-base membership polynomial with only five or six coordinate roots.
The full-field compact DAG uses ten raw Dickson fibers with the enormous
implicit degree recorded above. Neither native backend has solved unknown
inputs in that large compact DAG. A successful solve of the small expanded
system must not be described as a successful solve of the large circuit.

### Completed matched native benchmark

The finalized `native_conic_benchmark_results.json` contains fourteen
systems tested by each of two backends: twelve unchanged uniform targets
and two selected positive controls. All 28 solves completed, with fourteen
SAT results and fourteen UNSAT results, and no timeouts. This review checked
every saved SAT parameter assignment against all portable polynomial
equations and every saved witness against its actual point set and original
group equation.

A separate direct enumeration of distinct-coordinate point tuples, using
only the stored small bases, gave restricted generic support sizes 32 for
`p=823` and 176 for `p=433`. All 28 native statuses agree with those sets,
including every UNSAT result. This check is validation of existing small
point-decomposition results, not an unknown-scalar computation.

The uniform-query totals, excluding both selected positive controls, are:

| Fixture | Uniform targets | Native primary positives, each backend | Default formation + encoding + wall seconds | Split formation + encoding + wall seconds | Complete baseline query seconds |
|---|---:|---:|---:|---:|---:|
| `p=823`, actual B size 10 | 6 | 0 | 0.124251 | 0.104103 | 0.001001 |
| `p=433`, actual B size 12 | 6 | 5 | 0.745186 | 0.285147 | 0.001375 |

The separately recorded baseline setup is 0.0000668 and 0.0000991 seconds
respectively, shared across each fixture's queries. The native aggregate
correctly adds the recorded equation formation, encoding, and child-process
wall time. These are single-run measurements, not repeated distributions.

This native benchmark times only the restricted primary solve; it does not
run a complete fallback. The full baseline finds four and six positives on
the respective uniform target sets, including witnesses outside the native
chart. Therefore the native timings are not timings of a complete five-sum
algorithm. Adding fallback work would be necessary for that comparison and
would only increase the recorded native cost. The demonstrated result is
successful unknown-input solving on small actual-base systems, with no speed
advantage over the complete reference search.

During review a future status-label issue was reported and fixed by the
conic author: an abandoned nongeneric specialization is now called
`incomplete_specialization` rather than `no_rational_solution`. Existing saved
results had no such specialization and are unaffected; the complete fallback
remains in place.
