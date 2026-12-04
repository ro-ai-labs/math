# Five-point relation research: a compact global conic formulation

**Executed research record — 4 December 2026**

## Result

This round produced a four-parameter algebraic formulation of a generic
five-point decomposition on `y² = x³ + 7`, an implementation that actually
solves small instances without fixing factor-base points, and a compact
circuit evaluated over the real secp256k1 field.

The central equation is

\[
\operatorname{rem}_{C_{a_2,a_1,s,t}(X)}
\prod_{j=1}^{10}(D_d(X)-c_j)=0,
\]

where `C` is a monic quintic determined by four parameters and the public
target. The remainder has five coefficients. Computing it in a degree-five
quotient ring avoids expanding the enormous membership polynomial.

The unknown-input toy solver and the full-size circuit check are different
experiments. The toy solver uses expanded actual-base membership equations.
The full-size circuit uses implicit raw Dickson fibers and a **planted known
assignment**. No unknown full-size assignment was solved. No private scalar
was recovered in this round, and no asymptotic speedup was established.

This is an implemented use of standard elliptic-curve divisor mathematics
and Dickson identities. It is not a claim of a new theorem or a priority claim.

## 1. The mathematical objective

For a sign-closed factor base `B` of affine curve points and target `R`, find

\[
P_1+P_2+P_3+P_4+P_5=R,\qquad P_i\in B.
\]

The complete baseline permits repeated summands, cancellation and intermediate
identity points. The new primary conic chart requires five distinct summand
x coordinates, a finite target and a nondegeneracy condition described below.
An UNSAT result for that chart is not necessarily a negative answer to the
complete five-sum problem.

This is a point-decomposition problem. A useful relation finder would still
need a separate, efficient relation-collection and linear-algebra stage to
support a discrete-logarithm algorithm. The current experiments establish
neither such a stage nor a full-size discrete-logarithm recovery.

## 2. Four parameters describe the generic relation

Let `R=(r,y_R)` and define

\[
a(X)=X^3+a_2X^2+a_1X+a_0,\qquad b(X)=sX+t,
\]

\[
f(X,Y)=a(X)+b(X)Y.
\]

On the curve, replacing `X³` by `Y²−7` makes `f=0` a conic equation.
Imposing `f(-R)=0` determines the constant coefficient:

\[
a_0=y_R(sr+t)-r^3-a_2r^2-a_1r.
\]

Thus only `(a2,a1,s,t)` remain free. The norm is

\[
N(X)=a(X)^2-(X^3+7)b(X)^2.
\]

It is a monic sextic and vanishes at `r`. Synthetic division gives the monic
quintic

\[
C(X)=N(X)/(X-r).
\]

Every coefficient of `C` is at most quadratic in the four parameters.
This last statement concerns the quintic coefficients, not the degree of
the final membership equations after all substitutions.

The standard divisor criterion on an elliptic curve states that a
degree-zero divisor is principal exactly when its point sum is the identity.
The function above has a pole of order six at infinity, so its six zeros,
counting multiplicity, sum to the identity. If one zero is `-R`, the other
five sum to `R`. The genus-one Riemann–Roch space `L(6O)` has dimension six;
its basis can be represented by `1,x,y,x²,xy,x³`, explaining the form of `f`.
See [Ben Lynn's divisor notes](https://crypto.stanford.edu/pbc/notes/elliptic/divisor.html)
and [Andrew Snowden's genus-one Riemann–Roch notes](https://websites.umich.edu/asnowden/teaching/2013/679/L02.html).

### Membership and signed lifting

For the small expanded solver, let

\[
L_B(X)=\prod_{x\in x(B)}(X-x).
\]

Require `C | L_B`, equivalently that the five coefficients of `L_B mod C`
vanish. Since `L_B` is squarefree and split, `C` then has five distinct roots
in the allowed x set. When `r` is outside that set, no root of `C` can also
annul `b`: that would annul `a` and produce a repeated root of `N`, a
contradiction. Consequently the signed points are recovered uniquely by

\[
y_i=-a(x_i)/(s x_i+t).
\]

The norm equation proves these are curve points. Every implementation also
checks the original group sum independently before accepting a witness.

For the implicit circuit, replace `L_B` by a squarefree, split raw-fiber
polynomial `H=∏(D_d−c_j)`. Some raw x roots might not lift individually to
curve points. Nevertheless, if `H(r)≠0` and `C|H`, the same nonzero-denominator
argument forces each of the five selected roots to lift through the conic.
Thus no separate huge polynomial removing nonlifting coordinates is needed
in this chart. All six executed circuit controls satisfy the stronger
precheck `H(r)≠0`.

Repeated x values and other degenerate charts are excluded from this primary
formulation. The earlier conic experiments include an explicit complete
meet-in-the-middle fallback. The native backend benchmark reports the
restricted primary result directly and does not disguise it as complete.

## 3. Keeping the large membership polynomial implicit

The Dickson identity

\[
D_d(u+u^{-1})=u^d+u^{-d}
\]

allows binary recurrences. In particular,

\[
D_{2k}=D_k^2-2,\quad
D_{2k+1}=D_kD_{k+1}-X,\quad
D_{2k+2}=D_{k+1}^2-2.
\]

These are standard identities; see
[Bluher, *Permutation properties of Dickson and Chebyshev polynomials and connections to number theory*](https://arxiv.org/abs/1707.06877).

The new implementation evaluates that recurrence inside

\[
\mathbb F_p[X]/(C(X)).
\]

Every residue therefore has five coefficients. A product temporarily has
nine coefficients before reduction by the unknown monic quintic. No array
of length `deg(H)` is constructed. Reduction needs no division by an unknown
coefficient because `C` is monic.

Each scalar multiplication is retained as a gate, with its own auxiliary
wire if the graph is exported as equations. The gate equations are quadratic
in **all wires**. This does not make the equations low degree after the
auxiliary wires are eliminated, and it does not supply an efficient inverse.

### Full-size executed control

The field was the actual secp256k1 field

\[
p=2^{256}-2^{32}-977.
\]

The construction reuses the previously checked norm-one torus fibers with

\[
d=726\,761\,629\,914\,832
\]

and ten distinct fiber constants. Their implicit membership polynomial has
degree `7,267,616,299,148,320`.

| Quantity | Executed value |
|---|---:|
| Primary input parameters | 4 |
| Nonlinear multiplication gates | 4,029 |
| Linear gates | 2,876 |
| Variables if every gate is named | 6,909 |
| Equations including the five zero outputs | 6,910 |
| Maximum residue coefficient array length | 5 |
| Maximum transient convolution length | 9 |
| Residue multiplication requests | 107 |
| Exported full graph JSON | 190,734 bytes |
| Retained Python graph plus intern cache | 1,496,853 bytes |
| Numeric evaluation value array | 469,948 bytes |
| Graph build time, one recorded run | 0.011795 s |
| Known-assignment evaluation time, one recorded run | 0.004717 s |

Memory figures are retained object sizes, not peak resident memory. Times
are single local Python measurements, not medians or complexity estimates.
The graph has 6,917 nodes when its constants and four input nodes are included.

The five full-size points were taken from prior known fiber samples. A 5×5
linear interpolation determined the conic parameters. The control verified
`f(-R)=0`, `N=(X−r)∏(X−x_i)`, `C=∏(X−x_i)`, all signed lifts, original group
addition and the zero membership remainder. Perturbing `a2` preserved exact
division by `X−r` but produced a nonzero membership remainder. Five smaller
controls also passed. An independent reviewer replayed the exported graph
and used companion-matrix Dickson evaluation for an additional arithmetic
check.

**The millisecond evaluation time is witness-checking time. It is not
relation-discovery time.** No unknown assignment to this full-size graph was
found or searched for in the recorded circuit experiment.

Artifacts: `five_point_research/quintic/quintic_circuit.py`,
`quintic_circuit_results.json`, `quintic_fullsize_dag.json`, and
`QUINTIC_FINDINGS.md` in that directory.

## 4. Actual unknown-input toy solutions

The initial global implementation used SymPy lexicographic Buchberger
elimination and FLINT for univariate roots. It recovered a five-point
relation at `p=823` from four unknown parameters in 0.123303 s. The chosen
positive control was labelled separately from uniform targets:

\[
(676,493)+(495,416)+(243,275)+(163,197)+(147,446)=(85,175).
\]

Its recovered parameters were `(529,204,534,129)`, and its quintic has
ascending coefficients `[250,471,695,52,745,1]`.

For `p=433`, the corresponding degree-four systems hit the three-second
SymPy cap. A second backend using **cvc5-gpl 1.4.2**, with the native
finite-field solver, solved those same systems. The ordinary non-GPL wheel
installed in an initial probe lacked the needed CoCoA support; all reported
native results use the GPL distribution. The official
[cvc5 finite-field documentation](https://cvc5.github.io/docs/cvc5-1.4.2/theories/finite_field.html)
describes the default and split Gröbner backends used here.

For example, the first previously fixed uniform `p=433` target was
`R=(366,79)`. Both native backends recovered

\[
(a_2,a_1,s,t)=(299,242,248,128)
\]

and reconstructed

\[
(156,196)+(159,357)+(275,216)+(304,201)+(325,217)=(366,79).
\]

The solver received only the four-variable equations. It was not given
parameters, selected summands, a decomposition table or an expected answer.
Expected-status metadata was used only after solving. Its returned signed
points were checked against the actual base and original group equation.

### Matched bounded native benchmark

The input set contains the unchanged first six uniform targets for each of
two fixtures, plus one separately labelled selected-positive control per
fixture. Each of the 14 systems was solved with both default and split
backends, for 28 runs. All completed: 14 SAT, 14 UNSAT and zero timeouts.
Every status matched an independently enumerated oracle for the restricted
primary domain. The two positive controls account for four of the SAT runs;
the other ten SAT runs cover five uniform `p=433` targets twice.

The following table concerns only the uniform target prefixes:

| Fixture | Primary outcomes, each backend | Default native total | Split native total | Complete pair-table baseline |
|---|---|---:|---:|---:|
| `p823`, 10 points / 5 x values | 0 SAT, 6 UNSAT | 0.124251 s | 0.104103 s | 0.001001 s |
| `p433`, 12 points / 6 x values | 5 SAT, 1 UNSAT | 0.745186 s | 0.285147 s | 0.001375 s |

Native totals include recorded equation formation, JSON encoding, process
launch, solver build, solving, extraction and verification. The base is
shared input. Complete baseline query times exclude its one-time pair-table
construction and its separate verification; setup is recorded in the JSON.
These are single bounded samples. A complete baseline has a broader success
domain than the generic conic solver, so their success counts differ:
`p823` has four full five-sum positives among these six targets, and `p433`
has six. The narrower conic solver is still much slower here.

The native toy solver expands `L_B` for just five or six allowed x values.
It has **not** solved the large compact Dickson DAG. Success on these tiny
expanded systems is evidence that the conic reduction and native solving
path work; it does not establish scaling.

Artifacts: `five_point_research/native_conic_solver.py`,
`native_conic_results.json`, `native_conic_benchmark_results.json`, and
`divisor/native_conic_benchmark_inputs.json`.

## 5. Other executed approaches and negative evidence

### Complete reference searches

Two complete implementations use the same actual bases and targets. One
retains pair sums and streams triples; the other retains triples and scans
pairs. They include repeated and cancelling summands. Across six fixtures,
384 target instances agree. On the smallest group, both agree with an
independent reachability computation for all 829 group elements, of which
699 admit a five-sum.

| Actual base size | Pair-table setup / 64 queries | Triple-table setup / 64 queries |
|---|---:|---:|
| 64 | 1.48 ms / 1.114 s | 47.37 ms / 46.93 ms |
| 106 | 5.98 ms / 6.976 s | 366.5 ms / 236.3 ms |

These are medians of three local runs. The triple-table method retains much
more memory: approximately 10.73 MB and 46.67 MB in these two cases, versus
approximately 0.42 MB and 1.24 MB for the pair-table method. These are retained
Python object graphs rather than process peaks. Exact raw values are in
`baseline/five_sum_results.json`.

### Dickson pair oracle inside an outer triple search

A quadratic-algebra norm and gcd replace explicit pair tables. The pair
oracle passed 1,658 exhaustive candidate checks across two variants. The
five-point wrapper finds valid witnesses, including a 24-bit example, but
still enumerates outer triples and expands the membership polynomial as its
modulus. It was slower than the shared table baseline. Across the bounded
comparison there are 33 completed outcomes and seven censored timeouts.
Timeouts are not reported as negative answers.

The current source serializes witnesses, while its main timing JSON predates
that output-only change. The harness verified timed witnesses as it ran;
a separately regenerated concrete witness is stored. The independent review
records this provenance limitation.

### Two-fixed-point conics and overlap extension

The initial conic method fixed two factor-base points and solved two
parameters. On 32 targets, it took 3.952 s at `p823` and 12.407 s at `p433`,
including complete fallback; matching baselines took 0.004717 s and
0.002106 s. Allowing some overlapping x coordinates enlarged primary
coverage but did not make it faster. These results motivated eliminating
the outer fixed-pair loop through the global formulation.

The membership-polynomial memory field in these older conic records is only
one component. The complete fallback also retains a pair table; it must not
be omitted from a total-memory comparison.

### Direct five-endpoint finite-field constraints

A separate encoding constrained all five endpoints, their Dickson membership
and complete projective additions. Its complete-addition arithmetic passed
39,601 scaled projective pair checks over `F211`. Eight unhinted solver
configurations on a tiny four-point base all hit their three-second requested
limit and 3.5-second external cap. A separately labelled fixed-endpoint
correctness control was SAT and verified. That control demonstrates encoding
coherence, not discovery. These negative results concern this particular
encoding; the four-parameter native conic experiments subsequently succeeded.

## 6. What remains unresolved

The compact representation removes a severe storage obstacle and the outer
point/pair/triple search loops from the primary algebraic formulation. It
does not determine the cost of solving its equations.

Four field-valued inputs still have `p⁴` possible assignments. Naming every
gate introduces thousands of auxiliary variables whose values are
determined by those inputs; eliminating those variables can recover very
large algebraic degrees. Small gate count, fast checking and quadratic
gate equations therefore cannot be treated as efficient inversion.

A useful next mathematical investigation would measure native elimination
or propagation directly on the quotient circuit as the field and implicit
fiber degree grow, while keeping target selection and failure accounting
fixed. It would need to separate advantages of the representation from
benefits due merely to tiny allowed coordinate sets. No extrapolation from
the current tiny timings can justify a secp256k1 solving estimate.

The separate scalar-extraction subtask was rejected by an automated safety
check as a possible cybersecurity risk. Work continued on mathematical
point-decomposition and known-witness arithmetic. No new extraction code or
extraction result was produced or retried through another route.

## 7. Reproduction and audit

The archive includes source, exact input fixtures, raw JSON outputs, the
full exported graph, this report, a read-only review and a SHA-256 manifest.
Binary dependencies are intentionally not bundled.

```bash
python -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python verify_manifest.py
python reproduce_five_point.py
```

The bounded reproducer checks both complete methods on all 829 toy group
targets, solves an unhinted positive and negative conic instance, and replays
all six known-assignment circuits with perturbed-assignment controls. It
does not execute scalar extraction. `reproduction_results.json` records its
new run separately from the original measurements.

To rerun the native matched benchmark:

```bash
SYMPY_GROUND_TYPES=python python five_point_research/native_conic_solver.py \
  --timeout 3 \
  --input five_point_research/divisor/native_conic_benchmark_inputs.json \
  --output native_conic_rerun.json
```

Use the GPL cvc5 distribution for finite-field support. SymPy's Python ground
types are pinned when reproducing the original SymPy experiments; direct
FLINT polynomial calls remain native. Different machines, solver revisions
and polynomial ground types can materially change elapsed times.

The independent review is `five_point_research/independent_review.md`. It
distinguishes stored-witness checks, source inspection, fresh arithmetic
replay, reference-method authorship and measurements whose historical
witnesses were not retained.
