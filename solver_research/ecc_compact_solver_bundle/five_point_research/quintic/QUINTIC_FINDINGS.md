# Compact quintic circuit: implemented and evaluated

## Result and boundary

The complete generic five-point membership condition can be represented and evaluated without expanding the enormous Dickson membership polynomial and without enumerating outer triples. The implementation uses a monic quintic quotient, four original parameters, and a scalar arithmetic DAG whose individual equations have degree at most two.

For the proposed full-field construction on secp256k1, the implicit membership polynomial has degree **7,267,616,299,148,320**. The executed DAG contains **4,029 product gates and 2,876 linear gates**. A planted, known five-point witness passed the circuit in about **4.7 ms** on this run. The exported graph is **190,734 bytes**.

This establishes a compact representation and fast *evaluation of supplied parameters*. It does not find the parameters for an unknown decomposition. The full-field target was deliberately computed from five already known points. No private scalar was computed or requested in this experiment.

## Four parameters and a quintic

Let the finite target be R=(r,v), with v≠0, on y²=x³+7. Write

```text
f(x,y) = a(x) + b(x)y,
a(x) = x³ + a2 x² + a1 x + a0,
b(x) = s x + t.
```

The condition f(-R)=0 fixes

```text
a0 = v(sr+t) - r³ - a2 r² - a1 r.
```

Thus the only original parameters are (a2,a1,s,t). The norm

```text
N(x) = a(x)² - (x³+7)b(x)²
```

is monic of degree six and vanishes at r for every parameter assignment. Divide it exactly by x-r:

```text
N(x) = (x-r) C(x),
C(x) = x⁵ + c4 x⁴ + c3 x³ + c2 x² + c1 x + c0.
```

Every c_i is a polynomial of degree at most two in the four parameters. The implementation constructs N explicitly only in its seven x-coefficient slots, then performs synthetic division. Multiplication by r is multiplication by a fixed field constant.

For reference, the norm coefficients from x⁵ down to x⁰ are

```text
2a2 - s²,
a2² + 2a1 - 2st,
2a0 + 2a2 a1 - t²,
a1² + 2a2 a0 - 7s²,
2a1 a0 - 14st,
a0² - 7t².
```

The graph retains a diagnostic wire for the division remainder. It evaluated to zero for both the valid and invalid membership controls.

## Evaluating the enormous membership polynomial in five slots

Let L(X)=product_j(D_d(X)-c_j) be the union of the selected Dickson fibers. The condition tested by the circuit is **L mod C = 0**.

All residue polynomials are arrays of five scalar wires. A residue product first uses nine convolution slots, then reduces degrees eight through five using the monic C. No inverse of an unknown coefficient is required.

D_d(X) mod C is evaluated by binary Dickson recurrence. Starting with (D1,D2)=(X,X²-2), each remaining exponent bit computes the product AB-X and one square minus two. The full exponent d=726761629914832 has 50 bits, so this takes 98 residue multiplication requests. Combining ten fiber factors adds nine requests, for **107** in total. Forty-nine requests are squares, which use symmetric convolution.

The five final remainder coefficients are the zero-equation outputs. The implementation never constructs the degree-10d polynomial L, never expands these outputs as polynomials in the four original parameters, and never constructs a pair-sum or triple-sum table.

## Why raw fiber roots suffice in the stated chart

The chosen torus fibers each have d distinct roots in Fp, and their constants are distinct. Consequently L splits over Fp and is squarefree. Some of these x roots do not lift to points of the elliptic curve; this distinction remains essential.

The generic chart additionally requires C(r)≠0. If the five remainder equations hold, C divides the squarefree, split L, so C has five distinct roots x_i in Fp. At any such root, suppose b(x_i)=0. The norm equation then gives a(x_i)=0. Both squared terms in N have a double zero there; since x_i≠r, C would have a repeated root. That contradicts squarefreeness. Therefore b(x_i)≠0 at all five roots, and

```text
y_i = -a(x_i)/b(x_i)
```

is a well-defined element of Fp with y_i²=x_i³+7. Thus non-lifting raw x roots cannot satisfy the complete norm and divisibility conditions in this chart. Each recovered point belongs to the actual curve factor base, rather than merely passing an x filter.

The zeros of f are these five lifted points and -R, counting the generic simple intersections. Its pole has order six at the identity, so their group sum is the identity; the five points sum to R. Every planted control also verified this conclusion independently by ordinary point addition.

### Guard and scope

The exported graph explicitly records C(r)≠0 as the generic-chart guard. All six saved targets pass the stronger input-only check **L(r)≠0**. For those targets, C|L already implies the guard, so no additional unknown or equation is needed.

For a target lying in a selected raw fiber, the five remainder equations by themselves do not enforce this particular chart guard. One can enforce it with one additional variable w and one quadratic equation w*C(r)-1=0, where C(r) is a fixed linear combination of the coefficient wires. The separate x=r lifting case has not been executed in this experiment. Repeated-x decompositions and the identity target are also outside the tested chart. This is a generic distinct-x representation, not a claim that every possible five-point relation has been covered by these controls.

## Gate counts and what “quadratic” means

Each DAG product node has equation z_i-z_j z_k=0. Each linear node has equation z_i-constant-sum(alpha_j z_j)=0, with fixed field coefficients alpha_j. Constants are stored separately and do not require variables. Assigning a variable to each gate gives:

| Full-field graph quantity | Count |
|---|---:|
| Original parameters | 4 |
| Product gates / quadratic defining equations | 4,029 |
| Linear gates / linear defining equations | 2,876 |
| Auxiliary variables for all gates | 6,905 |
| Total variables including the original four | 6,909 |
| Final remainder-zero equations | 5 |
| Total equations with all gates named | 6,910 |
| Constant nodes | 8 |
| Total graph nodes | 6,917 |

These counts include the retained diagnostic norm and coefficient outputs. They are counts for this implementation, not a claim of minimality.

“Quadratic” describes equations in **all named wires**. Eliminating the 6,905 auxiliary variables can produce very high-degree equations in the four original parameters. The compact graph is not evidence that such a quadratic system is easy to solve.

A full graph evaluation performs 4,029 nonconstant product operations, 503 nontrivial fixed-scalar multiplications in the linear forms, and accumulates 6,073 linear terms. Unit coefficients and negation are excluded from the fixed-scalar multiplication count. The literal Python linear evaluator still writes coefficient-times-value for those unit terms; these are algebraic operation counts, not hardware instruction counts.

## Executed controls and provenance

Six positive assignments and six perturbed negative assignments were evaluated:

| Field bits | d | Fiber count | Implicit degree of L | Product gates | Linear gates |
|---|---:|---:|---:|---:|---:|
| 10 | 4 | 2 | 8 | 24 | 36 |
| 14 | 4 | 3 | 12 | 44 | 71 |
| 18 | 4 | 10 | 40 | 199 | 176 |
| 24 | 29 | 2 | 58 | 228 | 186 |
| 28 | 44 | 3 | 132 | 338 | 252 |
| 256 | 726,761,629,914,832 | 10 | 7,267,616,299,148,320 | 4,029 | 2,876 |

The first control uses the independently recovered small-field tuple supplied by the separate global-conic experiment:

```text
p = 823, R = (85,175),
(a2,a1,s,t) = (529,204,534,129),
C ascending = [250,471,695,52,745,1].
```

The next four controls choose five known distinct-x points from the shared toy factor bases, compute their sum, and interpolate the conic. They are planted controls, not additional decomposition searches.

The full-field control reads the prior torus sampler's saved first curve point from each of its first five fibers. It computes R from those points and solves a 5×5 linear interpolation system to obtain the conic parameters. Those supplied parameters are then evaluated by the DAG. The prior sampler's ten fiber constants define L. No enumeration of the full factor base is performed.

For every positive control, the script verifies:

- Five distinct x coordinates, finite R, and r outside those five roots.
- N equals the product of the six known linear factors, including x-r.
- C equals the product of the five witness-coordinate factors.
- The conic vanishes at the five points and -R.
- Point lifting from -a/b returns the supplied points.
- Every point satisfies the original curve equation and selected Dickson membership.
- The five-point sum passes an independent point-arithmetic check.
- All five circuit remainders vanish.

Perturbing a2 by one gives a nonzero membership remainder in each saved case while the norm division remains exact. These negative assignments demonstrate that the circuit is not identically zero; they are not an exhaustive characterization of non-solutions.

An independent agent replayed the saved assignments and checked curve membership, sums, norm=(X-r)C, and Dickson membership using companion-matrix exponentiation. The parsed exported graph reproduced both the positive and negative full-field remainders and the recorded gate counts. A second read-only code review checked the norm coefficients, synthetic division, descending quotient reduction, and binary recurrence. This is executed arithmetic validation and code review, not a Lean certificate.

## Runtime and retained memory

On the recorded full-field run, graph construction took 0.011795 seconds and evaluation of the supplied valid parameters took 0.004717 seconds. These are one-shot local timings, with no speed claim for unknown-input solving.

The recursive Python object-size measurement reports 1,201,329 bytes for the retained graph-node structure and 1,496,853 bytes for graph nodes together with the interning cache. The retained array of evaluated wire values occupies another 469,948 bytes. These measurements cover the named retained data structures; they are **not peak process memory** and exclude interpreter, imports, temporary allocations and serialization overhead. The exported full graph is 190,734 bytes after generic-chart metadata was added.

The change from the earlier expanded-modulus candidate is therefore concrete: storing the full membership polynomial is no longer required to evaluate the whole-decomposition condition. The remaining task is solving for the four parameters through this auxiliary-variable circuit. No scalable method for that inverse problem has been established here.

## Files and reproduction

- `quintic_circuit.py`: generic DAG builder, numeric evaluator, interpolation and controls.
- `quintic_circuit_results.json`: all assignments, targets, positive/negative outputs, operation counts, retained-memory measurements and timings.
- `quintic_fullsize_dag.json`: complete exported graph with node semantics, inputs, outputs and generic-chart guard.
- `QUINTIC_FINDINGS.md`: this report.

From the research root:

```sh
python five_point_research/quintic/quintic_circuit.py
```

Public Python entry points are `build_quintic_circuit(p, target, d, constants)` and `evaluate_circuit(circuit, [a2,a1,s,t])`. Dependencies for shared curve arithmetic and the toy fixtures are included elsewhere in the research tree. Generic-chart metadata was added to the saved run afterward by evaluating its already saved coordinates and quintic coefficients; no new solver experiment was performed.
