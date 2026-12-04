# Executed Dickson-circuit five-point experiment

## Outcome

A complete, exact five-point search was implemented using a Dickson-circuit pair-membership oracle and the same batched outer-triple iterator as the generic pair-table baseline. It returns actual points in the prescribed factor base whose sum is the target. It does not use target scalars or factor-base logarithms.

The candidate is correct on an exhaustive small control and loses query time in the measured cases. It avoids storing the pair-sum table, but it does not avoid degree-sized polynomial storage, and its five-point wrapper still enumerates outer triples. The subfiber variant was slower than the global polynomial in every completed comparison. No five-point exponent improvement or full-size private-key recovery was obtained.

## Exact construction

Work on E: y²=x³+7 over Fp, using an odd prime-order group, with a sign-closed factor base

B = {(x,y) in E(Fp): D_d(x) is one of c_1,...,c_k}.

The selected Dickson fibers split completely over Fp, are disjoint, and have simple roots. Let f(X)=product_i(D_d(X)-c_i), with degree L=kd. This polynomial includes coordinate roots that do not lift to E; the actual base contains only the rational curve points.

For a nonidentity target R=(r,s) and P=(X,Y), away from X=r,

x(R-P) = [r X(X+r)+14+2sY]/(X-r)².

The implementation evaluates this expression in

A = (Fp[X]/f)[Y]/(Y²-X³-7).

It evaluates D_d of the translated coordinate through the binary two-state recurrence. For a state (D_j(T),D_(j+1)(T)), a zero bit produces (D_j(T)²-2, D_j(T)D_(j+1)(T)-T), and a one bit produces (D_j(T)D_(j+1)(T)-T, D_(j+1)(T)²-2). Thus the translated Dickson polynomial is not expanded as a rational expression of degree proportional to d.

Write product_i(D_d(x(R-P))-c_i)=U+YV in A. The gcd

  gcd(f, U²-(X³+7)V²)

finds the possible first-point x-coordinates. Every resulting point is lifted, both signs are tried, and the residual R-P is checked against the actual base. The returned witness is verified by separate ordinary elliptic-curve arithmetic.

### Why the norm does not create non-lifting false positives here

If x is a root of f but x³+7 is a nonsquare, evaluating A at x produces a quadratic field extension. A zero norm implies that the translated membership polynomial is zero in this field. Since that polynomial splits completely over Fp, its argument must lie in Fp. But the translated coordinate has nonzero coefficient 2s/(x-r)² multiplying the non-rational Y, a contradiction. This relies on s≠0 and on completely split membership fibers. The odd prime-order toy groups have no nonidentity point with s=0. The implementation is specialized to these hypotheses.

### Exceptional cases

For R=O, P and -P give a pair immediately. If x(P)=r, P=R would leave O, which is not in B; P=-R is handled by checking whether 2R is in B. The root X=r is then removed before inverting the denominator. This avoids treating a cleared denominator as a valid relation.

### Subfiber variant

When d is even, D_d(X)=c is split into D_(d/2)(X)=±sqrt(c+2). The prototype repeatedly applies this split until degree 2 or an odd component remains, and applies the same translated membership circuit on each leaf modulus. It does not invent a successful pruning criterion: absent targets visit every leaf. The total stored degree stays L. At d=29 there is no binary split; at d=44 the leaves have degree 11.

## Five-point wrapper and fairness

For every unordered outer triple i≤j≤k, the wrapper asks the pair oracle for a decomposition of R-P_i-P_j-P_k. Repetition is allowed, so this covers every five-point decomposition. All four methods use the exact same B, public target coordinates, ordering, and `triple_residual_batches` implementation with batch size 64. Additions that were computed in an unfinished final batch are still counted.

Compared pair oracles are: a complete unordered pair-sum hash table; a batched scan through B; the global Dickson-circuit gcd; and the subfiber circuit gcd. Each candidate has a two-second budget per full five-point target, checked between pair-oracle calls. Timeouts are reported as unresolved, never as absent. The native FLINT polynomial backend and Python group loops are different implementations, so these are prototype measurements, not backend-independent lower bounds.

The source now emits witness coordinates for future benchmark runs. The already executed batched timing file predates that output-only addition. `five_point_witness_example.json` separately preserves one regenerated 24-bit witness, verifies its sum, and records the Dickson membership value for each point.

## Executed results

These times are totals for two identical public targets per row. They include unsuccessful target searches. Common factor-base generation and method setup are recorded separately in the JSON. Times are not averaged over repeated performance trials.

| Group bits | Actual M | d | Pair table | Point scan | Global circuit | Subfibers |
|---|---:|---:|---:|---:|---:|---:|
| 10 | 10 | 4 | 0.355 ms | 1.574 ms | 10.396 ms | 35.289 ms |
| 14 | 16 | 4 | 0.782 ms | 7.444 ms | 42.155 ms | 215.978 ms |
| 18 | 30 | 4 | 7.858 ms | 145.869 ms | 907.751 ms | 2.247 s; one timeout |
| 24 | 64 | 29 | 6.933 ms | 330.432 ms | 1.299 s | 1.621 s |
| 28 | 106 | 44 | 259.764 ms | 4.000 s; two timeouts | 4.001 s; two timeouts | 4.001 s; two timeouts |

At 10, 14 and 24 bits, both targets had a witness and all methods returned one. At 18 bits, one target had a witness and the other was absent; the subfiber method timed out on the absent target. At 28 bits, the pair table proved the first target absent and found a witness for the second; the other methods left both unresolved at the time limit.

Structural storage at 24 bits: 2,049 pair sums for the table versus a global modulus with 59 coefficients and 64 common base points. At 28 bits: 5,619 pair sums versus 133 modulus coefficients and 106 common base points. These are counts of stored algebraic objects, not measured process memory. The ordinary point scan also avoids the pair table and was faster than the circuit whenever both completed.

## Executed correctness control

On p=823, with a group of order 829 and M=10, each circuit pair oracle was compared against a complete pair-sum table for all 829 group targets, including the identity. Both modes had zero existence mismatches, and every returned pair was checked for membership and sum. There were 49 distinct pair sums. The global mode visited 828 moduli, called 828 gcds, extracted roots 48 times, and removed the exceptional x=r root ten times. The subfiber mode visited 3,216 moduli and also handled all ten exceptional targets.

This is an exhaustive arithmetic control for one small field, not a Lean certificate or a full-size test. At other sizes, every completed candidate result agreed with the complete baseline and every returned five-point witness was checked. The public benchmark targets are sampled uniformly from nonidentity rational points, while the exhaustive control includes the identity.

## Cost and implication

The short Dickson circuit saves expression expansion, but its multiplication gates operate on degree-L quotient-algebra elements. With a fast polynomial-multiplication cost Mpoly(L), a global pair query still incurs roughly O((log d+k) Mpoly(L)) arithmetic before gcd/root extraction costs. The concrete script additionally stores all actual base points for exact lifting and membership. L and M are distinct quantities; treating L as comparable to M is a point-lifting density heuristic, not an identity.

A complete unsuccessful five-point query makes binomial(M+2,3) pair queries. With L comparable to M, this approach has roughly quartic, up to logarithmic factors, worst-case online cost in M. The pair-table baseline has quadratic preprocessing/storage and cubic worst-case online cost. Splitting the circuit reduces individual polynomial degrees but does not reduce the total work enough here; negative instances visit all branches.

For the proposed full-size ten-fiber construction, L itself is approximately 7.27×10^15. This prototype expands a polynomial of that degree and therefore does not preserve a compact representation sufficiently to make that construction executable. The useful experimental conclusion is precise: evaluating the short Dickson circuit in a quotient algebra yields an exact low-pair-memory oracle, but neither this global gcd nor binary fiber splitting supplies the missing fast five-point decomposition algorithm.

## Files and reproduction

- `dickson_pair_oracle.py`: current implementation, shared batched outer triples, future witness output.
- `dickson_pair_oracle_batched_results.json`: principal executed run.
- `five_point_witness_example.json`: actual regenerated 24-bit relation with point membership evidence.
- `dickson_pair_oracle_initial.py` and `dickson_pair_oracle_results.json`: earlier unbatched exploratory run; not the source of the comparison table above.

Run from the project root:

```sh
python five_point_research/circuit/dickson_pair_oracle.py --bits 10 14 18 24 28 --targets 2 --timeout 2 --output fresh_results.json
```

The native FLINT package used here is in `four_point_research/vendor` and the shared factor-base and point-arithmetic modules are elsewhere in the same research directory tree.
