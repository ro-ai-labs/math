# Next Codex task: measure the cost of finding a valid relation

**Prepared 4 December 2026. This is a task specification, not a new experiment result or a newly compiled proof.**

## Objective and current checkpoint

Determine whether the newly proved quadratic-character condition improves the existing unknown-parameter relation solver. Deliver one bounded, reproducible comparison, a short formal equivalence supporting its alternative encoding, and an explicit account of the costs still needed for a useful relation pipeline.

The supplied Lean project already proves `norm_residual_points_sum_target` and `norm_quintic_relation_soundness`. The final recorded clean build and six audits cover 39 declarations with only standard Lean axioms. The actual elliptic group-sum implication is complete for the stated distinct-root chart. Preserve that implementation and its dependency pins. Do not reconstruct it from theorem descriptions or make formalizing the literal projective divisor a prerequisite for this task.

The remaining computational question is whether satisfying candidates can be found cheaply. The theorem accepts a candidate; it does not supply a fast search algorithm or establish existence for arbitrary targets.

## Included inputs and how to start

The accompanying handoff ZIP contains:

- This task file.
- `secp256k1_research_context.md`, the current research summary.
- `relation_soundness_review.md`, the source-level scope comparison.
- `inputs/tracecriterion-relation-source.zip`, the exact supplied Lean source/audit snapshot.
- `inputs/ecc_compact_solver_research.zip`, the existing solver sources, fixed corpus, results, environment pins, and reproduction scripts.
- `HANDOFF_MANIFEST.json`, hashes for the supplied handoff files and both original archives.

Continue in the existing successful Lean project if it is already present. Use the included source archive as a fallback/reference, preserving working changes. Extract the solver archive separately and inspect its README and recorded requirements. Keep original manifests and historical results unchanged; save fresh results under new names. The solver bundle's historical mathematical note predates the Lean completion and must be read with the newer context summary.

Relevant solver files, relative to the extracted solver project:

```text
compact_solver_research/baseline/compact_solver_corpus.json
compact_solver_research/baseline/CORPUS_NOTES.md
compact_solver_research/named_quintic_solver.py
compact_solver_research/alternative/inline_quintic_solver.py
compact_solver_research/alternative/compact_inline_matched_results.json
compact_solver_research/quadratic_character_trace.py
five_point_research/quintic/quintic_circuit.py
ecc_compact_solver_results.md
```

The saved record has 22 fixed targets. The previous compact solver completed seven SAT and seven UNSAT cases; eight larger cases remained unresolved. The point-sum oracle has 11 positives and 11 negatives for the distinct-abscissa objective. The more permissive complete five-sum objective has 17 positives and five negatives. Preserve that distinction.

The previous occupancy trace experiment concerns `Tr(D_d mod C)`. This task concerns `Tr((X^3+7)^((p-1)/2) mod C)`. They are different constraints. The latter has not yet been benchmarked as an unknown-input search enhancement.

## 1. Prove the short equivalence needed by the third encoding

Let p be prime with p>5. Let C in F_p[X] be monic, split, squarefree, and of degree five. Assume z^3+7 is nonzero at every root z of C. Put

\[
A=\mathbb F_p[X]/(C),\qquad
\theta=[X^3+7],\qquad V=\theta^{(p-1)/2}.
\]

Prove in the existing Lean project:

\[
\boxed{\operatorname{Tr}_{A/\mathbb F_p}(V)=5\quad\Longleftrightarrow\quad V=1.}
\]

Then connect this to the unique degree-below-five polynomial remainder

\[
v_0+v_1X+v_2X^2+v_3X^3+v_4X^4
=(X^3+7)^{(p-1)/2}\bmod C.
\]

The right-hand side is equivalent to v_0=1 and v_1=v_2=v_3=v_4=0.

Reuse the actual quotient evaluation equivalence and the proved character criterion. In evaluation coordinates, every component of V is +1 or -1. The trace condition, together with 5<p, forces all five components to be 1. Injectivity of the evaluation equivalence proves V=1. Conversely, the trace of the unit is five. The monic remainder interface identifies the coefficient equalities.

This is a direct corollary of the existing framework. It is not a claim of historical novelty. No elliptic-curve group theory or p!=7 condition is needed for this purely algebraic lemma.

Add the completed result to the default build and an appropriate axiom audit. Keep the original hypotheses explicit; use no custom axioms, `sorry`, or substitute trace definitions. Report precisely which quotient and remainder interfaces have been proved. A missing formal remainder bridge must remain labelled missing, even if its numerical implementation is checked.

## 2. Certify the benchmark objective before comparing timings

Freeze the exact 22-target corpus and record its hash. Preserve all targets and the distinction between uniform inputs and the two labelled positive controls. Keep the existing stronger target guard H(r)!=0 in this round; relaxing it to C(r)!=0 changes the benchmark domain and belongs in a separate experiment.

The existing positive oracle labels certify five-point group-sum witnesses. The completed soundness theorem alone does not establish the converse from every such witness to a normalized candidate. Therefore produce an independent finite candidate certificate for each oracle-positive case before using its label as candidate-system ground truth.

In the test harness only, use the saved five signed points and the anchor -R. Solve the six linear incidence equations for the five normalized coefficients (a_2,a_1,a_0,s,t):

\[
z^2a_2+za_1+a_0+zw\,s+w\,t=-z^3
\]

at each of the six points (z,w). Verify independently:

- The signed anchor equation and all five signed residual incidences.
- The full polynomial norm identity, with C the product of the five residual linear factors.
- Monicity, degree five, squarefreeness, and C(r)!=0.
- The five nonzero denominators and correct reconstructed signs.
- Factor-base membership and the original curve group sum.
- The fixed factor-base polynomial's splitting, squarefreeness and nonzero-cubic guards, using the test fixture data.

Save certificates as test-only metadata. Do not supply them as solver inputs, warm starts, asserted parameter values, root hints, or preselected solutions. If a positive point-sum witness cannot be certified, report the discrepancy explicitly; do not silently relabel it or treat a solver's UNSAT answer as a demonstrated solver defect.

For negative labels, exhaustive absence of a relation in the same distinct-abscissa domain, together with soundness, excludes a satisfying candidate. UNKNOWN and timeout results remain unresolved, regardless of oracle knowledge.

## 3. Implement three matched solver arms

For a finite target R=(r,y_R), retain the four unknowns (a_2,a_1,s,t) and set

\[
a_0=y_R(sr+t)-r^3-a_2r^2-a_1r,
\]

\[
a=X^3+a_2X^2+a_1X+a_0,\qquad b=sX+t,
\]

\[
C=\frac{a^2-(X^3+7)b^2}{X-r},\qquad
H=\prod_j(D_d-c_j).
\]

Use the existing compact quotient-circuit representation. The anchor substitution makes division by X-r exact; keep the independently checked norm identity in the verifier. Do not expand an enormous membership polynomial or enumerate its roots as hidden solver preprocessing.

| Arm | Asserted constraints |
|---|---|
| A: control | The five coefficients of H mod C vanish |
| B: character trace | A, plus Tr(V)=5 |
| C: residue identity | A, plus the five coefficient equations V=1 |

Here V=(X^3+7)^((p-1)/2) mod C. Arms B and C must use the same quotient-exponentiation implementation. Use the existing Newton trace formulas for B. Keep their common subexpressions shared, and keep the parameter representation, backend, and common membership encoding identical across all arms.

For the primary comparison, use the previous inline encoding, adapted to the strict worker boundary below. Do not switch only one arm to named gates or expanded polynomials. Those are separate encoding experiments if later evidence warrants them.

Under the guards, B and C are mathematically equivalent. Both are redundant on valid prime-field normalized conic candidates. The experiment asks whether their different encodings help propagation enough to offset their construction and search costs. Neither redundancy nor a smaller equation count predicts a speedup.

Implement a strict solver-worker interface:

```text
{p, target, d, constants}
```

The worker receives no point list, root list, oracle outcome, oracle witness, candidate coefficients, or private-scalar metadata. The current named-gate implementation already has this boundary. The older inline implementation receives points for post-solve verification; move that verification to the harness or replace it with factorization of only the returned quintic before using it as a strict-input worker.

On SAT, factor only the returned degree-five C, reconstruct the signed points, and independently check the theorem guards, norm identity, anchor, membership and original group sum. A satisfying solver model without that verification does not count as a verified relation.

## 4. Run a bounded, reproducible comparison

Retain the recorded `cvc5-gpl` 1.4.2 environment and `split` backend initially, subject to availability and checking the recorded setup. Record exact package versions, backend flags, machine, operating system and thread settings. Do not combine a backend upgrade, encoding change and added constraint into the same comparison. If a dependency must change, rerun every arm in the new shared environment and label the difference.

Use this default protocol, declared before viewing new results:

1. Stage 1: every one of the 22 targets, all three arms, five paired repetitions. Use the previous two-second internal solver limit and 2.5-second external worker cap.
2. Rotate A/B/C execution order deterministically across repetitions. Keep the solver seed fixed and recorded unless a separate seed experiment is explicitly declared.
3. Stage 2: all three arms on all eight targets from the two previously unresolved larger fixtures, three paired repetitions, with a ten-second solver limit and a twelve-second external worker cap. This selection is fixed by the historical corpus, not by which new arm looks favorable.
4. Run timed worker processes sequentially, with no concurrent CPU-heavy Lean build, oracle preparation or benchmark job. Root orchestration may continue lightweight work and save progress.
5. Budget at most 30 minutes for the timed comparison. Save every finished row immediately and preserve partially completed schedules if the budget is reached. The two full stages have approximately 28.2 minutes of external worker caps before harness overhead.

Preparation, certificate checks and Lean work have separate recorded times. Do not hide deployed per-instance preprocessing in test preparation: circuit construction, translation, model extraction, factorization and verification belong in the measured computational costs. Existing historical timing numbers are context, not a substitute for rerunning A on the same host as B and C.

Record per invocation:

- Input ID, arm, repetition, execution order, seed and all time/resource limits.
- SAT, UNSAT, UNKNOWN, external timeout, error or abnormal worker exit, preserving raw reason strings.
- Circuit construction and native-expression translation time.
- Solver time and available solver statistics.
- Model extraction, quintic factorization and verification time.
- Total process wall time; whether verification was included before the cap.
- Circuit nodes and multiplication count, asserted equations and named auxiliaries.
- Peak process memory if actually measured; otherwise label it unmeasured.
- Returned coefficients and independent verification result for every SAT model.

Report matched completion counts first, including unresolved cases. Separately report uniform targets and positive controls, SAT and UNSAT, each resource stage, and each field fixture. For jointly completed cases, report paired total-time medians and dispersion. Do not report only the subset where a favored arm completed. Include overheads and failures in attempted-cost summaries.

The old four-field progression changes field size and membership degree together. It cannot isolate a scaling exponent, and the same limitation remains unless a later controlled experiment varies one axis at a time.

## 5. Finish with a decision, not a speedup assumption

Use these predeclared continuation criteria as research decisions, not statistical theorems:

- Continue to a held-out test if B or C reproducibly completes more uniform instances at the same budget, especially on the previously unresolved fixtures, without an unexplained correctness failure.
- Also consider continuing if an arm achieves roughly twofold lower total verified-relation time on paired SAT instances with no material overall completion or memory regression. Report the actual distribution; a few noisy millisecond cases or a gain confined to positive controls is insufficient evidence.
- If both additions are consistently slower, retain the result, disable those heuristics by default, and identify the observed bottleneck rather than automatically extending the search budget.
- If results are inconclusive, name the concrete confound and propose one bounded follow-up resolving it.

A win over A establishes an encoding improvement on this corpus. Before claiming a relation-search advantage, compare on held-out targets against a combinatorial baseline solving the same distinct-abscissa objective, charging factor-base discovery and table construction and reporting cold and amortized costs. The existing complete five-sum baselines allow repeats and cancellation; keep those results in a separate column.

BSGS is an eventual end-to-end discrete-logarithm comparator, not a substitute for a baseline on this intermediate relation task. This round does not need a new scalar-extraction experiment.

## 6. Include a short end-to-end cost ledger

Explain which costs a compact description of H reduces and which remain. Distinguish:

- Degree of H, number of lifting abscissae, and number of signed factor-base points.
- Cost per attempted candidate search and rate of verified usable relations.
- The number of independent factor-base logarithm variables in the intended cyclic subgroup, accounting for the relationship between P and -P.
- Reuse of factor-base points across relations; in particular, how many new unknown point labels each new relation introduces.
- Independent-rank yield, linear-algebra time and memory, and target-relation costs.

A useful accounting identity is setup + relation search/collection + linear algebra + target handling. Any numerical projection must label its assumptions. A short circuit for H neither makes the factor-base logarithms known nor proves that the resulting relations provide enough independent information.

No new large relation-collection run is required in this round. State what is known, what the new experiment measures, and what remains unmeasured. Keep correctness, candidate existence, coverage, historical novelty and algorithmic advantage in separate conclusions.

## 7. Deliverables and acceptance

Return:

1. The Lean equivalence and remainder bridge, exact statements, a successful build, and the relevant axiom audit; list incomplete formal goals explicitly.
2. `CHARACTER_TRACE_EXPERIMENT.md`, recording the frozen protocol before timings.
3. `candidate_certificates.json`, stored as test-only benchmark metadata.
4. One shared A/B/C implementation, reproducible runner, exact environment pins and manifest.
5. Append-only raw results and `CHARACTER_TRACE_RESULTS.md`, with all outcomes and costs.
6. A short cost ledger and a clear continue/stop/inconclusive assessment.
7. An updated project summary that changes performance claims only after the new evidence exists.

Preserve the historical note that the earlier independent solver review was interrupted and never completed. Do not relabel it as a completed review or rerun that blocked review as part of this task. Ordinary new benchmark evidence must be described under its own actual scope.

Continue autonomously through the defined work. The task is complete when the comparison is reproducible and interpretable, including a negative result. Do not equate adding a proved constraint with finding a faster algorithm.

## Optional parallel mathematical task: completeness within this chart

If formalization capacity is available, the next geometric theorem should be the restricted converse, rather than the deferred alternative projective-divisor presentation.

Let E:y^2=x^3+7 have nonzero discriminant over K. Given affine points R=(r,y_R) and P_i=(x_i,y_i), assume all six abscissae are distinct and the actual group sum is sum_i P_i=R. Put C=product_i(X-x_i). Prove there exists a unique normalized pair a,b with a monic cubic and deg b<=1 satisfying the six signed incidences and

\[
a^2-(X^3+7)b^2=(X-r)C.
\]

Derive denominator nonvanishing and y_i=-a(x_i)/b(x_i). No nonzero-ordinate hypothesis is needed. This is candidate existence for a supplied relation in the specified chart; it is not existence of a relation for every target.

Suggested proof route reuses the current affine infrastructure:

1. The six-point sum is zero, so the product of their point ideals has identity class.
2. Use the reverse direction of the already invoked `ClassGroup.mk_eq_one_of_coe_ideal` to obtain a nonzero coordinate-ring generator F.
3. CRT gives dimension six for the quotient by its ideal; the existing norm-dimension theorem gives norm degree six.
4. Write F=A(x)+B(x)y in the rank-two K[X] basis. Nonzero terms in its norm have degrees 2 deg A and 3+2 deg B, of opposite parity, so no leading cancellation is possible. Norm degree six forces deg A=3 and deg B<=1, after explicitly treating zero-polynomial cases.
5. Normalize the leading coefficient of A. The six incidences and monicity identify the degree-six norm polynomial.
6. Reuse six-point normalized uniqueness and the squarefree-norm denominator lemmas.

This mathematical converse follows from the usual elliptic divisor/class-group correspondence; the outline above is not a claim that the new Lean converse has been checked. Under these exact six-distinct-affine-abscissa hypotheses, there is no further lower-pole normalization exception. Outside that domain, multiplicities and other charts remain separate.

The finite candidate certificates in Section 2 allow the bounded performance experiment to proceed while this general converse is being formalized.

## Supporting references

- Project evidence: the included source bundles, `ecc_compact_solver_results.md`, `CORPUS_NOTES.md`, the current summary, and `relation_soundness_review.md`.
- [cvc5 1.4.2 options](https://cvc5.github.io/docs/cvc5-1.4.2/options.html), for the recorded finite-field backend interface. Inspect the installed version's options before using them.
- [Official cvc5 release notes](https://github.com/cvc5/cvc5/blob/main/NEWS.md), for version provenance; do not silently change the pinned comparison environment.
- [Mathlib class-group API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/ClassGroup/Basic.html#ClassGroup.mk_eq_one_of_coe_ideal), as guidance for the proposed converse; inspect the pinned project's signature.
- [Andrew Snowden, elliptic curves and Riemann-Roch](https://websites.umich.edu/asnowden/teaching/2013/679/L02.html), for the standard geometric background. This reference supports the mathematics, not a novelty claim or solver-cost bound.
