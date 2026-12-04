# Project context: secp256k1 algebraic research and Lean formalization

**Checkpoint: 4 December 2026, updated after the distinct-root relation-soundness source review.** This context handoff accompanies the original specification, Codex's new `tracecriterion-relation-source.zip`, and `relation_soundness_review.md`. The previous 24-declaration comparison and the proposed divisor lemma remain historical records.

## 1. Objective

The long-term question is whether an efficiently computable representation, algebraic relation, or exploitable structure could make the elliptic-curve discrete-logarithm problem on secp256k1 substantially easier.

The problem is: given a generator G and a public point Q = [k]G on

\[
E:\ y^2=x^3+7\pmod p,\qquad p=2^{256}-2^{32}-977,
\]

recover k modulo the order n of G.

The initial motivation included a screenshot suggesting urgency around post-quantum migration and a question about possible connections to Riemann-hypothesis-related mathematics. Neither the screenshot's implied explanation nor an RH/GRH connection was established. The actual work has become a concrete investigation of finite-field algebra, coordinate representations, relation finding, and formal proof.

The user wants substantive mathematical and computational progress. Another finite audit of familiar identities alone would not satisfy the larger research objective.

## 2. Current status in one paragraph

The guarded distinct-root relation-soundness implication is now proved in the supplied Lean project. From a supplied normalized norm factorization and incidence at -R, the proof derives nonzero denominators, constructs the signed residual points, and proves that their sum is R in mathlib's actual projective elliptic-curve group. The prime-field wrapper combines the existing trace criterion and Frobenius descent to produce five points over F_p whose abscissae are roots of H, and it descends the supplied normalized coefficients. It requires p > 5 and p != 7 and permits a target with zero ordinate. The group proof uses affine principal ideal factorization and the injective point-to-class homomorphism. The literal projective divisor formula and order at infinity remain unformalized, but are no longer missing prerequisites for the established group equation. Candidate existence, coverage of other charts, historical novelty, and the cost of finding satisfying candidates remain unestablished. Earlier toy scalar-recovery pipelines were slower than BSGS; no arbitrary secp256k1 private scalar or improved complexity bound has been obtained. [R2-R5, R11-R12]

Codex's new final log records a successful clean build and six audits covering 39 distinct declarations. Their printed axiom dependencies contain only `propext`, `Classical.choice`, and `Quot.sound`. This review compared the actual proof sources and statements with the original specifications, checked the supplied build evidence, and verified all 33 source-manifest hashes; it did not independently rebuild Lean. The bundle now supplies Lean 4.36.0, Lake 5.0.0-src+611c117, mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and the dependency lockfile. The original handoff remains an uncompiled historical specification, separate from Codex's proved implementation. [R6-R8, R11-R12]

## 3. How the research developed

### A. Coordinate transformations and information loss

The initial line of inquiry asked whether changing coordinates could make translation by G or scalar recovery simple. The user supplied an audit reporting polynomial identities, arithmetic behind a large dimension obstruction for a particular exact fixed-matrix model, and small-field addition/doubling checks. It also explained limitations of quotient coordinates and inversion-invariant features.

This evidence is narrower than a formal proof of every claimed obstruction: the user specifically reported that Lean checked the arithmetic behind the matrix dimension bound, while the general argument was written mathematics. The original Python/reference files for that initial run were unavailable to that audit. [R1]

### B. Relation pipelines and polynomial formulations

The experiments moved to representing target points as sums of points from a chosen factor base. Small-group relation pipelines were implemented and could recover generated toy scalars through relation collection and linear algebra. Coordinate symmetries and query/rank choices improved some internal measurements, but the BSGS comparison remained faster. Explicit polynomial four-point searches also failed to outperform their complete table-search baselines. [R2-R3]

### C. Compact structured coordinate sets

Dickson polynomials describe candidate coordinates by equations of the form

\[
D_d(x)=c,
\]

using the classical identity

\[
D_d(t+t^{-1})=t^d+t^{-d}.
\]

The constants are constructed using the norm-one group in a quadratic field extension. A union of fibers has membership polynomial

\[
H(X)=\prod_j\bigl(D_d(X)-c_j\bigr).
\]

Its evaluation can have a short arithmetic circuit even when its degree and root set are enormous. The full-size construction produced verified samples over the secp256k1 field. That establishes a definition and sampling procedure; it does not supply the sampled points' discrete logarithms or a fast point-decomposition algorithm. [R3]

### D. The current five-point formulation

The intermediate problem is to find five factor-base points satisfying

\[
P_1+P_2+P_3+P_4+P_5=R.
\]

For a finite target R = (r,y_R), consider

\[
f(X,Y)=a(X)+(sX+t)Y,
\qquad
a=X^3+a_2X^2+a_1X+a_0.
\]

Impose f(-R) = 0. This determines

\[
a_0=y_R(sr+t)-r^3-a_2r^2-a_1r,
\]

leaving four unknown parameters a_2, a_1, s, t. The norm produces a monic quintic

\[
C(X)=\frac{a(X)^2-(X^3+7)(sX+t)^2}{X-r}.
\]

Under the distinct-root and nonvanishing guards, the five remaining roots encode signed curve points

\[
P_i=\left(x_i,-\frac{a(x_i)}{sx_i+t}\right).
\]

The membership condition is C dividing H. This norm-to-signed-points-to-group-sum implication is now formalized by `norm_residual_points_sum_target`; `norm_quintic_relation_soundness` adds the trace-based prime-field construction and coefficient descent. Computationally returned historical witnesses were also checked by original curve addition. The formal theorem accepts a candidate satisfying the polynomial identities; it does not find the four unknown parameters or assert that a candidate exists for every target. [R4-R5, R9-R12]

## 4. Mathematical findings and their scope

### The particular homomorphic torus shortcut is excluded

The curve subgroup order n is coprime to p+1, the order of the chosen norm-one torus. Thus every homomorphism from that subgroup to this torus is trivial. This is a specialization of a standard coprime-order theorem. It does not rule out every nonlinear construction or every other target group. [R5-R6]

### The quotient-algebra character criterion

Let p be an odd prime, 0 < r < p, and let C be a monic degree-r polynomial with distinct roots x_i in F_p. Let g(x_i) be nonzero at every root. Set A = F_p[X]/(C). Then

\[
\operatorname{Tr}_{A/\mathbb F_p}
\left([g]^{(p-1)/2}\right)=r
\quad\Longleftrightarrow\quad
\forall i,\ g(x_i)\text{ is a square in }\mathbb F_p.
\]

The trace is the trace of multiplication by the displayed element. The quotient is generally a product algebra, not a field. CRT turns the trace into a sum of Euler-character values. If m are negative, the sum is r-2m. Since m <= r < p, equality to r forces m = 0.

For the curve application, use r = 5 and g = X^3 + 7. The criterion certifies that all five selected abscissae lift to rational curve points. Codex has now formalized the quotient/product equivalence, its action on polynomial classes, the general criterion, root enumeration, and the specialization from a quintic divisor of H. It does not choose a desired relation or solve for the four unknown parameters. Evaluating it in O(log p) quotient multiplications for supplied coefficients is not an unknown-parameter solving bound. [R5-R8]

### Six-point normalized conic uniqueness

If two normalized cubic-plus-linear-times-y expressions vanish at the same six curve points with distinct x-coordinates, they have identical coefficients. Codex's `six_point_normalized_uniqueness` matches this original target. For their differences u and v, the polynomial

\[
u^2-(X^3+7)v^2
\]

has degree at most five and six distinct roots, so it is zero. Comparing coefficients forces u = v = 0. This proves uniqueness when such expressions exist; it does not prove existence for arbitrary points. The optional generalization to an arbitrary cubic in the blueprint is not among the attached statements. [R6-R8]

### Frobenius descent

Codex proved `six_point_frobenius_descent`: a normalized expression through six rational curve incidences with distinct abscissae has prime-field coefficients. The theorem does not require nonzero ordinates. Its proof uses the established uniqueness result rather than assuming uniqueness.

The earlier `quintic_conic_coefficients_descend` was incidence-based and assumed a nonzero ordinate for the sixth point. The new `norm_quintic_coefficients_descend` completes the norm-based application: squarefreeness gives nonvanishing of b at every norm root, the norm identity constructs the signed ordinates and all six incidences, the trace criterion supplies base-field lifts, and six-point Frobenius descent applies to the actual input coefficient vector. This new theorem permits a zero-ordinate anchor and returns the norm and anchor equations for the descended coefficients. [R7-R8, R11]

In the final wrapper, C and H are already in F_p[X], while the normalized coefficient vector may lie in any field carrying an F_p-algebra structure. Neither a finite-extension nor an algebraic-extension assumption is added. An initially extension-valued residual C requires the separate divisor-descent step mentioned in the original blueprint; that branch remains deferred. The retained nonvanishing condition at all roots of H excludes zero residual ordinates in the trace-based wrapper, but not a zero target ordinate. These results do not establish that the unknown-parameter equation system is radical, has low elimination degree, or is efficiently solvable. [R6, R10-R12]

### The elliptic-curve connection is now proved for the distinct-root chart

For F = a(x) + b(x)y, the original proposed route was the projective divisor identity

\[
\operatorname{div}(F)=[-R]+\sum_{i=1}^{5}[P_i]-6[O],
\qquad\text{hence}\qquad\sum_{i=1}^{5}P_i=R.
\]

The implemented proof instead establishes the exact affine ideal factorization

\[
(F)=\mathfrak m_{-R}\prod_{i=1}^{5}\mathfrak m_{P_i}.
\]

Incidence gives containment in the six point ideals, and distinct abscissae make those ideals pairwise comaximal. The norm has degree six, so the quotient by (F) has dimension six. Chinese remaindering gives the same dimension for the quotient by the intersection of the six point ideals; containment therefore becomes equality. A principal ideal has trivial class. Mathlib's injective point-to-class homomorphism gives the sum of the six actual affine points as O, and the projective-affine additive equivalence transports that equality to the actual projective group. [R11-R12]

The anchor is explicitly -R: a(r)-y_R b(r)=0. Thus the residual sum is R, with no arbitrary sign choices. The two final declarations are `norm_residual_points_sum_target` over a field with nonzero discriminant and `norm_quintic_relation_soundness` over F_p. The generic theorem also permits zero residual ordinates. It requires monic, split, squarefree C of degree five and C(r) != 0; it does not require the stronger H(r) != 0 guard. Nonzero denominators and b != 0 are derived in public supporting lemmas, rather than assumed. [R11-R12]

The literal projective divisor identity and ord_O(F) = -6 are not formalized. This is a difference from the full proposed four-part geometric statement, not a remaining gap in the proved group equation. For this curve, the proved discriminant is -2^4 * 3^3 * 7^2. The generic theorem assumes it is nonzero; the prime-field wrapper uses p > 5 and p != 7. The pure algebraic trace/descent theorems do not require the additional characteristic-7 exclusion. [R9-R12]

The existing group operation handles intermediate additions, including doubling and partial sums equal to O. The distinct-input hypotheses still exclude repeated abscissae, an anchor colliding with a residual root, input points at infinity, and lower-pole charts. A multiplicity-aware or other-chart extension has not been proved. [R11-R12]

## 5. Evidence ledger

| Work | Evidence and result | Limit |
|---|---|---|
| Initial coordinate audit | User reported checked identities, arithmetic behind a fixed-matrix dimension bound, 39,006 finite sums and 198 doublings over F_211 | Do not describe this as a Lean proof of every general claim or of the later trace/descent results |
| Earlier relation pipelines | Generated toy scalars recovered in small groups | Generic BSGS remained faster; this was not secp256k1 scalar recovery |
| Full-size structured construction | 640 sampled coordinates checked; 340 lifted, giving 680 curve points with both signs | Sampling and arithmetic verification, not unknown-scalar recovery |
| Latest compact unknown-input solver | 22 targets: 7 SAT, 7 UNSAT, 8 unresolved; all completed outcomes agreed with the restricted oracle | SAT means a toy relation witness; UNSAT is for the restricted distinct-x chart; timeouts remain unresolved |
| Quadratic-character trace implementation | 941 finite subset checks, zero failures | Supports implementation; not a universal Lean proof or an unknown-input speed benchmark |
| Codex core and conic verification | Actual quotient equivalence and trace criterion, root-free/quintic forms, and normalized six-point uniqueness; successful audits supplied | Original targets reconstructed from THEOREMS.md; comparison is semantic rather than a byte-identical target-file check |
| Earlier Codex Newton and descent verification | Quotient-connected Newton formulas and incidence-based descent; four audits and 24 declarations in the previous checkpoint | Historical baseline; superseded by the new relation-soundness checkpoint for current scope |
| Codex norm construction and descent | Signed ordinates, six incidences, denominator nonvanishing, and descent derived from the supplied norm factorization | Residual quintic starts over the prime field in the trace-based wrapper; no candidate-existence or search-cost theorem |
| Codex elliptic relation soundness | Actual projective group sum equals R; target sign and y_R = 0 supported; final clean build and six audits, 39 declarations total | Guarded distinct-root chart only; literal projective divisor and infinity order remain unformalized |
| Source-bundle review | Actual source/statement comparison, 33 matching manifest hashes, consistent final build/audit evidence and dependency pins | No independent compilation during this review; internal snapshot consistency is not a new build |

Sources: [R1-R8, R11-R12]. The latest independent solver review did not finish; saved arithmetic checks must not be described as a completed independent review. An earlier five-point package has its own separate review and scope. The successful Lean audits concern the stated mathematical declarations and do not retroactively complete that solver review. [R4-R5, R7, R11]

There are two different trace constraints. The earlier **occupancy trace** was benchmarked and was slower in the four paired cases. The later **quadratic-character trace** was checked mathematically and on known subsets, but has not been benchmarked as an unknown-input solver enhancement. Do not combine their performance claims. [R5]

## 6. Completed milestone and remaining work

The acceptance criterion in `CODEX_NEXT_STEPS.md` is met for the distinct-root chart: the actual group equation follows from the norm identity and signed anchor incidence. Norm construction, norm-based descent, the group-sum theorem, the prime-field composition, and the requested source/build/audit packaging are present. Do not retain the old norm-residuals-to-group-sum bridge as an outstanding mathematical lemma. The full planned projective divisor statement is a separately deferred auxiliary result. [R10-R12]

Possible subsequent formal tasks, each with a separate scope, are:

1. Formalize the literal projective divisor and order at infinity, if that interface is needed by a later caller.
2. Descend a residual quintic initially in an extension field, including trace base-change compatibility where needed.
3. Extend the relation representation to repeated roots and multiplicities, anchor collisions, infinity inputs, or other normalization charts.
4. Prove an existence or converse/coverage statement for a precisely specified class of inputs.

The algorithmic task is separate: find satisfying unknown-parameter candidates at useful cost and compare the entire pipeline against appropriate baselines. No new solver run was performed for this source review. The previous benchmark outcomes and unresolved cases remain unchanged. [R5, R10-R12]

## 7. What remains open

The central algorithmic gap is an efficient method for finding the unknown conic parameters at the intended scale. A short representation or cheaply evaluated constraint does not resolve that gap.

Even an improved relation solver would still need a complete analysis of relation availability, independent-rank yield, relation collection, linear algebra, memory, and end-to-end scalar extraction. Small-field success cannot be extrapolated to a 256-bit break without that evidence.

Three assessments must remain separate:

- **Correctness:** does the statement follow from the explicit hypotheses?
- **Novelty:** was the theorem or proof technique previously unknown?
- **Algorithmic value:** does it improve the cost of the intended computation?

The completed Lean results now establish correctness of the guarded relation representation, including its actual elliptic group-sum conclusion. Their existential outputs reconstruct roots, ordinates, and descended coefficients from a supplied satisfying candidate; they do not prove that the candidate exists or provide a search-complexity bound. Historical novelty and useful algorithmic improvement remain unestablished. [R5-R12]

## 8. Handoff sources

- **[R1]** User-provided initial research/audit log in this conversation. Treat its Lean findings as reported evidence; its original source files were not re-executed in this summary task.
- **[R2]** `ecc_executed_research/README.md` and the associated executed research package: small-group recovery, baselines, and coordinate-feature experiments.
- **[R3]** `ecc_compact_relation_bundle/README.md`: polynomial four-point experiments, full-size Dickson construction, toy extraction comparisons, and reproduction record.
- **[R4]** `ecc_five_point_bundle/README.md`: five-point conic experiments, circuit controls, and that package's review scope.
- **[R5]** `ecc_mathematical_analysis.md` and `ecc_compact_solver_results.md`: latest mathematical derivations, 22-target compact solver record, trace checks, and outstanding limitations.
- **[R6]** `lean_trace_handoff/README.md`, `THEOREMS.md`, `BLUEPRINT.md`, `NOVELTY.md`, `ACCEPTANCE.md`, and `CODEX_PROMPT.md`: original formalization specification and novelty assessment, retained for comparison.
- **[R7]** Previous user-supplied `CLAIM_MAP.md` and `BUILD_LOG.txt`: the earlier 24-declaration checkpoint with four audit runs. Retained as historical evidence.
- **[R8]** `lean_results_comparison.md`: the previous comparison of R7 with the original targets and blueprint, including the application gaps at that time.
- **[R9]** `norm_residual_group_sum_lemma.md`: the original full geometric specification and written divisor proof, with sign conventions and exceptional cases. Its group-sum objective is now implemented by the alternate affine ideal route; its literal projective divisor statement remains unformalized.
- **[R10]** `CODEX_NEXT_STEPS.md`: the task specification for norm incidences, norm-based descent, actual group soundness, scope boundaries, and source/build/audit acceptance gates. It explicitly permitted an alternate complete proof of the actual group equation.
- **[R11]** User-supplied `tracecriterion-relation-source.zip`, extracted for this review under `relation_source_review/`: actual Lean sources, current `CLAIM_MAP.md`, final `BUILD_LOG.txt`, six audit files, `ENVIRONMENT.md`, toolchain/dependency pins, and `SOURCE_MANIFEST.sha256`. Archive SHA-256: `52a50d06084dda34c6a6853dab22d79e0002c59738b362cd3e9262b65d299e5e`.
- **[R12]** `relation_soundness_review.md`: current source-level comparison, exact mathematical scopes of both named theorems, proof-route assessment, exception table, and evidence limits.

This summary reports the saved research record, supplied Codex verification, and the new source-level review. Neither the historical experiments nor Codex's Lean compilation was independently rerun while preparing this update.
