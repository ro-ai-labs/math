# Codex next task: prove soundness of the distinct-root conic relation

## Objective

Continue in the existing Lean 4/mathlib project containing the 24 locally verified declarations in `TraceCriterion.Results`. The next deliverable is a general theorem connecting the norm factorization and signed anchor incidence to five reconstructed factor-base points whose **actual elliptic-curve group sum** is the target.

Preserve and reuse the completed trace, root-enumeration, Newton, uniqueness, and incidence-descent results. Their correctness under their stated hypotheses is established by the previous local audits. Historical novelty and solver speedup remain unestablished. This task adds mathematical correctness of the relation representation.

This specification is self-contained. If available, read `lean_results_comparison.md` and `norm_residual_group_sum_lemma.md` for the detailed comparison and proof outline. Do not rely on an earlier handoff ZIP being present.

## Existing results to reuse

The verified project includes the following relevant declarations:

- `splitEvalEquiv`, `splitEvalEquiv_mk`;
- `monic_split_squarefree_root_enumeration`;
- `quotient_character_criterion_half`;
- `root_free_quotient_character_criterion`;
- `quintic_cubic_quotient_character_criterion`;
- `six_point_normalized_uniqueness`;
- `sqrt_mem_primeField`;
- `six_point_frobenius_descent`;
- `quintic_conic_coefficients_descend`.

Inspect their actual source signatures before implementation. Codex's quintic descent theorem starts with a polynomial already over the prime field and a conic already satisfying the six incidence equations. It does not construct those incidences from a norm identity. That is the immediate missing algebraic application.

## Preserve the working environment

Use the existing project and dependency versions. The supplied log records Lean 4.36.0 and Lake 5.0.0-src+611c117. Record the actual `lean-toolchain`, exact mathlib revision, dependency lockfile, project revision or source manifest, and build commands. Do not upgrade dependencies or refactor already verified interfaces as a prerequisite to this task.

Inspect the existing proof files and preserve a recoverable baseline. Add new modules for the new mathematics, and include completed modules in the default library build. No redundant reimplementation of the trace or Newton development is needed.

## Milestone 1: the norm identity constructs the signed incidences

Suggested module: `TraceCriterion/NormIncidence.lean`.

Let K be a field. Reuse the existing normalized polynomials

\[
a=X^3+a_2X^2+a_1X+a_0,\qquad b=b_1X+b_0,
\]

and put

\[
N=a^2-(X^3+7)b^2.
\]

Let C be a monic, split, squarefree quintic over K, and let Q_0=(r,y_0) satisfy y_0^2=r^3+7. Assume

\[
C(r)\ne0,\qquad a(r)+b(r)y_0=0,
\]

\[
N=(X-r)C.
\]

Prove:

1. N is squarefree.
2. At every root z of N, b(z) is nonzero. If b(z)=0, the norm identity forces a(z)=0, so (X-z)^2 divides N, a contradiction.
3. Enumerate the five roots x_i of C and define y_i=-a(x_i)/b(x_i).
4. Prove y_i^2=x_i^3+7 and a(x_i)+b(x_i)y_i=0.
5. Prove distinctness of the six abscissae and establish the six incidences, including Q_0.

Derive denominator nonvanishing; do not add it as an unproved hypothesis in the final norm-based theorem. This milestone is polynomial algebra and does not require the curve to be nonsingular.

The norm equation alone does not determine the anchor sign. Keep the signed anchor incidence in every final statement.

## Milestone 2: complete the original norm-based descent application

Suggested module: `TraceCriterion/NormDescent.lean`.

First implement the case that matches the verified theorem's interface: C,H in F_p[X], and normalized coefficients a,b in a field extension K/F_p. Let iota be the field embedding. Assume the existing quintic trace/divisibility/splitting/squarefreeness/nonvanishing hypotheses, C(r) nonzero, a rational curve anchor (r,y_0), the signed anchor incidence, and

\[
a^2-(X^3+7)b^2=(X-\iota(r))\operatorname{map}_{\iota}(C).
\]

Apply Milestone 1 over K. Apply the already proved trace criterion to obtain base-field square roots, and prove that the *constructed* ordinates -a(iota(x_i))/b(iota(x_i)) lie in the image of F_p. Then apply the existing six-point descent result to these actual incidences and this actual coefficient vector.

The final theorem must conclude that the normalized coefficients descend from the norm identity and the stated guards. It must not merely assume the six incidences as an additional input.

Support y_0=0 by using `six_point_frobenius_descent`, which already permits it. The stronger packaged quintic theorem assumed y_0 nonzero to conclude all six ordinates nonzero. That extra conclusion is unnecessary here. Retain the existing nonvanishing assumptions at the residual roots required by the trace theorem.

Do not broaden this first milestone to a quintic initially in K[X] unless an actual caller requires it. That later extension needs descent of a monic divisor of the image of a split squarefree H, plus any required scalar-extension compatibility for the trace. Record it as a separate extension if deferred.

## Milestone 3: establish the divisor and the actual group equation

Suggested module: `TraceCriterion/RelationSoundness.lean`.

Inspect the pinned mathlib infrastructure for the actual curve point group, rational functions, divisors, and their connection early, in parallel with the polynomial work. Do not guess API names. Establish which general ingredients are available and which need proof.

### Geometric target

Let E be the smooth projective curve

\[
Y^2Z=X^3+7Z^3,
\]

with identity O=[0:1:0]. Require nonzero discriminant

\[
\Delta=-16\cdot27\cdot49.
\]

For the finite-field application, p>5 must be supplemented by p!=7. The existing algebraic theorems do not need this new geometric restriction.

With the assumptions and constructed points from Milestone 1, set

\[
F=a(x)+b(x)y,\qquad P_i=(x_i,-a(x_i)/b(x_i)).
\]

Prove, for the actual rational function and divisor notions,

\[
\operatorname{div}(F)=[Q_0]+\sum_{i=1}^{5}[P_i]-6[O].
\]

The intended argument is:

- x has pole order two and y pole order three at O;
- the monic x^3 term gives F exactly pole order six, with no affine poles;
- the six distinct finite incidences give six zeros;
- degree zero of a principal divisor forces those to be all the zeros, each simple;
- the elliptic group/divisor-class correspondence gives

\[
\sum_{i=1}^{5}P_i=-Q_0.
\]

The conclusion must use the existing elliptic-curve group operation. Do not define a substitute sum that makes the statement tautological, assume the divisor-to-sum assertion, or use a custom axiom.

If the necessary divisor infrastructure is absent, implement the minimum general results needed, or give a complete proof using the existing total group law. A coordinate proof must handle the branches of that group law; do not add assumptions excluding inconvenient intermediate additions merely to simplify formulas. If the geometric proof remains unfinished, report the exact missing lemma and keep Milestones 1 and 2 as separate completed results.

### Final relation-soundness theorem

For a finite target R=(r,y_R), choose

\[
Q_0=-R=(r,-y_R),\qquad a(r)-y_Rb(r)=0.
\]

Compose the proved statements to conclude

\[
P_1+P_2+P_3+P_4+P_5=R.
\]

If C divides H, also prove H(x(P_i))=0 for every i. In the prime-field application, make the points' membership in E(F_p) explicit. The final theorem should state that any candidate satisfying the guarded norm system reconstructs five factor-base points whose group sum is R.

This is soundness. It does not assert existence of a candidate for every target, completeness across all charts, novelty, or an efficient way to find the candidate.

## Boundary cases for this round

Cover the distinct-root chart first. Preserve these boundaries explicitly:

- C is split, squarefree, monic of degree five, and C(r) is nonzero.
- The anchor and reconstructed points are affine; the monic cubic normalization is retained.
- Common roots of a,b and b identically zero are ruled out by the proved squarefree-norm argument.
- The geometric theorem should permit zero-ordinate points when its other hypotheses hold. Such a point need not give a repeated norm root. No division by its ordinate is needed in the divisor proof.
- The trace-based application retains its residual nonvanishing guard. Do not silently generalize that criterion to zero cubic values.
- The target sign is fixed by the anchor -R. Independent square-root sign choices are not substitutes for the constructed incidences.
- Intermediate group sums equal to O or requiring doubling are handled by the total group law.

Defer the multiplicity-aware extension, anchor collisions, points at infinity, lower-pole charts, the converse/existence theorem, and full coverage of all five-point relations to a later task. State these as scope exclusions, not as impossibility results.

## Completion gates

Add `AuditNormDescent.lean` for Milestones 1-2 and `AuditRelation.lean` for the actual group-sum theorem. These should print the full final statements and their axiom dependencies. Include the new completed proof modules in the default build.

No `sorry`, `admit`, `sorryAx`, project-defined axioms, circular assumptions, silently weakened statements, or finite-case replacements in completed proofs. Use ordinary kernel-checkable proof terms; do not close principal results through `native_decide`, `Lean.ofReduceBool`, or an external oracle. Report the actual axiom dependencies; the existing standard foundational dependencies are acceptable.

At completion run one clean project build and the existing audits plus the new audits:

```bash
lake clean traceCriterion
lake build
lake env lean AuditCore.lean
lake env lean AuditConic.lean
lake env lean AuditNewton.lean
lake env lean AuditDescent.lean
lake env lean AuditNormDescent.lean
lake env lean AuditRelation.lean
```

Retain commands, exit codes, and output. If a stage is incomplete, report that explicitly rather than weakening the theorem to make its audit pass. Existing successful stages remain useful and should be retained.

Return:

1. The source project, including all new proof and audit files, with dependency binaries/caches omitted.
2. `ENVIRONMENT.md`, `lean-toolchain`, the dependency lockfile, and exact mathlib/project revisions or source manifests.
3. Updated `CLAIM_MAP.md` with full hypotheses, conclusions, stage status, and axiom dependencies.
4. `BUILD_LOG.txt` with the final verification commands and results.
5. A short list of any outstanding lemmas or deferred cases.

Continue autonomously through the milestones. The acceptance criterion for full completion is the actual group-sum theorem derived from the norm identity and signed anchor incidence. Preserve the distinctions between a proved algebraic construction, a proved descent application, and a proved elliptic group relation.

## After this task

Once relation soundness is complete, the research can return to whether the compact system yields useful solving performance. That is a separate task requiring matched baselines and retained unsuccessful/timeout outcomes. No new solver benchmark or novelty claim is required for this formalization round.
