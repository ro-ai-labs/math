# Task for Codex: prove the trace criterion and conic uniqueness in Lean

Work in Lean 4 with mathlib. The attached `lean_trace_handoff` directory is a mathematical specification, not a completed proof project. Read `README.md`, `THEOREMS.md`, `BLUEPRINT.md`, and `ACCEPTANCE.md` before implementing. The supplied `.lean` files are uncompiled proposition and audit templates. No historical novelty or cryptanalytic result is claimed.

## Objective and priority

Prove universal mathematical statements, with the original meanings and hypotheses. The first core milestone is the actual quotient-algebra character criterion, including the bridge from a polynomial quotient to a product algebra. Finite tests, large constant arithmetic, or a theorem about a replacement definition of trace are insufficient.

Implement the following in order, and expose exact-type wrappers in `TraceCriterion/Results.lean` so `AuditCore.lean` can check them:

1. `sign_sum_eq_card_iff : Targets.SignSumStatement`.
2. `character_sum_eq_card_iff : Targets.CharacterSumStatement`.
3. `product_algebra_trace : Targets.ProductTraceStatement`.
4. `split_quotient_trace : Targets.SplitQuotientTraceStatement`.
5. `quotient_character_criterion : Targets.QuotientCharacterStatement`.

All result declarations belong to namespace `TraceCriterion.Results`; `Targets` is `TraceCriterion.Targets`. Introduce local `Fact (Nat.Prime p)` instances from the explicit primality hypotheses when required by mathlib.

## Principal mathematical theorem

Let p be an odd prime, 0 < r < p, x : Fin r -> F_p injective, C = product_i (X - x_i), and A = F_p[X]/(C). For every g in F_p[X] nonzero at every x_i, prove

    Algebra.trace F_p A ([g]^((p-1)/2)) = (r : F_p)
      iff every g(x_i) is a square in F_p.

The Lean target uses exponent p/2, matching mathlib's Euler-criterion API. Prove its equality with (p-1)/2 for odd p when giving the mathematical surface statement.

The intended proof is: Euler's criterion gives signs; if m signs are negative, their sum is r - 2m; equality to r implies p divides m; m <= r < p forces m = 0. Separately prove that the actual quotient's evaluation map is an F_p-algebra equivalence with F_p^r, that it maps polynomial classes to evaluations, and that multiplication trace is preserved. The quotient is generally not a field. Do not add irreducibility to obtain convenient instances.

For the root-free extension, prove root enumeration for every monic split squarefree C of degree r. Then specialize to r = 5, g = X^3 + 7, and C dividing a split squarefree H. The transfer of splitting, squarefreeness, and nonvanishing from H is part of that extension. Report it separately from the explicit-root theorem.

## Separate conic milestone

Prove `six_point_normalized_uniqueness : Targets.SixPointUniquenessStatement` and pass `AuditConic.lean`.

Over any field K, suppose six points satisfy y_i^2 = x_i^3 + 7 with pairwise distinct x_i. Two normalized expressions

    a(X) + b(X)Y,
    a = X^3 + a2 X^2 + a1 X + a0,
    b = b1 X + b0

that vanish at all six points must have identical coefficients. Use u = a-a', v = b-b', and N = u^2 - (X^3+7)v^2. The degree is at most five and N has six distinct roots, so N = 0. Coefficients 5, 4, 3, 2, and 0 successively force the five differences to vanish. This proof requires no curve-divisor formalization. It establishes uniqueness conditional on existence, not existence for arbitrary points.

Only after these prerequisites, consider the Newton trace formulas and Frobenius descent in the blueprint. For Newton formulas, prove the matrix/quotient correspondence. For descent, prove rationality, nonvanishing, and distinctness of the six incidence points, then apply the proved uniqueness theorem to the Frobenius transform. A theorem assuming the desired uniqueness is not the final descent result.

## Environment and implementation

- Reuse a working Lean/mathlib project if present. Otherwise initialize one using the official mathlib project instructions. Pin matching versions and record the exact mathlib revision, `lean-toolchain`, and lockfile. Do not guess compatibility.
- Copy the proposed target and audit files into the configured project. First elaborate the definitions. Repair syntax/API compatibility without weakening their semantics, and report any changes.
- Inspect the actual pinned mathlib source. The blueprint's API links are starting points, not a substitute for checking signatures. In particular, `ZMod.euler_criterion` uses p/2, and `AdjoinRoot` models the quotient without requiring irreducibility.
- Configure the library target to import the proof modules. Do not report a green build of only target definitions as proof completion.
- Keep useful completed stages even if a later stage remains open. Work autonomously through ordinary implementation choices.

## Trust and semantic requirements

No `sorry`, `admit`, `sorryAx`, project-defined axioms, circular hypotheses, or silently weakened statements in completed proofs. For principal results use ordinary kernel-checkable proof terms; do not close them through `native_decide`, `Lean.ofReduceBool`, or an external oracle. Print axiom dependencies for every advertised theorem. Standard mathlib foundations such as `propext`, `Classical.choice`, and `Quot.sound` may appear and must be reported accurately.

Do not define “trace” as the desired sum and call the quotient theorem proved. Prove the semantic bridge to `Algebra.trace` on `AdjoinRoot C`. Do not replace arbitrary p and r by a finite list of cases. Do not infer mathematical novelty or computational advantage from formal verification.

Use the two small counterexamples in `THEOREMS.md` as supplementary checks of the guards. The universal proofs are the deliverable. There is no need to test private keys or run cryptanalytic experiments for this task.

## Completion evidence

Run and retain the output and exit statuses of:

    lake env lean --version
    lake --version
    lake exe cache get
    lake build
    lake env lean AuditCore.lean
    lake env lean AuditConic.lean

The last command is required only if conic uniqueness is claimed complete. Perform a clean rebuild of project-owned modules; retaining the mathlib cache is fine.

Return the source project, dependency pins, `ENVIRONMENT.md`, `BUILD_LOG.txt`, and a completed `CLAIM_MAP.md`. For each claimed theorem include the exact full statement, file and declaration, hypotheses, proof status, and `#print axioms` output. Include the source diff for any target changes. If a stage is unfinished, state the precise remaining lemma and label that stage incomplete. Do not substitute finite arithmetic results for a missing general theorem.
