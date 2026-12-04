# Review of the distinct-root relation-soundness formalization

**4 December 2026.** Source-level comparison of Codex's `tracecriterion-relation-source.zip` with the original blueprint and subsequent relation-soundness specification.

## 1. Assessment

**The two named theorems establish the intended guarded group-soundness conclusion.** The previously missing implication from the norm factorization and correctly signed anchor incidence to an equality in mathlib's actual projective elliptic-curve group is now present. The prime-field wrapper also composes the trace criterion and coefficient descent, so its five output points and group equation are over the prime field. [S1-S4]

The implementation does not prove every conclusion of the original four-part geometric statement. In particular, the literal projective divisor identity and the exact pole order at infinity remain unformalized. Instead, it proves a principal affine ideal factorization and applies mathlib's injective point-to-class homomorphism, then transports the equality through the affine-projective additive equivalence. This is a complete alternative proof of the required group equation. The task specification explicitly allowed an alternative complete proof and made the actual group equation its acceptance criterion. [S1-S2, S5-S7]

The appropriate current status is therefore:

> **Distinct-root relation soundness: proved in the supplied Lean project. Literal projective divisor and infinity-order formulas: deferred. Candidate existence, representation coverage, and candidate-search cost: unestablished.**

This review examined the actual source statements and proof composition, the final recorded build and audit outputs, dependency pins, and source-manifest hashes. It did not independently compile the project or rerun Lean. The source and audit evidence are consistent with the reported verification. [S8-S10]

## 2. Sources and comparison baselines

The original blueprint primarily specified the trace, uniqueness, and Frobenius-descent development. The later exact residual-group-sum note and Codex task expanded the geometric objective. These baselines should not be conflated.

| Reference | Source | Role |
|---|---|---|
| S1 | [RelationSoundness.lean](sandbox:/workspace/scratch/d859b27cb295/relation_source_review/TraceCriterion/RelationSoundness.lean) | Actual group theorems, point definitions, discriminant, and proof composition |
| S2 | [AffineZeros.lean](sandbox:/workspace/scratch/d859b27cb295/relation_source_review/TraceCriterion/AffineZeros.lean) | Principal affine ideal factorization from incidence and norm degree |
| S3 | [NormIncidence.lean](sandbox:/workspace/scratch/d859b27cb295/relation_source_review/TraceCriterion/NormIncidence.lean) | Squarefree norm, denominator nonvanishing, signed ordinates and six incidences |
| S4 | [NormDescent.lean](sandbox:/workspace/scratch/d859b27cb295/relation_source_review/TraceCriterion/NormDescent.lean) | Norm-based prime-field descent and its composition with earlier trace results |
| S5 | [BLUEPRINT.md](sandbox:/workspace/scratch/d859b27cb295/lean_trace_handoff/BLUEPRINT.md) | Original algebra/trace targets; Section 6 specifies the norm-based descent argument |
| S6 | [norm_residual_group_sum_lemma.md](sandbox:/workspace/scratch/d859b27cb295/norm_residual_group_sum_lemma.md) | Full proposed four-part geometric statement, divisor proof, signs, and exceptions |
| S7 | [CODEX_NEXT_STEPS.md](sandbox:/workspace/scratch/d859b27cb295/CODEX_NEXT_STEPS.md) | Accepted scope, alternative-proof permission, and completion gates |
| S8 | [CLAIM_MAP.md](sandbox:/workspace/scratch/d859b27cb295/relation_source_review/CLAIM_MAP.md) | Supplied statements, audit dependencies, and explicit deferred scope |
| S9 | [BUILD_LOG.txt](sandbox:/workspace/scratch/d859b27cb295/relation_source_review/BUILD_LOG.txt) | Recorded clean build and six final audit runs |
| S10 | [ENVIRONMENT.md](sandbox:/workspace/scratch/d859b27cb295/relation_source_review/ENVIRONMENT.md) and [SOURCE_MANIFEST.sha256](sandbox:/workspace/scratch/d859b27cb295/relation_source_review/SOURCE_MANIFEST.sha256) | Declared environment, reconstruction history, and snapshot integrity |

The source archive itself is [tracecriterion-relation-source.zip](sandbox:/workspace/scratch/d859b27cb295/upload/tracecriterion-relation-source.zip). Its SHA-256 is `52a50d06084dda34c6a6853dab22d79e0002c59738b362cd3e9262b65d299e5e`.

## 3. Exact mathematical scope of the generic theorem

The theorem `TraceCriterion.Results.norm_residual_points_sum_target` works over a field K. It uses the actual curve with Weierstrass coefficients (0,0,0,0,7), with nonzero discriminant. The Lean section also has `[DecidableEq K]`, which is available classically and is an implementation requirement rather than a substantive restriction to a special family of fields. [S1]

To avoid confusing a polynomial with the rational function, write C for the source's polynomial `f`, and put

\[
a=X^3+a_2X^2+a_1X+a_0,\qquad b=b_1X+b_0,
\qquad F=a(x)+b(x)y.
\]

Its mathematical inputs are:

1. The curve E: y²=x³+7 is nonsingular, expressed as Δ≠0.
2. C is monic, split over K, squarefree, and has degree five.
3. R=(r,y_R) is an affine K-point, so y_R²=r³+7.
4. C(r)≠0.
5. The signed anchor incidence is a(r)−y_R b(r)=0.
6. The norm identity is

   \[
   a(X)^2-(X^3+7)b(X)^2=(X-r)C(X).
   \]

The conclusion supplies an enumeration x₁,…,x₅ of the roots of C, with all six abscissae r,x₁,…,x₅ distinct, and defines

\[
y_i=-\frac{a(x_i)}{b(x_i)}.
\]

It proves the curve equations y_i²=x_i³+7 and

\[
\boxed{\sum_{i=1}^{5}(x_i,y_i)=R}
\]

in `(shortWeierstrassSeven K).toProjective.Point`, using mathlib's existing group operation. It additionally proves H(x_i)=0 for every polynomial H over K divisible by C. Thus factor-base membership is available for any such H. [S1]

There is no trace hypothesis here: all coefficients and split roots already lie in K, so the signed ordinates are automatically K-rational once denominator nonvanishing is proved. There is also no nonzero-ordinate hypothesis, either for R or for the residual points. The generic discriminant condition allows characteristic five; the stricter p>5 condition belongs to the later trace application. [S1, S3]

Denominator nonvanishing is a derived fact, not an added premise. `norm_incidences_of_roots` and `norm_residual_incidences` explicitly return b(r)≠0, b(x_i)≠0, b≠0, squarefreeness of the full norm, and all six incidences. The final group theorem does not repeat those facts as output conjuncts. [S3]

## 4. Exact mathematical scope of the prime-field theorem

The theorem `TraceCriterion.Results.norm_quintic_relation_soundness` adds the original trace and descent interface. Its coefficient field L may be any field equipped with an F_p-algebra structure; it need not be a finite or algebraic extension. Write ι:F_p→L for the induced embedding. [S1, S4]

### Inputs

The hypotheses are:

- p is prime, p>5, and p≠7.
- C,H belong to F_p[X]. C is monic of degree five and C divides H.
- H splits over F_p and is squarefree.
- For every root z of H, z³+7≠0.
- The actual quotient-algebra trace accepts:

  \[
  \operatorname{Tr}_{\mathbb F_p[X]/(C)\,/\,\mathbb F_p}
    \left([X^3+7]^{(p-1)/2}\right)=5
    \quad\text{in }\mathbb F_p.
  \]

- The target coordinates r,y_R belong to F_p and satisfy y_R²=r³+7, with C(r)≠0.
- A normalized coefficient vector c is supplied over L, giving a_c and b_c.
- The signed anchor incidence is

  \[
  a_c(\iota(r))-\iota(y_R)b_c(\iota(r))=0.
  \]

- The supplied norm factorization is

  \[
  a_c(X)^2-(X^3+7)b_c(X)^2
  =(X-\iota(r))\operatorname{map}_{\iota}(C).
  \]

Splitting and squarefreeness of C are derived from C dividing the specified H. The trace is taken in `AdjoinRoot f`, the actual polynomial quotient, rather than a substitute definition chosen to make the criterion true. [S1, S4, S5]

### Outputs

The theorem produces x,y,d:Fin 5→F_p such that:

1. C=∏ᵢ(X−x_i), and the six abscissae r,x₁,…,x₅ are distinct.
2. Every x_i is a root of H.
3. Every residual y_i is nonzero and satisfies y_i²=x_i³+7.
4. The signs match the actual input expression:

   \[
   \iota(y_i)=-\frac{a_c(\iota(x_i))}{b_c(\iota(x_i))}.
   \]

5. The original normalized coefficients descend: ι(d_j)=c_j for every coefficient index j.
6. The five actual projective points over F_p sum to the target R over F_p.

The target ordinate may equal zero. The nonzero-cubic guard is imposed at roots of H, and therefore at the selected residual roots; it is not imposed at an arbitrary target abscissa. The proof uses the lower-level six-point Frobenius-descent theorem, avoiding the extra nonzero-anchor condition in the older packaged incidence-based descent theorem. [S1, S4]

The descended norm and anchor equations are also proved and returned by the intermediate `norm_quintic_coefficients_descend`. The final wrapper retains coefficient descent, signed-coordinate correspondence, factor-base membership, and the group equation, without repeating those intermediate equations. [S4]

## 5. Hypothesis and conclusion comparison

| Issue | Original requirement | Implemented statement | Assessment |
|---|---|---|---|
| Curve | Smooth y²=x³+7 | Same curve; Δ≠0 generically | Exact match |
| Prime-field smoothness | p>5 plus p≠7 for the group theorem | Both conditions explicit | Exact match; the additional p≠7 guard is geometric |
| Normalization | Monic cubic a; degree of b at most one | `conicA c`, `conicB c` | Exact match; constant b is allowed |
| Generic residual polynomial | Monic, split, squarefree quintic | All four assumptions explicit | Exact match |
| Prime-field polynomial | Base-field C dividing split squarefree H | Same; properties transferred to C | Matches the immediate accepted task |
| Extension-valued starting quintic | Optional branch in BLUEPRINT §6 | Not implemented by the final wrapper | Deferred branch; no claim that C itself descends |
| Anchor separation | C(r)≠0 | Same | No stronger H(r)≠0 assumption is added |
| Target sign | F vanishes at −R | a(r)−y_R b(r)=0 | Correct; residual sum is R |
| Norm identity | a²−(X³+7)b²=(X−r)C | Same, with scalar mapping where needed | Exact match |
| Denominator nonvanishing | Must follow from squarefreeness | Proved in public supporting lemmas | No extra nonvanishing premise |
| Six incidences | Must follow from norm data | Constructed in NormIncidence | Earlier norm-to-incidence gap closed |
| Residual signs | The signed ordinates determined by F | Explicit signedOrdinate equalities | No substitution of independently chosen square roots |
| Root enumeration | Work with a distinct enumeration | Public theorem supplies an existential enumeration | Interface difference; private proof also handles a supplied enumeration |
| Rationality | Points in E(F_p) in the final wrapper | x,y explicitly in `ZMod p`; actual group over that field | Exact match |
| Coefficient descent | Original normalized coefficients descend | An explicit d with ι(d)=c | Exact match |
| Actual group operation | Existing elliptic group | Actual projective Point group | Exact match |
| Zero target ordinate | Permitted in the geometric target and next task | Permitted by both named theorems | Earlier unnecessary wrapper restriction removed |
| Zero residual ordinate | Generic geometry permits it; trace wrapper excludes it | Same separation | Exact match |
| Literal divisor identity | div(F)=[−R]+Σ[P_i]−6[O] | Not formalized | A planned conclusion remains deferred |
| Infinity order | ord_O(F)=−6 | Not formalized | Polynomial norm degree six is not a pole-order theorem |
| Existence/search | Separate from soundness | Satisfying c, norm and anchor identities are premises | Scope preserved |

This comparison is semantic, using the original mathematical targets and the actual reconstructed implementation. The original uncompiled target files are not byte-identical to Codex's project. The new bundle now contains the implementation needed for this stronger source review. [S1-S8, S10]

## 6. Why the affine ideal proof establishes the group equation

### 6.1 Construct the actual signed points

Squarefreeness of C and C(r)≠0 make (X−r)C squarefree. If b(z)=0 at a norm root z, the norm identity gives a(z)=0. Thus X−z divides both a and b, so (X−z)² divides a²−(X³+7)b², contradicting squarefreeness. This applies at all five residual roots and at the anchor. It also excludes b=0 under the current hypotheses. [S3]

Consequently, y_i=−a(x_i)/b(x_i) is defined with a nonzero denominator. Evaluating the norm gives the curve equation and the incidence F(P_i)=0. The supplied signed anchor equation is F(−R)=0. No division by a point ordinate is used, which is why a zero-ordinate anchor is supported. [S1, S3]

### 6.2 Account for all six affine zeros using ideals

In the actual affine coordinate ring, the function is represented by

\[
F=a(x)+b(x)y.
\]

Let Q₀=−R and let m₀,m₁,…,m₅ be the six point ideals. Incidence gives (F)⊆∩ᵢmᵢ. Distinct abscissae imply pairwise comaximality, so the intersection equals the product and its quotient is K⁶ by the Chinese remainder theorem. [S2]

The source separately identifies the actual coordinate-ring norm with `conicNorm c`. Its nonvanishing and degree six follow from the monic quintic factorization. The theorem `finrank_quotient_span_eq_natDegree_norm` gives dimension six for the quotient by (F). Hence the natural surjection from that quotient to the quotient by ∩ᵢmᵢ is between vector spaces of equal finite dimension and is injective. This upgrades containment to

\[
(F)=\mathfrak m_{Q_0}\prod_{i=1}^{5}\mathfrak m_{P_i}.
\]

The ideal factorization is derived from the polynomial data; it is not assumed as a disguised group-sum hypothesis. [S1-S2]

### 6.3 Pass to ideal classes and the existing point group

A principal ideal has identity class. The product of the six point ideals therefore has identity class. `affine_incidence_points_sum_zero` applies the actual point-to-class homomorphism and its injectivity to obtain

\[
Q_0+\sum_iP_i=O
\]

in mathlib's affine point group. The result is transported through `WeierstrassCurve.Projective.Point.toAffineAddEquiv` to the actual projective group. The source uses its addition-preserving properties explicitly. [S1]

The relevant public mathlib APIs are documented in the official [affine point module](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.html#WeierstrassCurve.Affine.Point.toClass_injective) and [projective point module](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/EllipticCurve/Projective/Point.html#WeierstrassCurve.Projective.Point.toAffineAddEquiv). These current documentation pages explain the API roles; the supplied source and dependency pin are the version-specific evidence for this project.

Finally, the proof identifies Q₀=(r,−y_R) with the actual group negative of R and cancels that anchor. There are no assumptions excluding intermediate doubling, inverse addition, or partial sums equal to O. Those cases are handled by the existing total group operation. [S1]

### 6.4 What this route leaves unformalized

This establishes the group equation without constructing a projective divisor or proving ord_O(F)=−6. The affine ideal equality records the complete affine vanishing data in this chart, but the project has no new declaration about the literal projective divisor or the order at O. These must remain separately marked as deferred. They are not missing prerequisites of the proved soundness theorem. [S1-S2, S6-S8]

## 7. Exceptions, coverage, existence, and computational cost

| Case or claim | Present status |
|---|---|
| A supplied candidate satisfying every guard reconstructs a genuine target relation | Proved |
| Coefficients initially over L, with C and H over F_p | Supported; actual coefficient descent proved |
| Target y_R=0 | Supported |
| Residual y_i=0 | Supported by generic geometry; excluded by the trace wrapper's explicit H-root guard |
| b constant and nonzero | Allowed if the remaining hypotheses hold |
| b identically zero or b vanishing at a selected norm root | Proved impossible under the current squarefree-norm hypotheses |
| H(r)=0 but C(r)≠0 | Not excluded by the theorem; the minimal separation guard is on C |
| Repeated residual roots, repeated residual abscissae, or an inverse pair sharing an abscissa | Outside this chart |
| Anchor collision C(r)=0 | Outside this chart |
| Input target O, residual points at infinity, or lower-pole/other normalization charts | Not covered |
| Intermediate group operations involving O or doubling | Handled by the actual total group law |
| Initially extension-valued residual C | Separate divisor-descent branch remains unimplemented |
| Literal projective divisor and infinity-order theorem | Unformalized |
| A satisfying candidate exists for every target/factor base | Not proved |
| Every intended relation admits this normalized representation | Not proved |
| Efficient candidate search or improved cryptanalytic complexity | Not established |
| Historical mathematical novelty | Not established |

These are scope statements, not impossibility results outside the theorem's hypotheses. In particular, failure of a distinct-root guard does not show that no five-point decomposition exists. [S1-S8]

The quantifier order matters. Schematically, the theorem proves

\[
\forall(C,H,R,c),\quad
\operatorname{Guards}(C,H,R,c)
\Longrightarrow
\exists(x,y,d),\ \operatorname{CorrectRelation}(x,y,d,R,c).
\]

It does not prove

\[
\forall(H,R),\quad\exists(C,c),\ \operatorname{Guards}(C,H,R,c),
\]

and supplies no bound on the time needed to find C and c. The existentials in the conclusion enumerate roots, construct signed lifts, and witness descent from an already satisfying candidate. They do not express candidate existence for an arbitrary instance. [S1]

The source also uses noncomputable constructions and classical choice. An efficient reconstruction algorithm can be considered separately, but an existential Lean theorem alone is not an executable search procedure or complexity theorem. Neither the formal soundness result nor inexpensive checking of one candidate establishes inexpensive solution of the unknown-parameter system. [S1, S3-S4]

No new solver experiment or scalar-recovery run was performed for this review. Existing benchmark conclusions, including unresolved cases, remain unchanged.

## 8. Build, audit, and reproducibility evidence

The final verification block records the following commands, all with exit status zero. [S9]

| Command | Recorded outcome |
|---|---|
| `lake clean traceCriterion` | Successful clean of the project package |
| `lake build` | Successful build; 4,388 jobs completed |
| `lake env lean AuditCore.lean` | Passed; 14 audited declarations |
| `lake env lean AuditConic.lean` | Passed; 1 audited declaration |
| `lake env lean AuditNewton.lean` | Passed; 6 audited declarations |
| `lake env lean AuditDescent.lean` | Passed; 3 audited declarations |
| `lake env lean AuditNormDescent.lean` | Passed; 7 audited declarations |
| `lake env lean AuditRelation.lean` | Passed; 8 audited declarations |

There are **39 distinct audited declaration names**, not a count inflated by duplicate entries. All appear in the supplied claim map. The union of their printed axiom dependencies is exactly

```text
propext
Classical.choice
Quot.sound
```

No `sorryAx` or custom axiom dependency appears in those outputs. A supplementary scan of all 21 Lean source and audit files found no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `sorryAx`, `ofReduceBool`, or `implemented_by` occurrence. The recorded dependency audits are the more direct evidence for the 39 advertised declarations. [S8-S9]

The final build is successful, not warning-free. Its 73 warning headers consist of 66 module-system import advisories, five tactic suggestions, and two unused-variable warnings in the Newton audit. None is a failed proof. The root module imports the new relation-soundness module, so it is included in the default build. [S9]

The supplied pins are:

- Lean `leanprover/lean4:v4.36.0`.
- Logged Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Logged Lake `5.0.0-src+611c117`.
- Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, consistent between the project configuration and dependency lockfile.
- Eight additional dependency revisions in the lockfile. [S10]

All 33 file hashes in `SOURCE_MANIFEST.sha256` were recomputed and matched. The manifest covers every supplied Lean source/audit, the main documentation and logs, and the build/dependency configuration. The archive has no project Git revision; its source manifest identifies the snapshot. [S10]

The environment notes explain that the recorded local verification used unpacked dependency archives and local path overrides because terminal DNS failed. The published project declares the Git pins; toolchain/dependency binaries and caches are excluded from the delivered source archive. These facts help identify the recorded environment, but the review did not reproduce that environment. [S10]

**Evidence limit:** matching hashes establish consistency of the uploaded files with their manifest. They do not independently establish that the log was generated by recompiling exactly those bytes. The accurate claim is that the supplied source snapshot and final log support the reported successful clean build and six audits, with source-level inspection finding no mismatch in the intended guarded group-soundness statement.

## 9. Project-summary update

The updated [secp256k1_research_context.md](sandbox:/workspace/scratch/d859b27cb295/secp256k1_research_context.md) records the following status:

> The distinct-root normalized chart now has a proved soundness theorem linking a supplied norm factorization and incidence at −R to five signed residual points whose sum is R in mathlib's actual projective elliptic-curve group. The polynomial stage derives denominator nonvanishing and all six incidences. The prime-field wrapper combines the existing trace criterion and Frobenius descent to produce five points in E(F_p) with abscissae among the roots of H, and it descends the supplied normalized coefficients. It assumes p>5 and p≠7 and permits a target with zero ordinate. The group proof uses affine ideal factorization and injectivity of the point-to-class homomorphism; the literal projective divisor and pole-order formulas remain unformalized. Candidate existence, representation coverage, multiplicity and other-chart extensions, novelty, and the cost of finding satisfying candidates remain separate open questions.

The earlier norm-residuals-to-group-sum milestone is marked completed for this guarded chart. The summary no longer lists it as the central mathematical gap, and now records the supplied source project, exact dependency pins, six audits, and 39 declarations. Historical reports and benchmark outcomes are retained as historical evidence.

## Appendix: exact source theorem signatures

The following signatures are copied from `TraceCriterion/RelationSoundness.lean` without their proof bodies. They are in namespace `TraceCriterion.Results`, with `open Polynomial` and section variables `{K : Type*} [Field K]`. They are excerpts from the supplied project, not a separate newly compiled Lean file.

### norm_residual_points_sum_target

```lean
theorem norm_residual_points_sum_target [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0) (c : Fin 5 → K) (f : K[X])
    (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f) (hdeg : f.natDegree = 5)
    (r yR : K) (hr : f.eval r ≠ 0) (hyR : yR ^ 2 = r ^ 3 + 7)
    (hanchor : (Targets.conicA c).eval r - yR * (Targets.conicB c).eval r = 0)
    (hnorm : conicNorm c = (X - C r) * f) :
    ∃ x : Fin 5 → K, f = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      (∀ H : K[X], f ∣ H → ∀ i, H.IsRoot (x i)) ∧
      let y (i : Fin 5) := signedOrdinate (Targets.conicA c) (Targets.conicB c) (x i)
      ∃ hy : ∀ i, y i ^ 2 = x i ^ 3 + 7,
        (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = shortWeierstrassSevenPoint hΔ hyR
```

### norm_quintic_relation_soundness

```lean
theorem norm_quintic_relation_soundness
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p) (hp7 : p ≠ 7)
    {L : Type*} [Field L] [Algebra (ZMod p) L]
    (f H : (ZMod p)[X]) (hm : f.Monic) (hdeg : f.natDegree = 5) (hdvd : f ∣ H)
    (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0)
    (htrace : Algebra.trace (ZMod p) (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p))
    (r yR : ZMod p) (hyR : yR ^ 2 = r ^ 3 + 7) (hr : f.eval r ≠ 0)
    (c : Fin 5 → L)
    (hanchor : (Targets.conicA c).eval (algebraMap (ZMod p) L r) -
      algebraMap (ZMod p) L yR * (Targets.conicB c).eval (algebraMap (ZMod p) L r) = 0)
    (hnorm : conicNorm c = (X - C (algebraMap (ZMod p) L r)) * f.map (algebraMap (ZMod p) L)) :
    letI : Fact p.Prime := ⟨hp⟩
    let hΔ := shortWeierstrassSeven_discriminant_ne_zero p hp hp5 hp7
    let ι := algebraMap (ZMod p) L
    ∃ (x y d : Fin 5 → ZMod p),
      f = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      (∀ j, ι (d j) = c j) ∧ (∀ i, H.IsRoot (x i)) ∧
      (∀ i, y i ≠ 0 ∧
        ι (y i) = signedOrdinate (Targets.conicA c) (Targets.conicB c) (ι (x i))) ∧
      ∃ hy : ∀ i, y i ^ 2 = x i ^ 3 + 7,
        (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = shortWeierstrassSevenPoint hΔ hyR
```
