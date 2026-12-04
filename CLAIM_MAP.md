# Claim map

Declarations use the namespace `TraceCriterion.Results`. The statements below
open `Polynomial`, `TraceCriterion.Targets`, and the `BigOperators` scope.
The quotient is
`AdjoinRoot` and its multiplication trace is mathlib's `Algebra.trace`.

The shared definitions in [Targets.lean](TraceCriterion/Targets.lean) are displayed below.

```lean
noncomputable def splitPoly {F : Type*} [CommRing F] {r : ℕ} (x : Fin r → F) : F[X] :=
  ∏ i, (X - C (x i))

noncomputable def conicA {K : Type*} [Field K] (c : Fin 5 → K) : K[X] :=
  X ^ 3 + C (c 0) * X ^ 2 + C (c 1) * X + C (c 2)

noncomputable def conicB {K : Type*} [Field K] (c : Fin 5 → K) : K[X] :=
  C (c 3) * X + C (c 4)

```

## Core targets and conic uniqueness

### `sign_sum_eq_card_iff`

Declaration in [Results.lean](TraceCriterion/Results.lean#L9). Verified locally by Lean.

Odd prime, size below the characteristic, and entries in {1, −1}.

```lean
theorem sign_sum_eq_card_iff :
  ∀ (p r : ℕ), Nat.Prime p → Odd p → r < p →
    ∀ ε : Fin r → ZMod p, (∀ i, ε i = 1 ∨ ε i = -1) →
      ((∑ i, ε i) = (r : ZMod p) ↔ ∀ i, ε i = 1)
```

```text
'TraceCriterion.Results.sign_sum_eq_card_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `character_sum_eq_card_iff`

Declaration in [Results.lean](TraceCriterion/Results.lean#L11). Verified locally by Lean.

Odd prime, size below the characteristic, and nonzero tuple entries.

```lean
theorem character_sum_eq_card_iff :
  ∀ (p r : ℕ), Nat.Prime p → Odd p → r < p →
    ∀ u : Fin r → ZMod p, (∀ i, u i ≠ 0) →
      ((∑ i, u i ^ (p / 2)) = (r : ZMod p) ↔
        ∀ i, ∃ y : ZMod p, y ^ 2 = u i)
```

```text
'TraceCriterion.Results.character_sum_eq_card_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `product_algebra_trace`

Declaration in [Results.lean](TraceCriterion/Results.lean#L13). Verified locally by Lean.

A field and a finite coordinate product.

```lean
theorem product_algebra_trace :
  ∀ (F : Type*) [Field F] (r : ℕ) (w : Fin r → F),
    Algebra.trace F (Fin r → F) w = ∑ i, w i
```

```text
'TraceCriterion.Results.product_algebra_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `split_quotient_trace`

Declaration in [Results.lean](TraceCriterion/Results.lean#L15). Verified locally by Lean.

A field and a positive number of distinct evaluation points.

```lean
theorem split_quotient_trace :
  ∀ (F : Type*) [Field F] (r : ℕ), 0 < r →
    ∀ x : Fin r → F, Function.Injective x →
      ∀ f : F[X],
        Algebra.trace F (AdjoinRoot (splitPoly x)) (AdjoinRoot.mk (splitPoly x) f) =
          ∑ i, f.eval (x i)
```

```text
'TraceCriterion.Results.split_quotient_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `quotient_character_criterion`

Declaration in [Results.lean](TraceCriterion/Results.lean#L18). Verified locally by Lean.

Odd prime, positive degree below the characteristic, distinct roots, and nonzero evaluations.

```lean
theorem quotient_character_criterion :
  ∀ (p r : ℕ), Nat.Prime p → Odd p → 0 < r → r < p →
    ∀ x : Fin r → ZMod p, Function.Injective x →
      ∀ g : (ZMod p)[X], (∀ i, g.eval (x i) ≠ 0) →
        (Algebra.trace (ZMod p) (AdjoinRoot (splitPoly x))
          (AdjoinRoot.mk (splitPoly x) g ^ (p / 2)) = (r : ZMod p) ↔
          ∀ i, ∃ y : ZMod p, y ^ 2 = g.eval (x i))
```

```text
'TraceCriterion.Results.quotient_character_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `six_point_normalized_uniqueness`

Declaration in [Results.lean](TraceCriterion/Results.lean#L33). Verified locally by Lean.

A field, six curve incidences with distinct abscissae, and two normalized coefficient vectors vanishing at all six.

```lean
theorem six_point_normalized_uniqueness :
  ∀ (K : Type*) [Field K] (x y : Fin 6 → K), Function.Injective x →
    (∀ i, y i ^ 2 = x i ^ 3 + 7) →
    ∀ c d : Fin 5 → K,
      (∀ i, (conicA c).eval (x i) + (conicB c).eval (x i) * y i = 0) →
      (∀ i, (conicA d).eval (x i) + (conicB d).eval (x i) * y i = 0) →
      c = d
```

```text
'TraceCriterion.Results.six_point_normalized_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Evaluation equivalence and extensions

### `splitEvalEquiv`

Declaration in [SplitTrace.lean](TraceCriterion/SplitTrace.lean#L45). Verified locally by Lean.

A field and an injective finite root tuple.

```lean
noncomputable def splitEvalEquiv {F : Type*} [Field F] {r : ℕ}
    (x : Fin r → F) (hx : Function.Injective x) :
    AdjoinRoot (Targets.splitPoly x) ≃ₐ[F] (Fin r → F)
```

```text
'TraceCriterion.Results.splitEvalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `splitEvalEquiv_mk`

Declaration in [SplitTrace.lean](TraceCriterion/SplitTrace.lean#L63). Verified locally by Lean.

A field, an injective finite root tuple, a polynomial, and a coordinate index.

```lean
theorem splitEvalEquiv_mk {F : Type*} [Field F] {r : ℕ}
    (x : Fin r → F) (hx : Function.Injective x) (f : F[X]) (i : Fin r) :
    splitEvalEquiv x hx (AdjoinRoot.mk (Targets.splitPoly x) f) i = f.eval (x i)
```

```text
'TraceCriterion.Results.splitEvalEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `odd_half`

Declaration in [Signs.lean](TraceCriterion/Signs.lean#L11). Verified locally by Lean.

An odd natural number.

```lean
theorem odd_half (p : ℕ) (hodd : Odd p) : p / 2 = (p - 1) / 2
```

```text
'TraceCriterion.Results.odd_half' depends on axioms: [propext, Quot.sound]
```

### `quotient_character_criterion_half`

Declaration in [Results.lean](TraceCriterion/Results.lean#L25). Verified locally by Lean.

The hypotheses of the explicit-root criterion, with the exponent (p − 1)/2.

```lean
theorem quotient_character_criterion_half (p r : ℕ) (hp : Nat.Prime p) (hodd : Odd p)
    (hr : 0 < r) (hrp : r < p) (x : Fin r → ZMod p) (hx : Function.Injective x)
    (g : (ZMod p)[X]) (hg : ∀ i, g.eval (x i) ≠ 0) :
    Algebra.trace (ZMod p) (AdjoinRoot (Targets.splitPoly x))
      (AdjoinRoot.mk (Targets.splitPoly x) g ^ ((p - 1) / 2)) = (r : ZMod p) ↔
      ∀ i, ∃ y : ZMod p, y ^ 2 = g.eval (x i)
```

```text
'TraceCriterion.Results.quotient_character_criterion_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `monic_split_squarefree_root_enumeration`

Declaration in [RootFree.lean](TraceCriterion/RootFree.lean#L16). Verified locally by Lean.

A monic, split, squarefree polynomial of degree r over a field.

```lean
theorem monic_split_squarefree_root_enumeration {F : Type*} [Field F] {f : F[X]} {r : ℕ}
    (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f) (hdeg : f.natDegree = r) :
    ∃ x : Fin r → F, Function.Injective x ∧ f = Targets.splitPoly x ∧
      ∀ a : F, f.IsRoot a ↔ ∃ i, x i = a
```

```text
'TraceCriterion.Results.monic_split_squarefree_root_enumeration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `root_free_quotient_character_criterion`

Declaration in [RootFree.lean](TraceCriterion/RootFree.lean#L51). Verified locally by Lean.

Odd prime, positive degree below the characteristic, a monic split squarefree modulus, and nonvanishing at its roots.

```lean
theorem root_free_quotient_character_criterion
    (p r : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hr : 0 < r) (hrp : r < p)
    (f g : (ZMod p)[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f)
    (hdeg : f.natDegree = r) (hg : ∀ a : ZMod p, f.IsRoot a → g.eval a ≠ 0) :
    Algebra.trace (ZMod p) (AdjoinRoot f) (AdjoinRoot.mk f g ^ ((p - 1) / 2)) =
      (r : ZMod p) ↔ ∀ a : ZMod p, f.IsRoot a → ∃ y : ZMod p, y ^ 2 = g.eval a
```

```text
'TraceCriterion.Results.root_free_quotient_character_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `quintic_cubic_quotient_character_criterion`

Declaration in [RootFree.lean](TraceCriterion/RootFree.lean#L76). Verified locally by Lean.

Prime above five, monic quintic divisor of a split squarefree polynomial, and nonvanishing of the cubic at the ambient roots.

```lean
theorem quintic_cubic_quotient_character_criterion
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    (f H : (ZMod p)[X]) (hm : f.Monic) (hdeg : f.natDegree = 5) (hdvd : f ∣ H)
    (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0) :
    Algebra.trace (ZMod p) (AdjoinRoot f)
        (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p) ↔
      ∀ a : ZMod p, f.IsRoot a → ∃ y : ZMod p, y ^ 2 = a ^ 3 + 7
```

```text
'TraceCriterion.Results.quintic_cubic_quotient_character_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Supplementary guard checks

### `size_guard_counterexample`

Declaration in [Signs.lean](TraceCriterion/Signs.lean#L82). Verified locally by Lean.

Fixed tuple length and characteristic five.

```lean
theorem size_guard_counterexample :
    ∃ u : Fin 5 → ZMod 5, (∀ i, u i ≠ 0) ∧
      (∑ i, u i ^ (5 / 2 : ℕ)) = (5 : ZMod 5) ∧
      ¬ (∀ i, ∃ y : ZMod 5, y ^ 2 = u i)
```

```text
'TraceCriterion.Results.size_guard_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `nonvanishing_guard_counterexample`

Declaration in [Signs.lean](TraceCriterion/Signs.lean#L98). Verified locally by Lean.

Fixed tuple length five and characteristic seven.

```lean
theorem nonvanishing_guard_counterexample :
    ∃ u : Fin 5 → ZMod 7, u 3 = 0 ∧
      (∑ i, u i ^ (7 / 2 : ℕ)) = (5 : ZMod 7) ∧
      ¬ (∀ i, ∃ y : ZMod 7, y ^ 2 = u i)
```

```text
'TraceCriterion.Results.nonvanishing_guard_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Newton trace formulas

The matrix uses subdiagonal ones and the negative coefficients of the
modulus in its final column. See [quinticCompanion](TraceCriterion/NewtonMatrix.lean#L8).

### `quintic_companion_trace_powers`

Declaration in [NewtonMatrix.lean](TraceCriterion/NewtonMatrix.lean#L13). Verified locally by Lean.

A commutative ring and five descending coefficients of a monic quintic.

```lean
theorem quintic_companion_trace_powers {F : Type*} [CommRing F] (a b c d e : F) :
    Matrix.trace (quinticCompanion a b c d e ^ (0 : ℕ)) = 5 ∧
    Matrix.trace (quinticCompanion a b c d e ^ (1 : ℕ)) = -a ∧
    Matrix.trace (quinticCompanion a b c d e ^ (2 : ℕ)) = a ^ 2 - 2 * b ∧
    Matrix.trace (quinticCompanion a b c d e ^ (3 : ℕ)) = -a ^ 3 + 3 * a * b - 3 * c ∧
    Matrix.trace (quinticCompanion a b c d e ^ (4 : ℕ)) =
      a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 + 4 * a * c - 4 * d ∧
    Matrix.trace (quinticCompanion a b c d e ^ (5 : ℕ)) =
      -a ^ 5 + 5 * a ^ 3 * b - 5 * a * b ^ 2 - 5 * a ^ 2 * c + 5 * b * c + 5 * a * d - 5 * e
```

```text
'TraceCriterion.Results.quintic_companion_trace_powers' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `quotient_root_leftMulMatrix`

Declaration in [Newton.lean](TraceCriterion/Newton.lean#L15). Verified locally by Lean.

A field and a monic polynomial. The matrix represents multiplication by the class of `X`.

```lean
theorem quotient_root_leftMulMatrix {F : Type*} [Field F] {f : F[X]} (hm : f.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.root f) =
      Matrix.of (fun i j : Fin f.natDegree =>
        if (j : ℕ) + 1 = f.natDegree then -f.coeff i else if (i : ℕ) = j + 1 then 1 else 0)
```

```text
'TraceCriterion.Results.quotient_root_leftMulMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `quotient_trace_mk_eq_sum`

Declaration in [Newton.lean](TraceCriterion/Newton.lean#L31). Verified locally by Lean.

A field, a monic modulus, and an arbitrary polynomial representative.

```lean
theorem quotient_trace_mk_eq_sum {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (g : F[X]) :
    Algebra.trace F (AdjoinRoot f) (AdjoinRoot.mk f g) =
      ∑ i : Fin f.natDegree, (g %ₘ f).coeff i *
        Algebra.trace F (AdjoinRoot f) (AdjoinRoot.root f ^ (i : ℕ))
```

```text
'TraceCriterion.Results.quotient_trace_mk_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `quintic_companion_eq_reindex_leftMulMatrix`

Declaration in [Newton.lean](TraceCriterion/Newton.lean#L51). Verified locally by Lean.

A field and a monic degree-five modulus. Rows and columns use the same degree-index equivalence.

```lean
theorem quintic_companion_eq_reindex_leftMulMatrix {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : f.natDegree = 5) :
    quinticCompanion (f.coeff 4) (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0) =
      Matrix.reindexAlgEquiv F F (finCongr hdeg)
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.root f))
```

```text
'TraceCriterion.Results.quintic_companion_eq_reindex_leftMulMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `quintic_quotient_trace_powers`

Declaration in [Newton.lean](TraceCriterion/Newton.lean#L90). Verified locally by Lean.

A field and a monic quintic. The six formulas cover powers zero through five.

```lean
theorem quintic_quotient_trace_powers {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : f.natDegree = 5) :
    let t (k : ℕ) := Algebra.trace F (AdjoinRoot f) (AdjoinRoot.root f ^ k)
    let a := f.coeff 4
    let b := f.coeff 3
    let c := f.coeff 2
    let d := f.coeff 1
    let e := f.coeff 0
    t 0 = 5 ∧ t 1 = -a ∧ t 2 = a ^ 2 - 2 * b ∧ t 3 = -a ^ 3 + 3 * a * b - 3 * c ∧
      t 4 = a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 + 4 * a * c - 4 * d ∧
      t 5 = -a ^ 5 + 5 * a ^ 3 * b - 5 * a * b ^ 2 - 5 * a ^ 2 * c + 5 * b * c + 5 * a * d - 5 * e
```

```text
'TraceCriterion.Results.quintic_quotient_trace_powers' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `quintic_quotient_trace_mk`

Declaration in [Newton.lean](TraceCriterion/Newton.lean#L106). Verified locally by Lean.

A field, a monic quintic, and an arbitrary polynomial representative. The formula uses the coefficients of its remainder.

```lean
theorem quintic_quotient_trace_mk {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : f.natDegree = 5) (g : F[X]) :
    let r := g %ₘ f
    let a := f.coeff 4
    let b := f.coeff 3
    let c := f.coeff 2
    let d := f.coeff 1
    Algebra.trace F (AdjoinRoot f) (AdjoinRoot.mk f g) =
      r.coeff 0 * 5 + r.coeff 1 * (-a) + r.coeff 2 * (a ^ 2 - 2 * b) +
        r.coeff 3 * (-a ^ 3 + 3 * a * b - 3 * c) +
        r.coeff 4 * (a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 + 4 * a * c - 4 * d)
```

```text
'TraceCriterion.Results.quintic_quotient_trace_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Frobenius descent

### `sqrt_mem_primeField`

Declaration in [Descent.lean](TraceCriterion/Descent.lean#L9). Verified locally by Lean.

A field extension of the prime field and an element with the same square as an element from the prime field.

```lean
theorem sqrt_mem_primeField {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] {z : K} (a : ZMod p)
    (h : z ^ 2 = (algebraMap (ZMod p) K a) ^ 2) :
    z ∈ Set.range (algebraMap (ZMod p) K)
```

```text
'TraceCriterion.Results.sqrt_mem_primeField' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `six_point_frobenius_descent`

Declaration in [Descent.lean](TraceCriterion/Descent.lean#L20). Verified locally by Lean.

Six rational curve incidences with distinct abscissae and a normalized conic through them.

```lean
theorem six_point_frobenius_descent {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (x y : Fin 6 → K) (hx : Function.Injective x)
    (hxrat : ∀ i, x i ∈ Set.range (algebraMap (ZMod p) K))
    (hyrat : ∀ i, y i ∈ Set.range (algebraMap (ZMod p) K))
    (hcurve : ∀ i, y i ^ 2 = x i ^ 3 + 7) (c : Fin 5 → K)
    (hc : ∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0) :
    ∃ c₀ : Fin 5 → ZMod p, ∀ j, algebraMap (ZMod p) K (c₀ j) = c j
```

```text
'TraceCriterion.Results.six_point_frobenius_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `quintic_conic_coefficients_descend`

Declaration in [QuinticDescent.lean](TraceCriterion/QuinticDescent.lean#L11). Verified locally by Lean.

A prime above five, a monic quintic divisor of a split squarefree polynomial, nonvanishing of the cubic at the ambient roots, a successful trace test, and a supplied rational sixth point with nonzero ordinate and abscissa outside the quintic roots.

```lean
theorem quintic_conic_coefficients_descend
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (f H : (ZMod p)[X]) (hm : f.Monic) (hdeg : f.natDegree = 5) (hdvd : f ∣ H)
    (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0)
    (htrace : Algebra.trace (ZMod p) (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p))
    (x₀ y₀ : ZMod p) (hanchor : y₀ ^ 2 = x₀ ^ 3 + 7)
    (hy₀ : y₀ ≠ 0) (hx₀ : ¬ f.IsRoot x₀) :
    let ι := algebraMap (ZMod p) K
    ∃ x : Fin 5 → ZMod p,
      let x₆ : Fin 6 → K := ι ∘ Fin.cons x₀ x
      f = Targets.splitPoly x ∧ Function.Injective x₆ ∧
      (∃ v : Fin 5 → ZMod p, ∀ i, v i ^ 2 = x i ^ 3 + 7) ∧
      ∀ y : Fin 5 → K, (∀ i, y i ^ 2 = (ι (x i)) ^ 3 + 7) →
        let y₆ : Fin 6 → K := Fin.cons (ι y₀) y
        (∀ i, y₆ i ≠ 0 ∧ y₆ i ∈ Set.range ι) ∧
        ∀ c : Fin 5 → K,
          (∀ i, (Targets.conicA c).eval (x₆ i) +
            (Targets.conicB c).eval (x₆ i) * y₆ i = 0) →
          ∃ d : Fin 5 → ZMod p, ∀ j, ι (d j) = c j
```

```text
'TraceCriterion.Results.quintic_conic_coefficients_descend' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The original descent blueprint was unavailable. The verified application
above uses a supplied sixth prime-field point and a normalized conic
through the resulting six incidences. Its conclusion concerns the
coefficients of any such conic.

## Distinct-root relation soundness

The public statements below that use an ambient `K` take `{K : Type*} [Field K]`.
The group equation uses mathlib's total affine addition and its projective
additive equivalence. The class-group proof uses the actual function in the
affine coordinate ring and the product of its point ideals.

### Norm and signed incidences

#### `squarefree_mul_X_sub_C_of_eval_ne_zero`

Declaration in [NormIncidence.lean](TraceCriterion/NormIncidence.lean#L17). Verified locally by Lean.

A squarefree polynomial and an abscissa outside its roots.

```lean
theorem squarefree_mul_X_sub_C_of_eval_ne_zero {K : Type*} [Field K] {f : K[X]}
    (hsq : Squarefree f) {r : K} (hr : f.eval r ≠ 0) :
    Squarefree ((X - C r) * f)
```

```text
'TraceCriterion.Results.squarefree_mul_X_sub_C_of_eval_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `squarefree_norm_root_b_ne_zero`

Declaration in [NormIncidence.lean](TraceCriterion/NormIncidence.lean#L26). Verified locally by Lean.

A squarefree norm and one of its roots. A common root of both summands would make the squared linear factor divide the norm.

```lean
theorem squarefree_norm_root_b_ne_zero {K : Type*} [Field K] {a b g : K[X]}
    (hsq : Squarefree (a ^ 2 - g * b ^ 2)) {z : K} (hz : (a ^ 2 - g * b ^ 2).IsRoot z) :
    b.eval z ≠ 0
```

```text
'TraceCriterion.Results.squarefree_norm_root_b_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `norm_root_signed_incidence`

Declaration in [NormIncidence.lean](TraceCriterion/NormIncidence.lean#L44). Verified locally by Lean.

A root of a squarefree norm. The signed ordinate is derived by division by the proved nonzero denominator.

```lean
theorem norm_root_signed_incidence {K : Type*} [Field K] {a b g : K[X]}
    (hsq : Squarefree (a ^ 2 - g * b ^ 2)) {z : K} (hz : (a ^ 2 - g * b ^ 2).IsRoot z) :
    b.eval z ≠ 0 ∧
      signedOrdinate a b z ^ 2 = g.eval z ∧
      a.eval z + b.eval z * signedOrdinate a b z = 0
```

```text
'TraceCriterion.Results.norm_root_signed_incidence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `norm_incidences_of_roots`

Declaration in [NormIncidence.lean](TraceCriterion/NormIncidence.lean#L60). Verified locally by Lean.

An injective enumeration of the residual roots, a squarefree residual polynomial, and a distinct signed affine anchor.

```lean
theorem norm_incidences_of_roots {K : Type*} [Field K] (c : Fin 5 → K) (f : K[X])
    (x : Fin 5 → K) (hx : Function.Injective x) (hfactor : f = Targets.splitPoly x)
    (hsq : Squarefree f) (r y₀ : K) (hr : f.eval r ≠ 0) (hy₀ : y₀ ^ 2 = r ^ 3 + 7)
    (hanchor : (Targets.conicA c).eval r + (Targets.conicB c).eval r * y₀ = 0)
    (hnorm : conicNorm c = (X - C r) * f) :
    let xs : Fin 6 → K := Fin.cons r x
    let ys : Fin 6 → K :=
      Fin.cons y₀ (signedOrdinate (Targets.conicA c) (Targets.conicB c) ∘ x)
    Squarefree (conicNorm c) ∧ (∀ i, (Targets.conicB c).eval (xs i) ≠ 0) ∧
      Targets.conicB c ≠ 0 ∧ Function.Injective xs ∧ (∀ i, ys i ^ 2 = xs i ^ 3 + 7) ∧
      (∀ i, (Targets.conicA c).eval (xs i) + (Targets.conicB c).eval (xs i) * ys i = 0)
```

```text
'TraceCriterion.Results.norm_incidences_of_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `norm_residual_incidences`

Declaration in [NormIncidence.lean](TraceCriterion/NormIncidence.lean#L104). Verified locally by Lean.

A monic split squarefree quintic and the signed affine anchor. The theorem obtains the five roots and derives all six incidences, distinctness, and denominator nonvanishing.

```lean
theorem norm_residual_incidences {K : Type*} [Field K] (c : Fin 5 → K) (f : K[X])
    (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f) (hdeg : f.natDegree = 5)
    (r y₀ : K) (hr : f.eval r ≠ 0) (hy₀ : y₀ ^ 2 = r ^ 3 + 7)
    (hanchor : (Targets.conicA c).eval r + (Targets.conicB c).eval r * y₀ = 0)
    (hnorm : conicNorm c = (X - C r) * f) :
    ∃ x : Fin 5 → K, f = Targets.splitPoly x ∧
      let xs : Fin 6 → K := Fin.cons r x
      let ys : Fin 6 → K :=
        Fin.cons y₀ (signedOrdinate (Targets.conicA c) (Targets.conicB c) ∘ x)
      Squarefree (conicNorm c) ∧ (∀ i, (Targets.conicB c).eval (xs i) ≠ 0) ∧
        Targets.conicB c ≠ 0 ∧ Function.Injective xs ∧ (∀ i, ys i ^ 2 = xs i ^ 3 + 7) ∧
        (∀ i, (Targets.conicA c).eval (xs i) + (Targets.conicB c).eval (xs i) * ys i = 0)
```

```text
'TraceCriterion.Results.norm_residual_incidences' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Norm-based prime-field descent

#### `quintic_cubic_trace_from_remainder`

Declaration in [NormDescent.lean](TraceCriterion/NormDescent.lean#L13). Verified locally by Lean.

A prime field and a monic quintic. This instantiates the verified Newton formula on the representative of the cubic's character power.

```lean
theorem quintic_cubic_trace_from_remainder (p : ℕ) [Fact p.Prime]
    (f : (ZMod p)[X]) (hm : f.Monic) (hdeg : f.natDegree = 5) :
    let g : (ZMod p)[X] := (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)
    let r := g %ₘ f
    let a := f.coeff 4
    let b := f.coeff 3
    let c := f.coeff 2
    let d := f.coeff 1
    Algebra.trace (ZMod p) (AdjoinRoot f)
        (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) =
      r.coeff 0 * 5 + r.coeff 1 * (-a) + r.coeff 2 * (a ^ 2 - 2 * b) +
        r.coeff 3 * (-a ^ 3 + 3 * a * b - 3 * c) +
        r.coeff 4 * (a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 + 4 * a * c - 4 * d)
```

```text
'TraceCriterion.Results.quintic_cubic_trace_from_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `norm_quintic_coefficients_descend`

Declaration in [NormDescent.lean](TraceCriterion/NormDescent.lean#L33). Verified locally by Lean.

A prime above five, the existing trace and ambient root guards, a rational anchor, and the mapped norm equation. The actual signed ordinates and normalized coefficients descend. The anchor may have ordinate zero.

```lean
theorem norm_quintic_coefficients_descend
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (f H : (ZMod p)[X]) (hm : f.Monic) (hdeg : f.natDegree = 5) (hdvd : f ∣ H)
    (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0)
    (htrace : Algebra.trace (ZMod p) (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p))
    (r y₀ : ZMod p) (hcurve : y₀ ^ 2 = r ^ 3 + 7) (hanchorRoot : f.eval r ≠ 0)
    (c : Fin 5 → K)
    (hanchor : (Targets.conicA c).eval (algebraMap (ZMod p) K r) +
      (Targets.conicB c).eval (algebraMap (ZMod p) K r) * algebraMap (ZMod p) K y₀ = 0)
    (hnorm : conicNorm c = (X - C (algebraMap (ZMod p) K r)) * f.map (algebraMap (ZMod p) K)) :
    letI : Fact p.Prime := ⟨hp⟩
    let ι := algebraMap (ZMod p) K
    ∃ (x y : Fin 5 → ZMod p) (d : Fin 5 → ZMod p),
      f = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      (∀ j, ι (d j) = c j) ∧ (∀ i, H.IsRoot (x i)) ∧
      (∀ i, y i ^ 2 = x i ^ 3 + 7 ∧ y i ≠ 0 ∧
        ι (y i) = signedOrdinate (Targets.conicA c) (Targets.conicB c) (ι (x i))) ∧
      (∀ i, y i = signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i)) ∧
      conicNorm d = (X - C r) * f ∧
      (Targets.conicA d).eval r + (Targets.conicB d).eval r * y₀ = 0
```

```text
'TraceCriterion.Results.norm_quintic_coefficients_descend' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `monic_divisor_descends_of_splits`

Declaration in [NormDescent.lean](TraceCriterion/NormDescent.lean#L135). Verified locally by Lean.

A nonzero split polynomial over a base field and a monic divisor of its image over a field extension. The divisor descends to a monic divisor of the same degree over the base field.

```lean
theorem monic_divisor_descends_of_splits {F K : Type*} [Field F] [Field K] [Algebra F K]
    {H : F[X]} (hHs : H.Splits) (hH0 : H ≠ 0)
    {f : K[X]} (hm : f.Monic) (hdvd : f ∣ H.map (algebraMap F K)) :
    ∃ f₀ : F[X], f₀.Monic ∧ f₀.natDegree = f.natDegree ∧ f₀ ∣ H ∧
      f₀.map (algebraMap F K) = f
```

```text
'TraceCriterion.Results.monic_divisor_descends_of_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `adjoinRoot_trace_map`

Declaration in [NormDescent.lean](TraceCriterion/NormDescent.lean#L186). Verified locally by Lean.

A monic polynomial and an arbitrary polynomial over a base field. Algebra trace in the monic quotient commutes with scalar extension.

```lean
theorem adjoinRoot_trace_map {F K : Type*} [Field F] [Field K] [Algebra F K]
    {f₀ : F[X]} (hm : f₀.Monic) (g₀ : F[X]) :
    Algebra.trace K (AdjoinRoot (f₀.map (algebraMap F K)))
      (AdjoinRoot.mk (f₀.map (algebraMap F K)) (g₀.map (algebraMap F K))) =
      algebraMap F K (Algebra.trace F (AdjoinRoot f₀) (AdjoinRoot.mk f₀ g₀))
```

```text
'TraceCriterion.Results.adjoinRoot_trace_map' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `norm_quintic_coefficients_descend_ext`

Declaration in [NormDescent.lean](TraceCriterion/NormDescent.lean#L236). Verified locally by Lean.

Extension-supplied version of `norm_quintic_coefficients_descend`: the residual quintic `f` may be supplied initially over the field extension `K` as a monic divisor of `H.map ι`, with the trace test evaluated over `K`. Both `f` and the normalized conic coefficients descend to `ZMod p`.

```lean
theorem norm_quintic_coefficients_descend_ext
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (H : (ZMod p)[X]) (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0)
    (f : K[X]) (hm : f.Monic) (hdeg : f.natDegree = 5)
    (hdvd : f ∣ H.map (algebraMap (ZMod p) K))
    (htrace : Algebra.trace K (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : K)) ^ ((p - 1) / 2)) = (5 : K))
    (r y₀ : ZMod p) (hcurve : y₀ ^ 2 = r ^ 3 + 7)
    (hanchorRoot : f.eval (algebraMap (ZMod p) K r) ≠ 0)
    (c : Fin 5 → K)
    (hanchor : (Targets.conicA c).eval (algebraMap (ZMod p) K r) +
      (Targets.conicB c).eval (algebraMap (ZMod p) K r) * algebraMap (ZMod p) K y₀ = 0)
    (hnorm : conicNorm c = (X - C (algebraMap (ZMod p) K r)) * f) :
    letI : Fact p.Prime := ⟨hp⟩
    let ι := algebraMap (ZMod p) K
    ∃ (f₀ : (ZMod p)[X]) (x y d : Fin 5 → ZMod p),
      f₀.Monic ∧ f₀.natDegree = 5 ∧ f₀ ∣ H ∧ f₀.map ι = f ∧
      f₀ = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      (∀ j, ι (d j) = c j) ∧ (∀ i, H.IsRoot (x i)) ∧
      (∀ i, y i ^ 2 = x i ^ 3 + 7 ∧ y i ≠ 0 ∧
        ι (y i) = signedOrdinate (Targets.conicA c) (Targets.conicB c) (ι (x i))) ∧
      (∀ i, y i = signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i)) ∧
      conicNorm d = (X - C r) * f₀ ∧
      (Targets.conicA d).eval r + (Targets.conicB d).eval r * y₀ = 0
```

```text
'TraceCriterion.Results.norm_quintic_coefficients_descend_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Actual elliptic group relation

#### `affine_incidence_ideal_factorization`

Declaration in [AffineZeros.lean](TraceCriterion/AffineZeros.lean#L110). Verified locally by Lean.

Nonsingular affine incidences with distinct abscissae, and a nonzero coordinate-ring norm of degree equal to their number. The ideal equality accounts for all affine zeros.

```lean
theorem affine_incidence_ideal_factorization (W : WeierstrassCurve.Affine K)
    (a b : K[X]) {ι : Type*} [Fintype ι] (x y : ι → K) (hx : Function.Injective x)
    (hpts : ∀ i, W.Nonsingular (x i) (y i))
    (hinc : ∀ i, a.eval (x i) + b.eval (x i) * y i = 0)
    (hnormNe : Algebra.norm K[X] (affinePolynomialFunction W a b) ≠ 0)
    (hdeg : (Algebra.norm K[X] (affinePolynomialFunction W a b)).natDegree = Fintype.card ι) :
    Ideal.span {affinePolynomialFunction W a b} =
      ∏ i, CoordinateRing.XYIdeal W (x i) (Polynomial.C (y i))
```

```text
'TraceCriterion.Results.affine_incidence_ideal_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `affine_incidence_points_sum_zero`

Declaration in [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean#L16). Verified locally by Lean.

The same hypotheses on the function and incidences, using mathlib's point-to-class homomorphism and injectivity.

```lean
theorem affine_incidence_points_sum_zero [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (a b : K[X])
    {ι : Type*} [Fintype ι] (x y : ι → K) (hx : Function.Injective x)
    (hpts : ∀ i, W.Nonsingular (x i) (y i))
    (hinc : ∀ i, a.eval (x i) + b.eval (x i) * y i = 0)
    (hnormNe : Algebra.norm K[X] (affinePolynomialFunction W a b) ≠ 0)
    (hdeg : (Algebra.norm K[X] (affinePolynomialFunction W a b)).natDegree = Fintype.card ι) :
    (∑ i, Point.some (x i) (y i) (hpts i)) = (0 : W.Point)
```

```text
'TraceCriterion.Results.affine_incidence_points_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `shortWeierstrassSeven_discriminant`

Declaration in [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean#L56). Verified locally by Lean.

The discriminant of the model with a₆ equal to seven and all other coefficients zero.

```lean
theorem shortWeierstrassSeven_discriminant (K : Type*) [Field K] :
    (shortWeierstrassSeven K).Δ = -((2 : K) ^ 4 * (3 : K) ^ 3 * (7 : K) ^ 2)
```

```text
'TraceCriterion.Results.shortWeierstrassSeven_discriminant' depends on axioms: [propext, Quot.sound]
```

#### `shortWeierstrassSeven_discriminant_ne_zero`

Declaration in [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean#L62). Verified locally by Lean.

A prime above five different from seven.

```lean
theorem shortWeierstrassSeven_discriminant_ne_zero
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p) (hp7 : p ≠ 7) :
    letI : Fact p.Prime := ⟨hp⟩
    (shortWeierstrassSeven (ZMod p)).Δ ≠ 0
```

```text
'TraceCriterion.Results.shortWeierstrassSeven_discriminant_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `conic_affine_zero_ideal`

Declaration in [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean#L108). Verified locally by Lean.

A nonsingular short model, a factored conic norm with degree-five residual factor, and six distinct incidences.

```lean
theorem conic_affine_zero_ideal (hΔ : (shortWeierstrassSeven K).Δ ≠ 0)
    (c : Fin 5 → K) (f : K[X]) (r : K)
    (hm : f.Monic) (hdeg : f.natDegree = 5) (hnorm : conicNorm c = (X - C r) * f)
    (x y : Fin 6 → K) (hx : Function.Injective x)
    (hpts : ∀ i, y i ^ 2 = x i ^ 3 + 7)
    (hinc : ∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0) :
    Ideal.span (Set.singleton (affinePolynomialFunction (shortWeierstrassSeven K).toAffine
        (Targets.conicA c) (Targets.conicB c))) =
      ∏ i, CoordinateRing.XYIdeal (shortWeierstrassSeven K).toAffine (x i) (C (y i))
```

```text
'TraceCriterion.Results.conic_affine_zero_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `norm_residual_points_sum`

Declaration in [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean#L179). Verified locally by Lean.

The discriminant, the distinct-root quintic assumptions, the norm factorization, and the signed affine anchor. The five reconstructed projective points sum to the negative anchor.

```lean
theorem norm_residual_points_sum [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0) (c : Fin 5 → K) (f : K[X])
    (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f) (hdeg : f.natDegree = 5)
    (r y₀ : K) (hr : f.eval r ≠ 0) (hy₀ : y₀ ^ 2 = r ^ 3 + 7)
    (hanchor : (Targets.conicA c).eval r + (Targets.conicB c).eval r * y₀ = 0)
    (hnorm : conicNorm c = (X - C r) * f) :
    ∃ x : Fin 5 → K, f = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      let y (i : Fin 5) := signedOrdinate (Targets.conicA c) (Targets.conicB c) (x i)
      ∃ hy : ∀ i, y i ^ 2 = x i ^ 3 + 7,
        (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = -shortWeierstrassSevenPoint hΔ hy₀
```

```text
'TraceCriterion.Results.norm_residual_points_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `norm_residual_points_sum_target`

Declaration in [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean#L208). Verified locally by Lean.

The same hypotheses with incidence at the negative of the target. Each residual abscissa is a root of every multiple of the quintic, and the projective sum is the target.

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

```text
'TraceCriterion.Results.norm_residual_points_sum_target' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `norm_quintic_relation_soundness`

Declaration in [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean#L235). Verified locally by Lean.

A prime above five different from seven, the guarded quintic trace and divisibility conditions, a target in the prime field, and a normalized expression over an extension. The factor-base points and group equation are over the prime field.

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
        y i = signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i) ∧
        ι (y i) = signedOrdinate (Targets.conicA c) (Targets.conicB c) (ι (x i))) ∧
      ∃ hy : ∀ i, y i ^ 2 = x i ^ 3 + 7,
        (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = shortWeierstrassSevenPoint hΔ hyR
```

```text
'TraceCriterion.Results.norm_quintic_relation_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `norm_quintic_relation_soundness_ext`

Declaration in [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean#L280). Verified locally by Lean.

Extension-supplied version of `norm_quintic_relation_soundness`: the residual quintic `f` may be supplied initially over the extension `L` as a monic divisor of `H.map ι`, with the trace test evaluated over `L`. Both `f` and `c` descend to `ZMod p`, and the five reconstructed prime-field factor-base points sum to the target.

```lean
theorem norm_quintic_relation_soundness_ext
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p) (hp7 : p ≠ 7)
    {L : Type*} [Field L] [Algebra (ZMod p) L]
    (H : (ZMod p)[X]) (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0)
    (f : L[X]) (hm : f.Monic) (hdeg : f.natDegree = 5)
    (hdvd : f ∣ H.map (algebraMap (ZMod p) L))
    (htrace : Algebra.trace L (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : L)) ^ ((p - 1) / 2)) = (5 : L))
    (r yR : ZMod p) (hyR : yR ^ 2 = r ^ 3 + 7)
    (hr : f.eval (algebraMap (ZMod p) L r) ≠ 0)
    (c : Fin 5 → L)
    (hanchor : (Targets.conicA c).eval (algebraMap (ZMod p) L r) -
      algebraMap (ZMod p) L yR * (Targets.conicB c).eval (algebraMap (ZMod p) L r) = 0)
    (hnorm : conicNorm c = (X - C (algebraMap (ZMod p) L r)) * f) :
    letI : Fact p.Prime := ⟨hp⟩
    let hΔ := shortWeierstrassSeven_discriminant_ne_zero p hp hp5 hp7
    let ι := algebraMap (ZMod p) L
    ∃ (f₀ : (ZMod p)[X]) (x y d : Fin 5 → ZMod p),
      f₀.Monic ∧ f₀.natDegree = 5 ∧ f₀ ∣ H ∧ f₀.map ι = f ∧
      f₀ = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      (∀ j, ι (d j) = c j) ∧ (∀ i, H.IsRoot (x i)) ∧
      (∀ i, y i ≠ 0 ∧
        y i = signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i) ∧
        ι (y i) = signedOrdinate (Targets.conicA c) (Targets.conicB c) (ι (x i))) ∧
      ∃ hy : ∀ i, y i ^ 2 = x i ^ 3 + 7,
        (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = shortWeierstrassSevenPoint hΔ hyR
```

```text
'TraceCriterion.Results.norm_quintic_relation_soundness_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Scope and deferred cases

The verified affine ideal equality records the six simple affine zeros.
The pinned elliptic-curve API supplies the class-group homomorphism and
the projective–affine additive equivalence. The proof uses that route
to the projective group sum. A literal projective principal-divisor
formula would additionally require a bridge from the rational function
to orders on the projective curve, including the orders of the two
coordinate functions at the point at infinity.

Both prime-field-supplied (`norm_quintic_relation_soundness`) and
extension-supplied (`norm_quintic_relation_soundness_ext`) residual
moduli are now verified, using `monic_divisor_descends_of_splits` and
`adjoinRoot_trace_map`. Repeated roots, anchor collisions, a point at
infinity as an input, lower-pole charts, arbitrary-target existence, and
completeness across chart choices are deferred. The group proof covers
intermediate sums using the total group operation.

## Trace and quotient residue

### `quotient_character_trace_eq_card_iff_pow_eq_one`

Declaration in [TraceResidue.lean](TraceCriterion/TraceResidue.lean#L9). Verified locally by Lean.

An odd prime, a positive degree below the characteristic, a monic split squarefree modulus, and nonzero evaluations of the tested polynomial at all roots.

```lean
theorem quotient_character_trace_eq_card_iff_pow_eq_one
    (p r : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hr : 0 < r) (hrp : r < p)
    (f g : (ZMod p)[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f)
    (hdeg : f.natDegree = r) (hg : ∀ a : ZMod p, f.IsRoot a → g.eval a ≠ 0) :
    Algebra.trace (ZMod p) (AdjoinRoot f) (AdjoinRoot.mk f g ^ ((p - 1) / 2)) =
      (r : ZMod p) ↔ AdjoinRoot.mk f g ^ ((p - 1) / 2) = 1
```

```text
'TraceCriterion.Results.quotient_character_trace_eq_card_iff_pow_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `adjoinRoot_mk_eq_one_iff_remainder_eq_one`

Declaration in [TraceResidue.lean](TraceCriterion/TraceResidue.lean#L37). Verified locally by Lean.

A field and a monic positive-degree modulus. The quotient class is one precisely when its monic remainder is one.

```lean
theorem adjoinRoot_mk_eq_one_iff_remainder_eq_one {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : 0 < f.natDegree) (g : F[X]) :
    AdjoinRoot.mk f g = 1 ↔ g %ₘ f = 1
```

```text
'TraceCriterion.Results.adjoinRoot_mk_eq_one_iff_remainder_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `quintic_remainder_eq_one_iff_coeffs`

Declaration in [TraceResidue.lean](TraceCriterion/TraceResidue.lean#L55). Verified locally by Lean.

A field, a monic quintic, and any polynomial representative. The canonical remainder has degree below five.

```lean
theorem quintic_remainder_eq_one_iff_coeffs {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hdeg : f.natDegree = 5) (g : F[X]) :
    let v := g %ₘ f
    v = 1 ↔ v.coeff 0 = 1 ∧ v.coeff 1 = 0 ∧ v.coeff 2 = 0 ∧ v.coeff 3 = 0 ∧ v.coeff 4 = 0
```

```text
'TraceCriterion.Results.quintic_remainder_eq_one_iff_coeffs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `quintic_cubic_trace_eq_five_iff_pow_eq_one`

Declaration in [TraceResidue.lean](TraceCriterion/TraceResidue.lean#L77). Verified locally by Lean.

A prime above five, a monic split squarefree quintic, and nonzero cubic values at its roots.

```lean
theorem quintic_cubic_trace_eq_five_iff_pow_eq_one
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    (f : (ZMod p)[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f)
    (hdeg : f.natDegree = 5) (hnz : ∀ a : ZMod p, f.IsRoot a → a ^ 3 + 7 ≠ 0) :
    let V := AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)
    Algebra.trace (ZMod p) (AdjoinRoot f) V = (5 : ZMod p) ↔ V = 1
```

```text
'TraceCriterion.Results.quintic_cubic_trace_eq_five_iff_pow_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `quintic_cubic_trace_eq_five_iff_remainder_eq_one`

Declaration in [TraceResidue.lean](TraceCriterion/TraceResidue.lean#L89). Verified locally by Lean.

The same quintic hypotheses, using the canonical monic remainder.

```lean
theorem quintic_cubic_trace_eq_five_iff_remainder_eq_one
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    (f : (ZMod p)[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f)
    (hdeg : f.natDegree = 5) (hnz : ∀ a : ZMod p, f.IsRoot a → a ^ 3 + 7 ≠ 0) :
    Algebra.trace (ZMod p) (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p) ↔
      ((X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) %ₘ f = 1
```

```text
'TraceCriterion.Results.quintic_cubic_trace_eq_five_iff_remainder_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `quintic_cubic_trace_eq_five_iff_remainder_coeffs`

Declaration in [TraceResidue.lean](TraceCriterion/TraceResidue.lean#L101). Verified locally by Lean.

The same quintic hypotheses, with the five coefficient equations stated explicitly.

```lean
theorem quintic_cubic_trace_eq_five_iff_remainder_coeffs
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    (f : (ZMod p)[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f)
    (hdeg : f.natDegree = 5) (hnz : ∀ a : ZMod p, f.IsRoot a → a ^ 3 + 7 ≠ 0) :
    let v := ((X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) %ₘ f
    Algebra.trace (ZMod p) (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p) ↔
      v.coeff 0 = 1 ∧ v.coeff 1 = 0 ∧ v.coeff 2 = 0 ∧ v.coeff 3 = 0 ∧ v.coeff 4 = 0
```

```text
'TraceCriterion.Results.quintic_cubic_trace_eq_five_iff_remainder_coeffs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Converse for supplied distinct affine incidences

Statements with an ambient `K` take `{K : Type*} [Field K]`.

### `affine_incidence_generator_of_sum_zero`

Declaration in [AffineZeros.lean](TraceCriterion/AffineZeros.lean#L161). Verified locally by Lean.

Nonsingular affine incidences with distinct abscissae and zero sum in mathlib's point group. The generator norm is nonzero and its degree equals the number of incidences.

```lean
theorem affine_incidence_generator_of_sum_zero [DecidableEq K]
    (W : WeierstrassCurve.Affine K) {ι : Type*} [Fintype ι] (x y : ι → K)
    (hx : Function.Injective x) (hpts : ∀ i, W.Nonsingular (x i) (y i))
    (hsum : (∑ i, Point.some (x i) (y i) (hpts i)) = (0 : W.Point)) :
    ∃ a b : K[X], Algebra.norm K[X] (affinePolynomialFunction W a b) ≠ 0 ∧
      (Algebra.norm K[X] (affinePolynomialFunction W a b)).natDegree = Fintype.card ι ∧
      ∀ i, a.eval (x i) + b.eval (x i) * y i = 0
```

```text
'TraceCriterion.Results.affine_incidence_generator_of_sum_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `conic_generator_degrees`

Declaration in [ConicNormalize.lean](TraceCriterion/ConicNormalize.lean#L17). Verified locally by Lean.

A field and polynomials whose nonzero conic norm has degree six.

```lean
theorem conic_generator_degrees (a b : K[X])
    (hN : a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2 ≠ 0)
    (hdeg : (a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2).natDegree = 6) :
    a.natDegree = 3 ∧ b.natDegree ≤ 1
```

```text
'TraceCriterion.Results.conic_generator_degrees' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `normalize_conic_generator`

Declaration in [ConicNormalize.lean](TraceCriterion/ConicNormalize.lean#L54). Verified locally by Lean.

The same degree-six norm hypotheses. Scaling by the inverse leading coefficient gives the normalized coefficient vector.

```lean
theorem normalize_conic_generator (a b : K[X])
    (hN : a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2 ≠ 0)
    (hdeg : (a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2).natDegree = 6) :
    ∃ c : Fin 5 → K,
      Targets.conicA c = C a.leadingCoeff⁻¹ * a ∧
      Targets.conicB c = C a.leadingCoeff⁻¹ * b
```

```text
'TraceCriterion.Results.normalize_conic_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `normalize_conic_generator_incidence`

Declaration in [ConicNormalize.lean](TraceCriterion/ConicNormalize.lean#L83). Verified locally by Lean.

The degree-six norm hypotheses and six signed incidences. Normalization preserves each incidence.

```lean
theorem normalize_conic_generator_incidence (a b : K[X])
    (hN : a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2 ≠ 0)
    (hdeg : (a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2).natDegree = 6)
    {x y : Fin 6 → K} (hinc : ∀ i, a.eval (x i) + b.eval (x i) * y i = 0) :
    ∃ c : Fin 5 → K,
      Targets.conicA c = C a.leadingCoeff⁻¹ * a ∧
      Targets.conicB c = C a.leadingCoeff⁻¹ * b ∧
      (∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0)
```

```text
'TraceCriterion.Results.normalize_conic_generator_incidence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `short_curve_nonsingular`

Declaration in [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean#L80). Verified locally by Lean.

A nonzero discriminant and an affine incidence on the short Weierstrass equation.

```lean
theorem short_curve_nonsingular
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0) {x y : K} (h : y ^ 2 = x ^ 3 + 7) :
    (shortWeierstrassSeven K).toAffine.Nonsingular x y
```

```text
'TraceCriterion.Results.short_curve_nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `short_curve_point_neg`

Declaration in [RelationSoundness.lean](TraceCriterion/RelationSoundness.lean#L193). Verified locally by Lean.

The short model with nonzero discriminant, and the curve equations for an ordinate and its negative.

```lean
theorem short_curve_point_neg [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0)
    {r y : K} (hy : y ^ 2 = r ^ 3 + 7) (hny : (-y) ^ 2 = r ^ 3 + 7) :
    shortWeierstrassSevenPoint hΔ hny = -shortWeierstrassSevenPoint hΔ hy
```

```text
'TraceCriterion.Results.short_curve_point_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `distinct_affine_relation_normalized_converse`

Declaration in [RelationConverse.lean](TraceCriterion/RelationConverse.lean#L40). Verified locally by Lean.

A nonzero discriminant, six distinct affine abscissae, and a supplied five-point projective group relation. The theorem gives a unique normalized expression with the signed incidences and norm factorization and derives the signed quotient ordinates.

```lean
theorem distinct_affine_relation_normalized_converse [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0)
    (x y : Fin 5 → K) (r yR : K) (hx : Function.Injective (Fin.cons r x))
    (hy : ∀ i, y i ^ 2 = x i ^ 3 + 7) (hyR : yR ^ 2 = r ^ 3 + 7)
    (hsum : (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = shortWeierstrassSevenPoint hΔ hyR) :
    ∃! c : Fin 5 → K,
      (Targets.conicA c).eval r - yR * (Targets.conicB c).eval r = 0 ∧
      (∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0) ∧
      conicNorm c = (X - C r) * Targets.splitPoly x ∧
      (Targets.conicB c).eval r ≠ 0 ∧
      ∀ i, (Targets.conicB c).eval (x i) ≠ 0 ∧
        y i = signedOrdinate (Targets.conicA c) (Targets.conicB c) (x i)
```

```text
'TraceCriterion.Results.distinct_affine_relation_normalized_converse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The converse applies to supplied distinct-abscissa relations. Existence for
arbitrary targets and other charts remain outside this statement. The
trace–residue equivalence is a mathematical equality under its stated
hypotheses. This verification provides no search timing measurements.

## Extension-field `L(4O)` cubic Weil-descent soundness

### `shortWeierstrass_discriminant`

Declaration in [WeilCubic.lean](TraceCriterion/WeilCubic.lean#L18). Verified locally by Lean.

The discriminant of the short Weierstrass model `Y²Z = X³ + bZ³` over an arbitrary field.

```lean
theorem shortWeierstrass_discriminant {K : Type*} [Field K] (b : K) :
    (shortWeierstrass b).Δ = -((2 : K) ^ 4 * (3 : K) ^ 3 * b ^ 2)
```

```text
'TraceCriterion.Results.shortWeierstrass_discriminant' depends on axioms: [propext, Quot.sound]
```

### `weil_cubic_relation_soundness`

Declaration in [WeilCubic.lean](TraceCriterion/WeilCubic.lean#L73). Verified locally by Lean.

An arbitrary field extension `L / F`, a nonsingular short Weierstrass curve `Y²Z = X³ + bZ³` over `L`, a monic split squarefree cubic `C₀ ∈ F[X]`, and an `L`-rational divisor function `a(X) + b₀Y` vanishing at `-R` whose norm factors as `(X - r) * C₀.map ι`. Derives `b₀ ≠ 0`, extracts the three base-field abscissae `x : Fin 3 → F`, and proves the exact projective group sum `∑ P_i = R` over `L`.

```lean
theorem weil_cubic_relation_soundness {F L : Type*} [Field F] [Field L] [DecidableEq L]
    [Algebra F L] {b : L} (hΔ : (shortWeierstrass b).Δ ≠ 0)
    (C₀ : F[X]) (hm : C₀.Monic) (hs : C₀.Splits) (hsq : Squarefree C₀) (hdeg : C₀.natDegree = 3)
    (r yR : L) (hyR : yR ^ 2 = r ^ 3 + b)
    (hr : (C₀.map (algebraMap F L)).eval r ≠ 0)
    (a₁ a₀ b₀ : L)
    (hanchor : (cubicConicA a₁ a₀).eval r - yR * b₀ = 0)
    (hnorm : cubicConicNorm b a₁ a₀ b₀ = (X - C r) * C₀.map (algebraMap F L)) :
    let ι := algebraMap F L
    b₀ ≠ 0 ∧
      ∃ x : Fin 3 → F,
        C₀ = Targets.splitPoly x ∧
        Function.Injective (Fin.cons r (ι ∘ x)) ∧
        let y (i : Fin 3) := -((ι (x i)) ^ 2 + a₁ * ι (x i) + a₀) / b₀
        ∃ hy : ∀ i, y i ^ 2 = (ι (x i)) ^ 3 + b,
          (∑ i : Fin 3, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR
```

```text
'TraceCriterion.Results.weil_cubic_relation_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `four_point_cubic_uniqueness`

Declaration in [WeilCubic.lean](TraceCriterion/WeilCubic.lean#L166). Verified locally by Lean.

Uniqueness of the normalized `L(4O)` divisor function `a(X) + b₀Y` through four points on `y² = x³ + b` with distinct abscissae.

```lean
theorem four_point_cubic_uniqueness {K : Type*} [Field K] {b : K}
    (x y : Fin 4 → K) (hx : Function.Injective x) (hcurve : ∀ i, y i ^ 2 = x i ^ 3 + b)
    (a₁ a₀ b₀ a₁' a₀' b₀' : K)
    (hc : ∀ i, (cubicConicA a₁ a₀).eval (x i) + b₀ * y i = 0)
    (hd : ∀ i, (cubicConicA a₁' a₀').eval (x i) + b₀' * y i = 0) :
    a₁ = a₁' ∧ a₀ = a₀' ∧ b₀ = b₀'
```

```text
'TraceCriterion.Results.four_point_cubic_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `weil_cubic_relation_converse`

Declaration in [WeilCubic.lean](TraceCriterion/WeilCubic.lean#L254). Verified locally by Lean.

Converse for the `L(4O)` cubic Weil-descent chart: any 3-point projective group relation `∑ P_i = R` over `L` whose three abscissae lie in the base field `F` and are distinct from each other and from `r` admits a unique normalized `L(4O)` divisor function `(a₁, a₀, b₀)` with the signed incidences, base-field cubic norm factorization, and nonzero denominator `b₀`.

```lean
theorem weil_cubic_relation_converse {F L : Type*} [Field F] [Field L] [DecidableEq L]
    [Algebra F L] {b : L} (hΔ : (shortWeierstrass b).Δ ≠ 0)
    (x : Fin 3 → F) (y : Fin 3 → L) (r yR : L)
    (hx : Function.Injective (Fin.cons r (algebraMap F L ∘ x)))
    (hy : ∀ i, y i ^ 2 = (algebraMap F L (x i)) ^ 3 + b)
    (hyR : yR ^ 2 = r ^ 3 + b)
    (hsum : (∑ i : Fin 3, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR) :
    let ι := algebraMap F L
    ∃! p : L × L × L,
      (cubicConicA p.1 p.2.1).eval r - yR * p.2.2 = 0 ∧
      (∀ i, (cubicConicA p.1 p.2.1).eval (ι (x i)) + p.2.2 * y i = 0) ∧
      cubicConicNorm b p.1 p.2.1 p.2.2 = (X - C r) * (Targets.splitPoly x).map ι ∧
      p.2.2 ≠ 0 ∧
      ∀ i, y i = -((ι (x i)) ^ 2 + p.1 * ι (x i) + p.2.1) / p.2.2
```

```text
'TraceCriterion.Results.weil_cubic_relation_converse' depends on axioms: [propext, Classical.choice, Quot.sound]
```
