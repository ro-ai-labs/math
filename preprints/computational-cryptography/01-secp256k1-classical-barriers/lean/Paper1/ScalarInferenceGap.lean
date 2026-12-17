import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Polynomial.Div
import TraceCriterion.RelationSoundness

/-!
# Formalization of the Point-Relation to Scalar-Inference Gap

Cross-paper Lean 4 module: imports `TraceCriterion.RelationSoundness` from Paper 00
(`preprints/00-mixed-conic-sections-genus-two/lean`) via Lake path dependency.

The existing `TraceCriterion` modules establish an equivalence within the 6-distinct-affine-abscissa
chart between a conic certificate `(c, C)` satisfying `H` / character conditions and a single
5-point group sum `∑ P_i = R` on `E : y^2 = x^3 + 7`.

This module formalizes the four missing steps separating that theorem from recovering `k`
given public `(G, R = kG)`:
1. `conic_anchor_identity_universal`: `(X - C r) ∣ conicNorm` holds identically for *all*
   affine curve points `(r, yR)` and *all* `(a2, a1, s, t)` via `anchorTuple`, so the anchor
   divisibility constraint conveys zero information distinguishing `k`.
2. `conicNorm_flipConicB` & `point_neg_sum_eq_neg_target`: negating `(c 3, c 4)` leaves
   `conicNorm` (and therefore the degree-5 cofactor `C`, divisibility `C ∣ H`, trace `Tr(V)`,
   and root abscissae) completely invariant while transforming any sum `∑ P_i = R` into
   `∑ (-P_i) = -R`, proving single-target conic certificates cannot distinguish `k` from `n - k`.
3. `f13_no_six_distinct_abscissae`: on the prime-order curve `E(F_13)` (`n = 7`), every affine
   curve point has `x ∈ {7, 8, 11}`, so zero 6-distinct-abscissa conic relations exist for any `R`.
4. `linear_system_recovery_soundness` & `underdetermined_relation_ambiguous`: recovering `k` from
   factor-base point relations strictly requires collecting a relation matrix `M` over `ZMod n`
   whose row space contains the target incidence vector `t`. Whenever `t ∉ rowspace(M)` (captured
   by `M *ᵥ v = 0` with `t ⬝ᵥ v ≠ 0`), every `k' : ZMod n` is consistent with the entire system.
-/

namespace Paper1.ScalarInferenceGap

open Polynomial
open scoped Matrix

section AnchorUniversality

/-- Canonical conic parameter tuple enforcing `a(r) = yR * b(r)` identically for free `(a2, a1, s, t)`. -/
def anchorTuple {K : Type*} [Ring K] (r yR a2 a1 s t : K) : Fin 5 → K
  | 0 => a2
  | 1 => a1
  | 2 => yR * (s * r + t) - (r ^ 3 + a2 * r ^ 2 + a1 * r)
  | 3 => s
  | 4 => t

/-- At `X = r`, `conicA` evaluates to `yR * conicB.eval r` unconditionally across free parameters. -/
theorem conic_anchor_eval {K : Type*} [Field K] (r yR a2 a1 s t : K) :
    (TraceCriterion.Targets.conicA (anchorTuple r yR a2 a1 s t)).eval r =
      yR * (TraceCriterion.Targets.conicB (anchorTuple r yR a2 a1 s t)).eval r := by
  simp [TraceCriterion.Targets.conicA, TraceCriterion.Targets.conicB, anchorTuple, eval_add, eval_mul, eval_pow, eval_C, eval_X]

/-- Universal anchor tautology: `(X - C r) ∣ conicNorm` holds for *every* curve point `(r, yR)`
and *every* free tuple `(a2, a1, s, t)`, so anchor divisibility carries zero distinguishing power. -/
theorem conic_anchor_identity_universal {K : Type*} [Field K]
    {r yR : K} (hyR : yR ^ 2 = r ^ 3 + 7) (a2 a1 s t : K) :
    X - C r ∣ TraceCriterion.Results.conicNorm (anchorTuple r yR a2 a1 s t) := by
  rw [dvd_iff_isRoot, IsRoot.def, TraceCriterion.Results.conicNorm]
  simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_C]
  rw [conic_anchor_eval r yR a2 a1 s t, ← hyR]
  ring

end AnchorUniversality

section SignBlindness

/-- Sign involution flipping the linear denominator coefficients `(c 3, c 4) ↦ (-c 3, -c 4)`. -/
def flipConicB {K : Type*} [Ring K] (c : Fin 5 → K) : Fin 5 → K
  | 0 => c 0
  | 1 => c 1
  | 2 => c 2
  | 3 => -c 3
  | 4 => -c 4

@[simp]
theorem conicA_flipConicB {K : Type*} [Field K] (c : Fin 5 → K) :
    TraceCriterion.Targets.conicA (flipConicB c) = TraceCriterion.Targets.conicA c := by
  simp [TraceCriterion.Targets.conicA, flipConicB]

@[simp]
theorem conicB_flipConicB {K : Type*} [Field K] (c : Fin 5 → K) :
    TraceCriterion.Targets.conicB (flipConicB c) = -TraceCriterion.Targets.conicB c := by
  simp [TraceCriterion.Targets.conicB, flipConicB]
  ring

/-- Negating `(c 3, c 4)` leaves `conicNorm` (hence the cofactor `C`, factor-base divisibility `C ∣ H`,
character polynomial `V`, and all root abscissae) completely unchanged. -/
theorem conicNorm_flipConicB {K : Type*} [Field K] (c : Fin 5 → K) :
    TraceCriterion.Results.conicNorm (flipConicB c) = TraceCriterion.Results.conicNorm c := by
  simp [TraceCriterion.Results.conicNorm, conicA_flipConicB, conicB_flipConicB]

/-- On every root `z`, flipping `(c 3, c 4)` negates the recovered `signedOrdinate`. -/
theorem signedOrdinate_flipConicB {K : Type*} [Field K] (c : Fin 5 → K) (z : K) :
    TraceCriterion.Results.signedOrdinate (TraceCriterion.Targets.conicA (flipConicB c)) (TraceCriterion.Targets.conicB (flipConicB c)) z =
      -TraceCriterion.Results.signedOrdinate (TraceCriterion.Targets.conicA c) (TraceCriterion.Targets.conicB c) z := by
  simp [TraceCriterion.Results.signedOrdinate, conicA_flipConicB, conicB_flipConicB, eval_neg, div_neg]

/-- Anchor incidence invariant under simultaneous target `yR ↦ -yR` and `c ↦ flipConicB c`. -/
theorem anchor_eval_flipConicB {K : Type*} [Field K] (c : Fin 5 → K) (r yR : K) :
    (TraceCriterion.Targets.conicA (flipConicB c)).eval r - (-yR) * (TraceCriterion.Targets.conicB (flipConicB c)).eval r =
      (TraceCriterion.Targets.conicA c).eval r - yR * (TraceCriterion.Targets.conicB c).eval r := by
  simp [conicA_flipConicB, conicB_flipConicB, eval_neg]

/-- Negating every `y`-coordinate in a 5-point curve sum negates the resulting target point `-R`. -/
theorem point_neg_sum_eq_neg_target {K : Type*} [Field K] [DecidableEq K]
    (hΔ : (TraceCriterion.Results.shortWeierstrassSeven K).Δ ≠ 0)
    {x y : Fin 5 → K} {r yR : K}
    (hy : ∀ i, y i ^ 2 = x i ^ 3 + 7)
    (hny : ∀ i, (-y i) ^ 2 = x i ^ 3 + 7)
    (hyR : yR ^ 2 = r ^ 3 + 7)
    (hnyR : (-yR) ^ 2 = r ^ 3 + 7)
    (hsum : (∑ i : Fin 5, TraceCriterion.Results.shortWeierstrassSevenPoint hΔ (hy i)) =
      TraceCriterion.Results.shortWeierstrassSevenPoint hΔ hyR) :
    (∑ i : Fin 5, TraceCriterion.Results.shortWeierstrassSevenPoint hΔ (hny i)) =
      TraceCriterion.Results.shortWeierstrassSevenPoint hΔ hnyR := by
  have hpts : ∀ i : Fin 5,
      TraceCriterion.Results.shortWeierstrassSevenPoint hΔ (hny i) =
        -TraceCriterion.Results.shortWeierstrassSevenPoint hΔ (hy i) :=
    fun i => TraceCriterion.Results.short_curve_point_neg hΔ (hy i) (hny i)
  have htgt :
      TraceCriterion.Results.shortWeierstrassSevenPoint hΔ hnyR =
        -TraceCriterion.Results.shortWeierstrassSevenPoint hΔ hyR :=
    TraceCriterion.Results.short_curve_point_neg hΔ hyR hnyR
  calc
    (∑ i : Fin 5, TraceCriterion.Results.shortWeierstrassSevenPoint hΔ (hny i))
        = ∑ i : Fin 5, (-TraceCriterion.Results.shortWeierstrassSevenPoint hΔ (hy i)) := by
          simp_rw [hpts]
    _ = -(∑ i : Fin 5, TraceCriterion.Results.shortWeierstrassSevenPoint hΔ (hy i)) := by
          rw [Finset.sum_neg_distrib]
    _ = -TraceCriterion.Results.shortWeierstrassSevenPoint hΔ hyR := by rw [hsum]
    _ = TraceCriterion.Results.shortWeierstrassSevenPoint hΔ hnyR := htgt.symm

end SignBlindness

section SmallFieldImpossibility

/-- Over `ZMod 13`, every affine curve point `(x, y)` on `y^2 = x^3 + 7` has `x ∈ {7, 8, 11}`. -/
theorem f13_abscissa_mem :
    ∀ x y : ZMod 13, y ^ 2 = x ^ 3 + 7 → x ∈ ({7, 8, 11} : Finset (ZMod 13)) := by
  decide

/-- Counterexample to relation existence: although `y^2 = x^3 + 7` over `F_13` has prime order `7`,
no injective 6-tuple of curve-point abscissae exists in `ZMod 13`. -/
theorem f13_no_six_distinct_abscissae
    (x y : Fin 6 → ZMod 13)
    (hx : Function.Injective x)
    (hy : ∀ i, y i ^ 2 = x i ^ 3 + 7) :
    False := by
  have himg : (Finset.univ : Finset (Fin 6)).image x ⊆ ({7, 8, 11} : Finset (ZMod 13)) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact f13_abscissa_mem (x i) (y i) (hy i)
  have hcard_img : ((Finset.univ : Finset (Fin 6)).image x).card = 6 := by
    rw [Finset.card_image_of_injective Finset.univ hx, Finset.card_fin]
  have hle : 6 ≤ ({7, 8, 11} : Finset (ZMod 13)).card := by
    simpa [hcard_img] using Finset.card_le_card himg
  have hbound : ({7, 8, 11} : Finset (ZMod 13)).card ≤ 3 := by decide
  omega

end SmallFieldImpossibility

section ScalarInferenceLinearAlgebra

/-- Additional global linear-algebra theorem required to infer scalar `k` from factor-base
relations: if the collected relation matrix `M` satisfies `M *ᵥ ℓ = α`, the target decomposition
satisfies `t ⬝ᵥ ℓ = k + γ`, and `t` lies in the row space of `M` (`u ᵥ* M = t`), then `k` is
uniquely determined as `u ⬝ᵥ α - γ`. -/
theorem linear_system_recovery_soundness
    {q m n : ℕ} [Fact n.Prime]
    (M : Matrix (Fin q) (Fin m) (ZMod n))
    (α : Fin q → ZMod n)
    (t ℓ : Fin m → ZMod n)
    (γ k : ZMod n)
    (u : Fin q → ZMod n)
    (hrel : M *ᵥ ℓ = α)
    (htgt : t ⬝ᵥ ℓ = k + γ)
    (hu : u ᵥ* M = t) :
    k = u ⬝ᵥ α - γ := by
  calc
    k = t ⬝ᵥ ℓ - γ := (eq_sub_of_add_eq htgt.symm)
    _ = (u ᵥ* M) ⬝ᵥ ℓ - γ := by rw [hu]
    _ = u ⬝ᵥ (M *ᵥ ℓ) - γ := by rw [← Matrix.dotProduct_mulVec]
    _ = u ⬝ᵥ α - γ := by rw [hrel]

/-- Necessity of spanning rank (`t ∈ rowspace(M)`): whenever `t ∉ rowspace(M)` (witnessed by a
kernel vector `v` with `M *ᵥ v = 0` and `t ⬝ᵥ v ≠ 0`), **every** scalar candidate `k' : ZMod n`
is algebraically consistent with all collected relations `M *ᵥ ℓ' = α` and the target identity
`t ⬝ᵥ ℓ' - γ = k'`. -/
theorem underdetermined_relation_ambiguous
    {q m n : ℕ} [Fact n.Prime]
    (M : Matrix (Fin q) (Fin m) (ZMod n))
    (α : Fin q → ZMod n)
    (t ℓ₀ v : Fin m → ZMod n)
    (γ k : ZMod n)
    (hrel₀ : M *ᵥ ℓ₀ = α)
    (htgt₀ : t ⬝ᵥ ℓ₀ = k + γ)
    (hker : M *ᵥ v = 0)
    (hvt : t ⬝ᵥ v ≠ 0) :
    ∀ k' : ZMod n, ∃ ℓ' : Fin m → ZMod n, M *ᵥ ℓ' = α ∧ t ⬝ᵥ ℓ' - γ = k' := by
  intro k'
  let c : ZMod n := (k' - k) / (t ⬝ᵥ v)
  refine ⟨ℓ₀ + c • v, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hrel₀, hker, smul_zero, add_zero]
  · rw [dotProduct_add, dotProduct_smul, htgt₀]
    dsimp [c]
    rw [div_mul_cancel₀ _ hvt]
    ring

end ScalarInferenceLinearAlgebra

end Paper1.ScalarInferenceGap
