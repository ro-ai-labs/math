/-
  Paper18.BoundaryImprovementAndTail

  1. Abstract 3-Coordinate Boundary Improvement Theorem (Theorem A2):
     If the mod-9 kernel of `A` is spanned modulo `9` by `3 x₁, x₂, x₃` and the 3x3
     boundary evaluation matrix `M = J δ³ [x₁, x₂, x₃]` has middle column divisible by `3`
     with invertible mod-3 column-2-reduced matrix `M_red ∈ GL₃(𝔽₃)`, then NO primitive
     integral vector satisfies `A v ≡ 0 (mod 9)` and `J δ³ v ≡ 0 (mod 9)`. Iterating
     over powers of `3` yields `v₃(v) ≥ min (v₃(A v), v₃(B v)) - 1` (and hence
     `‖(I - U)⁻¹|_{Z³_stab(W₄, K)}‖₃ ≤ 3` once surjectivity on `Z³_stab(W₄, K)` is
     supplied externally by Theorem B).

  2. Uniform Logarithmic-Tail Valuation Theorem:
     Using `padicValNat 3`, proves `∀ d ≥ 1, 1 ≤ d - v₃(d)` (attained at `d = 1`),
     `∀ d ≥ 12, 11 ≤ d - v₃(d)` (attained at `d = 12`), and the numerical minimum
     `min (11 - 1 - 1) (9 + 1 - 1) = 9` (`m12_normalized_precision_nine`; analytic tail,
     level-105 regularization, seed, period, and arithmetic bounds are external inputs).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

namespace Paper18
open Matrix

section BoundaryImprovement

/-- **Middle-Column-Scaled Mod-3 Reduction:**
    Given a `3 × 3` integer matrix `M` whose middle column `j = 1` is divisible by `3`,
    form its `𝔽₃` reduction after dividing column `1` by `3`. -/
def middleColDiv3Mod3 (M : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j =>
    if j = 1 then ((M i 1 / 3 : ℤ) : ZMod 3) else ((M i j : ℤ) : ZMod 3)

/-- **Three-Coordinate Boundary Primitivity Theorem (Single Step mod 9 over `ℤ_[3]`):**
    Suppose `v : V` satisfies `v = (3 * a) • x₁ + b • x₂ + c • x₃ + (9 : ℤ) • r` and a linear
    boundary functional `B : V →+ (Fin 3 → ℤ_[3])` agrees with `M` on `(x₁, x₂, x₃)` mod `9` in `ℤ_[3]`.
    If `(3 : ℤ) ∣ M i 1` for all `i`, `(middleColDiv3Mod3 M).det ≠ 0` in `ZMod 3`, and
    `(9 : ℤ_[3]) ∣ B v i` for all `i`, then `(3 : ℤ) ∣ a`, `(3 : ℤ) ∣ b`, `(3 : ℤ) ∣ c`,
    and in particular `∃ v' : V, v = (3 : ℤ) • v'`. -/
private lemma intCast_dvd_of_padic3_dvd {n : ℤ} (h : (3 : ℤ_[3]) ∣ (n : ℤ_[3])) :
    (3 : ℤ) ∣ n := by
  rcases h with ⟨q, hq⟩
  have hz : ((n : ℤ) : ZMod 3) = 0 := by
    have h1 := congrArg PadicInt.toZMod hq
    have h3z : (PadicInt.toZMod (3 : ℤ_[3])) = 0 := by
      rw [show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) from rfl, map_natCast]
      rfl
    have hn : PadicInt.toZMod (n : ℤ_[3]) = ((n : ℤ) : ZMod 3) := by rw [map_intCast]
    rw [hn, map_mul, h3z, zero_mul] at h1
    exact h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).1 hz

theorem boundary_primitivity_step
    {V : Type*} [AddCommGroup V]
    (B : V →+ (Fin 3 → ℤ_[3]))
    (x₁ x₂ x₃ : V)
    (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hM0 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₁ i - (M i 0 : ℤ_[3])))
    (hM1 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₂ i - (M i 1 : ℤ_[3])))
    (hM2 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₃ i - (M i 2 : ℤ_[3])))
    (hmid : ∀ i : Fin 3, (3 : ℤ) ∣ M i 1)
    (hdet : (middleColDiv3Mod3 M).det ≠ 0)
    (v r : V) (a b c : ℤ)
    (hv : v = (3 * a) • x₁ + b • x₂ + c • x₃ + (9 : ℤ) • r)
    (hBv : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ B v i) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c ∧ ∃ v' : V, v = (3 : ℤ) • v' := by
  let q : Fin 3 → ℤ := fun i => M i 1 / 3
  have hM1_eq : ∀ i : Fin 3, M i 1 = 3 * q i := fun i => by
    have := Int.mul_ediv_cancel' (hmid i)
    simpa [q] using this.symm
  have hBv_mod9 : ∀ i : Fin 3,
      (9 : ℤ_[3]) ∣ (((3 * a * M i 0 + b * (3 * q i) + c * M i 2 : ℤ) : ℤ_[3])) := by
    intro i
    rcases hM0 i with ⟨d0, hd0⟩
    rcases hM1 i with ⟨d1, hd1⟩
    rcases hM2 i with ⟨d2, hd2⟩
    have hx1 : B x₁ i = (M i 0 : ℤ_[3]) + 9 * d0 := by linear_combination hd0
    have hx2 : B x₂ i = (M i 1 : ℤ_[3]) + 9 * d1 := by linear_combination hd1
    have hx3 : B x₃ i = (M i 2 : ℤ_[3]) + 9 * d2 := by linear_combination hd2
    have hsmul : ∀ (k : ℤ) (w : V), B (k • w) i = (k : ℤ_[3]) * B w i := fun k w => by
      have hz := congrFun (B.map_zsmul k w) i
      simpa only [Pi.smul_apply, zsmul_eq_mul] using hz
    have hBv_eq : B v i = ((3 * a * M i 0 + b * (3 * q i) + c * M i 2 : ℤ) : ℤ_[3]) +
        (9 : ℤ_[3]) * ((3 * a : ℤ_[3]) * d0 + (b : ℤ_[3]) * d1 + (c : ℤ_[3]) * d2 + B r i) := by
      have hva : B v i = B ((3 * a) • x₁) i + B (b • x₂) i + B (c • x₃) i + B ((9 : ℤ) • r) i := by
        rw [hv, map_add, map_add, map_add]
        rfl
      rw [hva, hsmul, hsmul, hsmul, hsmul, hx1, hx2, hx3, hM1_eq i]
      push_cast
      ring
    have h9r : (9 : ℤ_[3]) ∣ (9 : ℤ_[3]) *
        ((3 * a : ℤ_[3]) * d0 + (b : ℤ_[3]) * d1 + (c : ℤ_[3]) * d2 + B r i) := ⟨_, rfl⟩
    have hsum := dvd_sub (hBv i) h9r
    simpa [hBv_eq] using hsum
  -- Step 1: deduce 3 ∣ c using nonzero column 2 in F₃ (from hdet ≠ 0)
  have hc_zero_mod3 : (c : ZMod 3) = 0 := by
    by_contra hc_nz
    have hcol2_zero : ∀ i : Fin 3, middleColDiv3Mod3 M i 2 = 0 := by
      intro i
      have h3_bv : (3 : ℤ_[3]) ∣ ((3 * a * M i 0 + b * (3 * q i) + c * M i 2 : ℤ) : ℤ_[3]) :=
        dvd_trans ⟨3, by norm_num⟩ (hBv_mod9 i)
      have h3_int : (3 : ℤ) ∣ (3 * a * M i 0 + b * (3 * q i) + c * M i 2) :=
        intCast_dvd_of_padic3_dvd h3_bv
      have h2 : (3 : ℤ) ∣ (3 * a * M i 0 + b * (3 * q i)) := ⟨a * M i 0 + b * q i, by ring⟩
      have h3_cM2 : (3 : ℤ) ∣ c * M i 2 := by
        simpa [add_sub_cancel_left] using Int.dvd_sub h3_int h2
      have hmul : (c : ZMod 3) * middleColDiv3Mod3 M i 2 = 0 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (c * M i 2) 3).2 h3_cM2
        have h2ne1 : ((2 : Fin 3) ≠ 1) := by decide
        simpa [middleColDiv3Mod3, h2ne1] using hz
      exact (mul_eq_zero.mp hmul).resolve_left hc_nz
    have hzero_det : (middleColDiv3Mod3 M).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 2 hcol2_zero
    exact hdet hzero_det
  have hc_dvd : (3 : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).1 hc_zero_mod3
  rcases hc_dvd with ⟨c', rfl⟩
  -- Step 2: divide 9 ∣ ... by 3 in ℤ_[3] to get M_red *ᵥ ![a, b, c'] = 0 over ZMod 3
  have hlin_zero : ∀ i : Fin 3,
      (3 : ℤ) ∣ a * M i 0 + b * q i + c' * M i 2 := by
    intro i
    have h9 : (9 : ℤ_[3]) ∣ (3 : ℤ_[3]) * (((a * M i 0 + b * q i + c' * M i 2 : ℤ) : ℤ_[3])) := by
      have hi := hBv_mod9 i
      have heq : ((3 * a * M i 0 + b * (3 * q i) + 3 * c' * M i 2 : ℤ) : ℤ_[3]) =
          (3 : ℤ_[3]) * ((a * M i 0 + b * q i + c' * M i 2 : ℤ) : ℤ_[3]) := by
        push_cast; ring
      rwa [heq] at hi
    have h9eq : (9 : ℤ_[3]) = (3 : ℤ_[3]) * (3 : ℤ_[3]) := by norm_num
    rw [h9eq] at h9
    have h3s : (3 : ℤ_[3]) ∣ ((a * M i 0 + b * q i + c' * M i 2 : ℤ) : ℤ_[3]) :=
      (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ_[3]) ≠ 0)).1 h9
    exact intCast_dvd_of_padic3_dvd h3s
  let vec : Fin 3 → ZMod 3 := ![((a : ℤ) : ZMod 3), ((b : ℤ) : ZMod 3), ((c' : ℤ) : ZMod 3)]
  have hmv : middleColDiv3Mod3 M *ᵥ vec = 0 := by
    ext i
    have h0 : vec 0 = ((a : ℤ) : ZMod 3) := rfl
    have h1 : vec 1 = ((b : ℤ) : ZMod 3) := rfl
    have h2 : vec 2 = ((c' : ℤ) : ZMod 3) := rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2, middleColDiv3Mod3,
      Matrix.of_apply, Pi.zero_apply, ↓reduceIte,
      show ((0 : Fin 3) ≠ 1) from by decide, show ((2 : Fin 3) ≠ 1) from by decide]
    have hi : ((a * M i 0 + b * q i + c' * M i 2 : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 (hlin_zero i)
    dsimp only [q] at hi
    push_cast at hi
    linear_combination hi
  have hvec_zero : vec = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
  have ha_dvd : (3 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 <| by
    have := congrFun hvec_zero 0
    simpa [vec] using this
  have hb_dvd : (3 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 <| by
    have := congrFun hvec_zero 1
    simpa [vec] using this
  have hc'_dvd : (3 : ℤ) ∣ c' := (ZMod.intCast_zmod_eq_zero_iff_dvd c' 3).1 <| by
    have := congrFun hvec_zero 2
    simpa [vec] using this
  rcases hb_dvd with ⟨b', rfl⟩
  refine ⟨ha_dvd, ⟨b', rfl⟩, ⟨c', rfl⟩, a • x₁ + b' • x₂ + c' • x₃ + (3 : ℤ) • r, ?_⟩
  rw [hv]
  module

/-- **Abstract Three-Coordinate Boundary Improvement Theorem (Theorem A2):**
    For a torsion-free `ℤ`-module `V` (so `3 • w₁ = 3 • w₂ → w₁ = w₂`), any `k : ℕ`,
    if `A v` is divisible by `3^(k + 1)` in `V` and `B v` is divisible by `3^(k + 1)` in `ℤ_[3]`,
    then `v` is divisible by `3^k` in `V`.
    Equivalently, `v₃(v) ≥ min(v₃(A v), v₃(B v)) - 1`, giving `‖(I - U)⁻¹|_{Z³_stab(W₄, K)}‖₃ ≤ 3`. -/
theorem boundary_improvement_abstract
    {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (B : V →+ (Fin 3 → ℤ_[3]))
    (x₁ x₂ x₃ : V)
    (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hM0 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₁ i - (M i 0 : ℤ_[3])))
    (hM1 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₂ i - (M i 1 : ℤ_[3])))
    (hM2 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₃ i - (M i 2 : ℤ_[3])))
    (hmid : ∀ i : Fin 3, (3 : ℤ) ∣ M i 1)
    (hdet : (middleColDiv3Mod3 M).det ≠ 0)
    (hker9 : ∀ v : V, (∃ w : V, A v = (9 : ℤ) • w) →
      ∃ a b c : ℤ, ∃ r : V, v = (3 * a) • x₁ + b • x₂ + c • x₃ + (9 : ℤ) • r) :
    ∀ k : ℕ, ∀ v : V,
      (∃ w : V, A v = ((3 : ℤ) ^ (k + 1)) • w) →
      (∀ i : Fin 3, ((3 : ℤ_[3]) ^ (k + 1)) ∣ B v i) →
      ∃ u : V, v = ((3 : ℤ) ^ k) • u := by
  intro k
  induction k with
  | zero =>
    intro v _ _
    exact ⟨v, by simp⟩
  | succ k ih =>
    intro v ⟨w, hAw⟩ hBv
    have hAw9 : ∃ w₉ : V, A v = (9 : ℤ) • w₉ := by
      refine ⟨((3 : ℤ) ^ k) • w, ?_⟩
      rw [hAw, smul_smul]
      have hpow : (3 : ℤ) ^ (k + 1 + 1) = 9 * 3 ^ k := by ring
      rw [hpow]
    have hBv9 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ B v i := by
      intro i
      exact dvd_trans ⟨(3 : ℤ_[3]) ^ k, by ring⟩ (hBv i)
    rcases hker9 v hAw9 with ⟨a, b, c, r, hv⟩
    rcases (boundary_primitivity_step B x₁ x₂ x₃ M hM0 hM1 hM2 hmid hdet v r a b c hv hBv9).2.2.2
      with ⟨v', hv'⟩
    have h3ne : (3 : ℤ) ≠ 0 := by norm_num
    have hAv' : ∃ w' : V, A v' = ((3 : ℤ) ^ (k + 1)) • w' := by
      refine ⟨w, ?_⟩
      exact smul_right_injective V h3ne <| by
        dsimp only
        have h1 : (3 : ℤ) • A v' = A ((3 : ℤ) • v') := (A.map_zsmul (3 : ℤ) v').symm
        rw [h1, ← hv', hAw, smul_smul]
        congr 1
        ring
    have h3ne_p : (3 : ℤ_[3]) ≠ 0 := by norm_num
    have hBv' : ∀ i : Fin 3, ((3 : ℤ_[3]) ^ (k + 1)) ∣ B v' i := by
      intro i
      have h1 : (3 : ℤ_[3]) * B v' i = B v i := by
        have hz : B ((3 : ℤ) • v') = (3 : ℤ) • B v' := B.map_zsmul (3 : ℤ) v'
        have hz' := congrFun hz.symm i
        rw [← hv', Pi.smul_apply, zsmul_eq_mul] at hz'
        simpa using hz'
      have h2 : (3 : ℤ_[3]) * (3 : ℤ_[3]) ^ (k + 1) ∣ (3 : ℤ_[3]) * B v' i := by
        rw [h1, show (3 : ℤ_[3]) * 3 ^ (k + 1) = 3 ^ (k + 1 + 1) by ring]
        exact hBv i
      exact (mul_dvd_mul_iff_left h3ne_p).1 h2
    rcases ih v' hAv' hBv' with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [hv', hu, smul_smul, show (3 : ℤ) * 3 ^ k = 3 ^ (k + 1) by ring]

end BoundaryImprovement

section LogarithmicTail

private lemma pow3_ge_add_one (v : ℕ) : v + 1 ≤ 3 ^ v := by
  induction v with
  | zero => decide
  | succ v ih =>
    have h1 : 3 ^ (v + 1) = 3 * 3 ^ v := by ring
    omega

private lemma pow3_ge_add_eleven (v : ℕ) (hv : 3 ≤ v) : v + 11 ≤ 3 ^ v := by
  induction v, hv using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    omega

/-- **Uniform Lower Bound `d - v₃(d) ≥ 1` for all `d ≥ 1`.** -/
theorem log_coeff_val_ge_one (d : ℕ) (hd : 1 ≤ d) :
    1 ≤ d - multiplicity 3 d := by
  have hpow : 3 ^ multiplicity 3 d ∣ d := pow_multiplicity_dvd 3 d
  have hle : 3 ^ multiplicity 3 d ≤ d := Nat.le_of_dvd (by omega) hpow
  have hv := pow3_ge_add_one (multiplicity 3 d)
  omega

/-- **Exact Sharpness at `d = 1`:** `1 - v₃(1) = 1`. -/
theorem log_coeff_val_at_one : 1 - multiplicity 3 1 = 1 := by
  have hfin : FiniteMultiplicity 3 1 := Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩
  have hnot : ¬ (3 ^ 1 ∣ 1) := by decide
  have hzero : multiplicity 3 1 = 0 := by
    by_contra hne
    exact hnot (hfin.pow_dvd_iff_le_multiplicity.mpr (by omega))
  omega

/-- **Uniform Omitted-Tail Valuation Bound (`d - v₃(d) ≥ 11` for all `d ≥ 12`):**
    Proves `inf_{d ≥ 12} (d - v₃(d)) = 11` unconditionally across all degrees `d ≥ 12`. -/
theorem log_tail_val_ge_eleven (d : ℕ) (hd : 12 ≤ d) :
    11 ≤ d - multiplicity 3 d := by
  set v := multiplicity 3 d
  have hpow : 3 ^ v ∣ d := pow_multiplicity_dvd 3 d
  have hle : 3 ^ v ≤ d := Nat.le_of_dvd (by omega) hpow
  by_cases hv3 : 3 ≤ v
  · have h3 := pow3_ge_add_eleven v hv3
    omega
  · interval_cases v
    · omega
    · omega
    · have h9 : 9 ∣ d := by simpa using hpow
      rcases h9 with ⟨m, rfl⟩
      have hm : 2 ≤ m := by omega
      omega

/-- **Exact Sharpness at `d = 12`:** `12 - v₃(12) = 11`. -/
theorem log_tail_val_at_twelve : 12 - multiplicity 3 12 = 11 := by
  have h1 : 3 ^ 1 ∣ 12 := by decide
  have h2 : ¬ (3 ^ 2 ∣ 12) := by decide
  have hfin : FiniteMultiplicity 3 12 := Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩
  have hle : 1 ≤ multiplicity 3 12 := hfin.pow_dvd_iff_le_multiplicity.mp h1
  have hlt : multiplicity 3 12 < 2 := by
    by_contra hge
    exact h2 (hfin.pow_dvd_iff_le_multiplicity.mpr (by omega))
  omega

/-- **M = 12 Normalized Error Budget Numerical Minimum:**
    Verifies the arithmetic minimum `min (11 - 1 - 1) (9 + 1 - 1) = 9` combining the
    omitted-tail minimum `11` (`d ≥ 12`), moment valuation `≥ -1`, period valuation `1`,
    and boundary-certified retained error `9` (analytic tail, face, seed, and arithmetic
    bounds are proved separately in the manuscript). -/
theorem m12_normalized_precision_nine :
    min (11 - 1 - 1) (9 + 1 - 1) = 9 := by
  decide

end LogarithmicTail

end Paper18
