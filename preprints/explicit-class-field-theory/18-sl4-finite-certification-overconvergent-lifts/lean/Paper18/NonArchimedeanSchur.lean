/-
  Paper18.NonArchimedeanSchur

  1. Non-Archimedean Neumann series summability and inverse identities on complete normed rings
     (assuming series summability under norm < 1).
  2. Exact 2×2 noncommutative block Schur elimination identities (`blockDiag (A_LL - Δ) D`
     and `S_∞ = U₂₂ - E₂₂ - E₂₁ (I - E₁₁)⁻¹ E₁₂`).
  3. Exact local Smith perturbation stability over `ℤ_[3]`: if `U S V = diag(3^{e_i})`
     with `U, V` unimodular and `B ≡ S (mod 3^{e_max + 1})`, then `B` admits a unimodular
     equivalence to `diag(3^{e_i})` and satisfies the inverse-valuation bound
     `v₃(v) ≥ v₃(B v) - e_max`.
  4. Abstract mod-3 finite lifting-obstruction divisibility theorem:
     if the mod-3 kernel of `A` is spanned by `x₁, x₂, x₃` with `A xᵢ = 3^i rᵢ` (`i=1,2,3`),
     `H ∘ A = 0 mod 3`, and `[H r₁, H r₂, H r₃] ∈ GL₃(𝔽₃)`, then `81 ∣ A v → 3 ∣ v`,
     so `v₃(v) ≥ v₃(A v) - 3` on `im A` (surjectivity follows separately from finite Schur reduction).
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

namespace Paper18
open Matrix

section NeumannSeries

/-- **Complete Normed Ring Neumann Series:**
    If `R` is a complete normed ring (`[NormOneClass R]`) and `‖T‖ < 1`, then `fun n => T ^ n`
    is summable and `∑' n, T ^ n` is the two-sided multiplicative inverse of `1 - T`. -/
theorem neumann_isUnit_of_norm_lt_one
    {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]
    (T : R) (hT : ‖T‖ < 1) :
    Summable (fun n : ℕ => T ^ n) ∧
    (1 - T) * (∑' n : ℕ, T ^ n) = 1 ∧
    (∑' n : ℕ, T ^ n) * (1 - T) = 1 := by
  have hsum : Summable (fun n : ℕ => T ^ n) := by
    have hgeom : Summable (fun n : ℕ => ‖T‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg T) hT
    exact Summable.of_norm_bounded hgeom (fun n => norm_pow_le T n)
  have hshift : Summable (fun n : ℕ => T ^ (n + 1)) := (summable_nat_add_iff 1).2 hsum
  have htsum : (∑' n : ℕ, T ^ n) = 1 + T * (∑' n : ℕ, T ^ n) := by
    calc
      (∑' n : ℕ, T ^ n) = T ^ 0 + ∑' n : ℕ, T ^ (n + 1) := hsum.tsum_eq_zero_add
      _ = 1 + ∑' n : ℕ, T * T ^ n := by
        simp only [pow_zero, pow_succ']
      _ = 1 + T * ∑' n : ℕ, T ^ n := by
        congr 1
        exact hsum.tsum_mul_left T
  have htsumR : (∑' n : ℕ, T ^ n) = 1 + (∑' n : ℕ, T ^ n) * T := by
    calc
      (∑' n : ℕ, T ^ n) = T ^ 0 + ∑' n : ℕ, T ^ (n + 1) := hsum.tsum_eq_zero_add
      _ = 1 + ∑' n : ℕ, T ^ n * T := by
        simp only [pow_zero, pow_succ]
      _ = 1 + (∑' n : ℕ, T ^ n) * T := by
        congr 1
        exact hsum.tsum_mul_right T
  refine ⟨hsum, ?_, ?_⟩
  · calc
      (1 - T) * ∑' n : ℕ, T ^ n = (∑' n : ℕ, T ^ n) - T * ∑' n : ℕ, T ^ n := by
        rw [sub_mul, one_mul]
      _ = 1 := sub_eq_iff_eq_add.mpr htsum
  · calc
      (∑' n : ℕ, T ^ n) * (1 - T) = (∑' n : ℕ, T ^ n) - (∑' n : ℕ, T ^ n) * T := by
        rw [mul_sub, mul_one]
      _ = 1 := sub_eq_iff_eq_add.mpr htsumR

end NeumannSeries

section BlockSchurAlgebra

/-- Explicit `2 × 2` block matrices over abstract modules / noncommutative rings,
    formalized cleanly via four entries so block Schur elimination requires no typeclass diamonds. -/
@[ext]
structure Block2x2 (R : Type*) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

def Block2x2.mul {R : Type*} [Ring R] (X Y : Block2x2 R) : Block2x2 R where
  a11 := X.a11 * Y.a11 + X.a12 * Y.a21
  a12 := X.a11 * Y.a12 + X.a12 * Y.a22
  a21 := X.a21 * Y.a11 + X.a22 * Y.a21
  a22 := X.a21 * Y.a12 + X.a22 * Y.a22

/-- **First-Stage Infinite-Dimensional Schur Elimination Identity:**
    `L_elim * A * R_elim = blockDiag (A_LL - U_LH * D⁻¹ * U_HL) D`. -/
theorem schur_stage1_elimination
    {R : Type*} [Ring R]
    (A_LL U_LH U_HL D Dinv : R)
    (hDL : Dinv * D = 1) (hDR : D * Dinv = 1) :
    let A : Block2x2 R := ⟨A_LL, -U_LH, -U_HL, D⟩
    let L_elim : Block2x2 R := ⟨1, U_LH * Dinv, 0, 1⟩
    let R_elim : Block2x2 R := ⟨1, 0, Dinv * U_HL, 1⟩
    let Δ : R := U_LH * Dinv * U_HL
    Block2x2.mul (Block2x2.mul L_elim A) R_elim = ⟨A_LL - Δ, 0, 0, D⟩ := by
  dsimp only
  ext <;> simp only [Block2x2.mul, mul_one, one_mul, zero_mul, mul_zero, zero_add]
  · have hmul1 : (-U_LH + U_LH * Dinv * D) = 0 := by
      rw [mul_assoc U_LH Dinv D, hDL, mul_one, neg_add_cancel]
    rw [hmul1, zero_mul, add_zero, mul_neg, ← sub_eq_add_neg, mul_assoc U_LH Dinv U_HL]
  · rw [mul_assoc U_LH Dinv D, hDL, mul_one, neg_add_cancel]
  · rw [← mul_assoc D Dinv U_HL, hDR, one_mul, neg_add_cancel]

/-- **Explicit Inverse Identities for `L_elim` and `R_elim`:** -/
theorem schur_stage1_unimodular
    {R : Type*} [Ring R] (X Y : R) :
    Block2x2.mul (⟨1, X, 0, 1⟩ : Block2x2 R) ⟨1, -X, 0, 1⟩ = ⟨1, 0, 0, 1⟩ ∧
    Block2x2.mul (⟨1, 0, Y, 1⟩ : Block2x2 R) ⟨1, 0, -Y, 1⟩ = ⟨1, 0, 0, 1⟩ := by
  constructor <;> ext <;> simp [Block2x2.mul]

/-- **Second-Stage Finite Schur Elimination Identity:**
    Eliminates `E₁₂` and `E₂₁` via `(I - E₁₁)⁻¹` to yield
    `S_∞ = U₂₂ - E₂₂ - E₂₁ * (I - E₁₁)⁻¹ * E₁₂`. -/
theorem schur_stage2_elimination
    {R : Type*} [Ring R]
    (E₁₁ E₁₂ E₂₁ U₂₂ E₂₂ Kinv : R)
    (hKL : Kinv * (1 - E₁₁) = 1) (hKR : (1 - E₁₁) * Kinv = 1) :
    let M : Block2x2 R := ⟨1 - E₁₁, -E₁₂, -E₂₁, U₂₂ - E₂₂⟩
    let L₂ : Block2x2 R := ⟨1, 0, E₂₁ * Kinv, 1⟩
    let R₂ : Block2x2 R := ⟨1, Kinv * E₁₂, 0, 1⟩
    let S_inf : R := U₂₂ - E₂₂ - E₂₁ * Kinv * E₁₂
    Block2x2.mul (Block2x2.mul L₂ M) R₂ = ⟨1 - E₁₁, 0, 0, S_inf⟩ := by
  dsimp only
  ext <;> simp only [Block2x2.mul, mul_one, one_mul, zero_mul, mul_zero, add_zero]
  · calc
      (1 - E₁₁) * (Kinv * E₁₂) + -E₁₂ = ((1 - E₁₁) * Kinv) * E₁₂ + -E₁₂ := by
        simp only [mul_assoc]
      _ = E₁₂ + -E₁₂ := by rw [hKR, one_mul]
      _ = 0 := add_neg_cancel _
  · calc
      E₂₁ * Kinv * (1 - E₁₁) + -E₂₁ = E₂₁ * (Kinv * (1 - E₁₁)) + -E₂₁ := by
        simp only [mul_assoc]
      _ = E₂₁ + -E₂₁ := by rw [hKL, mul_one]
      _ = 0 := add_neg_cancel _
  · calc
      (E₂₁ * Kinv * (1 - E₁₁) + -E₂₁) * (Kinv * E₁₂) + (E₂₁ * Kinv * -E₁₂ + (U₂₂ - E₂₂))
          = (E₂₁ * (Kinv * (1 - E₁₁)) + -E₂₁) * (Kinv * E₁₂) +
              (U₂₂ - E₂₂ - E₂₁ * Kinv * E₁₂) := by
            simp only [mul_assoc, mul_neg, sub_eq_add_neg]; abel
      _ = (E₂₁ + -E₂₁) * (Kinv * E₁₂) + (U₂₂ - E₂₂ - E₂₁ * Kinv * E₁₂) := by
            rw [hKL, mul_one]
      _ = U₂₂ - E₂₂ - E₂₁ * Kinv * E₁₂ := by simp

end BlockSchurAlgebra

section SmithPerturbation

/-- A `k × k` matrix over `ℤ_[3]` congruent to `1` modulo `3` has determinant `≡ 1 (mod 3)`,
    hence is a unit in `Matrix (Fin k) (Fin k) ℤ_[3]`. -/
lemma padicInt_unit_of_equiv_one_mod3
    {k : ℕ} (W : Matrix (Fin k) (Fin k) ℤ_[3])
    (hW : ∀ i j : Fin k, (3 : ℤ_[3]) ∣ (W i j - (if i = j then 1 else 0))) :
    IsUnit W := by
  have hred : W.map (PadicInt.toZMod) = (1 : Matrix (Fin k) (Fin k) (ZMod 3)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    rcases hW i j with ⟨q, hq⟩
    have hq' : W i j = (if i = j then 1 else 0) + (3 : ℤ_[3]) * q := by linear_combination hq
    rw [hq', map_add, map_mul]
    have h3z : (PadicInt.toZMod (3 : ℤ_[3])) = 0 := by
      rw [show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) from rfl, map_natCast]
      rfl
    rw [h3z, zero_mul, add_zero]
    split_ifs <;> simp
  have hdet1 : PadicInt.toZMod W.det = (1 : ZMod 3) := by
    calc
      PadicInt.toZMod W.det = (W.map PadicInt.toZMod).det := by
        simpa using (RingHom.map_det (PadicInt.toZMod (p := 3)) W)
      _ = (1 : Matrix (Fin k) (Fin k) (ZMod 3)).det := by rw [hred]
      _ = 1 := Matrix.det_one
  have hdet_unit : IsUnit W.det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    intro h0
    exact one_ne_zero (hdet1.symm.trans h0)
  exact (Matrix.isUnit_iff_isUnit_det W).2 hdet_unit

/-- **Local Smith Perturbation Stability Theorem (Theorem A1, Core Lemma):**
    Suppose `U * S * V = diag(3^{e_i})` over `ℤ_[3]` with `U, V` units (`IsUnit U`, `IsUnit V`),
    `e i ≤ e_max` for all `i`, and `B ≡ S (mod 3^{e_max + 1})` entrywise.
    Then there exists a right unit `V'` (`IsUnit V'`) such that `U * B * V' = diag(3^{e_i})`.
    Consequently, `B` has identical local Smith invariants `diag(3^{e_i})` and
    `∀ v, (∀ i, (3 : ℤ_[3])^(m + e_max) ∣ (B *ᵥ v) i) → ∀ i, (3 : ℤ_[3])^m ∣ v i`. -/
theorem smith_perturbation_stability
    {k : ℕ}
    (U S V B : Matrix (Fin k) (Fin k) ℤ_[3])
    (e : Fin k → ℕ) (e_max : ℕ) (he : ∀ i, e i ≤ e_max)
    (_hU : IsUnit U) (hV : IsUnit V)
    (hD : U * S * V = Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ e i))
    (hBS : ∀ i j : Fin k, (3 : ℤ_[3]) ^ (e_max + 1) ∣ (B i j - S i j)) :
    ∃ V' : Matrix (Fin k) (Fin k) ℤ_[3],
      IsUnit V' ∧ U * B * V' = Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ e i) := by
  let E : Matrix (Fin k) (Fin k) ℤ_[3] :=
    Matrix.of fun i j => Classical.choose (hBS i j)
  have hB_eq : B = S + (3 : ℤ_[3]) ^ (e_max + 1) • E := by
    apply Matrix.ext; intro i j
    have hsp := Classical.choose_spec (hBS i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    linear_combination hsp
  let P : Matrix (Fin k) (Fin k) ℤ_[3] := U * E * V
  let M_corr : Matrix (Fin k) (Fin k) ℤ_[3] :=
    Matrix.of fun i j => (3 : ℤ_[3]) ^ (e_max + 1 - e i) * P i j
  let W : Matrix (Fin k) (Fin k) ℤ_[3] := 1 + M_corr
  have hW_unit : IsUnit W := by
    apply padicInt_unit_of_equiv_one_mod3
    intro i j
    simp only [W, Matrix.add_apply, Matrix.one_apply, M_corr, Matrix.of_apply, add_sub_cancel_left]
    have hpos : e_max + 1 - e i = (e_max - e i) + 1 := by
      have := he i
      omega
    rw [hpos, pow_succ', mul_assoc]
    exact ⟨_, rfl⟩
  let D : Matrix (Fin k) (Fin k) ℤ_[3] := Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ e i)
  have hD' : U * S * V = D := hD
  have hUBV : U * B * V = D * W := by
    calc
      U * B * V = U * (S + (3 : ℤ_[3]) ^ (e_max + 1) • E) * V := by rw [hB_eq]
      _ = U * S * V + (3 : ℤ_[3]) ^ (e_max + 1) • (U * E * V) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = D + (3 : ℤ_[3]) ^ (e_max + 1) • P := by rw [hD']
      _ = D + D * M_corr := by
        congr 1
        apply Matrix.ext; intro i j
        simp only [D, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, M_corr, Matrix.of_apply]
        have hsum : e i + (e_max + 1 - e i) = e_max + 1 := Nat.add_sub_of_le (by have := he i; omega)
        rw [← mul_assoc, ← pow_add, hsum]
      _ = D * (1 + M_corr) := by rw [Matrix.mul_add, Matrix.mul_one]
  rcases hW_unit with ⟨wU, hwU⟩
  refine ⟨V * ↑wU⁻¹, hV.mul (Units.isUnit _), ?_⟩
  rw [← Matrix.mul_assoc, hUBV, Matrix.mul_assoc, ← hwU]
  simp [D]

/-- **Sharp Inverse Valuation Bound from Smith Equivalence:**
    Any matrix `B` equivalent via `ℤ_[3]` units `U, V'` to `diag(3^{e_i})` with `e_i ≤ e_max`
    loses at most `e_max` ternary digits under inversion. -/
theorem inverse_valuation_of_smith_diag
    {k : ℕ} (U B V' : Matrix (Fin k) (Fin k) ℤ_[3])
    (e : Fin k → ℕ) (e_max : ℕ) (he : ∀ i, e i ≤ e_max)
    (hV' : IsUnit V')
    (hD : U * B * V' = Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ e i))
    (m : ℕ) (v : Fin k → ℤ_[3])
    (hBv : ∀ i : Fin k, (3 : ℤ_[3]) ^ (m + e_max) ∣ (B *ᵥ v) i) :
    ∀ i : Fin k, (3 : ℤ_[3]) ^ m ∣ v i := by
  rcases hV' with ⟨vU, hvU⟩
  let y : Fin k → ℤ_[3] := (↑vU⁻¹ : Matrix (Fin k) (Fin k) ℤ_[3]) *ᵥ v
  have hv_eq : v = V' *ᵥ y := by
    simp only [y, Matrix.mulVec_mulVec, ← hvU]
    simp
  have hDy : ∀ i : Fin k, (3 : ℤ_[3]) ^ (m + e_max) ∣
      ((Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ e i)) *ᵥ y) i := by
    have h1 : Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ e i) *ᵥ y = U *ᵥ (B *ᵥ v) := by
      calc
        Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ e i) *ᵥ y = (U * B * V') *ᵥ y := by rw [hD]
        _ = (U * B) *ᵥ (V' *ᵥ y) := (Matrix.mulVec_mulVec y (U * B) V').symm
        _ = (U * B) *ᵥ v := by rw [← hv_eq]
        _ = U *ᵥ (B *ᵥ v) := (Matrix.mulVec_mulVec v U B).symm
    intro i
    rw [h1]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hBv j) (U i j)
  have hy_dvd : ∀ i : Fin k, (3 : ℤ_[3]) ^ m ∣ y i := by
    intro i
    have hdi := hDy i
    simp only [Matrix.mulVec_diagonal] at hdi
    have hpow : (3 : ℤ_[3]) ^ (m + e_max) = (3 : ℤ_[3]) ^ e i * (3 : ℤ_[3]) ^ (m + (e_max - e i)) := by
      have : m + e_max = e i + (m + (e_max - e i)) := by
        have := he i
        omega
      rw [this, pow_add]
    rw [hpow] at hdi
    have h3ne : (3 : ℤ_[3]) ^ e i ≠ 0 := pow_ne_zero (e i) (by norm_num)
    have hmul : (3 : ℤ_[3]) ^ (m + (e_max - e i)) ∣ y i :=
      (mul_dvd_mul_iff_left h3ne).1 hdi
    exact dvd_trans ⟨(3 : ℤ_[3]) ^ (e_max - e i), by rw [pow_add]⟩ hmul
  intro i
  rw [hv_eq]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hy_dvd j) (V' i j)

end SmithPerturbation

section FiniteMod3Obstruction

/-- **Mod-3 Kernel Lifting-Obstruction Divisibility Theorem (CPU Certificate Core):**
    Suppose `A : V →+ V` on a torsion-free `ℤ`-module `V`, `H : V →+ (Fin 3 → ZMod 3)`
    vanishes on `range A`, the mod-3 kernel of `A` is spanned by `x₁, x₂, x₃ : V`,
    and `A x₁ = 3 • r₁`, `A x₂ = 9 • r₂`, `A x₃ = 27 • r₃` with the `𝔽₃` obstruction matrix
    `M_obs` (columns `H r₁, H r₂, H r₃`) having `M_obs.det ≠ 0`.
    Then `81 ∣ A v → 3 ∣ v` (so `v₃(v) ≥ v₃(A v) - 3` on the image of `A`, giving `‖A⁻¹‖₃ ≤ 27`
    once surjectivity is supplied, e.g. via the finite-rank Schur complement codomain basis). -/
private lemma mod3_obstruction_first_div
    {V : Type*} [AddCommGroup V]
    (H : V →+ (Fin 3 → ZMod 3)) (A : V →+ V) (hHA : ∀ w : V, H (A w) = 0)
    (r₁ r₂ r₃ : V) (M_obs : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (hM0 : ∀ i : Fin 3, M_obs i 0 = H r₁ i)
    (hM1 : ∀ i : Fin 3, M_obs i 1 = H r₂ i)
    (hM2 : ∀ i : Fin 3, M_obs i 2 = H r₃ i)
    (hdet : M_obs.det ≠ 0) :
    ∀ c₀ c₁ c₂ : ℤ, ∀ w u : V,
      c₀ • r₁ + c₁ • r₂ + c₂ • r₃ + A w = (3 : ℤ) • u →
      (3 : ℤ) ∣ c₀ ∧ (3 : ℤ) ∣ c₁ ∧ (3 : ℤ) ∣ c₂ := by
  intro c₀ c₁ c₂ w u hu
  have hHu : H ((3 : ℤ) • u) = 0 := by
    rw [H.map_zsmul (3 : ℤ) u]
    ext i
    simp only [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul]
    have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
    rw [h3, zero_mul]
  have hH_sum : H (c₀ • r₁ + c₁ • r₂ + c₂ • r₃ + A w) = 0 := by
    rw [hu, hHu]
  simp only [map_add, H.map_zsmul, hHA w, add_zero] at hH_sum
  let vec : Fin 3 → ZMod 3 := ![((c₀ : ℤ) : ZMod 3), ((c₁ : ℤ) : ZMod 3), ((c₂ : ℤ) : ZMod 3)]
  have hmv : M_obs *ᵥ vec = 0 := by
    ext i
    have hi := congrFun hH_sum i
    have h0 : vec 0 = ((c₀ : ℤ) : ZMod 3) := rfl
    have h1 : vec 1 = ((c₁ : ℤ) : ZMod 3) := rfl
    have h2 : vec 2 = ((c₂ : ℤ) : ZMod 3) := rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2, hM0, hM1, hM2,
      Pi.zero_apply]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi
    simp only [zsmul_eq_mul] at hi
    linear_combination hi
  have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd c₀ 3).1 ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c₁ 3).1 ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c₂ 3).1 ?_⟩
  · simpa [vec] using congrFun hv0 0
  · simpa [vec] using congrFun hv0 1
  · simpa [vec] using congrFun hv0 2

theorem mod3_obstruction_implies_ker9
    {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (H : V →+ (Fin 3 → ZMod 3))
    (hHA : ∀ w : V, H (A w) = 0)
    (x₁ x₂ x₃ r₁ r₂ r₃ : V)
    (hx₁ : A x₁ = (3 : ℤ) • r₁)
    (hx₂ : A x₂ = (9 : ℤ) • r₂)
    (hx₃ : A x₃ = (27 : ℤ) • r₃)
    (M_obs : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (hM0 : ∀ i : Fin 3, M_obs i 0 = H r₁ i)
    (hM1 : ∀ i : Fin 3, M_obs i 1 = H r₂ i)
    (hM2 : ∀ i : Fin 3, M_obs i 2 = H r₃ i)
    (hdet : M_obs.det ≠ 0)
    (hker3 : ∀ v : V, (∃ w : V, A v = (3 : ℤ) • w) →
      ∃ a₀ a₁ a₂ : ℤ, ∃ u : V, v = a₀ • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u) :
    ∀ v : V, (∃ w : V, A v = (9 : ℤ) • w) →
      ∃ a b c : ℤ, ∃ r : V, v = (3 * a) • x₁ + b • x₂ + c • x₃ + (9 : ℤ) • r := by
  have hobs_zero := mod3_obstruction_first_div H A hHA r₁ r₂ r₃ M_obs hM0 hM1 hM2 hdet
  have h3ne : (3 : ℤ) ≠ 0 := by norm_num
  have hcancel3 : ∀ a b : V, (3 : ℤ) • a = (3 : ℤ) • b → a = b :=
    fun a b h => smul_right_injective V h3ne h
  intro v ⟨w, hAv⟩
  have hAv3 : ∃ w₃ : V, A v = (3 : ℤ) • w₃ := ⟨(3 : ℤ) • w, by rw [hAv]; module⟩
  rcases hker3 v hAv3 with ⟨a₀, a₁, a₂, u₁, hv1⟩
  have h1eq : a₀ • r₁ + (3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁ = (3 : ℤ) • w := by
    apply hcancel3
    calc
      (3 : ℤ) • (a₀ • r₁ + (3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁)
          = A (a₀ • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u₁) := by
            simp only [map_add, A.map_zsmul, hx₁, hx₂, hx₃]; module
      _ = A v := by rw [← hv1]
      _ = (9 : ℤ) • w := hAv
      _ = (3 : ℤ) • ((3 : ℤ) • w) := by module
  have ha₀_dvd : (3 : ℤ) ∣ a₀ := by
    have hmem : a₀ • r₁ + (0 : ℤ) • r₂ + (0 : ℤ) • r₃ + A u₁ =
        (3 : ℤ) • (w - a₁ • r₂ - (3 : ℤ) • (a₂ • r₃)) := by
      calc
        a₀ • r₁ + (0 : ℤ) • r₂ + (0 : ℤ) • r₃ + A u₁
            = (a₀ • r₁ + (3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁) -
                ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃)) := by module
        _ = (3 : ℤ) • w - ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃)) := by rw [h1eq]
        _ = (3 : ℤ) • (w - a₁ • r₂ - (3 : ℤ) • (a₂ • r₃)) := by module
    exact (hobs_zero a₀ 0 0 u₁ (w - a₁ • r₂ - (3 : ℤ) • (a₂ • r₃)) hmem).1
  rcases ha₀_dvd with ⟨a₀', rfl⟩
  let u₁' := a₀' • x₁ + u₁
  have hv2 : v = a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u₁' := by
    rw [hv1]
    change (3 * a₀') • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u₁ =
      a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • (a₀' • x₁ + u₁)
    module
  have h2eq : (3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁' = (3 : ℤ) • w := by
    apply hcancel3
    calc
      (3 : ℤ) • ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁')
          = A (a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u₁') := by
            simp only [map_add, A.map_zsmul, hx₂, hx₃]; module
      _ = A v := by rw [← hv2]
      _ = (9 : ℤ) • w := hAv
      _ = (3 : ℤ) • ((3 : ℤ) • w) := by module
  have hAu1'_3 : ∃ w' : V, A u₁' = (3 : ℤ) • w' := by
    refine ⟨w - a₁ • r₂ - (3 : ℤ) • (a₂ • r₃), ?_⟩
    calc
      A u₁' = ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁') -
          ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃)) := by module
      _ = (3 : ℤ) • w - ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃)) := by rw [h2eq]
      _ = (3 : ℤ) • (w - a₁ • r₂ - (3 : ℤ) • (a₂ • r₃)) := by module
  rcases hker3 u₁' hAu1'_3 with ⟨b₀, b₁, b₂, u₂, hu1'⟩
  refine ⟨b₀, a₁ + 3 * b₁, a₂ + 3 * b₂, u₂, ?_⟩
  rw [hv2, hu1']
  module

theorem finite_mod3_lifting_obstruction
    {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (H : V →+ (Fin 3 → ZMod 3))
    (hHA : ∀ w : V, H (A w) = 0)
    (x₁ x₂ x₃ r₁ r₂ r₃ : V)
    (hx₁ : A x₁ = (3 : ℤ) • r₁)
    (hx₂ : A x₂ = (9 : ℤ) • r₂)
    (hx₃ : A x₃ = (27 : ℤ) • r₃)
    (M_obs : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (hM0 : ∀ i : Fin 3, M_obs i 0 = H r₁ i)
    (hM1 : ∀ i : Fin 3, M_obs i 1 = H r₂ i)
    (hM2 : ∀ i : Fin 3, M_obs i 2 = H r₃ i)
    (hdet : M_obs.det ≠ 0)
    (hker3 : ∀ v : V, (∃ w : V, A v = (3 : ℤ) • w) →
      ∃ a₀ a₁ a₂ : ℤ, ∃ u : V, v = a₀ • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u) :
    ∀ v : V, (∃ w : V, A v = (81 : ℤ) • w) → ∃ v' : V, v = (3 : ℤ) • v' := by
  have hobs_zero := mod3_obstruction_first_div H A hHA r₁ r₂ r₃ M_obs hM0 hM1 hM2 hdet
  have h3ne : (3 : ℤ) ≠ 0 := by norm_num
  have hcancel3 : ∀ a b : V, (3 : ℤ) • a = (3 : ℤ) • b → a = b :=
    fun a b h => smul_right_injective V h3ne h
  intro v ⟨w, hAv⟩
  -- Step 1: decompose v mod 3
  have hAv3 : ∃ w₃ : V, A v = (3 : ℤ) • w₃ := by
    refine ⟨(27 : ℤ) • w, ?_⟩
    rw [hAv]
    module
  rcases hker3 v hAv3 with ⟨a₀, a₁, a₂, u₁, hv1⟩
  have hAu1 : A (a₀ • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u₁) =
      (3 : ℤ) • (a₀ • r₁ + (3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁) := by
    simp only [map_add, A.map_zsmul, hx₁, hx₂, hx₃]
    module
  have h1eq : a₀ • r₁ + (3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁ = (27 : ℤ) • w := by
    apply hcancel3
    rw [← hAu1, ← hv1, hAv]
    module
  have ha₀_dvd : (3 : ℤ) ∣ a₀ := by
    have hmem : a₀ • r₁ + (0 : ℤ) • r₂ + (0 : ℤ) • r₃ + A u₁ =
        (3 : ℤ) • ((9 : ℤ) • w - a₁ • r₂ - (3 : ℤ) • (a₂ • r₃)) := by
      calc
        a₀ • r₁ + (0 : ℤ) • r₂ + (0 : ℤ) • r₃ + A u₁
            = (a₀ • r₁ + (3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁) -
                ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃)) := by module
        _ = (27 : ℤ) • w - ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃)) := by rw [h1eq]
        _ = (3 : ℤ) • ((9 : ℤ) • w - a₁ • r₂ - (3 : ℤ) • (a₂ • r₃)) := by module
    exact (hobs_zero a₀ 0 0 u₁ ((9 : ℤ) • w - a₁ • r₂ - (3 : ℤ) • (a₂ • r₃)) hmem).1
  rcases ha₀_dvd with ⟨a₀', rfl⟩
  -- Step 2: fold 3*a₀' • x₁ into 3 • u₁', so v = a₁•x₂ + a₂•x₃ + 3•u₁'
  let u₁' := a₀' • x₁ + u₁
  have hv2 : v = a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u₁' := by
    rw [hv1]
    change (3 * a₀') • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u₁ =
      a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • (a₀' • x₁ + u₁)
    module
  have h2eq : (3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁' = (27 : ℤ) • w := by
    apply hcancel3
    calc
      (3 : ℤ) • ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁')
          = A (a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u₁') := by
            simp only [map_add, A.map_zsmul, hx₂, hx₃]
            module
      _ = A v := by rw [← hv2]
      _ = (81 : ℤ) • w := hAv
      _ = (3 : ℤ) • ((27 : ℤ) • w) := by module
  have hAu1'_3 : ∃ w' : V, A u₁' = (3 : ℤ) • w' := by
    refine ⟨(9 : ℤ) • w - a₁ • r₂ - (3 : ℤ) • (a₂ • r₃), ?_⟩
    calc
      A u₁' = ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁') -
          ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃)) := by module
      _ = (27 : ℤ) • w - ((3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃)) := by rw [h2eq]
      _ = (3 : ℤ) • ((9 : ℤ) • w - a₁ • r₂ - (3 : ℤ) • (a₂ • r₃)) := by module
  rcases hker3 u₁' hAu1'_3 with ⟨b₀, b₁, b₂, u₂, hu1'⟩
  have h2eq_div3 : a₁ • r₂ + b₀ • r₁ + (3 : ℤ) • (b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃) + A u₂ =
      (9 : ℤ) • w := by
    apply hcancel3
    have hAu1'_exp : A u₁' =
        (3 : ℤ) • (b₀ • r₁ + (3 : ℤ) • (b₁ • r₂) + (9 : ℤ) • (b₂ • r₃) + A u₂) := by
      rw [hu1']
      simp only [map_add, A.map_zsmul, hx₁, hx₂, hx₃]
      module
    calc
      (3 : ℤ) • (a₁ • r₂ + b₀ • r₁ + (3 : ℤ) • (b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃) + A u₂)
          = (3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) +
              (3 : ℤ) • (b₀ • r₁ + (3 : ℤ) • (b₁ • r₂) + (9 : ℤ) • (b₂ • r₃) + A u₂) := by module
      _ = (3 : ℤ) • (a₁ • r₂) + (9 : ℤ) • (a₂ • r₃) + A u₁' := by rw [hAu1'_exp]
      _ = (27 : ℤ) • w := h2eq
      _ = (3 : ℤ) • ((9 : ℤ) • w) := by module
  have ha₁_b₀ := hobs_zero b₀ a₁ 0 u₂ ((3 : ℤ) • w - (b₁ • r₂ + a₂ • r₃) - (3 : ℤ) • (b₂ • r₃)) (by
    calc
      b₀ • r₁ + a₁ • r₂ + (0 : ℤ) • r₃ + A u₂
          = (a₁ • r₂ + b₀ • r₁ + (3 : ℤ) • (b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃) + A u₂) -
              ((3 : ℤ) • (b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃)) := by module
      _ = (9 : ℤ) • w - ((3 : ℤ) • (b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃)) := by rw [h2eq_div3]
      _ = (3 : ℤ) • ((3 : ℤ) • w - (b₁ • r₂ + a₂ • r₃) - (3 : ℤ) • (b₂ • r₃)) := by module)
  rcases ha₁_b₀.1 with ⟨b₀', rfl⟩
  rcases ha₁_b₀.2.1 with ⟨a₁', rfl⟩
  -- Step 3: fold 3*b₀'•x₁ into u₂' := b₀'•x₁ + u₂ (keeping a₁'•r₂ explicit)
  let u₂' := b₀' • x₁ + u₂
  have h3eq : (3 : ℤ) • (a₁' • r₂ + b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃) + A u₂' =
      (9 : ℤ) • w := by
    have hAu2' : A u₂' = b₀' • ((3 : ℤ) • r₁) + A u₂ := by
      simp only [u₂', map_add, A.map_zsmul, hx₁]
    calc
      (3 : ℤ) • (a₁' • r₂ + b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃) + A u₂'
          = (3 : ℤ) • (a₁' • r₂ + b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃) +
              (b₀' • ((3 : ℤ) • r₁) + A u₂) := by rw [hAu2']
      _ = (3 * a₁') • r₂ + (3 * b₀') • r₁ + (3 : ℤ) • (b₁ • r₂ + a₂ • r₃) +
            (9 : ℤ) • (b₂ • r₃) + A u₂ := by module
      _ = (9 : ℤ) • w := h2eq_div3
  have hAu2'_3 : ∃ w'' : V, A u₂' = (3 : ℤ) • w'' := by
    refine ⟨(3 : ℤ) • w - (a₁' • r₂ + b₁ • r₂ + a₂ • r₃) - (3 : ℤ) • (b₂ • r₃), ?_⟩
    calc
      A u₂' = ((3 : ℤ) • (a₁' • r₂ + b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃) + A u₂') -
          ((3 : ℤ) • (a₁' • r₂ + b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃)) := by module
      _ = (9 : ℤ) • w - ((3 : ℤ) • (a₁' • r₂ + b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃)) := by
            rw [h3eq]
      _ = (3 : ℤ) • ((3 : ℤ) • w - (a₁' • r₂ + b₁ • r₂ + a₂ • r₃) - (3 : ℤ) • (b₂ • r₃)) := by
            module
  rcases hker3 u₂' hAu2'_3 with ⟨c₀, c₁, c₂, u₃, hu2'⟩
  have h3eq_div3 : c₀ • r₁ + (a₁' + b₁) • r₂ + a₂ • r₃ + (3 : ℤ) • (c₁ • r₂ + b₂ • r₃) +
      (9 : ℤ) • (c₂ • r₃) + A u₃ = (3 : ℤ) • w := by
    apply hcancel3
    have hAu2'_exp : A u₂' =
        (3 : ℤ) • (c₀ • r₁ + (3 : ℤ) • (c₁ • r₂) + (9 : ℤ) • (c₂ • r₃) + A u₃) := by
      rw [hu2']
      simp only [map_add, A.map_zsmul, hx₁, hx₂, hx₃]
      module
    calc
      (3 : ℤ) • (c₀ • r₁ + (a₁' + b₁) • r₂ + a₂ • r₃ + (3 : ℤ) • (c₁ • r₂ + b₂ • r₃) +
            (9 : ℤ) • (c₂ • r₃) + A u₃)
          = (3 : ℤ) • (a₁' • r₂ + b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃) +
              (3 : ℤ) • (c₀ • r₁ + (3 : ℤ) • (c₁ • r₂) + (9 : ℤ) • (c₂ • r₃) + A u₃) := by module
      _ = (3 : ℤ) • (a₁' • r₂ + b₁ • r₂ + a₂ • r₃) + (9 : ℤ) • (b₂ • r₃) + A u₂' := by
            rw [hAu2'_exp]
      _ = (9 : ℤ) • w := h3eq
      _ = (3 : ℤ) • ((3 : ℤ) • w) := by module
  have ha₂_dvd := (hobs_zero c₀ (a₁' + b₁) a₂ u₃ (w - (c₁ • r₂ + b₂ • r₃) - (3 : ℤ) • (c₂ • r₃)) (by
    calc
      c₀ • r₁ + (a₁' + b₁) • r₂ + a₂ • r₃ + A u₃
          = (c₀ • r₁ + (a₁' + b₁) • r₂ + a₂ • r₃ + (3 : ℤ) • (c₁ • r₂ + b₂ • r₃) +
                (9 : ℤ) • (c₂ • r₃) + A u₃) -
              ((3 : ℤ) • (c₁ • r₂ + b₂ • r₃) + (9 : ℤ) • (c₂ • r₃)) := by module
      _ = (3 : ℤ) • w - ((3 : ℤ) • (c₁ • r₂ + b₂ • r₃) + (9 : ℤ) • (c₂ • r₃)) := by rw [h3eq_div3]
      _ = (3 : ℤ) • (w - (c₁ • r₂ + b₂ • r₃) - (3 : ℤ) • (c₂ • r₃)) := by module)).2.2
  rcases ha₂_dvd with ⟨a₂', rfl⟩
  refine ⟨a₁' • x₂ + a₂' • x₃ + u₁', ?_⟩
  rw [hv2]
  module

end FiniteMod3Obstruction

end Paper18
