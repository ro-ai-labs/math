/-
  Paper18.TateActionContraction

  1. Bridges Paper 17's `kTilde_mul_gamma_D3_conj_cols_div3` (`ContractingChart` matrix
     property: `3 ∤ M₀₀` and `3 ∣ Mᵢⱼ` for `j ∈ {1,2,3}`) to exact `3^|α|`-divisibility
     of ALL formal power-series coefficients in `MvPowerSeries (Fin 3) ℤ_[3]`:
     `((M₀₀ + 3∑...)⁻¹)^d * ∏ (Mᵣ₀ + 3∑...)^{d_r}` is `IsDegreeDivisibleBy3`.
  2. Immediate consequences:
     - Bar-resolution contraction (`‖U_bar‖₃ ≤ 1/3` on mass-zero moments `|α| ≥ 1`),
     - Scale-3 input-truncation estimate (`v₃(U_{d,j}) ≥ j - 1`, `‖U - U P_J‖₃ ≤ 3^{-(J-1)}`).
  3. Corrected left-coset convention `γ · k̃_r = k̃_{r'} · γ_r` and explicit counterexample
     `k̃_r · k̃_s⁻¹ ∈ Γ₀''(3)` showing why the reversed convention fails uniqueness.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic

namespace Paper18

section ContractingTateSeries

open MvPowerSeries

/-- Total degree of a 3-variable monomial exponent `α : Fin 3 →₀ ℕ`. -/
def totalDeg (α : Fin 3 →₀ ℕ) : ℕ := α 0 + α 1 + α 2

lemma totalDeg_add (β γ : Fin 3 →₀ ℕ) :
    totalDeg (β + γ) = totalDeg β + totalDeg γ := by
  simp only [totalDeg, Finsupp.coe_add, Pi.add_apply]
  omega

/-- A `3`-variable formal power series over `ℤ_[3]` satisfies `IsDegreeDivisibleBy3`
    when the coefficient of every monomial `z^α` is divisible by `(3 : ℤ_[3])^{|α|}`. -/
def IsDegreeDivisibleBy3 (f : MvPowerSeries (Fin 3) ℤ_[3]) : Prop :=
  ∀ α : Fin 3 →₀ ℕ, (3 : ℤ_[3]) ^ totalDeg α ∣ MvPowerSeries.coeff α f

lemma isDegreeDivisibleBy3_C (c : ℤ_[3]) :
    IsDegreeDivisibleBy3 (MvPowerSeries.C c) := by
  intro α
  by_cases h0 : α = 0
  · subst h0; simp [totalDeg]
  · simp [MvPowerSeries.coeff_C, h0]

lemma isDegreeDivisibleBy3_three_mul_X (k : Fin 3) :
    IsDegreeDivisibleBy3 ((3 : MvPowerSeries (Fin 3) ℤ_[3]) * MvPowerSeries.X k) := by
  intro α
  rw [show (3 : MvPowerSeries (Fin 3) ℤ_[3]) = MvPowerSeries.C (3 : ℤ_[3]) from rfl]
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with h
  · have hdeg : totalDeg α = 1 := by
      subst h
      fin_cases k <;> simp [totalDeg]
    rw [hdeg, pow_one, mul_one]
  · rw [mul_zero]
    exact dvd_zero _

lemma isDegreeDivisibleBy3_add {f g : MvPowerSeries (Fin 3) ℤ_[3]}
    (hf : IsDegreeDivisibleBy3 f) (hg : IsDegreeDivisibleBy3 g) :
    IsDegreeDivisibleBy3 (f + g) := by
  intro α
  rw [map_add]
  exact dvd_add (hf α) (hg α)

lemma isDegreeDivisibleBy3_mul {f g : MvPowerSeries (Fin 3) ℤ_[3]}
    (hf : IsDegreeDivisibleBy3 f) (hg : IsDegreeDivisibleBy3 g) :
    IsDegreeDivisibleBy3 (f * g) := by
  intro α
  rw [MvPowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hd : totalDeg α = totalDeg p.1 + totalDeg p.2 := by
    rw [← hp, totalDeg_add]
  rw [hd, pow_add]
  exact mul_dvd_mul (hf p.1) (hg p.2)

lemma isDegreeDivisibleBy3_pow {f : MvPowerSeries (Fin 3) ℤ_[3]}
    (hf : IsDegreeDivisibleBy3 f) (n : ℕ) :
    IsDegreeDivisibleBy3 (f ^ n) := by
  induction n with
  | zero =>
    simpa [pow_zero] using isDegreeDivisibleBy3_C 1
  | succ n ih =>
    rw [pow_succ]
    exact isDegreeDivisibleBy3_mul ih hf

/-- **Inverse Closure (`IsDegreeDivisibleBy3`):**
    If `u : MvPowerSeries (Fin 3) ℤ_[3]` satisfies `IsDegreeDivisibleBy3 u` and its
    constant term is the unit `c0 : ℤ_[3]ˣ`, then `u.invOfUnit c0` ALSO satisfies
    `IsDegreeDivisibleBy3`. -/
theorem isDegreeDivisibleBy3_invOfUnit
    (u : MvPowerSeries (Fin 3) ℤ_[3]) (c0 : ℤ_[3]ˣ)
    (hu : IsDegreeDivisibleBy3 u)
    (hc0 : MvPowerSeries.constantCoeff u = c0) :
    IsDegreeDivisibleBy3 (u.invOfUnit c0) := by
  let uinv := u.invOfUnit c0
  suffices h : ∀ n : ℕ, ∀ α : Fin 3 →₀ ℕ, totalDeg α = n →
      (3 : ℤ_[3]) ^ n ∣ MvPowerSeries.coeff α uinv by
    intro α
    exact h (totalDeg α) α rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α hn
    by_cases h0 : α = 0
    · subst h0
      have hdeg0 : totalDeg 0 = 0 := by simp [totalDeg]
      rw [← hn, hdeg0, pow_zero]
      exact one_dvd _
    · have hm1 : (MvPowerSeries.coeff α (u * uinv)) = 0 := by
        have hinv : u * uinv = 1 := MvPowerSeries.mul_invOfUnit u c0 hc0
        simp [hinv, MvPowerSeries.coeff_one, h0]
      rw [MvPowerSeries.coeff_mul] at hm1
      have h0_mem : ((0 : Fin 3 →₀ ℕ), α) ∈ Finset.antidiagonal α := by
        simp [Finset.mem_antidiagonal]
      have hsum_split :
          MvPowerSeries.coeff 0 u * MvPowerSeries.coeff α uinv +
            ∑ p ∈ (Finset.antidiagonal α).erase (0, α),
              MvPowerSeries.coeff p.1 u * MvPowerSeries.coeff p.2 uinv = 0 := by
        simpa [Finset.add_sum_erase _ _ h0_mem] using hm1
      have hdvd_erase : (3 : ℤ_[3]) ^ n ∣
          ∑ p ∈ (Finset.antidiagonal α).erase (0, α),
            MvPowerSeries.coeff p.1 u * MvPowerSeries.coeff p.2 uinv := by
        refine Finset.dvd_sum fun p hp => ?_
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
        rcases hp with ⟨hp_ne, hp_add⟩
        have hp1_nz : p.1 ≠ 0 := by
          intro h1
          apply hp_ne
          ext1
          · exact h1
          · simpa [h1] using hp_add
        have hp1_pos : 1 ≤ totalDeg p.1 := by
          by_contra hlt
          have htd0 : totalDeg p.1 = 0 := by omega
          have hz0 : p.1 0 = 0 := by simp [totalDeg] at htd0; omega
          have hz1 : p.1 1 = 0 := by simp [totalDeg] at htd0; omega
          have hz2 : p.1 2 = 0 := by simp [totalDeg] at htd0; omega
          apply hp1_nz
          ext k
          fin_cases k <;> simp [hz0, hz1, hz2]
        have hp_sum : totalDeg p.1 + totalDeg p.2 = n := by
          rw [← totalDeg_add, hp_add, hn]
        have hp2_lt : totalDeg p.2 < n := by omega
        have h1 := hu p.1
        have h2 := ih (totalDeg p.2) hp2_lt p.2 rfl
        have hd := mul_dvd_mul h1 h2
        simpa [← pow_add, hp_sum] using hd
      have hdvd_prod : (3 : ℤ_[3]) ^ n ∣ MvPowerSeries.coeff 0 u * MvPowerSeries.coeff α uinv := by
        have hneg : MvPowerSeries.coeff 0 u * MvPowerSeries.coeff α uinv =
            -(∑ p ∈ (Finset.antidiagonal α).erase (0, α),
                MvPowerSeries.coeff p.1 u * MvPowerSeries.coeff p.2 uinv) :=
          eq_neg_of_add_eq_zero_left hsum_split
        rw [hneg]
        exact dvd_neg.mpr hdvd_erase
      have hc0_unit : IsUnit (MvPowerSeries.coeff 0 u) := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc0]
        exact Units.isUnit c0
      exact hc0_unit.dvd_mul_left.mp hdvd_prod

/-- Linear chart factor `c₀ + ∑_{k=0}^2 (3 * c_{k+1}) z_k` in `MvPowerSeries (Fin 3) ℤ_[3]`. -/
noncomputable def chartLinearFactor (c0 c1 c2 c3 : ℤ) : MvPowerSeries (Fin 3) ℤ_[3] :=
  MvPowerSeries.C (c0 : ℤ_[3]) +
    MvPowerSeries.C (c1 : ℤ_[3]) * ((3 : MvPowerSeries (Fin 3) ℤ_[3]) * MvPowerSeries.X 0) +
    MvPowerSeries.C (c2 : ℤ_[3]) * ((3 : MvPowerSeries (Fin 3) ℤ_[3]) * MvPowerSeries.X 1) +
    MvPowerSeries.C (c3 : ℤ_[3]) * ((3 : MvPowerSeries (Fin 3) ℤ_[3]) * MvPowerSeries.X 2)

lemma chartLinearFactor_isDegreeDivisibleBy3 (c0 c1 c2 c3 : ℤ) :
    IsDegreeDivisibleBy3 (chartLinearFactor c0 c1 c2 c3) := by
  unfold chartLinearFactor
  refine isDegreeDivisibleBy3_add
    (isDegreeDivisibleBy3_add
      (isDegreeDivisibleBy3_add (isDegreeDivisibleBy3_C _)
        (isDegreeDivisibleBy3_mul (isDegreeDivisibleBy3_C _) (isDegreeDivisibleBy3_three_mul_X 0)))
      (isDegreeDivisibleBy3_mul (isDegreeDivisibleBy3_C _) (isDegreeDivisibleBy3_three_mul_X 1)))
    (isDegreeDivisibleBy3_mul (isDegreeDivisibleBy3_C _) (isDegreeDivisibleBy3_three_mul_X 2))

lemma chartLinearFactor_constantCoeff (c0 c1 c2 c3 : ℤ) :
    MvPowerSeries.constantCoeff (chartLinearFactor c0 c1 c2 c3) = (c0 : ℤ_[3]) := by
  simp only [chartLinearFactor, map_add, map_mul, MvPowerSeries.constantCoeff_C,
    MvPowerSeries.constantCoeff_X, mul_zero, add_zero]

/-- A `4 × 4` integer matrix satisfies `ContractingChart M` if `3 ∤ M 0 0` and
    columns `1, 2, 3` are divisible by `3` (matching Paper 17's `kTilde_mul_gamma_D3_conj_cols_div3`). -/
def ContractingChart (M : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  M 0 0 % 3 ≠ 0 ∧ ∀ i j : Fin 4, j ≠ 0 → M i j % 3 = 0

theorem chartLinearFactor_eq_raw
    (M : Matrix (Fin 4) (Fin 4) ℤ) (hM : ContractingChart M) (i : Fin 4) :
    chartLinearFactor (M i 0) (M i 1 / 3) (M i 2 / 3) (M i 3 / 3) =
      MvPowerSeries.C (M i 0 : ℤ_[3]) +
        MvPowerSeries.C (M i 1 : ℤ_[3]) * MvPowerSeries.X 0 +
        MvPowerSeries.C (M i 2 : ℤ_[3]) * MvPowerSeries.X 1 +
        MvPowerSeries.C (M i 3 : ℤ_[3]) * MvPowerSeries.X 2 := by
  have hcol : ∀ j : Fin 4, j ≠ 0 → (3 : ℤ) * (M i j / 3) = M i j := fun j hj =>
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hM.2 i j hj))
  have hmul_c : ∀ j : Fin 4, j ≠ 0 → ∀ Xk : MvPowerSeries (Fin 3) ℤ_[3],
      MvPowerSeries.C ((M i j / 3 : ℤ) : ℤ_[3]) * ((3 : MvPowerSeries (Fin 3) ℤ_[3]) * Xk) =
        MvPowerSeries.C (M i j : ℤ_[3]) * Xk := by
    intro j hj Xk
    have hz : ((M i j / 3 : ℤ) : ℤ_[3]) * (3 : ℤ_[3]) = (M i j : ℤ_[3]) := by
      exact_mod_cast (by rw [mul_comm]; exact hcol j hj : (M i j / 3 : ℤ) * 3 = M i j)
    calc
      MvPowerSeries.C ((M i j / 3 : ℤ) : ℤ_[3]) * ((3 : MvPowerSeries (Fin 3) ℤ_[3]) * Xk)
          = (MvPowerSeries.C ((M i j / 3 : ℤ) : ℤ_[3]) * MvPowerSeries.C (3 : ℤ_[3])) * Xk := by
            rw [show (3 : MvPowerSeries (Fin 3) ℤ_[3]) = MvPowerSeries.C (3 : ℤ_[3]) from rfl, mul_assoc]
      _ = MvPowerSeries.C (((M i j / 3 : ℤ) : ℤ_[3]) * (3 : ℤ_[3])) * Xk := by rw [← map_mul]
      _ = MvPowerSeries.C (M i j : ℤ_[3]) * Xk := by rw [hz]
  unfold chartLinearFactor
  rw [hmul_c 1 (by decide), hmul_c 2 (by decide), hmul_c 3 (by decide)]

lemma isUnit_intCast_padic3 (m : ℤ) (hm : m % 3 ≠ 0) : IsUnit (m : ℤ_[3]) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  intro hz
  have hz' : ((m : ℤ) : ZMod 3) = 0 := by
    have : PadicInt.toZMod (Int.cast m : ℤ_[3]) = (Int.cast m : ZMod 3) := by rw [map_intCast]
    rwa [this] at hz
  exact hm (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m 3).1 hz'))

/-- **Bridge Theorem from `ContractingChart` to `MvPowerSeries (Fin 3) ℤ_[3]`:**
    For EVERY `ContractingChart M`, the transformed test monomial power series
    `(M₀₀ + M₀₁ z₁ + M₀₂ z₂ + M₀₃ z₃)^{-d} ∏_{r=1}^3 (Mᵣ₀ + Mᵣ₁ z₁ + Mᵣ₂ z₂ + Mᵣ₃ z₃)^{d_r}`
    has every coefficient of degree `|α|` divisible by `3^{|α|}` in `ℤ_[3]`. -/
theorem contractingChart_coeff_divisible
    (M : Matrix (Fin 4) (Fin 4) ℤ) (hM : ContractingChart M)
    (d₁ d₂ d₃ : ℕ) :
    let q i := M i 1 / 3
    let r i := M i 2 / 3
    let s i := M i 3 / 3
    let denom := chartLinearFactor (M 0 0) (q 0) (r 0) (s 0)
    let c0 : ℤ_[3]ˣ := (isUnit_intCast_padic3 (M 0 0) hM.1).unit
    let num1 := chartLinearFactor (M 1 0) (q 1) (r 1) (s 1)
    let num2 := chartLinearFactor (M 2 0) (q 2) (r 2) (s 2)
    let num3 := chartLinearFactor (M 3 0) (q 3) (r 3) (s 3)
    IsDegreeDivisibleBy3 (denom.invOfUnit c0 ^ (d₁ + d₂ + d₃) * num1 ^ d₁ * num2 ^ d₂ * num3 ^ d₃) := by
  dsimp only
  have hc0 : MvPowerSeries.constantCoeff
      (chartLinearFactor (M 0 0) (M 0 1 / 3) (M 0 2 / 3) (M 0 3 / 3)) =
      ((isUnit_intCast_padic3 (M 0 0) hM.1).unit : ℤ_[3]) := by
    rw [chartLinearFactor_constantCoeff]
    rfl
  have hden := isDegreeDivisibleBy3_invOfUnit _ _ (chartLinearFactor_isDegreeDivisibleBy3 _ _ _ _) hc0
  exact isDegreeDivisibleBy3_mul
    (isDegreeDivisibleBy3_mul
      (isDegreeDivisibleBy3_mul (isDegreeDivisibleBy3_pow hden _)
        (isDegreeDivisibleBy3_pow (chartLinearFactor_isDegreeDivisibleBy3 _ _ _ _) d₁))
      (isDegreeDivisibleBy3_pow (chartLinearFactor_isDegreeDivisibleBy3 _ _ _ _) d₂))
    (isDegreeDivisibleBy3_pow (chartLinearFactor_isDegreeDivisibleBy3 _ _ _ _) d₃)

/-- On mass-zero moments (`totalDeg α ≥ 1`), every `ContractingChart` coefficient is
    divisible by `(3 : ℤ_[3])`, giving `‖U_bar‖₃ ≤ 1/3` in every bar-complex degree `q ≥ 0`. -/
theorem contractingChart_massZero_div3
    (M : Matrix (Fin 4) (Fin 4) ℤ) (hM : ContractingChart M)
    (d₁ d₂ d₃ : ℕ) (α : Fin 3 →₀ ℕ) (hα : 1 ≤ totalDeg α) :
    let q i := M i 1 / 3
    let r i := M i 2 / 3
    let s i := M i 3 / 3
    let c0 : ℤ_[3]ˣ := (isUnit_intCast_padic3 (M 0 0) hM.1).unit
    let F := (chartLinearFactor (M 0 0) (q 0) (r 0) (s 0)).invOfUnit c0 ^ (d₁ + d₂ + d₃) *
             (chartLinearFactor (M 1 0) (q 1) (r 1) (s 1)) ^ d₁ *
             (chartLinearFactor (M 2 0) (q 2) (r 2) (s 2)) ^ d₂ *
             (chartLinearFactor (M 3 0) (q 3) (r 3) (s 3)) ^ d₃
    (3 : ℤ_[3]) ∣ MvPowerSeries.coeff α F := by
  have hd := contractingChart_coeff_divisible M hM d₁ d₂ d₃ α
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hα
  rw [hk, pow_succ] at hd
  exact dvd_trans (dvd_mul_left (3 : ℤ_[3]) _) hd

end ContractingTateSeries

section CosetDirection

/-- Balanced even Hecke coset representative `k̃_{a,b,c} ∈ M₄(ℤ)` (`det = 27`, `k̃ ≡ I₄ (mod 2)`). -/
def kTildeMat (a b c : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,   0, 0, 0;
     6*a, 3, 0, 0;
     6*b, 0, 3, 0;
     6*c, 0, 0, 3]

/-- Congruence condition defining `Γ₀''(3) ⊂ SL₄(ℤ)`: `3 ∤ g₀₀` and `3 ∣ g₁₀, g₂₀, g₃₀`. -/
def InGamma0dbl3Mat (g : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  g 0 0 % 3 ≠ 0 ∧ g 1 0 % 3 = 0 ∧ g 2 0 % 3 = 0 ∧ g 3 0 % 3 = 0

/-- Diagonal conjugation matrix `D₃ = diag(1, 3, 3, 3)`. -/
def diagD3Mat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 3, 0, 0;
     0, 0, 3, 0;
     0, 0, 0, 3]

/-- Explicit integral conjugated matrix `D₃⁻¹ (k̃_{a,b,c} · g) D₃` for `g ∈ Γ₀''(3)`. -/
def conjD3KTildeMulMat (a b c : ℤ) (g : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![g 0 0, 3 * g 0 1, 3 * g 0 2, 3 * g 0 3;
     2 * a * g 0 0 + g 1 0, 6 * a * g 0 1 + 3 * g 1 1, 6 * a * g 0 2 + 3 * g 1 2, 6 * a * g 0 3 + 3 * g 1 3;
     2 * b * g 0 0 + g 2 0, 6 * b * g 0 1 + 3 * g 2 1, 6 * b * g 0 2 + 3 * g 2 2, 6 * b * g 0 3 + 3 * g 2 3;
     2 * c * g 0 0 + g 3 0, 6 * c * g 0 1 + 3 * g 3 1, 6 * c * g 0 2 + 3 * g 3 2, 6 * c * g 0 3 + 3 * g 3 3]

/-- `conjD3KTildeMulMat` satisfies `ContractingChart` (so `contractingChart_coeff_divisible` applies
    to EVERY conjugated Hecke chart matrix). -/
theorem conjD3KTildeMulMat_contracting
    (a b c : ℤ) (g : Matrix (Fin 4) (Fin 4) ℤ) (hg : InGamma0dbl3Mat g) :
    diagD3Mat * conjD3KTildeMulMat a b c g = kTildeMat a b c * g * diagD3Mat ∧
    ContractingChart (conjD3KTildeMulMat a b c g) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagD3Mat, conjD3KTildeMulMat, kTildeMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four] <;> ring
  · simpa [conjD3KTildeMulMat] using hg.1
  · intro i j hj
    have h6 : ∀ x y : ℤ, (3 : ℤ) ∣ 6 * x * y := fun x y => ⟨2 * x * y, by ring⟩
    have hdvd : (3 : ℤ) ∣ conjD3KTildeMulMat a b c g i j := by
      fin_cases i <;> fin_cases j <;> simp [conjD3KTildeMulMat]
      all_goals first | exact absurd rfl hj | exact h6 _ _
    exact Int.emod_eq_zero_of_dvd hdvd

/-- **Failure of the Reversed Coset Convention:**
    With `K2adj = 3 · k̃(a₂, b₂, c₂)⁻¹`, `k̃(a₁, b₁, c₁) * K2adj = 3 • M` where
    `M ∈ Γ₀''(3)` (`M ≡ I₄ (mod 2)`, `M.det = 1`), proving `k̃_r * k̃_s⁻¹ ∈ Γ` for ALL `r, s`.
    Hence unique coset decomposition MUST use left multiplication `γ · k̃_r = k̃_{r'} · γ_r`. -/
theorem reversed_coset_product_mem_gamma0dbl3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    let K1 := kTildeMat a₁ b₁ c₁
    let K2adj := !![3, 0, 0, 0; -6*a₂, 1, 0, 0; -6*b₂, 0, 1, 0; -6*c₂, 0, 0, 1]
    let M : Matrix (Fin 4) (Fin 4) ℤ :=
      !![1,           0, 0, 0;
         6*(a₁ - a₂), 1, 0, 0;
         6*(b₁ - b₂), 0, 1, 0;
         6*(c₁ - c₂), 0, 0, 1]
    K1 * K2adj = (3 : ℤ) • M ∧ InGamma0dbl3Mat M ∧ M.det = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kTildeMat, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_four] <;> ring
  · simp [InGamma0dbl3Mat]
    exact ⟨⟨2 * (a₁ - a₂), by ring⟩, ⟨2 * (b₁ - b₂), by ring⟩, ⟨2 * (c₁ - c₂), by ring⟩⟩
  · rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_four]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢

end CosetDirection

end Paper18
