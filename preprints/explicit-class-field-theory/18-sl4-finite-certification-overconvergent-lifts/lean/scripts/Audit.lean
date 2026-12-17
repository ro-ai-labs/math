import Lean
import Paper18

open Lean

/-- Strict axiom, inventory, public-definition pinning, and 100% typed signature-stability
    audit across all declarations in `Paper18`.
    Run via `scripts/run_audit.sh` (which executes both `lake build` and
    `lake env lean scripts/Audit.lean` under `set -euo pipefail`, and prints the definitive
    `AUDIT PASS` banner ONLY after both Lean processes exit with status 0). -/
def expectedTheorems : List Name := [
  -- NonArchimedeanSchur (9)
  `Paper18.neumann_isUnit_of_norm_lt_one,
  `Paper18.schur_stage1_elimination,
  `Paper18.schur_stage1_unimodular,
  `Paper18.schur_stage2_elimination,
  `Paper18.padicInt_unit_of_equiv_one_mod3,
  `Paper18.smith_perturbation_stability,
  `Paper18.inverse_valuation_of_smith_diag,
  `Paper18.mod3_obstruction_implies_ker9,
  `Paper18.finite_mod3_lifting_obstruction,
  -- FredholmControlAndClosedness (4)
  `Paper18.fredholm_finite_rank_perturbation_bijective,
  `Paper18.invariant_subspace_bijective_of_perturbation,
  `Paper18.ordinary_control_fixed_isomorphism,
  `Paper18.automatic_closedness_and_equivariance,
  -- TateActionContraction (15)
  `Paper18.totalDeg_add,
  `Paper18.isDegreeDivisibleBy3_C,
  `Paper18.isDegreeDivisibleBy3_three_mul_X,
  `Paper18.isDegreeDivisibleBy3_add,
  `Paper18.isDegreeDivisibleBy3_mul,
  `Paper18.isDegreeDivisibleBy3_pow,
  `Paper18.isDegreeDivisibleBy3_invOfUnit,
  `Paper18.chartLinearFactor_isDegreeDivisibleBy3,
  `Paper18.chartLinearFactor_constantCoeff,
  `Paper18.chartLinearFactor_eq_raw,
  `Paper18.isUnit_intCast_padic3,
  `Paper18.contractingChart_coeff_divisible,
  `Paper18.contractingChart_massZero_div3,
  `Paper18.conjD3KTildeMulMat_contracting,
  `Paper18.reversed_coset_product_mem_gamma0dbl3,
  -- BoundaryImprovementAndTail (7)
  `Paper18.boundary_primitivity_step,
  `Paper18.boundary_improvement_abstract,
  `Paper18.log_coeff_val_ge_one,
  `Paper18.log_coeff_val_at_one,
  `Paper18.log_tail_val_ge_eleven,
  `Paper18.log_tail_val_at_twelve,
  `Paper18.m12_normalized_precision_nine,
  -- FiniteCertificates (16)
  `Paper18.coordsMat_det_ne_zero,
  `Paper18.obstructionZsMat_det_eq_one,
  `Paper18.obstructionZsMat_det_ne_zero,
  `Paper18.boundaryJMat_middle_col_div3,
  `Paper18.boundaryJMat_reduced_det_eq_two,
  `Paper18.boundaryJMat_reduced_det_ne_zero,
  `Paper18.boundaryJMat_implies_improvement,
  `Paper18.boundaryJMat_of_obstruction_implies_improvement,
  `Paper18.obstructionZsMat_implies_lifting_bound,
  `Paper18.schurExps_le_three,
  `Paper18.schur_unimodular_mod3,
  `Paper18.schur_smith_eq_mod729,
  `Paper18.schurUTrPadic_isUnit,
  `Paper18.schurVTrPadic_isUnit,
  `Paper18.schur_certified_perturbation_stability,
  `Paper18.schur_certified_inverse_bound
]

def expectedPublicDefs : List Name := [
  `Paper18.Block2x2.mul,
  `Paper18.totalDeg,
  `Paper18.IsDegreeDivisibleBy3,
  `Paper18.chartLinearFactor,
  `Paper18.ContractingChart,
  `Paper18.kTildeMat,
  `Paper18.InGamma0dbl3Mat,
  `Paper18.diagD3Mat,
  `Paper18.conjD3KTildeMulMat,
  `Paper18.middleColDiv3Mod3,
  `Paper18.coordsIntMat,
  `Paper18.coordsMat,
  `Paper18.obstructionZsMat,
  `Paper18.boundaryJMat,
  `Paper18.schurSFullInt,
  `Paper18.schurUTrInt,
  `Paper18.schurVTrInt,
  `Paper18.schurUTrInvMod3Int,
  `Paper18.schurVTrInvMod3Int,
  `Paper18.schurExps
]

def allowedAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

section SignatureStability

open Matrix MvPowerSeries

-- === Public Mathematical Definition Pinning (20/20) ===
example {R : Type*} [Ring R] (X Y : Paper18.Block2x2 R) :
    Paper18.Block2x2.mul X Y =
      ⟨X.a11 * Y.a11 + X.a12 * Y.a21, X.a11 * Y.a12 + X.a12 * Y.a22,
       X.a21 * Y.a11 + X.a22 * Y.a21, X.a21 * Y.a12 + X.a22 * Y.a22⟩ := rfl

example (α : Fin 3 →₀ ℕ) : Paper18.totalDeg α = α 0 + α 1 + α 2 := rfl

example (f : MvPowerSeries (Fin 3) ℤ_[3]) :
    Paper18.IsDegreeDivisibleBy3 f =
      (∀ α : Fin 3 →₀ ℕ, (3 : ℤ_[3]) ^ Paper18.totalDeg α ∣ MvPowerSeries.coeff α f) := rfl

example (c0 c1 c2 c3 : ℤ) :
    Paper18.chartLinearFactor c0 c1 c2 c3 =
      MvPowerSeries.C (c0 : ℤ_[3]) +
        MvPowerSeries.C (c1 : ℤ_[3]) * ((3 : MvPowerSeries (Fin 3) ℤ_[3]) * MvPowerSeries.X 0) +
        MvPowerSeries.C (c2 : ℤ_[3]) * ((3 : MvPowerSeries (Fin 3) ℤ_[3]) * MvPowerSeries.X 1) +
        MvPowerSeries.C (c3 : ℤ_[3]) * ((3 : MvPowerSeries (Fin 3) ℤ_[3]) * MvPowerSeries.X 2) := rfl

example (M : Matrix (Fin 4) (Fin 4) ℤ) :
    Paper18.ContractingChart M =
      (M 0 0 % 3 ≠ 0 ∧ ∀ i j : Fin 4, j ≠ 0 → M i j % 3 = 0) := rfl

example (a b c : ℤ) :
    Paper18.kTildeMat a b c =
      !![1, 0, 0, 0; 6 * a, 3, 0, 0; 6 * b, 0, 3, 0; 6 * c, 0, 0, 3] := rfl

example (g : Matrix (Fin 4) (Fin 4) ℤ) :
    Paper18.InGamma0dbl3Mat g =
      (g 0 0 % 3 ≠ 0 ∧ g 1 0 % 3 = 0 ∧ g 2 0 % 3 = 0 ∧ g 3 0 % 3 = 0) := rfl

example :
    Paper18.diagD3Mat = !![1, 0, 0, 0; 0, 3, 0, 0; 0, 0, 3, 0; 0, 0, 0, 3] := rfl

example (a b c : ℤ) (g : Matrix (Fin 4) (Fin 4) ℤ) :
    Paper18.conjD3KTildeMulMat a b c g =
      !![g 0 0, 3 * g 0 1, 3 * g 0 2, 3 * g 0 3;
         2 * a * g 0 0 + g 1 0, 6 * a * g 0 1 + 3 * g 1 1, 6 * a * g 0 2 + 3 * g 1 2, 6 * a * g 0 3 + 3 * g 1 3;
         2 * b * g 0 0 + g 2 0, 6 * b * g 0 1 + 3 * g 2 1, 6 * b * g 0 2 + 3 * g 2 2, 6 * b * g 0 3 + 3 * g 2 3;
         2 * c * g 0 0 + g 3 0, 6 * c * g 0 1 + 3 * g 3 1, 6 * c * g 0 2 + 3 * g 3 2, 6 * c * g 0 3 + 3 * g 3 3] := rfl

example (M : Matrix (Fin 3) (Fin 3) ℤ) :
    Paper18.middleColDiv3Mod3 M =
      Matrix.of (fun i j => if j = 1 then ((M i 1 / 3 : ℤ) : ZMod 3) else ((M i j : ℤ) : ZMod 3)) := rfl

example : Paper18.coordsIntMat = !![1, 7, 7; 0, 5, 0; 0, 5, 5] := rfl
example : Paper18.coordsMat = Paper18.coordsIntMat.map Int.cast := rfl
example : Paper18.obstructionZsMat = !![0, 0, 2; 0, 1, 0; 1, 0, 0] := rfl
example : Paper18.boundaryJMat = !![1, 3, 1; 0, 3, 1; 5, 6, 7] := rfl
example : Paper18.schurSFullInt =
  !![159, 231, 663, 201, 450, 417, 186, 660, 243,  12;
     423, 136, 508, 524, 159, 696, 609, 612, 234, 108;
     675, 324, 482, 713, 118, 633, 219, 162, 303, 471;
     486,   9, 369, 410, 138,  28, 366, 300, 564,  51;
       0, 306, 702, 180, 176, 115, 502, 276,  63,  96;
     387,  99, 243, 297, 108,  19, 408,  58,  27,  75;
     648, 648, 657,   0, 675, 675, 569, 335, 198, 358;
     603, 531,  36, 162, 162, 594, 513, 425, 508, 720;
     693, 333, 495, 720, 513, 243, 675, 648, 342, 612;
     135, 234, 171, 369, 189,  81,  27, 162, 702, 711] := rfl

example : Paper18.schurUTrInt =
  !![  0,   1,   0,   0,   0,   0,   0,   0,   0,   0;
       0, 405,   1,   0,   0,   0,   0,   0,   0,   0;
       0, 477, 711,   1,   0,   0,   0,   0,   0,   0;
       0,  99, 639,  90,   1,   0,   0,   0,   0,   0;
       0, 225, 549, 198, 387,   1,   0,   0,   0,   0;
       0, 324, 144, 639, 684, 432,   1,   0,   0,   0;
       0, 117, 450, 405, 612, 306, 126,   1,   0,   0;
       1,  12, 414, 189, 531, 312, 150, 138,   0,   0;
     528, 414, 432, 486, 702, 225, 630, 450,   1,   0;
     279, 252, 234, 315, 396, 126, 666, 486, 705,   1] := rfl

example : Paper18.schurVTrInt =
  !![  0,   0,   0,   0,   0,   0,   0, 494,  91, 496;
     595, 640, 307, 565,  88, 547, 294, 540, 648,  98;
       0, 506, 253, 476, 558, 344, 634, 360, 338, 153;
       0,   0, 443, 681, 451,  93,  19, 504, 653, 464;
       0,   0,   0, 254, 517, 446, 143, 459, 523, 416;
       0,   0,   0,   0, 181, 561,   4, 288,  32,  44;
       0,   0,   0,   0,   0, 167, 319, 630,  59, 678;
       0,   0,   0,   0,   0,   0, 329, 666, 139, 598;
       0,   0,   0,   0,   0,   0,   0,   0, 610, 223;
       0,   0,   0,   0,   0,   0,   0,   0,   0, 547] := rfl

example : Paper18.schurUTrInvMod3Int =
  !![0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := rfl

example : Paper18.schurVTrInvMod3Int =
  !![0, 1, 1, 2, 0, 0, 0, 0, 0, 0;
     0, 0, 2, 2, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 2, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 2, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 2, 2, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 2, 1, 0;
     2, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 2;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := rfl

example : Paper18.schurExps = fun
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | _ => 0 := rfl

-- === NonArchimedeanSchur (9/9) ===
example {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R] (T : R) (hT : ‖T‖ < 1) :
    Summable (fun n : ℕ => T ^ n) ∧
    (1 - T) * (∑' n : ℕ, T ^ n) = 1 ∧
    (∑' n : ℕ, T ^ n) * (1 - T) = 1 :=
  Paper18.neumann_isUnit_of_norm_lt_one T hT

example {R : Type*} [Ring R] (A_LL U_LH U_HL D Dinv : R)
    (hDL : Dinv * D = 1) (hDR : D * Dinv = 1) :
    let A : Paper18.Block2x2 R := ⟨A_LL, -U_LH, -U_HL, D⟩
    let L_elim : Paper18.Block2x2 R := ⟨1, U_LH * Dinv, 0, 1⟩
    let R_elim : Paper18.Block2x2 R := ⟨1, 0, Dinv * U_HL, 1⟩
    let Δ : R := U_LH * Dinv * U_HL
    Paper18.Block2x2.mul (Paper18.Block2x2.mul L_elim A) R_elim = ⟨A_LL - Δ, 0, 0, D⟩ :=
  Paper18.schur_stage1_elimination A_LL U_LH U_HL D Dinv hDL hDR

example {R : Type*} [Ring R] (X Y : R) :
    Paper18.Block2x2.mul (⟨1, X, 0, 1⟩ : Paper18.Block2x2 R) ⟨1, -X, 0, 1⟩ = ⟨1, 0, 0, 1⟩ ∧
    Paper18.Block2x2.mul (⟨1, 0, Y, 1⟩ : Paper18.Block2x2 R) ⟨1, 0, -Y, 1⟩ = ⟨1, 0, 0, 1⟩ :=
  Paper18.schur_stage1_unimodular X Y

example {R : Type*} [Ring R] (E₁₁ E₁₂ E₂₁ U₂₂ E₂₂ Kinv : R)
    (hKL : Kinv * (1 - E₁₁) = 1) (hKR : (1 - E₁₁) * Kinv = 1) :
    let M : Paper18.Block2x2 R := ⟨1 - E₁₁, -E₁₂, -E₂₁, U₂₂ - E₂₂⟩
    let L₂ : Paper18.Block2x2 R := ⟨1, 0, E₂₁ * Kinv, 1⟩
    let R₂ : Paper18.Block2x2 R := ⟨1, Kinv * E₁₂, 0, 1⟩
    let S_inf : R := U₂₂ - E₂₂ - E₂₁ * Kinv * E₁₂
    Paper18.Block2x2.mul (Paper18.Block2x2.mul L₂ M) R₂ = ⟨1 - E₁₁, 0, 0, S_inf⟩ :=
  Paper18.schur_stage2_elimination E₁₁ E₁₂ E₂₁ U₂₂ E₂₂ Kinv hKL hKR

example {k : ℕ} (W : Matrix (Fin k) (Fin k) ℤ_[3])
    (hW : ∀ i j : Fin k, (3 : ℤ_[3]) ∣ (W i j - (if i = j then 1 else 0))) :
    IsUnit W :=
  Paper18.padicInt_unit_of_equiv_one_mod3 W hW

example {k : ℕ} (U S V B : Matrix (Fin k) (Fin k) ℤ_[3])
    (e : Fin k → ℕ) (e_max : ℕ) (he : ∀ i, e i ≤ e_max)
    (hU : IsUnit U) (hV : IsUnit V)
    (hD : U * S * V = Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ e i))
    (hBS : ∀ i j : Fin k, (3 : ℤ_[3]) ^ (e_max + 1) ∣ (B i j - S i j)) :
    ∃ V' : Matrix (Fin k) (Fin k) ℤ_[3],
      IsUnit V' ∧ U * B * V' = Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ e i) :=
  Paper18.smith_perturbation_stability U S V B e e_max he hU hV hD hBS

example {k : ℕ} (U B V' : Matrix (Fin k) (Fin k) ℤ_[3])
    (e : Fin k → ℕ) (e_max : ℕ) (he : ∀ i, e i ≤ e_max)
    (hV' : IsUnit V')
    (hD : U * B * V' = Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ e i))
    (m : ℕ) (v : Fin k → ℤ_[3])
    (hBv : ∀ i : Fin k, (3 : ℤ_[3]) ^ (m + e_max) ∣ (B *ᵥ v) i) :
    ∀ i : Fin k, (3 : ℤ_[3]) ^ m ∣ v i :=
  Paper18.inverse_valuation_of_smith_diag U B V' e e_max he hV' hD m v hBv

example {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (H : V →+ (Fin 3 → ZMod 3))
    (hHA : ∀ w : V, H (A w) = 0)
    (x₁ x₂ x₃ r₁ r₂ r₃ : V)
    (hx₁ : A x₁ = (3 : ℤ) • r₁) (hx₂ : A x₂ = (9 : ℤ) • r₂) (hx₃ : A x₃ = (27 : ℤ) • r₃)
    (M_obs : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (hM0 : ∀ i : Fin 3, M_obs i 0 = H r₁ i)
    (hM1 : ∀ i : Fin 3, M_obs i 1 = H r₂ i)
    (hM2 : ∀ i : Fin 3, M_obs i 2 = H r₃ i)
    (hdet : M_obs.det ≠ 0)
    (hker3 : ∀ v : V, (∃ w : V, A v = (3 : ℤ) • w) →
      ∃ a₀ a₁ a₂ : ℤ, ∃ u : V, v = a₀ • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u) :
    ∀ v : V, (∃ w : V, A v = (9 : ℤ) • w) →
      ∃ a b c : ℤ, ∃ r : V, v = (3 * a) • x₁ + b • x₂ + c • x₃ + (9 : ℤ) • r :=
  Paper18.mod3_obstruction_implies_ker9 A H hHA x₁ x₂ x₃ r₁ r₂ r₃ hx₁ hx₂ hx₃ M_obs
    hM0 hM1 hM2 hdet hker3

example {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (H : V →+ (Fin 3 → ZMod 3))
    (hHA : ∀ w : V, H (A w) = 0)
    (x₁ x₂ x₃ r₁ r₂ r₃ : V)
    (hx₁ : A x₁ = (3 : ℤ) • r₁) (hx₂ : A x₂ = (9 : ℤ) • r₂) (hx₃ : A x₃ = (27 : ℤ) • r₃)
    (M_obs : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (hM0 : ∀ i : Fin 3, M_obs i 0 = H r₁ i)
    (hM1 : ∀ i : Fin 3, M_obs i 1 = H r₂ i)
    (hM2 : ∀ i : Fin 3, M_obs i 2 = H r₃ i)
    (hdet : M_obs.det ≠ 0)
    (hker3 : ∀ v : V, (∃ w : V, A v = (3 : ℤ) • w) →
      ∃ a₀ a₁ a₂ : ℤ, ∃ u : V, v = a₀ • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u) :
    ∀ v : V, (∃ w : V, A v = (81 : ℤ) • w) → ∃ v' : V, v = (3 : ℤ) • v' :=
  Paper18.finite_mod3_lifting_obstruction A H hHA x₁ x₂ x₃ r₁ r₂ r₃ hx₁ hx₂ hx₃ M_obs
    hM0 hM1 hM2 hdet hker3

-- === FredholmControlAndClosedness (4/4) ===
example {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    (T F : E →ₗ[K] E)
    (hF : FiniteDimensional K (LinearMap.range F))
    (hS : Function.Bijective ((LinearMap.id : E →ₗ[K] E) - (T - F)))
    (hinj : Function.Injective ((LinearMap.id : E →ₗ[K] E) - T)) :
    Function.Bijective ((LinearMap.id : E →ₗ[K] E) - T) :=
  Paper18.fredholm_finite_rank_perturbation_bijective T F hF hS hinj

example {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (U : V →ₗ[K] V) (Z : Submodule K V)
    (hZ : ∀ z ∈ Z, U z ∈ Z)
    (hinj : Function.Injective ((LinearMap.id : V →ₗ[K] V) - U))
    (F : Z →ₗ[K] Z) (hF : FiniteDimensional K (LinearMap.range F))
    (hS : Function.Bijective ((LinearMap.id : Z →ₗ[K] Z) - (U.restrict hZ - F))) :
    Function.Bijective ((LinearMap.id : Z →ₗ[K] Z) - U.restrict hZ) :=
  Paper18.invariant_subspace_bijective_of_perturbation U Z hZ hinj F hF hS

example {K : Type*} [Field K] {Q_prev K_H D_H Q_H K_Hp : Type*}
    [AddCommGroup Q_prev] [Module K Q_prev] [FiniteDimensional K Q_prev]
    [AddCommGroup K_H] [Module K K_H]
    [AddCommGroup D_H] [Module K D_H]
    [AddCommGroup Q_H] [Module K Q_H] [FiniteDimensional K Q_H]
    [AddCommGroup K_Hp] [Module K K_Hp]
    (δ₀ : Q_prev →ₗ[K] K_H) (i : K_H →ₗ[K] D_H) (sp : D_H →ₗ[K] Q_H) (δ₁ : Q_H →ₗ[K] K_Hp)
    (h_exact₁ : LinearMap.ker i = LinearMap.range δ₀)
    (h_exact₂ : LinearMap.ker sp = LinearMap.range i)
    (h_exact₃ : LinearMap.ker δ₁ = LinearMap.range sp)
    (U_Qp : Q_prev →ₗ[K] Q_prev) (U_K : K_H →ₗ[K] K_H)
    (U_D : D_H →ₗ[K] D_H) (U_Q : Q_H →ₗ[K] Q_H) (U_Kp : K_Hp →ₗ[K] K_Hp)
    (h_comm_δ₀ : ∀ q, U_K (δ₀ q) = δ₀ (U_Qp q))
    (h_comm_i : ∀ k, U_D (i k) = i (U_K k))
    (h_comm_sp : ∀ x, U_Q (sp x) = sp (U_D x))
    (h_comm_δ₁ : ∀ y, U_Kp (δ₁ y) = δ₁ (U_Q y))
    (hUK_bij : Function.Bijective ((LinearMap.id : K_H →ₗ[K] K_H) - U_K))
    (hUKp_inj : Function.Injective ((LinearMap.id : K_Hp →ₗ[K] K_Hp) - U_Kp)) :
    (∀ x₁ x₂ : D_H, U_D x₁ = x₁ → U_D x₂ = x₂ → sp x₁ = sp x₂ → x₁ = x₂) ∧
    (∀ y : Q_H, U_Q y = y → ∃ x : D_H, U_D x = x ∧ sp x = y) :=
  Paper18.ordinary_control_fixed_isomorphism δ₀ i sp δ₁ h_exact₁ h_exact₂ h_exact₃
    U_Qp U_K U_D U_Q U_Kp h_comm_δ₀ h_comm_i h_comm_sp h_comm_δ₁ hUK_bij hUKp_inj

example {K : Type*} [Field K] {V Q : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]
    (U : V →ₗ[K] V) (Z : Submodule K V) (mass : V →ₗ[K] Q)
    (hZ_inv : ∀ z ∈ Z, U z ∈ Z)
    (h_inj_K : ∀ w ∈ LinearMap.ker mass, ((LinearMap.id : V →ₗ[K] V) - U) w = 0 → w = 0)
    (h_surj_ZK : ∀ b ∈ Z ⊓ LinearMap.ker mass,
      ∃ z ∈ Z ⊓ LinearMap.ker mass, ((LinearMap.id : V →ₗ[K] V) - U) z = b)
    (Ψ : V) (hΨ_Z : Ψ ∈ Z) (Φ₀ : Q)
    (hmass_Ψ : mass Ψ = Φ₀) (hmass_UΨ : mass (U Ψ) = Φ₀)
    (Φ : V) (hmass_Φ : mass Φ = Φ₀) (hU_Φ : U Φ = Φ) :
    Φ ∈ Z :=
  Paper18.automatic_closedness_and_equivariance U Z mass hZ_inv h_inj_K h_surj_ZK
    Ψ hΨ_Z Φ₀ hmass_Ψ hmass_UΨ Φ hmass_Φ hU_Φ

-- === TateActionContraction (14/14) ===
example (β γ : Fin 3 →₀ ℕ) : Paper18.totalDeg (β + γ) = Paper18.totalDeg β + Paper18.totalDeg γ :=
  Paper18.totalDeg_add β γ

example (c : ℤ_[3]) : Paper18.IsDegreeDivisibleBy3 (MvPowerSeries.C c) :=
  Paper18.isDegreeDivisibleBy3_C c

example (k : Fin 3) : Paper18.IsDegreeDivisibleBy3 ((3 : MvPowerSeries (Fin 3) ℤ_[3]) * MvPowerSeries.X k) :=
  Paper18.isDegreeDivisibleBy3_three_mul_X k

example {f g : MvPowerSeries (Fin 3) ℤ_[3]}
    (hf : Paper18.IsDegreeDivisibleBy3 f) (hg : Paper18.IsDegreeDivisibleBy3 g) :
    Paper18.IsDegreeDivisibleBy3 (f + g) :=
  Paper18.isDegreeDivisibleBy3_add hf hg

example {f g : MvPowerSeries (Fin 3) ℤ_[3]}
    (hf : Paper18.IsDegreeDivisibleBy3 f) (hg : Paper18.IsDegreeDivisibleBy3 g) :
    Paper18.IsDegreeDivisibleBy3 (f * g) :=
  Paper18.isDegreeDivisibleBy3_mul hf hg

example {f : MvPowerSeries (Fin 3) ℤ_[3]}
    (hf : Paper18.IsDegreeDivisibleBy3 f) (n : ℕ) :
    Paper18.IsDegreeDivisibleBy3 (f ^ n) :=
  Paper18.isDegreeDivisibleBy3_pow hf n

example (u : MvPowerSeries (Fin 3) ℤ_[3]) (c0 : ℤ_[3]ˣ)
    (hu : Paper18.IsDegreeDivisibleBy3 u)
    (hc0 : MvPowerSeries.constantCoeff u = c0) :
    Paper18.IsDegreeDivisibleBy3 (u.invOfUnit c0) :=
  Paper18.isDegreeDivisibleBy3_invOfUnit u c0 hu hc0

example (c0 c1 c2 c3 : ℤ) : Paper18.IsDegreeDivisibleBy3 (Paper18.chartLinearFactor c0 c1 c2 c3) :=
  Paper18.chartLinearFactor_isDegreeDivisibleBy3 c0 c1 c2 c3

example (c0 c1 c2 c3 : ℤ) :
    MvPowerSeries.constantCoeff (Paper18.chartLinearFactor c0 c1 c2 c3) = (c0 : ℤ_[3]) :=
  Paper18.chartLinearFactor_constantCoeff c0 c1 c2 c3

example (M : Matrix (Fin 4) (Fin 4) ℤ) (hM : Paper18.ContractingChart M) (i : Fin 4) :
    Paper18.chartLinearFactor (M i 0) (M i 1 / 3) (M i 2 / 3) (M i 3 / 3) =
      MvPowerSeries.C (M i 0 : ℤ_[3]) +
        MvPowerSeries.C (M i 1 : ℤ_[3]) * MvPowerSeries.X 0 +
        MvPowerSeries.C (M i 2 : ℤ_[3]) * MvPowerSeries.X 1 +
        MvPowerSeries.C (M i 3 : ℤ_[3]) * MvPowerSeries.X 2 :=
  Paper18.chartLinearFactor_eq_raw M hM i

example (m : ℤ) (hm : m % 3 ≠ 0) : IsUnit (m : ℤ_[3]) :=
  Paper18.isUnit_intCast_padic3 m hm

example (M : Matrix (Fin 4) (Fin 4) ℤ) (hM : Paper18.ContractingChart M) (d₁ d₂ d₃ : ℕ) :
    let q i := M i 1 / 3
    let r i := M i 2 / 3
    let s i := M i 3 / 3
    let denom := Paper18.chartLinearFactor (M 0 0) (q 0) (r 0) (s 0)
    let c0 : ℤ_[3]ˣ := (Paper18.isUnit_intCast_padic3 (M 0 0) hM.1).unit
    let num1 := Paper18.chartLinearFactor (M 1 0) (q 1) (r 1) (s 1)
    let num2 := Paper18.chartLinearFactor (M 2 0) (q 2) (r 2) (s 2)
    let num3 := Paper18.chartLinearFactor (M 3 0) (q 3) (r 3) (s 3)
    Paper18.IsDegreeDivisibleBy3 (denom.invOfUnit c0 ^ (d₁ + d₂ + d₃) * num1 ^ d₁ * num2 ^ d₂ * num3 ^ d₃) :=
  Paper18.contractingChart_coeff_divisible M hM d₁ d₂ d₃

example (M : Matrix (Fin 4) (Fin 4) ℤ) (hM : Paper18.ContractingChart M)
    (d₁ d₂ d₃ : ℕ) (α : Fin 3 →₀ ℕ) (hα : 1 ≤ Paper18.totalDeg α) :
    let q i := M i 1 / 3
    let r i := M i 2 / 3
    let s i := M i 3 / 3
    let c0 : ℤ_[3]ˣ := (Paper18.isUnit_intCast_padic3 (M 0 0) hM.1).unit
    let F := (Paper18.chartLinearFactor (M 0 0) (q 0) (r 0) (s 0)).invOfUnit c0 ^ (d₁ + d₂ + d₃) *
             (Paper18.chartLinearFactor (M 1 0) (q 1) (r 1) (s 1)) ^ d₁ *
             (Paper18.chartLinearFactor (M 2 0) (q 2) (r 2) (s 2)) ^ d₂ *
             (Paper18.chartLinearFactor (M 3 0) (q 3) (r 3) (s 3)) ^ d₃
    (3 : ℤ_[3]) ∣ MvPowerSeries.coeff α F :=
  Paper18.contractingChart_massZero_div3 M hM d₁ d₂ d₃ α hα

example (a b c : ℤ) (g : Matrix (Fin 4) (Fin 4) ℤ) (hg : Paper18.InGamma0dbl3Mat g) :
    Paper18.diagD3Mat * Paper18.conjD3KTildeMulMat a b c g = Paper18.kTildeMat a b c * g * Paper18.diagD3Mat ∧
    Paper18.ContractingChart (Paper18.conjD3KTildeMulMat a b c g) :=
  Paper18.conjD3KTildeMulMat_contracting a b c g hg

example (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    let K1 := Paper18.kTildeMat a₁ b₁ c₁
    let K2adj := !![3, 0, 0, 0; -6*a₂, 1, 0, 0; -6*b₂, 0, 1, 0; -6*c₂, 0, 0, 1]
    let M : Matrix (Fin 4) (Fin 4) ℤ :=
      !![1, 0, 0, 0; 6*(a₁ - a₂), 1, 0, 0; 6*(b₁ - b₂), 0, 1, 0; 6*(c₁ - c₂), 0, 0, 1]
    K1 * K2adj = (3 : ℤ) • M ∧ Paper18.InGamma0dbl3Mat M ∧ M.det = 1 :=
  Paper18.reversed_coset_product_mem_gamma0dbl3 a₁ b₁ c₁ a₂ b₂ c₂

-- === BoundaryImprovementAndTail (7/7) ===
example {V : Type*} [AddCommGroup V]
    (B : V →+ (Fin 3 → ℤ_[3])) (x₁ x₂ x₃ : V) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hM0 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₁ i - (M i 0 : ℤ_[3])))
    (hM1 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₂ i - (M i 1 : ℤ_[3])))
    (hM2 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₃ i - (M i 2 : ℤ_[3])))
    (hmid : ∀ i : Fin 3, (3 : ℤ) ∣ M i 1)
    (hdet : (Paper18.middleColDiv3Mod3 M).det ≠ 0)
    (v r : V) (a b c : ℤ)
    (hv : v = (3 * a) • x₁ + b • x₂ + c • x₃ + (9 : ℤ) • r)
    (hBv : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ B v i) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c ∧ ∃ v' : V, v = (3 : ℤ) • v' :=
  Paper18.boundary_primitivity_step B x₁ x₂ x₃ M hM0 hM1 hM2 hmid hdet v r a b c hv hBv

example {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (B : V →+ (Fin 3 → ℤ_[3])) (x₁ x₂ x₃ : V) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hM0 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₁ i - (M i 0 : ℤ_[3])))
    (hM1 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₂ i - (M i 1 : ℤ_[3])))
    (hM2 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₃ i - (M i 2 : ℤ_[3])))
    (hmid : ∀ i : Fin 3, (3 : ℤ) ∣ M i 1)
    (hdet : (Paper18.middleColDiv3Mod3 M).det ≠ 0)
    (hker9 : ∀ v : V, (∃ w : V, A v = (9 : ℤ) • w) →
      ∃ a b c : ℤ, ∃ r : V, v = (3 * a) • x₁ + b • x₂ + c • x₃ + (9 : ℤ) • r) :
    ∀ k : ℕ, ∀ v : V,
      (∃ w : V, A v = ((3 : ℤ) ^ (k + 1)) • w) →
      (∀ i : Fin 3, ((3 : ℤ_[3]) ^ (k + 1)) ∣ B v i) →
      ∃ u : V, v = ((3 : ℤ) ^ k) • u :=
  Paper18.boundary_improvement_abstract A B x₁ x₂ x₃ M hM0 hM1 hM2 hmid hdet hker9

example (d : ℕ) (hd : 1 ≤ d) : 1 ≤ d - multiplicity 3 d :=
  Paper18.log_coeff_val_ge_one d hd

example : 1 - multiplicity 3 1 = 1 := Paper18.log_coeff_val_at_one

example (d : ℕ) (hd : 12 ≤ d) : 11 ≤ d - multiplicity 3 d :=
  Paper18.log_tail_val_ge_eleven d hd

example : 12 - multiplicity 3 12 = 11 := Paper18.log_tail_val_at_twelve

example : min (11 - 1 - 1) (9 + 1 - 1) = 9 := Paper18.m12_normalized_precision_nine

-- === FiniteCertificates (16/16) ===
example : Paper18.coordsMat.det ≠ 0 := Paper18.coordsMat_det_ne_zero
example : Paper18.obstructionZsMat.det = 1 := Paper18.obstructionZsMat_det_eq_one
example : Paper18.obstructionZsMat.det ≠ 0 := Paper18.obstructionZsMat_det_ne_zero
example : ∀ i : Fin 3, (3 : ℤ) ∣ Paper18.boundaryJMat i 1 := Paper18.boundaryJMat_middle_col_div3
example : (Paper18.middleColDiv3Mod3 Paper18.boundaryJMat).det = 2 := Paper18.boundaryJMat_reduced_det_eq_two
example : (Paper18.middleColDiv3Mod3 Paper18.boundaryJMat).det ≠ 0 := Paper18.boundaryJMat_reduced_det_ne_zero

example {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (B : V →+ (Fin 3 → ℤ_[3])) (x₁ x₂ x₃ : V)
    (hM0 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₁ i - (Paper18.boundaryJMat i 0 : ℤ_[3])))
    (hM1 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₂ i - (Paper18.boundaryJMat i 1 : ℤ_[3])))
    (hM2 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₃ i - (Paper18.boundaryJMat i 2 : ℤ_[3])))
    (hker9 : ∀ v : V, (∃ w : V, A v = (9 : ℤ) • w) →
      ∃ a b c : ℤ, ∃ r : V, v = (3 * a) • x₁ + b • x₂ + c • x₃ + (9 : ℤ) • r) :
    ∀ k : ℕ, ∀ v : V,
      (∃ w : V, A v = ((3 : ℤ) ^ (k + 1)) • w) →
      (∀ i : Fin 3, ((3 : ℤ_[3]) ^ (k + 1)) ∣ B v i) →
      ∃ u : V, v = ((3 : ℤ) ^ k) • u :=
  Paper18.boundaryJMat_implies_improvement A B x₁ x₂ x₃ hM0 hM1 hM2 hker9

example {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (H : V →+ (Fin 3 → ZMod 3)) (B : V →+ (Fin 3 → ℤ_[3]))
    (hHA : ∀ w : V, H (A w) = 0)
    (x₁ x₂ x₃ r₁ r₂ r₃ : V)
    (hx₁ : A x₁ = (3 : ℤ) • r₁) (hx₂ : A x₂ = (9 : ℤ) • r₂) (hx₃ : A x₃ = (27 : ℤ) • r₃)
    (hO0 : ∀ i : Fin 3, Paper18.obstructionZsMat i 0 = H r₁ i)
    (hO1 : ∀ i : Fin 3, Paper18.obstructionZsMat i 1 = H r₂ i)
    (hO2 : ∀ i : Fin 3, Paper18.obstructionZsMat i 2 = H r₃ i)
    (hker3 : ∀ v : V, (∃ w : V, A v = (3 : ℤ) • w) →
      ∃ a₀ a₁ a₂ : ℤ, ∃ u : V, v = a₀ • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u)
    (hM0 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₁ i - (Paper18.boundaryJMat i 0 : ℤ_[3])))
    (hM1 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₂ i - (Paper18.boundaryJMat i 1 : ℤ_[3])))
    (hM2 : ∀ i : Fin 3, (9 : ℤ_[3]) ∣ (B x₃ i - (Paper18.boundaryJMat i 2 : ℤ_[3]))) :
    ∀ k : ℕ, ∀ v : V,
      (∃ w : V, A v = ((3 : ℤ) ^ (k + 1)) • w) →
      (∀ i : Fin 3, ((3 : ℤ_[3]) ^ (k + 1)) ∣ B v i) →
      ∃ u : V, v = ((3 : ℤ) ^ k) • u :=
  Paper18.boundaryJMat_of_obstruction_implies_improvement A H B hHA x₁ x₂ x₃ r₁ r₂ r₃
    hx₁ hx₂ hx₃ hO0 hO1 hO2 hker3 hM0 hM1 hM2

example {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (A : V →+ V) (H : V →+ (Fin 3 → ZMod 3))
    (hHA : ∀ w : V, H (A w) = 0)
    (x₁ x₂ x₃ r₁ r₂ r₃ : V)
    (hx₁ : A x₁ = (3 : ℤ) • r₁) (hx₂ : A x₂ = (9 : ℤ) • r₂) (hx₃ : A x₃ = (27 : ℤ) • r₃)
    (hM0 : ∀ i : Fin 3, Paper18.obstructionZsMat i 0 = H r₁ i)
    (hM1 : ∀ i : Fin 3, Paper18.obstructionZsMat i 1 = H r₂ i)
    (hM2 : ∀ i : Fin 3, Paper18.obstructionZsMat i 2 = H r₃ i)
    (hker3 : ∀ v : V, (∃ w : V, A v = (3 : ℤ) • w) →
      ∃ a₀ a₁ a₂ : ℤ, ∃ u : V, v = a₀ • x₁ + a₁ • x₂ + a₂ • x₃ + (3 : ℤ) • u) :
    ∀ v : V, (∃ w : V, A v = (81 : ℤ) • w) → ∃ v' : V, v = (3 : ℤ) • v' :=
  Paper18.obstructionZsMat_implies_lifting_bound A H hHA x₁ x₂ x₃ r₁ r₂ r₃ hx₁ hx₂ hx₃ hM0 hM1 hM2 hker3

example : ∀ i : Fin 10, Paper18.schurExps i ≤ 3 := Paper18.schurExps_le_three

example :
    (Paper18.schurUTrInt.map (Int.cast : ℤ → ZMod 3)) * (Paper18.schurUTrInvMod3Int.map (Int.cast : ℤ → ZMod 3)) = 1 ∧
    (Paper18.schurUTrInvMod3Int.map (Int.cast : ℤ → ZMod 3)) * (Paper18.schurUTrInt.map (Int.cast : ℤ → ZMod 3)) = 1 ∧
    (Paper18.schurVTrInt.map (Int.cast : ℤ → ZMod 3)) * (Paper18.schurVTrInvMod3Int.map (Int.cast : ℤ → ZMod 3)) = 1 ∧
    (Paper18.schurVTrInvMod3Int.map (Int.cast : ℤ → ZMod 3)) * (Paper18.schurVTrInt.map (Int.cast : ℤ → ZMod 3)) = 1 :=
  Paper18.schur_unimodular_mod3

example :
    (Paper18.schurUTrInt.map (Int.cast : ℤ → ZMod 729)) *
      (Paper18.schurSFullInt.map (Int.cast : ℤ → ZMod 729)) *
      (Paper18.schurVTrInt.map (Int.cast : ℤ → ZMod 729)) =
    Matrix.diagonal (fun i => ((3 : ℤ) ^ Paper18.schurExps i : ZMod 729)) :=
  Paper18.schur_smith_eq_mod729

example : IsUnit (Paper18.schurUTrInt.map (Int.cast : ℤ → ℤ_[3])) := Paper18.schurUTrPadic_isUnit
example : IsUnit (Paper18.schurVTrInt.map (Int.cast : ℤ → ℤ_[3])) := Paper18.schurVTrPadic_isUnit

example (B : Matrix (Fin 10) (Fin 10) ℤ_[3])
    (hBS : ∀ i j : Fin 10, (3 : ℤ_[3]) ^ (3 + 1) ∣ (B i j - (Paper18.schurSFullInt i j : ℤ_[3]))) :
    ∃ U' V' : Matrix (Fin 10) (Fin 10) ℤ_[3],
      IsUnit U' ∧ IsUnit V' ∧
      U' * B * V' = Matrix.diagonal (fun i => (3 : ℤ_[3]) ^ Paper18.schurExps i) :=
  Paper18.schur_certified_perturbation_stability B hBS

example (B : Matrix (Fin 10) (Fin 10) ℤ_[3])
    (hBS : ∀ i j : Fin 10, (3 : ℤ_[3]) ^ (3 + 1) ∣ (B i j - (Paper18.schurSFullInt i j : ℤ_[3])))
    (m : ℕ) (v : Fin 10 → ℤ_[3])
    (hBv : ∀ i : Fin 10, (3 : ℤ_[3]) ^ (m + 3) ∣ (B *ᵥ v) i) :
    ∀ i : Fin 10, (3 : ℤ_[3]) ^ m ∣ v i :=
  Paper18.schur_certified_inverse_bound B hBS m v hBv

end SignatureStability

def expectedCompilerAuxDefs : List Name := [
  `Paper18.Block2x2.mk.noConfusion,
  `Paper18.Block2x2.casesOn,
  `Paper18.Block2x2.noConfusionType,
  `Paper18.Block2x2.ctorIdx,
  `Paper18.Block2x2.recOn,
  `Paper18.Block2x2.noConfusion,
  `Paper18.Block2x2.ext.match_1,
  `Paper18.schurExps.match_1,
  `Paper18.boundary_improvement_abstract.match_1_1,
  `Paper18.mod3_obstruction_implies_ker9.match_1_1,
  `Paper18.finite_mod3_lifting_obstruction.match_1_1
]

def expectedCompilerAuxThms : List Name := [
  `Paper18.Block2x2.ext,
  `Paper18.Block2x2.ext_iff,
  `Paper18.Block2x2.mk.inj,
  `Paper18.Block2x2.mk.injEq,
  `Paper18.Block2x2.mk.sizeOf_spec,
  `Paper18.Block2x2.mul.eq_1,
  `Paper18.totalDeg.eq_1,
  `Paper18.chartLinearFactor.eq_1,
  `Paper18.kTildeMat.eq_1,
  `Paper18.InGamma0dbl3Mat.eq_1,
  `Paper18.diagD3Mat.eq_1,
  `Paper18.conjD3KTildeMulMat.eq_1,
  `Paper18.middleColDiv3Mod3.eq_1,
  `Paper18.schurExps.eq_1,
  `Paper18.schurExps.eq_2,
  `Paper18.schurExps.eq_3,
  `Paper18.schurExps.eq_4
]

#eval show MetaM Unit from do
  let env ← getEnv
  if expectedTheorems.eraseDups.length != expectedTheorems.length then
    throwError "AUDIT FAILURE: duplicate theorem names in expectedTheorems"
  if expectedTheorems.length != 51 then
    throwError "AUDIT FAILURE: expected 51 explicit theorem statements, got {expectedTheorems.length}"
  if expectedPublicDefs.eraseDups.length != expectedPublicDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedPublicDefs"
  if expectedPublicDefs.length != 20 then
    throwError "AUDIT FAILURE: expected 20 public definitions, got {expectedPublicDefs.length}"
  if expectedCompilerAuxDefs.eraseDups.length != expectedCompilerAuxDefs.length then
    throwError "AUDIT FAILURE: duplicate names in expectedCompilerAuxDefs"
  if expectedCompilerAuxDefs.length != 11 then
    throwError "AUDIT FAILURE: expected 11 compiler auxiliary definitions, got {expectedCompilerAuxDefs.length}"
  if expectedCompilerAuxThms.eraseDups.length != expectedCompilerAuxThms.length then
    throwError "AUDIT FAILURE: duplicate names in expectedCompilerAuxThms"
  if expectedCompilerAuxThms.length != 17 then
    throwError "AUDIT FAILURE: expected 17 compiler auxiliary theorems, got {expectedCompilerAuxThms.length}"
  let mut checked := 0
  for decl in expectedTheorems do
    unless (env.find? decl).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: declaration {decl} is missing or is not a theorem"
    let axioms ← collectAxioms decl
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throwError "AUDIT FAILURE: {decl} depends on disallowed axiom {ax}"
    checked := checked + 1
  for dname in expectedPublicDefs do
    unless (env.find? dname).any (fun c => c matches .defnInfo _) do
      throwError "AUDIT FAILURE: public definition {dname} is missing or is not a def"
  for aname in expectedCompilerAuxDefs do
    unless (env.find? aname).any (fun c => c matches .defnInfo _) do
      throwError "AUDIT FAILURE: expected compiler auxiliary {aname} is missing"
  for atname in expectedCompilerAuxThms do
    unless (env.find? atname).any (fun c => c matches .thmInfo _) do
      throwError "AUDIT FAILURE: expected compiler auxiliary theorem {atname} is missing"
  let mut totalThms : Nat := 0
  let mut totalDecls : Nat := 0
  let mut unpinnedDefs : List Name := []
  let mut unlistedPublicThms : List Name := []
  for (n, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if modName.getRoot == `Paper18 then
      totalDecls := totalDecls + 1
      if let .axiomInfo _ := info then
        throwError "AUDIT FAILURE: unapproved local axiom {n} in {modName}"
      if let .thmInfo _ := info then
        if n.getRoot == `Paper18 then
          totalThms := totalThms + 1
          if !isPrivateName n && !n.isInternal && !expectedTheorems.contains n && !expectedCompilerAuxThms.contains n then
            unlistedPublicThms := n :: unlistedPublicThms
      if let .defnInfo _ := info then
        if n.getRoot == `Paper18 && !isPrivateName n && !env.isProjectionFn n &&
           !n.isInternal && !expectedPublicDefs.contains n && !expectedCompilerAuxDefs.contains n then
          unpinnedDefs := n :: unpinnedDefs
      let axs ← collectAxioms n
      for ax in axs do
        if !allowedAxioms.contains ax then
          throwError "AUDIT FAILURE: declaration {n} in {modName} uses disallowed axiom {ax}"
  if !unpinnedDefs.isEmpty then
    throwError "AUDIT FAILURE: unpinned public definitions in Paper18: {unpinnedDefs}"
  if !unlistedPublicThms.isEmpty then
    throwError "AUDIT FAILURE: unlisted public theorems in Paper18: {unlistedPublicThms}"
  if totalThms != 102 then
    throwError "AUDIT FAILURE: expected 102 namespace theorems in Paper18, got {totalThms} (totalDecls={totalDecls})"
  if totalDecls != 156 then
    throwError "AUDIT FAILURE: expected 156 imported Paper18 declarations, got {totalDecls}"
  IO.println s!"AUDIT INVENTORY OK: {checked}/{checked} explicit named theorems, {expectedPublicDefs.length}/{expectedPublicDefs.length} pinned public definitions, {expectedCompilerAuxDefs.length}/{expectedCompilerAuxDefs.length} enumerated compiler auxiliaries ({totalThms} namespace theorems, {totalDecls} imported Paper18 declarations; axioms subset of [propext, Classical.choice, Quot.sound])."
