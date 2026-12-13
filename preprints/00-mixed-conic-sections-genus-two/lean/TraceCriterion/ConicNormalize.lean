import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import TraceCriterion.Targets

open Polynomial
open scoped BigOperators Polynomial.Bivariate

namespace TraceCriterion.Results

open WeierstrassCurve.Affine

variable {K : Type*} [Field K]

/-- The weighted degree of an affine coordinate-ring element determines the
ordinary degrees when its norm has degree six. -/
theorem conic_degrees_of_weighted_six (a b : K[X])
    (hweighted : max (2 • a.degree) (2 • b.degree + 3) = (6 : WithBot ℕ)) :
    a.natDegree = 3 ∧ b.natDegree ≤ 1 := by
  have hbweighted : b.natDegree ≤ 1 ∧ 2 • b.degree + 3 < (6 : WithBot ℕ) := by
    by_cases hb : b = 0
    · simpa [hb] using WithBot.bot_lt_coe (6 : ℕ)
    have hbcast : 2 • b.degree + 3 = (↑(b.natDegree + b.natDegree + 3) : WithBot ℕ) := by
      rw [two_nsmul, degree_eq_natDegree hb]
      rfl
    have hb_le := le_max_right (2 • a.degree) (2 • b.degree + 3)
    rw [hweighted, hbcast] at hb_le
    have hb_nat : b.natDegree + b.natDegree + 3 ≤ 6 := WithBot.coe_le_coe.mp hb_le
    have hb_lt : b.natDegree + b.natDegree + 3 < 6 := by omega
    rw [hbcast]
    exact ⟨by omega, WithBot.coe_lt_coe.mpr hb_lt⟩
  have hab : 2 • b.degree + 3 ≤ 2 • a.degree := by
    by_contra! h
    rw [max_eq_right h.le] at hweighted
    exact hbweighted.2.ne hweighted
  rw [max_eq_left hab] at hweighted
  have ha : a ≠ 0 := by
    intro ha
    simp [ha] at hweighted
  rw [two_nsmul, degree_eq_natDegree ha] at hweighted
  have ha_nat : a.natDegree + a.natDegree = 6 := WithBot.coe_injective hweighted
  exact ⟨by omega, hbweighted.1⟩

/-- A degree-six norm forces the `a` term to have degree three and the `b` term
to have degree at most one. A nonzero `b` contributes an odd weighted degree. -/
theorem conic_generator_degrees (a b : K[X])
    (hN : a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2 ≠ 0)
    (hdeg : (a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2).natDegree = 6) :
    a.natDegree = 3 ∧ b.natDegree ≤ 1 := by
  let W : WeierstrassCurve.Affine K := ⟨0, 0, 0, 0, 7⟩
  have hnorm := CoordinateRing.degree_norm_smul_basis (W' := W) a b
  rw [CoordinateRing.norm_smul_basis] at hnorm
  simp only [W, map_zero, zero_mul, add_zero, mul_zero, sub_zero, mul_comm (b ^ 2)] at hnorm
  have hweighted : max (2 • a.degree) (2 • b.degree + 3) = (6 : WithBot ℕ) := by
    rw [← hnorm, degree_eq_natDegree hN, hdeg]
    rfl
  exact conic_degrees_of_weighted_six a b hweighted

/-- A cubic polynomial and a polynomial of degree at most one have a
canonical normalized coefficient tuple after a common scaling. -/
theorem normalize_conic_of_degrees (a b : K[X]) (ha : a.natDegree = 3) (hb : b.natDegree ≤ 1) :
    ∃ c : Fin 5 → K, Targets.conicA c = C a.leadingCoeff⁻¹ * a ∧
      Targets.conicB c = C a.leadingCoeff⁻¹ * b := by
  have hlead : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro h
    simp [h] at ha)
  let A := C a.leadingCoeff⁻¹ * a
  let B := C a.leadingCoeff⁻¹ * b
  let c : Fin 5 → K := ![A.coeff 2, A.coeff 1, A.coeff 0, B.coeff 1, B.coeff 0]
  have hA : A.natDegree < 4 := (natDegree_C_mul_le _ a).trans_lt (by omega)
  have hB : B.natDegree ≤ 1 := (natDegree_C_mul_le _ b).trans hb
  have htop : A.coeff 3 = 1 := by
    change (C a.leadingCoeff⁻¹ * a).coeff 3 = 1
    rw [coeff_C_mul, ← ha, coeff_natDegree, inv_mul_cancel₀ hlead]
  refine ⟨c, ?_, ?_⟩
  · change Targets.conicA c = A
    calc
      Targets.conicA c = ∑ n ∈ Finset.range 4, C (A.coeff n) * X^n := by
        simp [Targets.conicA, c, Finset.sum_range_succ, htop]
        ring
      _ = A := (A.as_sum_range_C_mul_X_pow' hA).symm
  · change Targets.conicB c = B
    simpa [Targets.conicB, c] using (eq_X_add_C_of_natDegree_le_one hB).symm

/-- Scaling both components by the inverse of the leading coefficient of `a`
gives the normalized cubic and linear polynomials represented by `c`. -/
theorem normalize_conic_generator (a b : K[X])
    (hN : a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2 ≠ 0)
    (hdeg : (a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2).natDegree = 6) :
    ∃ c : Fin 5 → K,
      Targets.conicA c = C a.leadingCoeff⁻¹ * a ∧
      Targets.conicB c = C a.leadingCoeff⁻¹ * b := by
  obtain ⟨ha, hb⟩ := conic_generator_degrees a b hN hdeg
  exact normalize_conic_of_degrees a b ha hb

/-- The same normalization preserves all six signed incidence equations. -/
theorem normalize_conic_generator_incidence (a b : K[X])
    (hN : a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2 ≠ 0)
    (hdeg : (a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2).natDegree = 6)
    {x y : Fin 6 → K} (hinc : ∀ i, a.eval (x i) + b.eval (x i) * y i = 0) :
    ∃ c : Fin 5 → K,
      Targets.conicA c = C a.leadingCoeff⁻¹ * a ∧
      Targets.conicB c = C a.leadingCoeff⁻¹ * b ∧
      (∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0) := by
  obtain ⟨c, ha, hb⟩ := normalize_conic_generator a b hN hdeg
  refine ⟨c, ha, hb, fun i => ?_⟩
  rw [ha, hb, eval_mul, eval_mul, eval_C, mul_assoc, ← mul_add, hinc i, mul_zero]

end TraceCriterion.Results
