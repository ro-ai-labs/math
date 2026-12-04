import TraceCriterion.Targets
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace TraceCriterion.Results

/-- The normalized pair of polynomials through six points with distinct abscissae
is unique. The proof uses the polynomial norm of the difference of the pairs. -/
theorem proveSixPointUniqueness : Targets.SixPointUniquenessStatement := by
  intro K _ x y hx hcurve c d hc hd
  let a₂ := c 0 - d 0
  let a₁ := c 1 - d 1
  let a₀ := c 2 - d 2
  let b₁ := c 3 - d 3
  let b₀ := c 4 - d 4
  let u : K[X] := C a₂ * X ^ 2 + C a₁ * X + C a₀
  let v : K[X] := C b₁ * X + C b₀
  let N := u ^ 2 - (X ^ 3 + C (7 : K)) * v ^ 2
  have hu : u = Targets.conicA c - Targets.conicA d := by
    simp only [u, a₂, a₁, a₀, Targets.conicA, map_sub]
    ring
  have hv : v = Targets.conicB c - Targets.conicB d := by
    simp only [v, b₁, b₀, Targets.conicB, map_sub]
    ring
  have hroot (i : Fin 6) : N.eval (x i) = 0 := by
    have hdiff : u.eval (x i) + v.eval (x i) * y i = 0 := by
      rw [hu, hv, eval_sub, eval_sub]
      linear_combination (hc i) - (hd i)
    have heval : u.eval (x i) = -(v.eval (x i) * y i) := by
      linear_combination hdiff
    have hcubic : (X ^ 3 + C (7 : K)).eval (x i) = y i ^ 2 := by
      simpa only [eval_add, eval_pow, eval_X, eval_C] using (hcurve i).symm
    change (u ^ 2 - (X ^ 3 + C (7 : K)) * v ^ 2).eval (x i) = 0
    rw [eval_sub, eval_mul, eval_pow, eval_pow, heval, hcubic]
    ring
  have hdegree : N.natDegree < Fintype.card (Fin 6) := by
    simp only [Fintype.card_fin]
    dsimp only [N, u, v]
    compute_degree!
  have hzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero N hx hroot hdegree
  -- Expand by powers of X so each descending coefficient comparison is explicit.
  have hexpand : N =
      C (-(b₁ ^ 2)) * X ^ 5 +
      C (a₂ ^ 2 - 2 * b₁ * b₀) * X ^ 4 +
      C (2 * a₂ * a₁ - b₀ ^ 2) * X ^ 3 +
      C (a₁ ^ 2 + 2 * a₂ * a₀ - 7 * b₁ ^ 2) * X ^ 2 +
      C (2 * a₁ * a₀ - 14 * b₁ * b₀) * X +
      C (a₀ ^ 2 - 7 * b₀ ^ 2) := by
    simp only [N, u, v, map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hcoeff (n : ℕ) : N.coeff n = 0 := by rw [hzero, coeff_zero]
  simp only [hexpand, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hcoeff
  have hb₁ : b₁ = 0 := by
    simpa [pow_two] using hcoeff 5
  have ha₂ : a₂ = 0 := by
    simpa [hb₁, pow_two] using hcoeff 4
  have hb₀ : b₀ = 0 := by
    simpa [ha₂, pow_two] using hcoeff 3
  have ha₁ : a₁ = 0 := by
    simpa [hb₁, ha₂, pow_two] using hcoeff 2
  have ha₀ : a₀ = 0 := by
    simpa [hb₀, pow_two] using hcoeff 0
  funext i
  fin_cases i
  · exact sub_eq_zero.mp ha₂
  · exact sub_eq_zero.mp ha₁
  · exact sub_eq_zero.mp ha₀
  · exact sub_eq_zero.mp hb₁
  · exact sub_eq_zero.mp hb₀

end TraceCriterion.Results
