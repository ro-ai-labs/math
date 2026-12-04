import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

namespace TraceCriterion.Results

/-- Companion matrix for the coefficients of a monic quintic in descending order. -/
def quinticCompanion {F : Type*} [CommRing F] (a b c d e : F) : Matrix (Fin 5) (Fin 5) F :=
  Matrix.of (fun i j =>
    if (j : ℕ) + 1 = 5 then -![e, d, c, b, a] i else if (i : ℕ) = j + 1 then 1 else 0)

/-- The first five Newton sums of the companion matrix, together with the identity trace. -/
theorem quintic_companion_trace_powers {F : Type*} [CommRing F] (a b c d e : F) :
    Matrix.trace (quinticCompanion a b c d e ^ (0 : ℕ)) = 5 ∧
    Matrix.trace (quinticCompanion a b c d e ^ (1 : ℕ)) = -a ∧
    Matrix.trace (quinticCompanion a b c d e ^ (2 : ℕ)) = a ^ 2 - 2 * b ∧
    Matrix.trace (quinticCompanion a b c d e ^ (3 : ℕ)) = -a ^ 3 + 3 * a * b - 3 * c ∧
    Matrix.trace (quinticCompanion a b c d e ^ (4 : ℕ)) =
      a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 + 4 * a * c - 4 * d ∧
    Matrix.trace (quinticCompanion a b c d e ^ (5 : ℕ)) =
      -a ^ 5 + 5 * a ^ 3 * b - 5 * a * b ^ 2 - 5 * a ^ 2 * c + 5 * b * c + 5 * a * d - 5 * e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  all_goals
    simp [quinticCompanion, Matrix.trace, Matrix.diag, pow_succ', Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring

end TraceCriterion.Results
