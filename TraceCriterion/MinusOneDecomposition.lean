import TraceCriterion.MarkedScales

/-! A character-sum proof of the elliptic decomposition for the minus-one sextic
over any finite field of odd characteristic. -/
namespace TraceCriterion.MinusOneDecomposition

open Finset MarkedScales

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- At scale minus one the actual trace is the sum of two elliptic character
traces, including over extensions of the defining field. -/
theorem trace_eq_two_sums (h₂ : ringChar F ≠ 2) {b : F} (hb : b ≠ 0) :
    sexticTrace b (-1) =
      -(∑ x : F, quadraticChar F (x^3+b^2)) - ∑ x : F, quadraticChar F (x^3-b^4) := by
  classical
  let χ := quadraticChar F
  let f (z : F) := χ (b^2-z^3)
  have squares : (∑ x : F, f (x^2)) = ∑ z : F, (χ z + 1) * f z := by
    rw [← Fintype.sum_fiberwise' (fun x : F => x^2) f]
    apply sum_congr rfl
    intro z _
    rw [sum_const, card_univ, nsmul_eq_mul]
    congr 1
    simpa only [Set.toFinset_ofPred, Fintype.card_subtype] using
      (quadraticChar_card_sqrts h₂ z)
  have first : (∑ z : F, f z) = ∑ x : F, χ (x^3+b^2) := by
    convert Equiv.sum_comp (Equiv.neg F) (fun x : F => χ (x^3+b^2)) using 1
    apply sum_congr rfl
    intro z _
    change χ (b^2-z^3) = χ ((-z)^3+b^2)
    congr 1
    ring
  let e := (Equiv.inv F).trans (Equiv.mulLeft₀ (b^2) (pow_ne_zero _ hb))
  have second : (∑ z : F, χ z * f z) = (∑ x : F, χ (x^3-b^4)) - χ (-1) := by
    have once (z : F) : χ z * f z = χ ((e z)^3-b^4) - (if z=0 then χ (-1) else 0) := by
      change χ z * χ (b^2-z^3) = χ ((b^2*z⁻¹)^3-b^4) - _
      by_cases hz : z=0
      · subst z
        have h : χ (-(b^4)) = χ (-1) := by
          rw [show -(b^4) = (-1)*(b^2)^2 by ring, map_mul, quadraticChar_sq_one' (pow_ne_zero _ hb), mul_one]
        simp [h,χ] at *
      · rw [ite_eq_right_iff.mpr (fun h => (hz h).elim), sub_zero]
        have eq : (b^2*z⁻¹)^3-b^4 = ((b/z)^2)^2 * (z*(b^2-z^3)) := by
          field_simp [hz]
        rw [eq, map_mul χ (((b/z)^2)^2), quadraticChar_sq_one' (pow_ne_zero _ (div_ne_zero hb hz)), one_mul, map_mul]
    simp_rw [once]
    rw [sum_sub_distrib, Equiv.sum_comp e (fun x : F => χ (x^3-b^4))]
    simp
  have affine (x : F) : quadraticChar F ((b+x^3)*(b+(-1)*x^3)) = f (x^2) := by
    change χ _ = χ _
    congr 1
    ring
  simp only [sexticTrace, sexticPoints, fiberSize, quadraticChar_card_sqrts h₂, affine,
    sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [squares]
  simp_rw [add_mul, one_mul]
  rw [sum_add_distrib, first, second]
  dsimp only [χ]
  ring

end TraceCriterion.MinusOneDecomposition
