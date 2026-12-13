import TraceCriterion.MarkedScales

/-! Exact cancellation of the marked sextic trace under a reciprocal change of abscissa. -/

namespace TraceCriterion.ReciprocalTrace

open Finset MarkedScales

/-- If `u³ = b²/c` and `c` is a nonsquare, the involution `x ↦ u/x` negates the
quadratic character on the nonzero abscissae. The fibers over zero and infinity
supply the remaining two points in the count `#K+1`. -/
theorem sexticTrace_eq_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) {b c : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : ∃ u : K, u^3 = b^2/c) (hχ : quadraticChar K c = -1) :
    sexticTrace b c = 0 := by
  obtain ⟨u, hu⟩ := hu
  have hu0 : u ≠ 0 := by
    intro h
    apply (div_ne_zero (pow_ne_zero 2 hb) hc)
    rw [← hu, h, zero_pow (by decide : 3 ≠ 0)]
  have χu : quadraticChar K (u^3) = -1 := by
    have H := congrArg (quadraticChar K) ((eq_div_iff hc).mp hu)
    rw [map_mul, hχ, quadraticChar_sq_one' hb] at H
    omega
  let f (x : K) := (b + x^3) * (b + c*x^3)
  let e := (Equiv.inv Kˣ).trans (Equiv.mulLeft (Units.mk0 u hu0))
  let a (x : Kˣ) := quadraticChar K (f x)
  have sign (x : Kˣ) : a (e x) = -a x := by
    have eqn : f (u/(x : K)) * ((x : K)^3)^2 = u^3 * f x := by
      dsimp only [f]
      rw [div_pow, hu]
      field_simp
      ring
    have H := congrArg (quadraticChar K) eqn
    rw [map_mul (quadraticChar K) (f _) _, map_mul (quadraticChar K) (u^3) (f _),
      quadraticChar_sq_one' (pow_ne_zero _ x.ne_zero), χu, mul_one, neg_one_mul] at H
    simpa [a, e, div_eq_mul_inv] using H
  have orbit : ∑ x : Kˣ, a x = 0 := by
    have H := e.sum_comp a
    simp_rw [sign, sum_neg_distrib] at H
    omega
  have atZero : quadraticChar K (f 0) = 1 := by simpa [f, sq] using quadraticChar_sq_one' hb
  have total : ∑ x : K, quadraticChar K (f x) = 1 := by
    rw [sum_zero_units, atZero]
    change 1 + ∑ x : Kˣ, a x = 1
    rw [orbit, add_zero]
  change ((Fintype.card K : ℤ) + 1 - ((∑ x : K, fiberSize (f x)) + fiberSize c)) = 0
  simp only [fiberSize, quadraticChar_card_sqrts hchar, sum_add_distrib, total, hχ,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

end TraceCriterion.ReciprocalTrace
