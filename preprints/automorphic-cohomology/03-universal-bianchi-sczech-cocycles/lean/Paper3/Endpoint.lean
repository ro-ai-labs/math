import Paper3.HalfPeriods
import Paper3.RatioAnalyticResidue

/-! Half-period translations and the three endpoint terms of the weighted sum. -/
namespace Paper3
open Filter
open scoped Topology
noncomputable section

variable {L : PeriodPair} {T : Fin 3 → Torus L}

/-- The interpolation coefficients are genuinely nonzero residues. -/
theorem residue_spec (ht : HalfPeriods T) (U : Torus L) (hu : U+U ≠ 0)
    (j : Fin 3) (t : ℂ) (hp : proj L t = T j) :
    residue T U j ≠ 0 ∧ Tendsto (fun z : ℂ => (z-t) * (logDerivative U (proj L z))⁻¹)
      (𝓝[≠] t) (𝓝 (residue T U j)) :=
  ⟨residue_ne_zero ht U hu j, residue_limit T U j t ht hp (residue_denominator ht j)⟩

/-- Translation by a nonzero half-period on the Weierstrass line. -/
theorem half_translate (ht : HalfPeriods T) (U : Torus L) (hu : U+U ≠ 0) (j : Fin 3) :
    (wpStar L (U+T j) - wpStar L (T j)) * (wpStar L U - wpStar L (T j)) =
      3 * wpStar L (T j)^2 - L.g₂/4 := by
  have hn : U ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨htn,ht2⟩ := ht.2 j
  have hd := half_distinct ht U hu j
  have hs : U+T j ≠ 0 := fun h =>
    hd ((wpStar_fiber _ _ hn htn).mpr (.inr (eq_neg_iff_add_eq_zero.mpr h)))
  have hz := Z_chord U (T j) hn htn hd
  rw [Z_half _ ht2,wpPrime_half _ ht2,add_zero,sub_zero] at hz
  have h := addition (L:=L) U (T j)
  simp only [F,F₂,delta,ite_eq_right hn,ite_eq_right htn,ite_eq_right hs,Z_half _ ht2,hz] at h
  have hv : (wpPrime L U / (2 * (wpStar L U - wpStar L (T j))))^2 =
      wpStar L U + wpStar L (T j) + wpStar L (U+T j) := by
    linear_combination -2*h
  rw [div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hd)))] at hv
  apply mul_left_cancel₀ (mul_ne_zero (show (4:ℂ) ≠ 0 by norm_num) (sub_ne_zero.mpr hd))
  linear_combination wp_curve U hn - hv + 4*(ht.roots.root j)

theorem endpoint_moments (ht : HalfPeriods T) (U : Torus L) (hu : U+U ≠ 0) :
    ∀ i, ∑ j, residue T U j * wpStar L (T j - marks U i) = ![(1:ℂ),-2,-2] i := by
  have hx : ∑ j, residue T U j * wpStar L (U + T j) = -2 := by
    have he (j : Fin 3) : residue T U j * wpStar L (U+T j) =
        residue T U j * wpStar L (T j) - 1 := by
      have h : residue T U j * (wpStar L (U+T j) - wpStar L (T j)) = -1 := by
        rw [residue,div_mul_eq_mul_div,div_eq_iff (residue_denominator ht j)]
        linear_combination -half_translate ht U hu j
      linear_combination h
    simp_rw [he]
    rw [Finset.sum_sub_distrib,(residue_moments ht U).2]
    norm_num
  intro i
  fin_cases i
  · change ∑ j, residue T U j * wpStar L (T j - 0) = 1
    simp only [sub_zero, (residue_moments ht U).2]
  · have he (j : Fin 3) : T j - U = -(U+T j) := by
      rw [neg_add,neg_eq_iff_add_eq_zero.mpr (ht.2 j).2,sub_eq_add_neg,add_comm]
    change ∑ j, residue T U j * wpStar L (T j - U) = -2
    simp only [he,wpStar_neg,hx]
  · change ∑ j, residue T U j * wpStar L (T j - -U) = -2
    simp only [sub_neg_eq_add, add_comm _ U, hx]

end
end Paper3
