import Paper3.RatioDifference
import Paper3.TestMatrices

/-! A two-matrix test for additivity of normalized ratio differences. -/
namespace Paper3
open scoped Classical
noncomputable section

variable {L : PeriodPair} {U : Torus L} {n : Ideal (endRing L)}

private lemma defect_calc (c x y s σ : ℂ) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y = x + s^2*c) :
    s/(c*y)*σ - s/(c*x)*σ = -s^3*σ/(x*y) := by
  field_simp
  linear_combination -s*σ*h

/-- For the lower and upper elementary matrices of parameter s the
defect is an explicit fraction. Only the displayed entries are needed. -/
theorem ratio_defect (P : SL L) (A B : principal (level n)) (s : endRing L)
    (hu : U+U ≠ 0) (hn : ∀ t ∈ n, t • U = 0) (hc : GoodDenominator (P 1 0) U)
    (ha : A.val 1 0 = s) (ha' : A.val 1 1 = 1) (hb : B.val 1 0 = 0)
    (hab : (A*B).val 1 0 = s) (hab' : (A*B).val 1 1 = 1+s^2) :
    ratioDifference U P (A*B).val - (ratioDifference U P A.val + ratioDifference U P B.val) =
      -(s:ℂ)^3 * columnSlope (P 0 0) U /
        (((A.val*P) 1 0 : ℂ) * (((A*B).val*P) 1 0 : ℂ)) := by
  obtain ⟨T,ht⟩ := halfPeriods_exist L
  have ht' (j : Fin 3) : (2 : endRing L) • T j = 0 := by rw [two_smul,(ht.2 j).2]
  have hne (Q : principal (level n)) : ((Q.val * P) 1 0 : ℂ) ≠ 0 := fun h =>
    (good_congr hu hn hc (principal_mul_sub Q P 1 0)).1 (Subtype.ext h)
  have he : (((A*B).val*P) 1 0 : ℂ) = ((A.val*P) 1 0 : ℂ) + (s:ℂ)^2 * (P 1 0 : ℂ) := by
    have entry (Q : SL L) : (Q*P) 1 0 = Q 1 0 * P 0 0 + Q 1 1 * P 1 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    rw [entry,entry,hab,hab',ha,ha']
    push_cast
    ring
  rw [ratio_difference _ _ ht hu hn hc,ratio_difference _ A ht hu hn hc,
    ratio_difference _ B ht hu hn hc,weighted_character _ _ _ _ _ _ ht' hn,
    ha,hb,hab]
  have h := defect_calc _ _ _ _ (columnSlope (P 0 0) U) (fun h => hc.1 (Subtype.ext h))
    (hne A) (hne (A*B)) he
  push_cast
  simp only [zero_div,zero_mul,add_zero]
  linear_combination h

/-- The admissibility condition is also necessary for the ratio
difference to define a character on the principal congruence subgroup. -/
theorem ratio_character_iff (P : SL L) (hu : U+U ≠ 0)
    (hn : ∀ t ∈ n, t • U = 0) (hn' : n ≠ ⊥) (hc : GoodDenominator (P 1 0) U) :
    (∀ A B : principal (level n), ratioDifference U P (A*B).val =
        ratioDifference U P A.val + ratioDifference U P B.val) ↔
      P 0 0 • U = U ∨ P 0 0 • U = -U := by
  constructor
  · intro h
    obtain ⟨s,hs,hs₀⟩ := level_nonzero hn'
    obtain ⟨A,B,ha,ha',hb,hab,hab'⟩ := test_matrices s hs
    have he := ratio_defect P A B s hu hn hc ha ha' hb hab hab'
    rw [h,sub_self] at he
    have hs' : (s:ℂ) ≠ 0 := fun h => hs₀ (Subtype.ext h)
    have hne (Q : principal (level n)) : ((Q.val * P) 1 0 : ℂ) ≠ 0 := fun h =>
      (good_congr hu hn hc (principal_mul_sub Q P 1 0)).1 (Subtype.ext h)
    by_contra haU
    have hσ : columnSlope (P 0 0) U ≠ 0 := by
      rw [columnSlope,ite_eq_right haU]
      split <;> norm_num
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hs')) hσ)
      (mul_ne_zero (hne A) (hne (A*B))) he.symm
  · intro ha A B
    obtain ⟨T,ht⟩ := halfPeriods_exist L
    have ht' (j : Fin 3) : (2 : endRing L) • T j = 0 := by rw [two_smul,(ht.2 j).2]
    simp only [fun Q => ratio_difference_admissible P Q ht hu hn ⟨hc,ha⟩]
    exact weighted_character _ _ _ _ _ _ ht' hn A B

end
end Paper3
