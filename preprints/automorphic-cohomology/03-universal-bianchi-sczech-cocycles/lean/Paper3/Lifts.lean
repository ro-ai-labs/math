import Paper3.Completions

/-! At any good denominator the numerator can realize every
endomorphism of the marked point. The unit shear reads off its slope. -/
namespace Paper3
variable {L : PeriodPair}

/-- Lift t on the marked point to a numerator congruent to 1 modulo c. -/
theorem column_lift (c : endRing L) (U : Torus L) (hc : GoodDenominator c U)
    (t : endRing L) :
    ∃ P : SL L, P 1 0 = c ∧ P 1 1 = 1 ∧ P 0 0 • U = t • U := by
  obtain ⟨b,d,h,hd⟩ := hc.2
  have hb : (b*c) • U = U := by
    rw [eq_sub_iff_add_eq.mpr h,sub_smul,one_smul,mul_smul,hd,smul_zero,sub_zero]
  let P : SL L := ⟨!![1+b*c*(t-1), b*(t-1); c, 1],by
    simp [Matrix.det_fin_two]
    ring⟩
  refine ⟨P,rfl,rfl,?_⟩
  change (1+b*c*(t-1)) • U = t • U
  rw [add_smul,one_smul,mul_comm (b*c),mul_smul,hb,sub_smul,one_smul,add_sub_cancel]

/-- Every slope allowed by the marked point occurs at each good
denominator, with a completion whose lower-right entry is one. -/
theorem unit_shear_lift (c : endRing L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator c U) (t : endRing L) :
    ∃ P : SL L, P 1 0 = c ∧ P 1 1 = 1 ∧ P 0 0 • U = t • U ∧
      weighted (P 0 0) c T U (residue T U) (P * shear 1) -
        weighted (P 0 0) c T U (residue T U) P = columnSlope t U := by
  obtain ⟨P,hc',hd,ha⟩ := column_lift c U hc t
  refine ⟨P,hc',hd,ha,?_⟩
  have h := weighted_shear P T U ht hu (by rwa [hc']) 1
  rw [hc'] at h
  have hs : columnSlope (P 0 0) U = columnSlope t U := by
    unfold columnSlope
    rw [ha]
  simp [h,hs]

end Paper3
