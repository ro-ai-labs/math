import Paper3.RatioIdentity

/-! The value of the translated sum on completions of a fixed column.
The determinant identifies the set of completions with the endomorphism
ring even when an entry is zero or the denominator is a unit. -/
namespace Paper3
open scoped Classical
variable {L : PeriodPair}
noncomputable section

/-- The upper unipotent shear with parameter q. -/
def shear (q : endRing L) : SL L :=
  ⟨!![1,q; 0,1],by simp [Matrix.det_fin_two]⟩

private lemma shear_entries (P : SL L) (q : endRing L) :
    (P * shear q) 0 0 = P 0 0 ∧ (P * shear q) 1 0 = P 1 0 ∧
    (P * shear q) 0 1 = P 0 0*q + P 0 1 ∧ (P * shear q) 1 1 = P 1 0*q + P 1 1 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  simp [shear]

private lemma determinant (P : SL L) : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 :=
  (Matrix.det_fin_two P.val).symm.trans P.property

/-- Two matrices of determinant one with equal first columns differ
by the shear whose parameter is a determinant of their second columns. -/
theorem completion_shear (P Q : SL L) (ha : Q 0 0 = P 0 0) (hc : Q 1 0 = P 1 0) :
    Q = P * shear (P 1 1 * Q 0 1 - P 0 1 * Q 1 1) := by
  have hp := determinant P
  have hq := determinant Q
  rw [ha,hc] at hq
  obtain ⟨h₁,h₂,h₃,h₄⟩ := shear_entries P (P 1 1 * Q 0 1 - P 0 1 * Q 1 1)
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change Q i j = (P * shear (P 1 1 * Q 0 1 - P 0 1 * Q 1 1)) i j
  fin_cases i <;> fin_cases j
  · exact ha.trans h₁.symm
  · have hb : Q 0 1 = P 0 0 * (P 1 1 * Q 0 1 - P 0 1 * Q 1 1) + P 0 1 := by
      linear_combination P 0 1 * hq - Q 0 1 * hp
    exact hb.trans h₃.symm
  · exact hc.trans h₂.symm
  · have hd : Q 1 1 = P 1 0 * (P 1 1 * Q 0 1 - P 0 1 * Q 1 1) + P 1 1 := by
      linear_combination P 1 1 * hq - Q 1 1 * hp
    exact hd.trans h₄.symm

private lemma slope_zero (a : endRing L) (U : Torus L) :
    columnSlope a U = 0 ↔ a • U = U ∨ a • U = -U := by
  unfold columnSlope
  by_cases hs : a • U = U ∨ a • U = -U
  · simp [hs]
  rw [ite_eq_right hs,iff_false_intro hs]
  split <;> norm_num

private lemma shear_zero : shear (0 : endRing L) = 1 := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The kernel of a unit contains only the origin, so the ratio sum
has no terms. -/
theorem ratioSum_unit (a c : endRing L) (U : Torus L) (hc : IsUnit c) :
    ratioSum a c U = 0 := by
  have he : (fib L c 0).erase 0 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun t ht => ?_
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
    have hz := (mem_fib L c hc.ne_zero _ _).mp ht
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp hc
    apply hne
    calc
      t = (b*c) • t := by rw [hb,one_smul]
      _ = 0 := by rw [mul_smul,hz,smul_zero]
  simp [ratioSum,he]

/-- The right shear leaves the first column fixed and adds precisely q
times its slope, including when the original lower-right entry is zero. -/
theorem weighted_shear (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator (P 1 0) U)
    (q : endRing L) :
    weighted (P 0 0) (P 1 0) T U (residue T U) (P * shear q) =
      weighted (P 0 0) (P 1 0) T U (residue T U) P + (q:ℂ) * columnSlope (P 0 0) U := by
  obtain ⟨ha,hc',_,hd⟩ := shear_entries P q
  have he := weighted_ratio_general (P * shear q) T U ht hu (by rwa [hc'])
  rw [ha,hc',hd] at he
  rw [he,weighted_ratio_general P T U ht hu hc]
  have hn : (P 1 0 : ℂ) ≠ 0 := fun h => hc.1 (Subtype.ext h)
  push_cast
  field_simp
  ring

/-- The translated sum depends only on the first column exactly when
the numerator preserves the unordered pair of marked points. -/
theorem completion_iff (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator (P 1 0) U) :
    (∀ Q : SL L, Q 0 0 = P 0 0 → Q 1 0 = P 1 0 →
      weighted (P 0 0) (P 1 0) T U (residue T U) Q =
        weighted (P 0 0) (P 1 0) T U (residue T U) P) ↔
      P 0 0 • U = U ∨ P 0 0 • U = -U := by
  rw [← slope_zero]
  constructor
  · intro h
    obtain ⟨ha,hc',_⟩ := shear_entries P 1
    have hh := h _ ha hc'
    rw [weighted_shear P T U ht hu hc] at hh
    simpa using hh
  · intro hs Q ha hc'
    rw [completion_shear P Q ha hc',weighted_shear P T U ht hu hc,
      hs,mul_zero,add_zero]

/-- Outside the invariant case different completions always give
different values. -/
theorem weighted_completion_eq_iff (P Q : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator (P 1 0) U)
    (ha : Q 0 0 = P 0 0) (hc' : Q 1 0 = P 1 0) :
    weighted (P 0 0) (P 1 0) T U (residue T U) Q =
      weighted (P 0 0) (P 1 0) T U (residue T U) P ↔
      Q = P ∨ P 0 0 • U = U ∨ P 0 0 • U = -U := by
  constructor
  · let q := P 1 1 * Q 0 1 - P 0 1 * Q 1 1
    have he : Q = P * shear q := completion_shear P Q ha hc'
    intro h
    rw [he,weighted_shear P T U ht hu hc,add_eq_left] at h
    rcases mul_eq_zero.mp h with hq | hs
    · have hq' : q = 0 := Subtype.ext hq
      left
      rwa [hq',shear_zero,mul_one] at he
    · exact .inr ((slope_zero _ _).mp hs)
  · rintro (rfl | hs)
    · rfl
    exact (completion_iff P T U ht hu hc).mpr hs Q ha hc'

/-- For an individual completion the endpoint correction may vanish
because d = 0 even when the value depends on the completion. -/
theorem weighted_eq_ratio_iff (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator (P 1 0) U) :
    weighted (P 0 0) (P 1 0) T U (residue T U) P =
      ratioSum (P 0 0) (P 1 0) U / (P 1 0 : ℂ) ↔
      P 1 1 = 0 ∨ P 0 0 • U = U ∨ P 0 0 • U = -U := by
  have hn : (P 1 0 : ℂ) ≠ 0 := fun h => hc.1 (Subtype.ext h)
  have he : (P 1 1 : ℂ) = 0 ↔ P 1 1 = 0 :=
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [weighted_ratio_general P T U ht hu hc,add_eq_left,mul_eq_zero,div_eq_zero_iff,
    or_iff_left hn,he,slope_zero]

/-- A completion realizing the uncorrected ratio exists exactly for a
unit denominator or a numerator preserving the marked pair. -/
theorem ratio_completion_iff (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator (P 1 0) U) :
    (∃ Q : SL L, Q 0 0 = P 0 0 ∧ Q 1 0 = P 1 0 ∧
      weighted (P 0 0) (P 1 0) T U (residue T U) Q =
        ratioSum (P 0 0) (P 1 0) U / (P 1 0 : ℂ)) ↔
      IsUnit (P 1 0) ∨ P 0 0 • U = U ∨ P 0 0 • U = -U := by
  have test (Q : SL L) (ha : Q 0 0 = P 0 0) (hc' : Q 1 0 = P 1 0) :
      weighted (P 0 0) (P 1 0) T U (residue T U) Q =
        ratioSum (P 0 0) (P 1 0) U / (P 1 0 : ℂ) ↔
        Q 1 1 = 0 ∨ P 0 0 • U = U ∨ P 0 0 • U = -U := by
    have h := weighted_eq_ratio_iff Q T U ht hu (by rwa [hc'])
    rwa [ha,hc'] at h
  constructor
  · rintro ⟨Q,ha,hc',h⟩
    rcases (test Q ha hc').mp h with hd | hs
    · have hq := determinant Q
      rw [hd,hc',mul_zero,zero_sub,← neg_mul] at hq
      exact .inl (isUnit_iff_exists_inv'.mpr ⟨_,hq⟩)
    exact .inr hs
  · rintro (hc' | hs)
    · obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hc'
      obtain ⟨ha,hc'',_,hd⟩ := shear_entries P (-(b*P 1 1))
      refine ⟨_,ha,hc'',(test _ ha hc'').mpr (.inl ?_)⟩
      rw [hd,mul_neg,← mul_assoc,hb,one_mul,neg_add_cancel]
    exact ⟨P,rfl,rfl,(test P rfl rfl).mpr (.inr hs)⟩

end
end Paper3
