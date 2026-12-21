import Paper3.Interpolation
import Paper3.RatioAnalytic

/-! Interpolation on the Weierstrass curve of a period pair. -/
namespace Paper3
noncomputable section

variable {L : PeriodPair} {T : Fin 3 → Torus L}

theorem HalfPeriods.roots (ht : HalfPeriods T) :
    CubicRoots (L.g₂/4) (L.g₃/4) (fun j => wpStar L (T j)) := by
  constructor
  · intro i j he
    apply ht.1
    have h := (wpStar_fiber _ _ (ht.2 i).1 (ht.2 j).1).mp he
    rw [neg_eq_iff_add_eq_zero.mpr (ht.2 j).2] at h
    exact h.elim id id
  · intro i
    have h := wp_curve _ (ht.2 i).1
    rw [wpPrime_half _ (ht.2 i).2] at h
    linear_combination -h/4

theorem residue_denominator (ht : HalfPeriods T) (j : Fin 3) :
    3 * wpStar L (T j)^2 - L.g₂/4 ≠ 0 :=
  ht.roots.simple j

theorem residue_moments (ht : HalfPeriods T) (U : Torus L) :
    (∑ j, residue T U j) = 0 ∧ (∑ j, residue T U j * wpStar L (T j)) = 1 :=
  ht.roots.moments (wpStar L U)

private lemma nonzero_of_double {z : Torus L} (hz : z+z ≠ 0) : z ≠ 0 := by
  rintro rfl
  simp at hz

theorem half_distinct (ht : HalfPeriods T) (z : Torus L) (hz : z+z ≠ 0) (j : Fin 3) :
    wpStar L z ≠ wpStar L (T j) := by
  intro h
  have he := (wpStar_fiber _ _ (nonzero_of_double hz) (ht.2 j).1).mp h
  rw [neg_eq_iff_add_eq_zero.mpr (ht.2 j).2,or_self] at he
  exact hz (by rw [he]; exact (ht.2 j).2)

theorem residue_ne_zero (ht : HalfPeriods T) (U : Torus L) (hu : U+U ≠ 0) (j : Fin 3) :
    residue T U j ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (half_distinct ht U hu j).symm)
    (residue_denominator ht j)

/-- Off the half-periods, none of the three factors of the cubic vanishes. -/
theorem wpPrime_ne (z : Torus L) (hz : z+z ≠ 0) : wpPrime L z ≠ 0 := by
  obtain ⟨T,ht⟩ := halfPeriods_exist L
  intro h
  have hc := wp_curve z (nonzero_of_double hz)
  rw [h] at hc
  have he : wpStar L z ^ 3 - L.g₂/4 * wpStar L z - L.g₃/4 = 0 := by
    linear_combination -hc/4
  rw [ht.roots.factor] at he
  have hn := fun i => sub_ne_zero.mpr (half_distinct ht z hz i)
  exact mul_ne_zero (mul_ne_zero (hn 0) (hn 1)) (hn 2) he

/-- All divisions in this evaluation have nonzero denominators. -/
theorem log_regular {U z : Torus L} (hu : U+U ≠ 0) (hz : Safe U z) :
    z ≠ 0 ∧ wpStar L z ≠ wpStar L U ∧ wpPrime L z ≠ 0 ∧ logDerivative U z ≠ 0 := by
  have hn := nonzero_of_double hz.1
  have hx : wpStar L z ≠ wpStar L U :=
    mt (wpStar_fiber _ _ hn (nonzero_of_double hu)).mp (not_or.mpr hz.2)
  have hy := wpPrime_ne z hz.1
  exact ⟨hn,hx,hy,div_ne_zero hy (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx))⟩

/-- The reciprocal formula is valid at both marked points too, where
the reciprocal extends to zero. -/
theorem reciprocal_sum (ht : HalfPeriods T) (U z : Torus L) (hz : z+z ≠ 0) :
    (∑ j, residue T U j * Z L (z-T j)) = (logDerivative U z)⁻¹ := by
  have hc : wpPrime L z ^ 2 = 4 * wpStar L z ^ 3 -
      4*(L.g₂/4)*wpStar L z - 4*(L.g₃/4) := by
    rw [wp_curve z (nonzero_of_double hz)]
    ring
  refine Eq.trans ?_ (ht.roots.reciprocal (wpStar L U) (wpStar L z) (wpPrime L z)
    (Z L z) hc (half_distinct ht z hz))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg,neg_eq_iff_add_eq_zero.mpr (ht.2 j).2,
    Z_chord _ _ (nonzero_of_double hz) (ht.2 j).1 (half_distinct ht z hz j),
    Z_half _ (ht.2 j).2,wpPrime_half _ (ht.2 j).2,sub_zero,add_zero]
  rfl

theorem reciprocal_marks (ht : HalfPeriods T) (U : Torus L) (hu : U+U ≠ 0) (i : Fin 3) :
    (∑ j, residue T U j * Z L (marks U i-T j)) = 0 := by
  fin_cases i
  · refine Finset.sum_eq_zero fun j _ => ?_
    change residue T U j * Z L (0-T j) = 0
    rw [zero_sub,Z_neg,Z_half _ (ht.2 j).2,neg_zero,mul_zero]
  · change (∑ j, residue T U j * Z L (U-T j)) = 0
    rw [reciprocal_sum ht _ _ hu]
    simp [logDerivative]
  · change (∑ j, residue T U j * Z L (-U-T j)) = 0
    rw [reciprocal_sum ht _ _ (by rwa [← neg_add,neg_ne_zero])]
    simp [logDerivative,wpStar_neg]

/-- The second factor in the translated product sum. -/
theorem translate_sum {U z : Torus L} (hu : U+U ≠ 0) (hz : Safe U z) :
    (∑ k : Fin 3, ![(-2:ℂ),1,1] k * Z L (z + marks U k)) = 2 * logDerivative U z := by
  obtain ⟨hn,hx,_⟩ := log_regular hu hz
  have h := nonzero_of_double hu
  simp [Fin.sum_univ_three,marks]
  rw [Z_chord z U hn h hx,Z_chord z (-U) hn (neg_ne_zero.mpr h) (by rwa [wpStar_neg]),
    Z_neg,wpPrime_neg,wpStar_neg,logDerivative]
  ring

end
end Paper3
