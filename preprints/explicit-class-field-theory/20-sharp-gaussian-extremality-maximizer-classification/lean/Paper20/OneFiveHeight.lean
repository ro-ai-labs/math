import Paper20.OneDefs

/-! The two nonconstant slopes and the vertical term control the
one-prime maximum up to a bounded integral offset. -/
namespace Paper20
open Paper7

/-- Uniform error in the four candidate rows and the vertical term. -/
theorem one_height (c : GInt) : |oneQ c - oneHeight c| ≤ 16 := by
  have hb : 5*|c.2| ≤ dirBase c ∧ dirBase c ≤ 5*|c.2|+10 := by
    unfold dirBase eps4
    split <;> omega
  have hp : |(dirPeak c - |4*(c.1-1)-2*c.2|)| ≤ 16 := by
    unfold dirPeak dirValue
    simp only [Bool.false_eq_true, ite_false, ite_true]
    split_ifs <;> simp only [abs_eq_max_neg] <;> omega
  have hs : |(max |oneValue c false| |oneValue c true| - |3*(c.1-1)+c.2|)| ≤ 16 := by
    unfold oneValue
    simp only [Bool.false_eq_true, ite_false, ite_true]
    split_ifs <;> simp only [abs_eq_max_neg] <;> omega
  unfold oneQ oneHeight
  obtain ⟨_,_⟩ := abs_le.mp hp
  obtain ⟨_,_⟩ := abs_le.mp hs
  rw [abs_le]
  omega

/-- The oblique lower bound comes from the second slope when the
coordinates have equal signs, and the first slope otherwise. -/
theorem one_lower (c : GInt) :
    5 * |c.2| ≤ oneQ c ∧ 3*|c.1-1| + |c.2| ≤ oneQ c + 16 := by
  constructor
  · have hb : 5*|c.2| ≤ dirBase c := by unfold dirBase eps4; split <;> omega
    exact hb.trans ((le_max_left _ _).trans (le_max_left _ _))
  have h := (abs_le.mp (one_height c)).1
  unfold oneHeight at h
  simp only [abs_eq_max_neg] at h ⊢
  omega

end Paper20
