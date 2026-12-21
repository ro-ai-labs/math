import Paper20.AngularFive

/-! A lower bound realized inside the short list. -/
namespace Paper20
open Paper7

theorem list_floor (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hi : 5 ∣ c.2)
    (hN : 196 < gnorm c) :
    2/25*Real.sqrt (gnorm c:ℝ) ≤ listMax c + 12/5 ∧
    (4*|(c.1:ℝ)|+3*|(c.2:ℝ)|)/50 ≤ listMax c + 12/5 ∧ |(c.2:ℝ)|/4 ≤ listMax c := by
  have ha := list_five c hc hr hi hN
  have hb : |(c.2:ℝ)|/4 ≤ listMax c := by
    refine le_trans ?_ (list_base_le c hc (by omega))
    have hh : 5*|c.2| ≤ dirBase c := by unfold dirBase eps4; split <;> omega
    have hh' : 5*|(c.2:ℝ)| ≤ dirBase c := by exact_mod_cast hh
    linarith
  refine ⟨?_,ha,hb⟩
  have hn := Real.sq_sqrt (show (0:ℝ) ≤ gnorm c by exact_mod_cast gnorm_nonneg c)
  simp only [gnorm, Int.cast_add, Int.cast_mul] at hn
  have he : Real.sqrt (gnorm c : ℝ)^2 = |(c.1:ℝ)|^2 + |(c.2:ℝ)|^2 := by
    simp only [sq_abs, gnorm, Int.cast_add, Int.cast_mul]; linarith
  have hx := abs_nonneg (c.1:ℝ)
  have hy := abs_nonneg (c.2:ℝ)
  by_cases h : |(c.2:ℝ)| ≤ 3*|(c.1:ℝ)|
  · have : 4 * Real.sqrt (gnorm c : ℝ) ≤ 4*|(c.1:ℝ)|+3*|(c.2:ℝ)| := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [he, mul_nonneg hy (sub_nonneg.mpr h), sq_nonneg |(c.2:ℝ)|]
    linarith
  have : Real.sqrt (gnorm c : ℝ) ≤ 2*|(c.2:ℝ)| := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [he, mul_self_le_mul_self (show 0 ≤ 3*|(c.1:ℝ)| by positivity)
      (le_of_not_ge h), sq_nonneg |(c.2:ℝ)|]
  linarith

end Paper20
