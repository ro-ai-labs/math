import Paper20.OneFiniteFilter
import Paper20.OneLarge
import Paper20.OneFiveLimit

/-! Theorem 7.2, in the orientation where 1−2i divides the modulus.
The signed exceptional values are one_exception_85 and one_exception_505. -/
namespace Paper20
open Paper7 Filter Topology

/-- The four-row formula, with the two exceptional increments. -/
theorem one_exact (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (hp : (c.1+2*c.2)%5 ≠ 0) (hm : (c.1-2*c.2)%5 = 0) :
    20 * diskMax c = (oneTarget c:ℝ) := by
  by_cases hu : gnorm c < 8100
  · exact one_finite c hc hN hu hp hm
  obtain ⟨A,ha,he,ho,h⟩ := one_target_attained c hc hN hp hm
  apply le_antisymm
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<20),disk_le_iff c hc hN]
    rintro M hM rfl hout
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<20),mul_comm]
    have hb := one_large M hM hc hout (by omega) hp hm
    have hq : oneQ M.c ≤ oneTarget M.c := by unfold oneTarget; split <;> omega
    exact_mod_cast hb.trans hq
  · have hh : (20:ℝ)*|(KPlusMat A:ℝ)| = (oneTarget c:ℝ) := by exact_mod_cast h
    rw [← hh]
    exact mul_le_mul_of_nonneg_left (disk_lift_le c hc hN A ha he ho) (by norm_num)

/-- The three linear forms give the limit along every convergent direction
in this splitting class. Only eventual membership is required. -/
theorem one_limit (c : ℕ → GInt) (x y : ℝ)
    (hc : ∀ᶠ n in atTop, IsPrimary (c n) ∧ ((c n).1+2*(c n).2)%5 ≠ 0 ∧
      ((c n).1-2*(c n).2)%5 = 0)
    (hC : Tendsto (fun n => Real.sqrt (gnorm (c n) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => ((c n).1 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((c n).2 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => diskMax (c n) / Real.sqrt (gnorm (c n) : ℝ))
      atTop (𝓝 (max (max (5*|y|) |4*x-2*y|) |3*x+y| / 20)) := by
  apply (one_target_limit c x y hC hx hy).congr'
  filter_upwards [hc,hC.eventually (eventually_ge_atTop 3)] with n h hn
  have hN : 5 < gnorm (c n) := by
    have hq := Real.sq_sqrt (show (0:ℝ) ≤ gnorm (c n) by exact_mod_cast gnorm_nonneg _)
    change 3 ≤ Real.sqrt (gnorm (c n) : ℝ) at hn
    exact_mod_cast (show (5:ℝ) < gnorm (c n) by nlinarith)
  rw [← one_exact _ h.1 hN h.2.1 h.2.2,mul_div_mul_left _ _ (by norm_num : (20:ℝ) ≠ 0)]

end Paper20
