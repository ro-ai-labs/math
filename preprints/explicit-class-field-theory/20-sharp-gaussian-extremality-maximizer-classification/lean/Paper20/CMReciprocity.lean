import Paper20.CMDoubleTrace
import Paper20.CMFTrace

namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

private theorem pair_cost (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a c x y : ℂ) (ha : cmGood L a) (hc : cmGood L c) :
    (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L a,
      (cmFStar L (x/c+p) + cmDelta L (x/c+p) * ℘[L] (y/a+q))) =
      a*c*cmCost L (a/c) x y := by
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
    ← Finset.sum_mul,cm_trace_delta L c hc,cm_trace_x L hs a ha,cm_trace_f_all L hs c hc,
    mul_div_cancel₀ _ ha.1,mul_div_cancel₀ _ hc.1,ha.2.2.2]
  rw [cmCost]
  have h1 := hc.1
  have h2 : star c ≠ 0 := by simpa using h1
  change _ = _ * (star (a/c) * _ + _)
  rw [star_div₀]
  field_simp

private theorem terminal_cost (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a b c d x y : ℂ) (hdet : a*d-b*c=1)
    (ha : cmGood L a) (hc : cmGood L c) (hac : cmGood L (a*c))
    (hb : cmEnd L b) (hd : cmEnd L d) :
    (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L a,
      (cmFStar L (x/c+p+(y/a+q)) + cmDelta L (x/c+p+(y/a+q)) * ℘[L] (x/c+p))) =
      a*c*cmCost L (1/(a*c)) (a*x+c*y) (b*x+d*y) := by
  let g (t : ℂ) := cmFStar L t + cmDelta L t * ℘[L] (b*x+d*y)
  have hg (t s : ℂ) (h : t-s ∈ L.lattice) : g t = g s := by
    simp only [g,cm_f_period L t s h,cm_delta_period L t s h]
  refine Eq.trans ?_ ((cm_double_sum L a b c d x y hdet ha hc hac hb hd g hg).trans ?_)
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    have ht : c*(x/c+p)-x ∈ L.lattice := by
      rw [mul_add,mul_div_cancel₀ _ hc.1,add_sub_cancel_left]
      exact cm_ker_mem L c hc p hp
    have hu : a*(y/a+q)-y ∈ L.lattice := by
      rw [mul_add,mul_div_cancel₀ _ ha.1,add_sub_cancel_left]
      exact cm_ker_mem L a ha q hq
    exact congrArg (_ + ·) (cm_terminal L a b c d x y _ _ hdet ha.2.1 hb hd ht hu)
  · simp only [g,Finset.sum_add_distrib,← Finset.sum_mul,cm_trace_f_all L hs _ hac,
      cm_trace_delta L _ hac,mul_div_cancel₀ _ hac.1,cmCost,Complex.star_def,map_div₀,map_one]
    rw [mul_add,← mul_assoc (a*c) (1/(a*c) * _),← mul_assoc (a*c) (1/(a*c)),
      mul_one_div_cancel hac.1]
    ring

/-- Two-kernel reciprocity on a square torus, valid also on the
three exceptional divisors and their intersection. -/
theorem cm_reciprocity (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a b c d x y : ℂ) (hdet : a*d-b*c=1)
    (ha : cmGood L a) (hc : cmGood L c) (hac : cmGood L (a*c))
    (hb : cmEnd L b) (hd : cmEnd L d) :
    cmProd L a c x y + cmProd L c a y x =
      cmZStar L x * cmZStar L y + cmCost L (a/c) x y + cmCost L (c/a) y x +
        cmCost L (1/(a*c)) (a*x+c*y) (b*x+d*y) := by
  have h := Finset.sum_congr (s₁ := cmKer L c) rfl fun p _ =>
    Finset.sum_congr (s₁ := cmKer L a) rfl fun q _ =>
      cm_frob_corrected L (x/c+p) (y/a+q)
  have swap := cm_double_prod L hs c a y x hc ha
  have swap' := pair_cost L hs c a y x hc ha
  rw [Finset.sum_comm] at swap swap'
  have ht := terminal_cost L hs a b c d x y hdet ha hc hac hb hd
  have hf := pair_cost L hs a c x y ha hc
  simp only [Finset.sum_add_distrib] at h ht hf swap'
  rw [cm_double_prod L hs a c x y ha hc,swap,cm_double_cross L hs a c x y ha hc,
    hf,swap',ht] at h
  apply mul_left_cancel₀ hac.1
  linear_combination h

end
end Paper20
