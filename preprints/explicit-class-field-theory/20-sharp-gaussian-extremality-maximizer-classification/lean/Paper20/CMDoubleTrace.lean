import Paper20.CMPhi
import Paper20.CMAddition

namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

theorem cm_double_prod (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a c x y : ℂ) (ha : cmGood L a) (hc : cmGood L c) :
    (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L a,
      cmZStar L (x/c+p) * cmZStar L (x/c+p+(y/a+q))) = a*c*cmProd L a c x y := by
  simp only [← add_assoc,← Finset.mul_sum,cm_trace_z L hs a ha]
  rw [cmProd,mul_assoc,mul_div_cancel₀ _ hc.1]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [mul_add,mul_div_cancel₀ _ ha.1]; ring

theorem cm_double_cross (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a c x y : ℂ) (ha : cmGood L a) (hc : cmGood L c) :
    (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L a,
      cmZStar L (x/c+p) * cmZStar L (y/a+q)) = a*c*(cmZStar L x * cmZStar L y) := by
  simp only [← Finset.mul_sum,← Finset.sum_mul,cm_trace_z L hs a ha,cm_trace_z L hs c hc,
    mul_div_cancel₀ _ ha.1,mul_div_cancel₀ _ hc.1]
  ring

/-- At a zero of t+s the determinant forces t to be the negative of
the terminal second coordinate on the torus. -/
theorem cm_terminal (L : PeriodPair) (a b c d x y t s : ℂ) (hdet : a*d-b*c=1)
    (ha : cmEnd L a) (hb : cmEnd L b) (hd : cmEnd L d)
    (ht : c*t-x ∈ L.lattice) (hu : a*s-y ∈ L.lattice) :
    cmDelta L (t+s) * ℘[L] t = cmDelta L (t+s) * ℘[L] (b*x+d*y) := by
  by_cases hz : t+s ∈ L.lattice
  · have h := sub_mem (hd _ (sub_mem (ha _ hz) hu)) (hb _ ht)
    rw [show d*(a*(t+s)-(a*s-y))-b*(c*t-x) = t - -(b*x+d*y) by
      linear_combination t*hdet] at h
    rw [cm_x_period L t _ h,L.weierstrassP_neg]
  simp [cmDelta,hz]

theorem cm_double_sum (L : PeriodPair) (a b c d x y : ℂ) (hdet : a*d-b*c=1)
    (ha : cmGood L a) (hc : cmGood L c) (hac : cmGood L (a*c))
    (hb : cmEnd L b) (hd : cmEnd L d)
    (g : ℂ → ℂ) (hg : ∀ t s, t-s ∈ L.lattice → g t = g s) :
    (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L a, g (x/c+p+(y/a+q))) =
      ∑ r ∈ cmKer L (a*c), g ((a*x+c*y)/(a*c)+r) := by
  have he : (a*x+c*y)/(a*c) = x/c+y/a := by
    have := ha.1
    have := hc.1
    field_simp
  rw [he,← cm_ker_crt L a b c d hdet ha hc hac hb hd (fun t => g (x/c+y/a+t))
    (fun t s h => hg _ _ (by simpa using h))]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg g (by ring)

end
end Paper20
