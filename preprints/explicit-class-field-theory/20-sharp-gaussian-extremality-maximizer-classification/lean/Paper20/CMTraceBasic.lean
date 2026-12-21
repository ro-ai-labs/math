import Paper3.CMAddition
import Paper20.CMReindex
import Paper20.CMDistribution
import Paper20.CMCorrection

namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

theorem cm_f_i (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁) (z : ℂ) :
    cmFStar L (I*z) = -cmFStar L z := by
  have h : cmZStar L (I*z) = -I*cmZStar L z := by
    by_cases hz : z ∈ L.lattice <;>
      simp [cmZStar,cm_lattice_i L hs,hz,cmCompleted,cm_zeta_i L hs,cm_correction_i L hs]
    ring
  rw [cmFStar,cmFStar,cm_wp_i L hs,h,mul_pow,neg_sq,I_sq]
  ring

theorem cm_trace_z (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (c : ℂ) (hc : cmGood L c) (z : ℂ) :
    ∑ p ∈ cmKer L c, cmZStar L (z+p) = c*cmZStar L (c*z) :=
  cm_z_dist L hs c hc.1 hc.2.1 _ hc.2.2.1 hc.2.2.2 z

theorem cm_trace_x (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (c : ℂ) (hc : cmGood L c) (z : ℂ) :
    ∑ p ∈ cmKer L c, ℘[L] (z+p) = c^2*℘[L] (c*z) :=
  cm_x_dist L hs c hc.1 hc.2.1 _ hc.2.2.1 hc.2.2.2 z

theorem cm_trace_delta (L : PeriodPair) (c : ℂ) (hc : cmGood L c) (z : ℂ) :
    ∑ p ∈ cmKer L c, cmDelta L (z+p) = cmDelta L (c*z) := by
  by_cases hz : c*z ∈ L.lattice
  · obtain ⟨p,⟨hp,he⟩,hu⟩ := hc.2.2.1.2 (-z) (by simpa using hz)
    have h : z+p ∈ L.lattice := by simpa [neg_sub,add_comm] using neg_mem he
    rw [Finset.sum_eq_single_of_mem p hp,cmDelta,cmDelta,ite_eq_left hz,ite_eq_left h]
    intro q hq hne
    refine ite_eq_right (fun hx => hne (hu q ⟨hq,?_⟩))
    rw [sub_eq_add_neg,← neg_add]
    exact neg_mem hx
  · rw [cmDelta,ite_eq_right hz]
    refine Finset.sum_eq_zero fun p hp => ite_eq_right fun h => hz ?_
    have he := hc.2.1 _ h
    rw [mul_add] at he
    simpa using sub_mem he (cm_ker_mem L c hc p hp)

end
end Paper20
