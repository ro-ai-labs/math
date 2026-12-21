import Paper20.CMFiber
import Paper20.CMAdditionAnalytic
import Paper20.CMLegendre

/-! Distribution of completed zeta and ℘ under an endomorphism of a
square torus. Removing the principal part before differentiation gives
the trace formula even at a point of the kernel. -/

namespace Paper20
open Filter Complex
open scoped PeriodPair Topology
noncomputable section

open scoped Classical in
private def zetaLocal (L : PeriodPair) (x t : ℂ) : ℂ :=
  cmZStar L (x+t) + cmCorrection L t - if x ∈ L.lattice then 1/t else 0

/-- At each base point remove the principal part if necessary and undo
the real-linear completion in the increment. -/
private lemma zeta_local_deriv (L : PeriodPair) (x : ℂ) :
    HasDerivAt (zetaLocal L x) (-(℘[L] x)) 0 := by
  by_cases hx : x ∈ L.lattice
  · have hh : ℘[L] x = 0 := L.weierstrassP_coe ⟨x,hx⟩
    rw [hh,neg_zero]
    apply (cm_zeta_regular L).congr_of_eventuallyEq
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with t ht
    have hp : cmZStar L (x+t) = cmZStar L t :=
      cm_zstar_period L _ _ (by simpa using hx)
    have he : cmZStar L t = cmCompleted L t := by
      by_cases h : t ∈ L.lattice
      · have : t = 0 := by by_contra hn; exact ht ⟨h,hn⟩
        subst t
        simp [cmZStar,cmCompleted_zero]
      simp [cmZStar,h]
    simp [zetaLocal,hx,hp,he,cmCompleted]
  · have hd : HasDerivAt (fun t => cmZeta L (x+t)) (-(℘[L] x)) 0 :=
      HasDerivAt.comp_const_add x 0 (by simpa using cmZeta_hasDerivAt L x hx)
    apply (hd.sub_const (cmCorrection L x)).congr_of_eventuallyEq
    have he : ∀ᶠ t in 𝓝 (0:ℂ), x+t ∉ L.lattice :=
      (continuousAt_const.add continuousAt_id).eventually
        (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hx))
    filter_upwards [he] with t ht
    simp [zetaLocal,hx,cmZStar,ht,cmCompleted,map_add]
    ring

variable (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (c : ℂ) (hc : c ≠ 0)
  (hm : cmEnd L c) (s : Finset ℂ) (hf : cmFiber L c 0 s) (hn : (s.card : ℂ) = c * star c)

open scoped Classical in
include hc hm hf in
private lemma principal_parts (z t : ℂ) :
    (∑ p ∈ s, if z+p ∈ L.lattice then 1/t else 0) =
      c * if c*z ∈ L.lattice then 1/(c*t) else 0 := by
  have he (p : ℂ) : z+p ∈ L.lattice ↔ -z-p ∈ L.lattice := by
    rw [← neg_add', L.lattice.neg_mem_iff]
  by_cases hz : c*z ∈ L.lattice
  · obtain ⟨p,⟨hp,hp'⟩,hu⟩ := hf.2 (-z) (by simpa using hz)
    rw [Finset.sum_eq_single_of_mem p hp,ite_eq_left ((he p).mpr hp'),ite_eq_left hz]
    · rw [one_div,one_div,mul_inv,← mul_assoc,mul_inv_cancel₀ hc,one_mul]
    exact fun q hq hne => ite_eq_right fun h => hne (hu q ⟨hq,(he q).mp h⟩)
  rw [ite_eq_right hz,mul_zero]
  refine Finset.sum_eq_zero fun p hp => ite_eq_right fun h => hz ?_
  simpa [mul_add] using sub_mem (hm _ h) (hf.1 p hp)

include hs hc hm hf hn in
private lemma trace_increment (z t : ℂ) :
    (∑ p ∈ s, zetaLocal L (z+p) t) - c*zetaLocal L (c*z) (c*t) =
      (∑ p ∈ s, cmZStar L (z+t+p)) - c*cmZStar L (c*(z+t)) := by
  have he (p : ℂ) : z+p+t = z+t+p := add_right_comm _ _ _
  simp only [zetaLocal,he,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,principal_parts L c hc hm s hf,hn,cm_correction_square L hs,star_mul,mul_add]
  ring

include hs hc hm hf hn in
private lemma trace_deriv (z : ℂ) :
    HasDerivAt (fun w => (∑ p ∈ s, cmZStar L (w+p)) - c*cmZStar L (c*w))
      ((∑ p ∈ s, -(℘[L] (z+p))) - c * (-(℘[L] (c*z)) * c)) z := by
  have h₁ := HasDerivAt.fun_sum (u := s) (fun p _ => zeta_local_deriv L (z+p))
  have h₂ : HasDerivAt (fun t => c*zetaLocal L (c*z) (c*t)) (c * (-(℘[L] (c*z)) * c)) 0 := by
    have hh := HasDerivAt.comp (h₂ := zetaLocal L (c*z)) (h₂' := -(℘[L] (c*z))) (0:ℂ)
      (by simpa using zeta_local_deriv L (c*z)) ((hasDerivAt_id' (0:ℂ)).const_mul c)
    simpa [Function.comp_def] using hh.const_mul c
  have hd := h₁.sub h₂
  simp only [Pi.sub_def,trace_increment L hs c hc hm s hf hn] at hd
  have hh := HasDerivAt.comp_sub_const z z (by simpa using hd : HasDerivAt
    (fun t => (∑ p ∈ s, cmZStar L (z+t+p)) - c * cmZStar L (c*(z+t)))
    ((∑ p ∈ s, -(℘[L] (z+p))) - c * (-(℘[L] (c*z)) * c)) (z-z))
  simpa using hh

include hf in
private lemma zeta_kernel_sum : (∑ p ∈ s, cmZStar L p) = 0 := by
  have he (p : ℂ) (hp : p ∈ s) : ∃! q, q ∈ s ∧ -p-q ∈ L.lattice := by
    refine hf.2 _ ?_
    simpa using neg_mem (hf.1 _ hp)
  let r (p : ℂ) (hp : p ∈ s) := (he p hp).exists.choose
  have hr (p : ℂ) (hp : p ∈ s) : r p hp ∈ s ∧ -p-r p hp ∈ L.lattice :=
    (he p hp).exists.choose_spec
  have hinv (p : ℂ) (hp : p ∈ s) : r (r p hp) (hr p hp).1 = p := by
    refine (he _ (hr p hp).1).unique (hr _ (hr p hp).1) ⟨hp,?_⟩
    rw [show -r p hp-p = -p-r p hp by ring]
    exact (hr p hp).2
  apply CharZero.eq_neg_self_iff.mp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij' r r (fun p hp => (hr p hp).1) (fun p hp => (hr p hp).1)
    hinv hinv fun p hp => ?_
  rw [← cm_zstar_period L (-p) _ (hr p hp).2,cm_zstar_neg,neg_neg]

include hs hc hm hf hn in
/-- Distribution of the completed zeta function over the kernel of c.
The sum uses any system of representatives, including at the poles. -/
theorem cm_z_dist (z : ℂ) :
    (∑ p ∈ s, cmZStar L (z+p)) = c * cmZStar L (c*z) := by
  let f (w : ℂ) := (∑ p ∈ s, cmZStar L (w+p)) - c*cmZStar L (c*w)
  have hd : Differentiable ℂ f := fun w =>
    (trace_deriv L hs c hc hm s hf hn w).differentiableAt
  have hp (w t : ℂ) (ht : t ∈ L.lattice) : f (w+t) = f w := by
    have hu (p : ℂ) : cmZStar L (w+t+p) = cmZStar L (w+p) :=
      cm_zstar_period L _ _ (by simpa using ht)
    have hv : cmZStar L (c*(w+t)) = cmZStar L (c*w) :=
      cm_zstar_period L _ _ (by simpa [mul_add] using hm t ht)
    simp only [f,hu,hv]
  have hb := (IsZLattice.isCompact_range_of_periodic L.lattice f hd.continuous hp).isBounded
  have hz : f 0 = 0 := by
    have he : cmZStar L 0 = 0 := by simp [cmZStar]
    simp [f,zeta_kernel_sum L c s hf,he]
  exact sub_eq_zero.mp ((hd.apply_eq_apply_of_bounded hb z 0).trans hz)

include hs hc hm hf hn in
/-- The ℘ trace includes the assigned zero at each lattice point,
because the regularized zeta summand has derivative zero there. -/
theorem cm_x_dist (z : ℂ) :
    (∑ p ∈ s, ℘[L] (z+p)) = c^2 * ℘[L] (c*z) := by
  have h := trace_deriv L hs c hc hm s hf hn z
  simp only [cm_z_dist L hs c hc hm s hf hn,sub_self,Finset.sum_neg_distrib] at h
  have he := h.unique (hasDerivAt_const z (0:ℂ))
  linear_combination -he

end
end Paper20
