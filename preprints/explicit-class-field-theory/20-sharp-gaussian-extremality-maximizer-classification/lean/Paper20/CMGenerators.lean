import Paper20.CMPhi

/-! Generator identities for the shifted symbol. For a unit multiplier,
the kernel has a single representative, which need only be congruent
to zero. This also handles the origin term in the cost. -/
namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

private lemma cost_shift (L : PeriodPair) (r x y q : ℂ) (hq : cmEnd L q) :
    cmCost L r x (q*x+y) = cmCost L r x y := by
  by_cases hx : x ∈ L.lattice
  · rw [cmCost,cmCost,cm_x_period L (q*x+y) y (by simpa using hq _ hx)]
  simp [cmCost,cmDelta,hx]

private lemma prod_shear (L : PeriodPair) (a c x y q : ℂ) (hq : cmEnd L q)
    (gc : cmGood L c) :
    cmProd L (a+q*c) c x y = cmProd L a c x (q*x+y) := by
  unfold cmProd
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  congr 1
  apply cm_zstar_period
  rw [show (a+q*c)*(x/c+p)+y - (a*(x/c+p)+(q*x+y)) = q*(c*p) by
    have hc := gc.1
    field_simp
    ring]
  exact hq _ (cm_ker_mem L c gc _ hp)

/-- Left translation by the upper unipotent matrix with parameter q. -/
theorem cm_phi_shear (L : PeriodPair) (a b c d x y q : ℂ) (hq : cmEnd L q)
    (gc : c ≠ 0 → cmGood L c) (det : a*d-b*c=1) :
    cmPhi L (a+q*c) (b+q*d) c d x y = -cmCost L q x y + cmPhi L a b c d x (q*x+y) := by
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero,add_zero,sub_zero] at det ⊢
    rw [cmPhi,cmPhi,ite_eq_left rfl,ite_eq_left rfl,
      show a*(b+q*d) = q+a*b by linear_combination q*det,cm_cost_add,cost_shift L _ _ _ q hq]
    ring
  rw [cmPhi,cmPhi,ite_eq_right hc,ite_eq_right hc,prod_shear L _ _ _ _ q hq (gc hc),
    show (a+q*c)/c = q+a/c by field_simp; ring,
    show (a+q*c)*x+c*y = a*x+c*(q*x+y) by ring,
    show (b+q*d)*x+d*y = b*x+d*(q*x+y) by ring,
    cm_cost_add,cost_shift L _ _ _ q hq]
  ring

private lemma unit_kernel (L : PeriodPair) (u v : ℂ) (hu : cmGood L u)
    (hv : cmEnd L v) (huv : u*v = 1) :
    ∃ p : ℂ, p ∈ L.lattice ∧ cmKer L u = {p} := by
  obtain ⟨p,⟨hp,he⟩,huniq⟩ := hu.2.2.1.2 0 (by simp)
  have hp0 : p ∈ L.lattice := by simpa using he
  refine ⟨p,hp0,Finset.ext fun t => ?_⟩
  rw [Finset.mem_singleton]
  constructor
  · intro ht
    have h := hv _ (cm_ker_mem L u hu t ht)
    rw [← mul_assoc,mul_comm v u,huv,one_mul] at h
    exact huniq t ⟨ht,sub_mem (zero_mem _) h⟩
  · rintro rfl
    exact hp

private lemma unit_cost (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (u v t x y : ℂ) (hu : cmGood L u) (hv : cmEnd L v) (ht : cmEnd L t) (huv : u*v = 1) :
    cmCost L (t/u) (u*y) (-v*x+t*y) = cmCost L (u*t) y x := by
  obtain ⟨p,hp,hker⟩ := unit_kernel L u v hu hv huv
  have hn : u * conj u = 1 := by
    have h := hu.2.2.2.symm
    rw [hker,Finset.card_singleton,Nat.cast_one] at h
    exact h
  have hx (z : ℂ) : ℘[L] z = u^2 * ℘[L] (u*z) := by
    have h := cm_trace_x L hs u hu z
    rwa [hker,Finset.sum_singleton,cm_x_period L (z+p) z (by simpa using hp)] at h
  have hz : cmZStar L y = u * cmZStar L (u*y) := by
    have h := cm_trace_z L hs u hu y
    rwa [hker,Finset.sum_singleton,cm_zstar_period L (y+p) y (by simpa using hp)] at h
  have hf : cmFStar L y = u^2 * cmFStar L (u*y) := by
    rw [cmFStar,cmFStar,hz,hx y]
    ring
  have h₀ := hu.1
  have he : conj (t/u)*cmFStar L (u*y) = conj (u*t)*cmFStar L y := by
    rw [map_div₀,map_mul,hf,show conj u = 1/u by rw [eq_div_iff h₀,mul_comm,hn]]
    field_simp
  rw [cmCost,cmCost,he]
  have hm : u*y ∈ L.lattice ↔ y ∈ L.lattice := by
    refine ⟨fun h => ?_,hu.2.1 y⟩
    have h' := hv _ h
    rwa [← mul_assoc,mul_comm v u,huv,one_mul] at h'
  by_cases hy : y ∈ L.lattice
  · have h' := hx (-v*x)
    rw [show u*(-v*x) = -x by linear_combination -x*huv,L.weierstrassP_neg] at h'
    rw [cm_x_period L (-v*x+t*y) (-v*x) (by simpa using ht _ hy),h']
    simp only [cmDelta,hm,hy,ite_true]
    field_simp
  simp [cmDelta,hm,hy]

private lemma phi_zero (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (u v t x y : ℂ) (hu : cmGood L u) (hv : cmEnd L v) (ht : cmEnd L t) (huv : u*v = 1) :
    cmPhi L 0 (-v) u t x y = cmZStar L x * cmZStar L y - cmCost L (u*t) y x := by
  have hprod : cmProd L 0 u x y = cmZStar L x * cmZStar L y := by
    simp only [cmProd,zero_mul,zero_add,← Finset.sum_mul,cm_trace_z L hs u hu,
      mul_div_cancel₀ _ hu.1]
    have h := hu.1
    field_simp
  rw [cmPhi,ite_eq_right hu.1,hprod,zero_mul,zero_add,unit_cost L hs u v t x y hu hv ht huv]
  simp [cmCost]

/-- Left translation by the inversion matrix, when one entry of the
first column is zero. Both cases reduce to a unit kernel. -/
theorem cm_phi_boundary (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a b c d x y : ℂ) (_ha : cmEnd L a) (hb : cmEnd L b) (_hc : cmEnd L c) (hd : cmEnd L d)
    (ga : a ≠ 0 → cmGood L a) (gc : c ≠ 0 → cmGood L c)
    (det : a*d-b*c=1) (hz : a = 0 ∨ c = 0) :
    cmPhi L (-c) (-d) a b x y =
      cmZStar L x * cmZStar L y + cmPhi L a b c d y (-x) := by
  rcases hz with rfl | rfl
  · have h : c*(-b) = 1 := by linear_combination det
    have hc : c ≠ 0 := left_ne_zero_of_mul_eq_one h
    have hv : cmEnd L (-b) := fun z hz => by rw [neg_mul]; exact neg_mem (hb z hz)
    have he := phi_zero L hs c (-b) d y (-x) (gc hc) hv hd h
    rw [neg_neg,cm_zstar_neg,cm_cost_even] at he
    rw [cmPhi,ite_eq_left rfl,neg_mul_neg,he]
    ring
  · have h : a*d = 1 := by simpa using det
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one h
    rw [neg_zero,phi_zero L hs a d b x y (ga ha) hd hb h,
      cmPhi,ite_eq_left rfl,cm_cost_even_right]
    ring

end
end Paper20
