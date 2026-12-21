import Paper20.CMFiber
import Paper20.CMIndex

namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

private def lmul (L : PeriodPair) (c : ℂ) (hm : cmEnd L c) :
    L.lattice →ₗ[ℤ] L.lattice where
  toFun t := ⟨c*t,hm _ t.2⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' n x := Subtype.ext (by
    change c*(n • (x:ℂ)) = n • (c*(x:ℂ))
    simp only [zsmul_eq_mul,mul_left_comm])

private theorem det_mul (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a : GInt) (hm : cmEnd L (cmEmbed a)) :
    LinearMap.det (lmul L (cmEmbed a) hm) = a.1^2 + a.2^2 := by
  let f := lmul L (cmEmbed a) hm
  let b := L.latticeBasis
  have h0 : f (b 0) = a.1 • b 0 + a.2 • b 1 := by
    apply Subtype.ext
    change cmEmbed a * (L.latticeBasis 0 : ℂ) =
      a.1 • (L.latticeBasis 0 : ℂ) + a.2 • (L.latticeBasis 1 : ℂ)
    simp only [L.latticeBasis_zero,L.latticeBasis_one,cmEmbed,hs,zsmul_eq_mul]
    ring
  have h1 : f (b 1) = (-a.2) • b 0 + a.1 • b 1 := by
    apply Subtype.ext
    change cmEmbed a * (L.latticeBasis 1 : ℂ) =
      (-a.2) • (L.latticeBasis 0 : ℂ) + a.1 • (L.latticeBasis 1 : ℂ)
    simp only [L.latticeBasis_zero,L.latticeBasis_one,cmEmbed,hs,zsmul_eq_mul]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  change LinearMap.det f = _
  rw [← LinearMap.det_toMatrix b,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,h0,h1,Module.Basis.repr_self]
  ring

/-- Kernel points represented by the period lattice modulo its c-multiple.
The index is computed over the integers using the two period vectors. -/
theorem cm_kernel_exists (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a : GInt) (hc : cmEmbed a ≠ 0) :
    ∃ s : Finset ℂ, cmFiber L (cmEmbed a) 0 s ∧
      (s.card : ℂ) = cmEmbed a * star (cmEmbed a) := by
  let c := cmEmbed a
  let hm := cm_end_embed L hs a
  let f := lmul L c hm
  have hinj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (mul_left_cancel₀ hc (congrArg Subtype.val he))
  let N := LinearMap.range f
  let Q := L.lattice ⧸ N
  have hn : (Nat.card Q : ℂ) = c * star c := by
    have hh := cm_index _ f hinj
    change (LinearMap.det f).natAbs = Nat.card Q at hh
    rw [← hh,show LinearMap.det f = _ from det_mul L hs a hm]
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (by positivity)]
    simp [c,cmEmbed]
    ring_nf
    rw [I_sq]
    ring
  have : Finite Q := Nat.finite_of_card_ne_zero (fun he => by
    rw [he,Nat.cast_zero] at hn
    exact (mul_ne_zero hc (by simpa [c] using hc)) hn.symm)
  let : Fintype Q := Fintype.ofFinite Q
  let rep (x : Q) : ℂ := (Quotient.out x : L.lattice) / c
  have hr (q : Q) : c * rep q = (Quotient.out q : L.lattice) := mul_div_cancel₀ _ hc
  have he (t : ℂ) (ht : c*t ∈ L.lattice) (q : Q) :
      t - rep q ∈ L.lattice ↔ Submodule.Quotient.mk (p := N) ⟨c*t,ht⟩ = q := by
    conv_rhs => rhs; rw [← Submodule.Quotient.mk_out q]
    rw [Submodule.Quotient.eq]
    constructor
    · intro h
      refine ⟨⟨t-rep q,h⟩,Subtype.ext ?_⟩
      change c*(t-rep q) = c*t - (Quotient.out q : L.lattice)
      rw [mul_sub,hr]
    · rintro ⟨x,hx⟩
      have hh := congrArg Subtype.val hx
      change c*(x:ℂ) = c*t - (Quotient.out q : L.lattice) at hh
      rw [← hr,← mul_sub] at hh
      rw [← mul_left_cancel₀ hc hh]
      exact x.2
  have hi : Function.Injective rep := by
    intro x y heq
    have hh := congrArg (c * ·) heq
    rw [hr,hr] at hh
    have hq := congrArg (Submodule.Quotient.mk (p := N)) (Subtype.ext hh)
    simpa only [Submodule.Quotient.mk_out] using hq
  refine ⟨Finset.univ.image rep,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    rw [sub_zero,hr]
    exact (Quotient.out q : L.lattice).2
  · intro t ht
    rw [sub_zero] at ht
    let q : Q := Submodule.Quotient.mk (p := N) ⟨c*t,ht⟩
    refine ⟨rep q,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),(he t ht q).mpr rfl⟩,?_⟩
    rintro p ⟨hp,hp'⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    exact congrArg rep ((he t ht j).mp hp').symm
  · rw [Finset.card_image_of_injective _ hi,Finset.card_univ,← Nat.card_eq_fintype_card]
    exact hn

/-- Representatives of the kernel on the torus. All sums below are
independent of this choice. -/
def cmKer (L : PeriodPair) (c : ℂ) : Finset ℂ :=
  if h : ∃ s : Finset ℂ, cmFiber L c 0 s ∧ (s.card : ℂ) = c * star c
  then h.choose else ∅

theorem cm_ker (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a : GInt) (hc : cmEmbed a ≠ 0) :
    cmFiber L (cmEmbed a) 0 (cmKer L (cmEmbed a)) ∧
      ((cmKer L (cmEmbed a)).card : ℂ) = cmEmbed a * star (cmEmbed a) := by
  have hh := cm_kernel_exists L hs a hc
  rw [cmKer,dite_eq_left hh]
  exact hh.choose_spec

end
end Paper20
