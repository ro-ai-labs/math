import Paper3.TorusBasic
import Paper3.CMIndex

/-! The index of multiplication on an arbitrary period lattice.
The determinant computed in an integral period basis is the product
of the complex multiplier and its conjugate. -/
namespace Paper3
open Paper20 Complex
open scoped ComplexConjugate Classical
noncomputable section

private def latticeMul (L : PeriodPair) (c : endRing L) : L.lattice →ₗ[ℤ] L.lattice where
  toFun t := ⟨(c:ℂ)*t,c.property _ t.2⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' n x := Subtype.ext (by
    change (c:ℂ)*(n • (x:ℂ)) = n • ((c:ℂ)*(x:ℂ))
    simp only [zsmul_eq_mul,mul_left_comm])

private theorem area_ne_zero (L : PeriodPair) :
    L.ω₁ * conj L.ω₂ - L.ω₂ * conj L.ω₁ ≠ 0 := by
  intro h
  have hn : L.ω₁ ≠ 0 := by
    intro he
    exact L.ω₁_div_two_notMem_lattice (by simp [he])
  have hr : ((L.ω₂/L.ω₁).re : ℂ) = L.ω₂/L.ω₁ := by
    apply Complex.conj_eq_iff_re.mp
    rw [map_div₀,div_eq_div_iff (by simpa using hn) hn,mul_comm]
    exact sub_eq_zero.mp h
  have he := LinearIndependent.pair_iff.mp L.indep (L.ω₂/L.ω₁).re (-1) (by
    rw [real_smul,hr,div_mul_cancel₀ _ hn,neg_one_smul,add_neg_cancel])
  norm_num at he

private theorem det_mul (L : PeriodPair) (c : endRing L) :
    ((LinearMap.det (latticeMul L c) : ℤ) : ℂ) = (c:ℂ) * star (c:ℂ) := by
  let f := latticeMul L c
  let B := L.latticeBasis
  obtain ⟨a,b,h0⟩ := PeriodPair.mem_lattice.mp (c.property _ L.ω₁_mem_lattice)
  obtain ⟨d,e,h1⟩ := PeriodPair.mem_lattice.mp (c.property _ L.ω₂_mem_lattice)
  have he0 : f (B 0) = a • B 0 + b • B 1 := by
    apply Subtype.ext
    change (c:ℂ) * (L.latticeBasis 0 : ℂ) =
      a • (L.latticeBasis 0 : ℂ) + b • (L.latticeBasis 1 : ℂ)
    simpa only [L.latticeBasis_zero,L.latticeBasis_one,zsmul_eq_mul] using h0.symm
  have he1 : f (B 1) = d • B 0 + e • B 1 := by
    apply Subtype.ext
    change (c:ℂ) * (L.latticeBasis 1 : ℂ) =
      d • (L.latticeBasis 0 : ℂ) + e • (L.latticeBasis 1 : ℂ)
    simpa only [L.latticeBasis_zero,L.latticeBasis_one,zsmul_eq_mul] using h1.symm
  have hd : LinearMap.det f = a*e - d*b := by
    rw [← LinearMap.det_toMatrix B,Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply,he0,he1,Module.Basis.repr_self]
  have ha : (c:ℂ) * star (c:ℂ) * (L.ω₁ * conj L.ω₂ - L.ω₂ * conj L.ω₁) =
      (c:ℂ)*L.ω₁*conj ((c:ℂ)*L.ω₂) - (c:ℂ)*L.ω₂*conj ((c:ℂ)*L.ω₁) := by
    rw [star_def,map_mul,map_mul]
    ring
  change ((LinearMap.det f : ℤ) : ℂ) = _
  apply mul_right_cancel₀ (area_ne_zero L)
  rw [ha,← h0,← h1,hd]
  simp only [map_add,map_mul,map_intCast,Int.cast_sub,Int.cast_mul]
  ring

/-- Kernel points are represented by the period lattice modulo its
c-multiple, divided by c. The index is the squared complex modulus. -/
theorem kernel_exists (L : PeriodPair) (c : endRing L) (hc : c ≠ 0) :
    ∃ s : Finset ℂ, cmFiber L (c:ℂ) 0 s ∧ (s.card : ℂ) = (c:ℂ) * star (c:ℂ) := by
  have hne : (c:ℂ) ≠ 0 := fun h => hc (Subtype.ext h)
  let f := latticeMul L c
  have hinj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val he))
  let N := LinearMap.range f
  let Q := L.lattice ⧸ N
  have hn : (Nat.card Q : ℂ) = (c:ℂ) * star (c:ℂ) := by
    have hh := cm_index _ f hinj
    change (LinearMap.det f).natAbs = Nat.card Q at hh
    have hd : ((LinearMap.det f : ℤ) : ℂ) = (c:ℂ) * star (c:ℂ) := det_mul L c
    have hp : 0 ≤ LinearMap.det f := by
      have hre := congrArg Complex.re hd
      rw [intCast_re,star_def,mul_conj,ofReal_re] at hre
      have hr : 0 ≤ ((LinearMap.det f : ℤ) : ℝ) := hre.symm ▸ normSq_nonneg _
      exact_mod_cast hr
    rw [← hh,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hp,hd]
  have : Finite Q := Nat.finite_of_card_ne_zero (fun he => by
    rw [he,Nat.cast_zero] at hn
    exact (mul_ne_zero hne (by simpa using hne)) hn.symm)
  let : Fintype Q := Fintype.ofFinite Q
  let rep (x : Q) : ℂ := (Quotient.out x : L.lattice) / (c:ℂ)
  have hr (q : Q) : (c:ℂ) * rep q = (Quotient.out q : L.lattice) := mul_div_cancel₀ _ hne
  have he (t : ℂ) (ht : (c:ℂ)*t ∈ L.lattice) (q : Q) :
      t - rep q ∈ L.lattice ↔ Submodule.Quotient.mk (p := N) ⟨(c:ℂ)*t,ht⟩ = q := by
    conv_rhs => rhs; rw [← Submodule.Quotient.mk_out q]
    rw [Submodule.Quotient.eq]
    constructor
    · intro h
      refine ⟨⟨t-rep q,h⟩,Subtype.ext ?_⟩
      change (c:ℂ)*(t-rep q) = (c:ℂ)*t - (Quotient.out q : L.lattice)
      rw [mul_sub,hr]
    · rintro ⟨x,hx⟩
      have hh := congrArg Subtype.val hx
      change (c:ℂ)*(x:ℂ) = (c:ℂ)*t - (Quotient.out q : L.lattice) at hh
      rw [← hr,← mul_sub] at hh
      rw [← mul_left_cancel₀ hne hh]
      exact x.2
  have hi : Function.Injective rep := by
    intro x y heq
    have hh := congrArg ((c:ℂ) * ·) heq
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
    let q : Q := Submodule.Quotient.mk (p := N) ⟨(c:ℂ)*t,ht⟩
    refine ⟨rep q,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),(he t ht q).mpr rfl⟩,?_⟩
    rintro p ⟨hp,hp'⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    exact congrArg rep ((he t ht j).mp hp').symm
  · rw [Finset.card_image_of_injective _ hi,Finset.card_univ,← Nat.card_eq_fintype_card]
    exact hn

end
end Paper3
