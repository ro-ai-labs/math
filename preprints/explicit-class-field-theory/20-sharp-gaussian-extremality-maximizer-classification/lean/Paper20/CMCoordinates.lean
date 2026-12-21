import Paper3.CMFiber
import Paper20.CMValues
import Paper20.CMDuplication
import Paper20.CMCompletion
import Paper20.CMPeriod
import Paper20.CMSurjective
import Paper20.CMSquare

/-! Identification of the coordinate functions with actual elliptic
functions on the complex torus. Values at the origin are assigned zero. -/
namespace Paper20
open Paper7 Complex
open scoped PeriodPair
noncomputable section

theorem cm_embed_add (a b : GInt) : cmEmbed (gadd a b) = cmEmbed a + cmEmbed b := by
  simp only [cmEmbed,gadd,Int.cast_add]
  ring

theorem cm_embed_neg (a : GInt) : cmEmbed (gneg a) = -cmEmbed a := by
  simp only [cmEmbed,gneg,Int.cast_neg]
  ring

theorem cm_embed_sub (a b : GInt) : cmEmbed (gsub a b) = cmEmbed a - cmEmbed b := by
  simp only [cmEmbed,gsub,Int.cast_sub]
  ring

theorem cm_embed_mul (a b : GInt) : cmEmbed (gmul a b) = cmEmbed a * cmEmbed b := by
  simp only [cmEmbed,gmul,Int.cast_sub,Int.cast_add,Int.cast_mul]
  ring_nf
  rw [I_sq]
  ring

open scoped Classical in
def cmParam (L : PeriodPair) (z : ℂ) : Option (ℂ × ℂ) :=
  if z ∈ L.lattice then none else some (℘[L] z,℘'[L] z)

theorem cm_param_add (L : PeriodPair) (z : ℂ) (l : L.lattice) :
    cmParam L (z+l) = cmParam L z := by
  have hh : z + l ∈ L.lattice ↔ z ∈ L.lattice :=
    ⟨fun h => by simpa using sub_mem h l.2,fun h => add_mem h l.2⟩
  unfold cmParam
  rw [L.weierstrassP_add_coe,L.derivWeierstrassP_add_coe]
  split_ifs <;> first | rfl | tauto

theorem cm_param_neg (L : PeriodPair) (z : ℂ) :
    cmParam L (-z) = cmNeg (cmParam L z) := by
  have hh : -z ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.neg_mem_iff
  unfold cmParam
  rw [L.weierstrassP_neg,L.derivWeierstrassP_neg]
  split_ifs <;> first | rfl | tauto

theorem cm_param_some (L : PeriodPair) (z x y : ℂ) :
    cmParam L z = some (x,y) ↔ z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  by_cases h : z ∈ L.lattice <;> simp [cmParam,h]

/-- The normalized periods and a preimage of the marked point both exist. -/
theorem cm_marked :
    ∃ (L : PeriodPair) (u : ℂ), L.ω₂ = I * L.ω₁ ∧ L.g₂ = 4 ∧ L.g₃ = 0 ∧
      cmParam L u = cmPoint 1 := by
  obtain ⟨L,hs,h2,h3⟩ := cm_square
  obtain ⟨u,hn,hx,hy⟩ := cm_wp_lift L I (2-2*I) (by
    norm_num [h2,h3,Complex.ext_iff,pow_succ])
  exact ⟨L,u,hs,h2,h3,(cm_param_some _ _ _ _).mpr ⟨hn,hx,hy⟩⟩

private lemma half_iff (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (z : ℂ) (hz : z ∉ L.lattice) : ℘'[L] z = 0 ↔ 2*z ∈ L.lattice := by
  refine ⟨fun hy => ?_,cm_wp_half L z⟩
  by_contra hn
  have hh := cm_wp_double L h2 h3 z hz hn
  have hc := cm_curve L h2 h3 z hz
  rw [hy,zero_pow (by decide : 2 ≠ 0),zero_mul,eq_comm,sq_eq_zero_iff] at hh
  rw [hy] at hc
  have hx : ℘[L] z = 0 := by linear_combination hc/8 + (℘[L] z/2)*hh
  simp [hx] at hh

private lemma completed_half (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice)
    (ht : 2*z ∈ L.lattice) : cmCompleted L z = 0 := by
  have hh := cmCompleted_add L (-z) (by simpa using hz) ⟨2*z,ht⟩
  rw [show -z + ((⟨2*z,ht⟩ : L.lattice) : ℂ) = z by change -z + 2*z = z; ring,
    cmCompleted_neg] at hh
  exact CharZero.eq_neg_self_iff.mp hh

theorem cm_three_lifts (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (u : ℂ) (hu : cmParam L u = cmPoint 1) (hi : ℘[L] ((1+I)*u) = 1)
    (hn : (1+I)*u ∉ L.lattice) :
    cmParam L (2*u) = cmPoint 2 ∧ cmParam L ((1+I)*u) = cmPoint 5 ∧
      2*((1+I)*u) ∈ L.lattice := by
  obtain ⟨hz,hx,hy⟩ := (cm_param_some L u I (2-2*I)).mp hu
  have h2u : 2*u ∉ L.lattice := by
    rw [← half_iff L h2 h3 _ hz,hy]
    norm_num [Complex.ext_iff]
  have hd := cm_wp_double L h2 h3 u hz h2u
  rw [hx,hy,I_sq] at hd
  have he : ℘[L] (2*u) = 0 := by
    have hh : (2-2*I)^2 ≠ 0 := pow_ne_zero _ (by norm_num [Complex.ext_iff])
    exact (mul_eq_zero.mp (hd.trans (by norm_num))).resolve_left hh
  have hf : ℘'[L] (2*u) = 0 := by
    apply sq_eq_zero_iff.mp
    rw [cm_curve L h2 h3 _ h2u,he]
    norm_num
  have hg : ℘'[L] ((1+I)*u) = 0 := by
    apply sq_eq_zero_iff.mp
    rw [cm_curve L h2 h3 _ hn,hi]
    norm_num
  exact ⟨(cm_param_some _ _ _ _).mpr ⟨h2u,he,hf⟩,(cm_param_some _ _ _ _).mpr ⟨hn,hi,hg⟩,
    (half_iff L h2 h3 _ hn).mp hg⟩

private lemma torsion_x (a : Fin 8) (x y : ℂ) (h : cmPoint a = some (x,y)) (hy : y ≠ 0) :
    x^2 + 1 = 0 := by
  fin_cases a <;> simp [cmPoint] at h <;> obtain ⟨rfl,rfl⟩ := h <;>
    first | contradiction | norm_num [I_sq]

/-- Oddness fixes all half-period values. At the points of order four,
the tangent formula expresses the completed zeta value in coordinates. -/
theorem cm_zeta_value (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (z : ℂ) (a : Fin 8) (ha : cmParam L z = cmPoint a) :
    cmZStar L z = cmZ (cmPoint a) := by
  rw [← ha]
  by_cases hz : z ∈ L.lattice
  · simp [cmParam,cmZStar,cmZ,hz]
  simp only [cmZStar,cmParam,hz,ite_false,cmZ]
  by_cases hy : ℘'[L] z = 0
  · rw [completed_half L _ hz ((half_iff L h2 h3 _ hz).mp hy)]
    simp [hy]
  have hn := mt (cm_wp_half L z) hy
  have hx := torsion_x a (℘[L] z) (℘'[L] z) (ha.symm.trans (by simp [cmParam,hz])) hy
  have hd := cm_wp_double L h2 h3 _ hz hn
  rw [hx,zero_pow (by decide : 2 ≠ 0)] at hd
  have he := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ hy)
  have ht : ℘'[L] (2*z) = 0 := by
    apply sq_eq_zero_iff.mp
    rw [cm_curve L h2 h3 _ hn,he]
    norm_num
  have hf := cm_wp_tangent L h2 h3 (cm_wp_double L h2 h3) (cmZeta L) (cmZeta_neg L)
    (cmZeta_hasDerivAt L) _ hz hn
  rw [← cmCompleted_double,completed_half _ _ hn ((half_iff L h2 h3 _ hn).mp ht)] at hf
  field_simp at hf ⊢
  linear_combination -hf

end
end Paper20
