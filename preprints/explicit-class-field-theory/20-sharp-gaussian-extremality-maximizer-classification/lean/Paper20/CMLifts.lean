import Paper20.CMCoordinates
import Paper20.CMGaussianDup
import Paper20.CMSquare

/-! A single analytic argument above U gives compatible arguments
for the whole torsion subgroup, with the same residue indexing as
the algebraic word evaluator. -/
namespace Paper20
open Paper7 Complex
open scoped PeriodPair

/-- Short representatives for the Gaussian residues in Paper 07. -/
def cmRep (a : Fin 8) : GInt :=
  ![(0,0),(1,0),(2,0),(-1,0),(0,1),(1,1),(0,-1),(-1,1)] a

theorem cm_rep (a : Fin 8) : idx8 (cmRep a) = a := by
  revert a
  decide

private lemma rotate (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    cmParam L (I*z) = cmI (cmParam L z) := by
  by_cases hz : z ∈ L.lattice <;>
    simp [cmParam,cm_lattice_i L hs,hz,cm_wp_i L hs,cm_deriv_wp_i L hs,cmI]

private lemma off_lattice (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁)
    (u : ℂ) (hx : ℘[L] u = I) : (1+I)*u ∉ L.lattice := by
  intro h
  have he := L.weierstrassP_sub_coe u ⟨(1+I)*u,h⟩
  change ℘[L] (u-(1+I)*u) = ℘[L] u at he
  rw [show u-(1+I)*u = -(I*u) by ring,L.weierstrassP_neg,cm_wp_i L hs,hx] at he
  norm_num [Complex.ext_iff] at he

private lemma residues (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁)
    (u : ℂ) (hu : cmParam L u = cmPoint 1) (h2 : cmParam L (2*u) = cmPoint 2)
    (h5 : cmParam L ((1+I)*u) = cmPoint 5) (a : Fin 8) :
    cmParam L (cmEmbed (cmRep a)*u) = cmPoint a := by
  have h4 : cmParam L (I*u) = cmPoint 4 := by rw [rotate _ hs,hu,cm_rotate]; rfl
  have h3 : cmParam L (-u) = cmPoint 3 := by rw [cm_param_neg,hu,cm_neg]; rfl
  have h6 : cmParam L (-(I*u)) = cmPoint 6 := by rw [cm_param_neg,h4,cm_neg]; rfl
  have h7 : cmParam L ((-1+I)*u) = cmPoint 7 := by
    rw [show (-1+I)*u = I*((1+I)*u) by rw [← mul_assoc,mul_add,I_mul_I]; ring,
      rotate _ hs,h5,cm_rotate]
    rfl
  fin_cases a <;> norm_num [cmRep,cmEmbed,hu,h2,h3,h4,h5,h6,h7]
  simp [cmParam,cmPoint]

private lemma difference (q : GInt) :
    ∃ b : GInt, gsub q (cmRep (idx8 q)) = gmul b (2,2) := by
  have h : ∀ a : Fin 8, add8 a (neg8 a) = 0 := by decide
  rw [← cm_ann,cm_generate,idx8_gsub,cm_rep,h]
  rfl

private lemma periodic (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁)
    (u : ℂ) (h : 2*((1+I)*u) ∈ L.lattice) (q : GInt) :
    cmEmbed q*u - cmEmbed (cmRep (idx8 q))*u ∈ L.lattice := by
  obtain ⟨b,hb⟩ := difference q
  rw [← sub_mul,← cm_embed_sub,hb,cm_embed_mul]
  have hi := (cm_lattice_i L hs _).mpr h
  have hg := L.lattice.add_mem (L.lattice.smul_mem b.1 h) (L.lattice.smul_mem b.2 hi)
  rw [zsmul_eq_mul,zsmul_eq_mul] at hg
  convert hg using 1
  norm_num [cmEmbed]
  ring

/-- All Gaussian multiples of one analytic lift of U evaluate to
the indexed algebraic points, including the origin. -/
theorem cm_lift (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (u : ℂ) (hu : cmParam L u = cmPoint 1) (q : GInt) :
    cmParam L (cmEmbed q*u) = cmPoint (idx8 q) := by
  obtain ⟨hu',hx,_⟩ := (cm_param_some L u I (2-2*I)).mp hu
  have hn := off_lattice L hs u hx
  have hi : ℘[L] ((1+I)*u) = 1 := by
    have hh := cm_wp_gaussian L h2 h3 u hu' hn
    rw [hx,mul_assoc (2:ℂ) I I,I_mul_I,I_sq] at hh
    linear_combination -hh/2
  obtain ⟨h2u,h5,h⟩ := cm_three_lifts L h2 h3 u hu hi hn
  have hk := periodic L hs u h q
  have he := cm_param_add L (cmEmbed (cmRep (idx8 q))*u) ⟨_,hk⟩
  rw [show cmEmbed q*u = cmEmbed (cmRep (idx8 q))*u +
    ((⟨_,hk⟩ : L.lattice) : ℂ) by
      exact (add_sub_cancel _ _).symm, he]
  exact residues L hs u hu h2u h5 _

end Paper20
