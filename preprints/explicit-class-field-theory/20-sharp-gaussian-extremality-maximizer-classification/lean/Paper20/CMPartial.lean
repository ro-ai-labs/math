import Paper20.CMFiber
import Paper20.CMAddition

/-! Partial fraction expansions at the marked point.  The three half-periods
give the reciprocal of the logarithmic derivative.  The translates by
the divisor 2(O) − (U) − (−U) give the logarithmic derivative itself. -/
namespace Paper20
open Paper7 Complex
open scoped PeriodPair
noncomputable section

/-- Half the logarithmic derivative of ℘(z) − ℘(u). -/
def cmLog (L : PeriodPair) (u z : ℂ) : ℂ :=
  ℘'[L] z / (2*(℘[L] z - ℘[L] u))

private lemma reciprocal (x y Z : ℂ) (hc : y^2 = 4*x^3 - 4*x)
    (hx : ∀ j, x ≠ cmX (cmPoint (cmRoot j))) :
    (∑ j, cmResidue j * (Z + y/(2*(x - cmX (cmPoint (cmRoot j)))))) =
      (y/(2*(x-I)))⁻¹ := by
  have h0 : x ≠ 0 := hx 0
  have h1 : x-1 ≠ 0 := sub_ne_zero.mpr (hx 1)
  have h2 : x+1 ≠ 0 := by simpa using sub_ne_zero.mpr (show x ≠ -1 from hx 2)
  have hy : y ≠ 0 := by
    intro he
    have hh : x*(x-1)*(x+1) = 0 := by rw [he] at hc; linear_combination -hc/4
    exact mul_ne_zero (mul_ne_zero h0 h1) h2 hh
  rw [inv_div,Fin.sum_univ_three]
  norm_num [cmResidue,cmX,cmRoot,cmPoint]
  field_simp
  linear_combination 2*(x-I)*hc

private lemma half_data (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (j : Fin 3) :
    let t := cmEmbed (cmRep (cmRoot j))*u
    t ∉ L.lattice ∧ ℘[L] t = cmX (cmPoint (cmRoot j)) ∧ ℘'[L] t = 0 ∧
      cmZStar L t = 0 ∧ cmR L u j = cmResidue j := by
  have he := cm_lift L h.1 h.2.1 h.2.2.1 u h.2.2.2 (cmRep (cmRoot j))
  rw [cm_rep] at he
  have hz := cm_zeta_value L h.2.1 h.2.2.1 _ _ he
  have hp : cmPoint (cmRoot j) = some (cmX (cmPoint (cmRoot j)),0) := by
    fin_cases j <;> rfl
  rw [hp] at he hz
  obtain ⟨ht,hx,hy⟩ := (cm_param_some _ _ _ _).mp he
  obtain ⟨_,hu,_⟩ := (cm_param_some _ _ I (2-2*I)).mp h.2.2.2
  exact ⟨ht,hx,hy,by simpa [cmZ] using hz,by rw [cmR,hx,hu,cmResidue]⟩

/-- The reciprocal sum vanishes at all three points of the translating
divisor, including the origin. -/
theorem cm_partial_zero (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (k : Fin 3) :
    (∑ j : Fin 3, cmR L u j * cmZStar L
      (cmEmbed (cmRep (cmShift k))*u - cmEmbed (cmRep (cmRoot j))*u)) = 0 := by
  have hr (j : Fin 3) : cmR L u j = cmResidue j := (half_data L u h j).2.2.2.2
  have hz (a b : GInt) : cmZStar L (cmEmbed a*u - cmEmbed b*u) =
      cmZ (cmPoint (idx8 (gsub a b))) := by
    rw [← sub_mul,← cm_embed_sub]
    exact cm_zeta_value L h.2.1 h.2.2.1 _ _ (cm_lift L h.1 h.2.1 h.2.2.1 u h.2.2.2 _)
  have he : ∀ a j, idx8 (gsub (cmRep (cmShift a)) (cmRep (cmRoot j))) =
      (![![2,5,7],![3,6,4],![1,4,6]] : Fin 3 → Fin 3 → Fin 8) a j := by decide
  simp only [hr,hz,he]
  fin_cases k <;> norm_num [Fin.sum_univ_three,cmResidue,cmX,cmRoot,cmPoint,cmZ,
    Complex.ext_iff,pow_two,Complex.div_re,Complex.div_im,Complex.normSq_apply]

private lemma off_subgroup (L : PeriodPair) (u z : ℂ)
    (hne : ∀ a : GInt, z - cmEmbed a*u ∉ L.lattice) :
    z ∉ L.lattice ∧ ∀ a : GInt, cmEmbed a*u ∉ L.lattice → ℘[L] z ≠ ℘[L] (cmEmbed a*u) := by
  have hz : z ∉ L.lattice := by simpa [cmEmbed] using hne (0,0)
  have hn (a : GInt) (ha : cmEmbed a*u ∉ L.lattice) :
      ℘[L] z ≠ ℘[L] (cmEmbed a*u) := by
    intro he
    rcases (cm_wp_fiber_all L z _ hz ha).mp he with he | he
    · exact hne a he
    · exact hne (gneg a) (by rw [cm_embed_neg,neg_mul,sub_neg_eq_add]; exact he)
  exact ⟨hz,hn⟩

/-- All factors in the logarithmic derivative are regular and nonzero
away from the marked subgroup. -/
theorem cm_log_ne (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (z : ℂ) (hne : ∀ a : GInt, z - cmEmbed a*u ∉ L.lattice) :
    z ∉ L.lattice ∧ ℘[L] z ≠ ℘[L] u ∧ ℘'[L] z ≠ 0 ∧ cmLog L u z ≠ 0 := by
  obtain ⟨hz,hn⟩ := off_subgroup L u z hne
  obtain ⟨hu,_,_⟩ := (cm_param_some _ _ I (2-2*I)).mp h.2.2.2
  have hx : ℘[L] z ≠ ℘[L] u := by
    simpa [cmEmbed] using hn (1,0) (by simpa [cmEmbed] using hu)
  have hy : ℘'[L] z ≠ 0 := by
    intro he
    have hc := cm_curve L h.2.1 h.2.2.1 z hz
    rw [he] at hc
    obtain ⟨j,hj,_⟩ := (cm_roots (℘[L] z)).mp (by linear_combination -hc/4)
    obtain ⟨ht,hx',_⟩ := half_data L u h j
    exact hn _ ht (by rw [hx',hj,cmX])
  exact ⟨hz,hx,hy,div_ne_zero hy (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx))⟩

/-- The two Gaussian partial fraction identities away from the marked subgroup. -/
theorem cm_partial (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (z : ℂ) (hne : ∀ a : GInt, z - cmEmbed a*u ∉ L.lattice) :
    (∑ j : Fin 3, cmR L u j * cmZStar L (z - cmEmbed (cmRep (cmRoot j))*u)) =
      (cmLog L u z)⁻¹ ∧
    (∑ k : Fin 3, (cmWeight k : ℂ) * cmZStar L (z + cmEmbed (cmRep (cmShift k))*u)) =
      -2 * cmLog L u z := by
  obtain ⟨hz,hn⟩ := off_subgroup L u z hne
  have hsub (t : ℂ) (ht : t ∉ L.lattice) (hx : ℘[L] z ≠ ℘[L] t) :
      cmZStar L (z-t) = cmZStar L z - cmZStar L t +
        (℘'[L] z + ℘'[L] t)/(2*(℘[L] z - ℘[L] t)) := by
    rw [sub_eq_add_neg,cm_z_add_all L z (-t) hz
      (by simpa using ht) (by rwa [L.weierstrassP_neg]),
      cm_zstar_neg,L.weierstrassP_neg,L.derivWeierstrassP_neg,sub_neg_eq_add,← sub_eq_add_neg]
  obtain ⟨hu,hx,_⟩ := (cm_param_some _ _ I (2-2*I)).mp h.2.2.2
  constructor
  · have hd (j : Fin 3) : ℘[L] z ≠ cmX (cmPoint (cmRoot j)) := by
      obtain ⟨ht,he,_⟩ := half_data L u h j
      rw [← he]
      exact hn _ ht
    rw [cmLog,hx,← reciprocal _ _ (cmZStar L z) (cm_curve L h.2.1 h.2.2.1 z hz) hd]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨ht,he,hy,hZ,hr⟩ := half_data L u h j
    rw [hr,hsub _ ht (hn _ ht),hZ,he,hy,sub_zero,add_zero]
  · have hd : ℘[L] z ≠ ℘[L] u := by
      simpa [cmEmbed] using hn (1,0) (by simpa [cmEmbed] using hu)
    norm_num [Fin.sum_univ_three,cmWeight,cmRep,cmShift,cmEmbed]
    rw [← sub_eq_add_neg z u,hsub _ hu hd,cm_z_add_all L z u hz hu hd,cmLog]
    ring

end
end Paper20
