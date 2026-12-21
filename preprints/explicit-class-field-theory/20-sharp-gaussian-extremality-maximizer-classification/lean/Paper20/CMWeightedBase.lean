import Paper20.CMFiber

/-! Primary Gaussian multipliers fix the marked subgroup.  The three
exceptional pairs have weights 4, 1, 1.  The weighted translates of ℘
at these pairs are 1, −2, −2 and cancel. -/
namespace Paper20
open Paper7 Complex
open scoped PeriodPair Classical
noncomputable section

def cmU (u : ℂ) (k : Fin 3) : ℂ := cmEmbed (cmRep (cmShift k))*u

def cmT (u : ℂ) (j : Fin 3) : ℂ := cmEmbed (cmRep (cmRoot j))*u

theorem cm_primary_fix (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (a : GInt) (ha : IsPrimary a) (q : GInt) :
    cmEmbed a * (cmEmbed q*u) - cmEmbed q*u ∈ L.lattice := by
  have he : ∀ i, add8 (mul8 1 i) (neg8 i) = 0 := by decide
  rw [← mul_assoc,← cm_embed_mul,← sub_mul,← cm_embed_sub,(cm_analytic_tables L u h _).1,
    idx8_gsub,idx8_gmul,show idx8 a = 1 from ha,he]

theorem cm_primary_ne (a : GInt) (ha : IsPrimary a) : cmEmbed a ≠ 0 := by
  intro he
  simp [cmEmbed,Complex.ext_iff] at he
  have h0 : a = (0,0) := Prod.ext he.1 he.2
  rw [h0] at ha
  exact (by decide : ¬ IsPrimary (0,0)) ha

theorem cm_start_ne (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (j k : Fin 3) :
    cmU u k - cmT u j ∉ L.lattice := by
  have he : ∀ a b, add8 (cmShift a) (neg8 (cmRoot b)) ≠ 0 := by decide
  rw [cmU,cmT,← sub_mul,← cm_embed_sub,(cm_analytic_tables L u h _).1,idx8_gsub,cm_rep,cm_rep]
  exact he k j

private lemma shift_root (a j : Fin 3) : idx8 (gsub (cmRep (cmShift a)) (cmRep (cmRoot j))) =
    (![![2,5,7],![3,6,4],![1,4,6]] : Fin 3 → Fin 3 → Fin 8) a j := by
  revert a j
  decide

private lemma weighted_wp (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (k : Fin 3) :
    (∑ j : Fin 3, cmR L u j * ℘[L] (cmT u j - cmU u k)) = (if k = 0 then 1 else -2) := by
  have hr (j : Fin 3) : cmR L u j = cmResidue j := by
    have hh := (cm_analytic_residue L u h j).symm.trans (cm_residue_table j)
    exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) ((div_left_inj₀ I_ne_zero).mp hh)
  have hx (a b : GInt) : ℘[L] (cmEmbed b*u - cmEmbed a*u) =
      cmX (cmPoint (idx8 (gsub a b))) := by
    rw [← L.weierstrassP_neg,neg_sub,← sub_mul,← cm_embed_sub]
    have he := (cm_analytic_tables L u h (gsub a b)).2.1
    rw [cm_wp_table] at he
    exact (mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) he).symm
  simp only [cmU,cmT,hr,hx,shift_root]
  fin_cases k <;> norm_num [Fin.sum_univ_three,cmResidue,cmX,cmRoot,cmPoint,
    Complex.ext_iff,pow_two,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem cm_exceptional (L : PeriodPair) (u : ℂ) (h : cmMarked L u) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, cmR L u j * cmWeight k * cmWeight l *
      (if cmU u k + cmU u l ∈ L.lattice then ℘[L] (cmT u j - cmU u k) else 0)) = 0 := by
  have he (k l : Fin 3) : cmU u k + cmU u l ∈ L.lattice ↔ k+l = 0 := by
    rw [cmU,cmU,← add_mul,← cm_embed_add,(cm_analytic_tables L u h _).1,idx8_gadd,cm_rep,cm_rep]
    revert k l
    decide
  rw [Finset.sum_comm]
  apply Eq.trans (b := ∑ k : Fin 3, (cmWeight k : ℂ)^2 * (if k = 0 then 1 else -2))
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← weighted_wp L u h k,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    fin_cases k <;> norm_num [Fin.sum_univ_three,he,cmWeight]
    ring
  norm_num [Fin.sum_univ_three,cmWeight]

end
end Paper20
