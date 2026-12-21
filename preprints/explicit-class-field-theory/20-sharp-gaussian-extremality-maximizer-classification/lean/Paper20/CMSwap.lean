import Paper20.CMDescent

namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

/-- The shifted reciprocity formula already cancels the three costs
at the matrix level. The second matrix exchanges the entries of the
first column and negates and exchanges those of the second. -/
theorem cm_phi_swap (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a b c d x y : ℂ) (hdet : a*d-b*c=1)
    (ha : cmGood L a) (hc : cmGood L c) (hac : cmGood L (a*c))
    (hb : cmEnd L b) (hd : cmEnd L d) :
    cmPhi L a b c d x y + cmPhi L c (-d) a (-b) y x = cmZStar L x * cmZStar L y := by
  have he := cm_reciprocity L hs a b c d x y hdet ha hc hac hb hd
  have hm : d/c = 1/(a*c) + b/a := by
    have := ha.1
    have := hc.1
    field_simp
    linear_combination hdet
  rw [cmPhi,cmPhi,ite_eq_right hc.1,ite_eq_right ha.1,
    show c*y+a*x = a*x+c*y by ring,show -d*y + -b*x = -(b*x+d*y) by ring,
    cm_cost_even_right,neg_div,cm_cost_neg,hm,cm_cost_add]
  linear_combination he

private theorem half_t (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (j : Fin 3) :
    cmT u j + cmT u j ∈ L.lattice := by
  rw [cmT,← add_mul,← cm_embed_add,(cm_analytic_tables L u h _).1,idx8_gadd,cm_rep]
  revert j
  decide

private theorem z_cancel (L : PeriodPair) (u : ℂ) (h : cmMarked L u) (j : Fin 3) :
    ∑ k : Fin 3, (cmWeight k : ℂ) * cmZStar L (cmU u k - cmT u j) = 0 := by
  have he (z : ℂ) : cmZStar L (-z-cmT u j) = -cmZStar L (z-cmT u j) := by
    rw [← cm_zstar_neg]
    apply cm_zstar_period
    convert neg_mem (half_t L u h j) using 1
    ring
  have hz : cmZStar L (0-cmT u j) = 0 :=
    CharZero.eq_neg_self_iff.mp (by simpa only [neg_zero] using he 0)
  have h0 : cmU u 0 = 0 := by change cmEmbed (0,0)*u = 0; simp [cmEmbed]
  have h2 : cmU u 2 = -cmU u 1 := by
    change cmEmbed (-1,0)*u = -(cmEmbed (1,0)*u)
    simp [cmEmbed]
  rw [Fin.sum_univ_three,h0,h2,he,hz]
  norm_num [cmWeight]

private theorem weighted_swap (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (M N : SL2Zi) (he : ∀ x y, cmPhiMat L M x y + cmPhiMat L N y x =
      cmZStar L x * cmZStar L y) :
    cmTranslated L u (cmEmbed M.a) (cmEmbed M.b) (cmEmbed M.c) (cmEmbed M.d) +
    cmTranslated L u (cmEmbed N.a) (cmEmbed N.b) (cmEmbed N.c) (cmEmbed N.d) = 0 := by
  rw [cmTranslated,cmTranslated,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h' (k l : Fin 3) :
      cmPhiMat L M (cmU u k-cmT u j) (cmT u j+cmU u l) +
      cmPhiMat L N (cmU u l-cmT u j) (cmT u j+cmU u k) =
        cmZStar L (cmU u k-cmT u j) * cmZStar L (cmT u j+cmU u l) := by
    rw [← he]
    refine congrArg (HAdd.hAdd _) (cm_phi_period L h.1 N _ _ _ _ ?_ ?_)
    · convert neg_mem (half_t L u h j) using 1
      ring
    · convert half_t L u h j using 1
      ring
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Eq.trans (b := ∑ k : Fin 3, ∑ l : Fin 3,
    ((cmWeight k:ℂ)*cmZStar L (cmU u k-cmT u j)) *
    (-8*cmR L u j/I*cmWeight l*cmZStar L (cmT u j+cmU u l)))
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have heq := h' k l
    unfold cmPhiMat at heq
    linear_combination (-8*cmR L u j/I*cmWeight k*cmWeight l)*heq
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ => by rw [← Finset.sum_mul,z_cancel L u h,zero_mul]

/-- Antisymmetry of Paper 03's elliptic ratio sums on primary
Gaussian columns, obtained before invoking the integer evaluator. -/
theorem cm_d_reciprocity (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    cmD L u (cmEmbed M.a) (cmEmbed M.c) / cmEmbed M.c +
    cmD L u (cmEmbed M.c) (cmEmbed M.a) / cmEmbed M.a = 0 := by
  let N : SL2Zi := ⟨M.c,gneg M.d,M.a,gneg M.b,by
    rw [← M.det_eq]
    ext <;> simp only [gsub,gmul,gneg] <;> ring⟩
  have hg := cm_good L h.1 (gmul M.a M.c) (by
    rw [cm_embed_mul]
    exact mul_ne_zero (cm_primary_ne _ ha) (cm_primary_ne _ hc))
  rw [cm_embed_mul] at hg
  have he (x y : ℂ) : cmPhiMat L M x y + cmPhiMat L N y x = cmZStar L x * cmZStar L y := by
    simp only [cmPhiMat,N,cm_embed_neg]
    exact cm_phi_swap L h.1 _ _ _ _ x y (cm_det M)
      (cm_good L h.1 _ (cm_primary_ne _ ha)) (cm_good L h.1 _ (cm_primary_ne _ hc))
      hg (cm_end_embed L h.1 _) (cm_end_embed L h.1 _)
  have hw := weighted_swap L u h M N he
  rw [cm_translated L u h M ha hc,cm_translated L u h N hc ha] at hw
  change 32 * cmD L u (cmEmbed M.a) (cmEmbed M.c) / (I * cmEmbed M.c) +
    32 * cmD L u (cmEmbed M.c) (cmEmbed M.a) / (I * cmEmbed M.a) = 0 at hw
  apply mul_left_cancel₀ (show (32:ℂ)/I ≠ 0 by exact div_ne_zero (by norm_num) I_ne_zero)
  rw [mul_zero,← hw]
  ring

end
end Paper20
