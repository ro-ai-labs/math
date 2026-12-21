import Paper20.CMReciprocity
import Paper20.CMGenerators

namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

private theorem prod_flip (L : PeriodPair) (a c x y : ℂ) (ha : cmGood L a)
    (hc : cmGood L c) : cmProd L (-a) c x y = -cmProd L a c (-x) y := by
  let g (t : ℂ) := cmZStar L (-x/c+t) * cmZStar L (a*(-x/c+t)+y)
  have hg (t s : ℂ) (h : t-s ∈ L.lattice) : g t = g s := by
    have hh : -x/c+t-(-x/c+s) ∈ L.lattice := by simpa using h
    have h' : a*(-x/c+t)+y - (a*(-x/c+s)+y) ∈ L.lattice := by
      rw [add_sub_add_right_eq_sub]
      exact cm_end_sub L a _ _ ha.2.1 hh
    simp only [g,cm_zstar_period _ _ _ hh,cm_zstar_period _ _ _ h']
  have he := cm_ker_map L c hc (-·)
    (fun p hp => by simpa using neg_mem (cm_ker_mem L c hc _ hp))
    (fun p q h => by simpa [sub_eq_add_neg,add_comm] using neg_mem h) g hg
  rw [cmProd,cmProd,← neg_div,← he,← Finset.sum_neg_distrib]
  refine congrArg (· / c) (Finset.sum_congr rfl fun p _ => ?_)
  dsimp only [g]
  rw [show -x/c + -p = -(x/c+p) by ring,cm_zstar_neg]
  simp only [mul_neg,neg_mul,neg_neg]

private theorem s_regular (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (a b c d x y : ℂ) (hdet : a*d-b*c=1)
    (ha : cmGood L a) (hc : cmGood L c) (hac : cmGood L (a*c))
    (hb : cmEnd L b) (hd : cmEnd L d) :
    cmPhi L (-c) (-d) a b x y =
      cmZStar L x * cmZStar L y + cmPhi L a b c d y (-x) := by
  have hr := cm_reciprocity L hs a b c d y (-x) hdet ha hc hac hb hd
  rw [cm_zstar_neg,cm_cost_even L (c/a)] at hr
  have hm : d/c = 1/(a*c) + b/a := by
    have := ha.1
    have := hc.1
    field_simp
    linear_combination hdet
  rw [cmPhi,cmPhi,ite_eq_right ha.1,ite_eq_right hc.1,prod_flip L c a x y hc ha,
    neg_div,cm_cost_neg,show -c*x+a*y = a*y+c*(-x) by ring,
    show -d*x+b*y = b*y+d*(-x) by ring,hm,cm_cost_add]
  linear_combination -hr

theorem cm_det (M : SL2Zi) :
    cmEmbed M.a * cmEmbed M.d - cmEmbed M.b * cmEmbed M.c = 1 := by
  rw [← cm_embed_mul,← cm_embed_mul,← cm_embed_sub,M.det_eq]
  simp [cmEmbed]

def cmPhiMat (L : PeriodPair) (M : SL2Zi) (x y : ℂ) : ℂ :=
  cmPhi L (cmEmbed M.a) (cmEmbed M.b) (cmEmbed M.c) (cmEmbed M.d) x y

private theorem left_s (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (M : SL2Zi) (x y : ℂ) :
    cmPhiMat L (SL2Zi.S*M) x y = cmZStar L x * cmZStar L y + cmPhiMat L M y (-x) := by
  have hh (q : GInt) : cmEmbed (gmul (0,0) q) = 0 := by simp [cmEmbed,gmul]
  have hi (q : GInt) : cmEmbed (gmul (1,0) q) = cmEmbed q := by simp [cmEmbed,gmul]
  have hn (q : GInt) : cmEmbed (gmul (-1,0) q) = -cmEmbed q := by simp [cmEmbed,gmul]; ring
  change cmPhi L (cmEmbed (gadd (gmul (0,0) M.a) (gmul (-1,0) M.c)))
    (cmEmbed (gadd (gmul (0,0) M.b) (gmul (-1,0) M.d)))
    (cmEmbed (gadd (gmul (1,0) M.a) (gmul (0,0) M.c)))
    (cmEmbed (gadd (gmul (1,0) M.b) (gmul (0,0) M.d))) x y = _
  simp only [cm_embed_add,hh,hi,hn,zero_add,add_zero,cmPhiMat]
  by_cases hz : cmEmbed M.a = 0 ∨ cmEmbed M.c = 0
  · exact cm_phi_boundary L hs _ _ _ _ _ _ (cm_end_embed L hs _) (cm_end_embed L hs _)
      (cm_end_embed L hs _) (cm_end_embed L hs _) (cm_good L hs _) (cm_good L hs _) (cm_det M) hz
  obtain ⟨ha,hc⟩ := not_or.mp hz
  have hac := cm_good L hs (gmul M.a M.c) (by rw [cm_embed_mul]; exact mul_ne_zero ha hc)
  rw [cm_embed_mul] at hac
  exact s_regular L hs _ _ _ _ _ _ (cm_det M) (cm_good L hs _ ha) (cm_good L hs _ hc)
    hac (cm_end_embed L hs _) (cm_end_embed L hs _)

private theorem left_t (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (M : SL2Zi) (x y : ℂ) (q : GInt) :
    cmPhiMat L (SL2Zi.T q*M) x y =
      cmStep L (.T q) x y + cmPhiMat L M x (cmEmbed q*x+y) := by
  have ht : cmStep L (.T q) x y = -cmCost L (cmEmbed q) x y := by
    by_cases h : x ∈ L.lattice
    · have h0 := L.weierstrassP_coe ⟨x,h⟩
      change ℘[L] x = 0 at h0
      simp [cmStep,cmCost,cmFStar,cmDelta,cmZStar,h,h0]
    simp [cmStep,cmCost,cmFStar,cmDelta,h]
  change cmPhi L (cmEmbed (gadd (gmul (1,0) M.a) (gmul q M.c)))
    (cmEmbed (gadd (gmul (1,0) M.b) (gmul q M.d)))
    (cmEmbed (gadd (gmul (0,0) M.a) (gmul (1,0) M.c)))
    (cmEmbed (gadd (gmul (0,0) M.b) (gmul (1,0) M.d))) x y = _
  simp only [cm_embed_add,cm_embed_mul,show cmEmbed (1,0) = 1 by simp [cmEmbed],
    show cmEmbed (0,0) = 0 by simp [cmEmbed],one_mul,zero_mul,zero_add,ht,cmPhiMat]
  exact cm_phi_shear L _ _ _ _ _ _ _ (cm_end_embed L hs _) (cm_good L hs _) (cm_det M)

/-- No torsion or genericity restriction on the input row. -/
theorem cm_phi_word (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (w : List SL2Zi.Gen) (x y : ℂ) :
    cmPhiMat L (SL2Zi.wordMat w) x y = cmWord L w x y := by
  induction w generalizing x y with
  | nil =>
    change cmPhi L (cmEmbed (1,0)) (cmEmbed (0,0)) (cmEmbed (0,0)) (cmEmbed (1,0)) x y = 0
    simp [cmPhi,cmCost,cmEmbed]
  | cons s w ih =>
    cases s with
    | S =>
      change cmPhiMat L (SL2Zi.S * SL2Zi.wordMat w) x y = _
      rw [left_s L hs,ih]
      rfl
    | T q =>
      change cmPhiMat L (SL2Zi.T q * SL2Zi.wordMat w) x y = _
      rw [left_t L hs,ih]
      rfl

private theorem cocycle_word (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (w : List SL2Zi.Gen) (N : SL2Zi) (x y : ℂ) :
    let M := SL2Zi.wordMat w
    cmPhiMat L (M*N) x y = cmPhiMat L M x y +
      cmPhiMat L N (cmEmbed M.a*x+cmEmbed M.c*y) (cmEmbed M.b*x+cmEmbed M.d*y) := by
  induction w generalizing x y with
  | nil =>
    have h := cm_phi_word L hs [] x y
    change cmPhiMat L 1 x y = 0 at h
    change cmPhiMat L (1*N) x y = cmPhiMat L 1 x y +
      cmPhiMat L N (cmEmbed (1,0)*x+cmEmbed (0,0)*y) (cmEmbed (0,0)*x+cmEmbed (1,0)*y)
    rw [SL2Zi.one_mul',h]
    simp [cmEmbed]
  | cons s w ih =>
    let M := SL2Zi.wordMat w
    change cmPhiMat L (SL2Zi.genMat s*M*N) x y = cmPhiMat L (SL2Zi.genMat s*M) x y + _
    rw [SL2Zi.mul_assoc']
    cases s with
    | S =>
      change cmPhiMat L (SL2Zi.S*(M*N)) x y = cmPhiMat L (SL2Zi.S*M) x y + _
      rw [left_s L hs,left_s L hs,ih,add_assoc]
      refine congrArg (HAdd.hAdd _) (congrArg (HAdd.hAdd _) (congrArg₂ (cmPhiMat L N) ?_ ?_))
      · change _ = cmEmbed (gadd (gmul (0,0) M.a) (gmul (-1,0) M.c))*x +
          cmEmbed (gadd (gmul (1,0) M.a) (gmul (0,0) M.c))*y
        simp only [cm_embed_add,cm_embed_mul,M,show cmEmbed (0,0) = 0 by simp [cmEmbed],
          show cmEmbed (1,0) = 1 by simp [cmEmbed],show cmEmbed (-1,0) = -1 by simp [cmEmbed]]
        ring
      · change _ = cmEmbed (gadd (gmul (0,0) M.b) (gmul (-1,0) M.d))*x +
          cmEmbed (gadd (gmul (1,0) M.b) (gmul (0,0) M.d))*y
        simp only [cm_embed_add,cm_embed_mul,M,show cmEmbed (0,0) = 0 by simp [cmEmbed],
          show cmEmbed (1,0) = 1 by simp [cmEmbed],show cmEmbed (-1,0) = -1 by simp [cmEmbed]]
        ring
    | T q =>
      change cmPhiMat L (SL2Zi.T q*(M*N)) x y = cmPhiMat L (SL2Zi.T q*M) x y + _
      rw [left_t L hs,left_t L hs,ih,add_assoc]
      refine congrArg (HAdd.hAdd _) (congrArg (HAdd.hAdd _) (congrArg₂ (cmPhiMat L N) ?_ ?_))
      · change _ = cmEmbed (gadd (gmul (1,0) M.a) (gmul q M.c))*x +
          cmEmbed (gadd (gmul (0,0) M.a) (gmul (1,0) M.c))*y
        simp only [cm_embed_add,cm_embed_mul,M,show cmEmbed (0,0) = 0 by simp [cmEmbed],
          show cmEmbed (1,0) = 1 by simp [cmEmbed]]
        ring
      · change _ = cmEmbed (gadd (gmul (1,0) M.b) (gmul q M.d))*x +
          cmEmbed (gadd (gmul (0,0) M.b) (gmul (1,0) M.d))*y
        simp only [cm_embed_add,cm_embed_mul,M,show cmEmbed (0,0) = 0 by simp [cmEmbed],
          show cmEmbed (1,0) = 1 by simp [cmEmbed]]
        ring

/-- The shifted Sczech cocycle for every row on every square torus. -/
theorem cm_phi_cocycle (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (M N : SL2Zi) (x y : ℂ) :
    cmPhiMat L (M*N) x y = cmPhiMat L M x y +
      cmPhiMat L N (cmEmbed M.a*x+cmEmbed M.c*y) (cmEmbed M.b*x+cmEmbed M.d*y) := by
  simpa only [wordMat_factorSL2] using cocycle_word L hs (factorSL2 M) N x y

end
end Paper20
