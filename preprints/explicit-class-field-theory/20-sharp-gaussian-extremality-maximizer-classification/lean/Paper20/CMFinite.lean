import Paper20.CMShifted
import Paper20.CMTranslate
import Paper20.CMTotal

namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

/-- The same weighted sum, first evaluated on complex arguments along
a word and then by division points of its matrix. -/
theorem cm_word_translated (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁)
    (u : ℂ) (w : List SL2Zi.Gen) :
    let M := SL2Zi.wordMat w
    cmTotal L u SL2Mod8.one w =
      cmTranslated L u (cmEmbed M.a) (cmEmbed M.b) (cmEmbed M.c) (cmEmbed M.d) := by
  dsimp only
  unfold cmTotal cmTranslated
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  have hi : cmEmbed (cmRep 1) = 1 := by
    change cmEmbed (1,0) = 1
    simp [cmEmbed]
  have hz : cmEmbed (cmRep 0) = 0 := by
    change cmEmbed (0,0) = 0
    simp [cmEmbed]
  simp only [cmTwistWord,SL2Mod8.one,hi,hz,zero_mul,one_mul,zero_add,add_zero,← cm_phi_word L hs]
  rfl

/-- Paper 03's finite sum coincides with the integer of Paper 20.
The expression on the left uses ℘ and ℘' on the actual kernel. -/
theorem cm_d_symbol (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    cmD L u (cmEmbed M.a) (cmEmbed M.c) / (4*I*cmEmbed M.c) = (KPlusMat M : ℂ) := by
  have he := cm_symbol L u h (factorSL2 M) (by rwa [wordMat_factorSL2]) (by rwa [wordMat_factorSL2])
  rw [cm_word_translated L h.1,wordMat_factorSL2,cm_translated L u h M ha hc] at he
  rw [← he]
  ring

/-- The exact maximum for the explicit division-point formula. -/
theorem cm_d_maximum (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (c : GInt) (hc : IsPrimary c) (hN : 5 ≤ gnorm c) :
    IsGreatest {v : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      v = ‖cmD L u (cmEmbed M.a) (cmEmbed c) / (4*I*cmEmbed c)‖} (MVal c : ℝ) := by
  constructor
  · obtain ⟨M,ha,he,_,hm⟩ := MVal_attained_on_units c hc
    subst c
    refine ⟨M,ha,rfl,?_⟩
    rw [cm_d_symbol L u h M ha hc,← hm]
    simp
  · rintro v ⟨M,ha,he,rfl⟩
    subst c
    rw [cm_d_symbol L u h M ha hc]
    simp only [Complex.norm_intCast]
    exact_mod_cast sharp_maximum M ha hc hN

theorem cm_d_disk (L : PeriodPair) (u : ℂ) (h : cmMarked L u)
    (c : GInt) (hc : IsPrimary c) :
    sSup {v : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      v = ‖cmD L u (cmEmbed M.a) (cmEmbed c) / (4*I*cmEmbed c)‖} = diskMax c := by
  unfold diskMax
  congr 1
  ext v
  constructor
  · rintro ⟨M,ha,he,ho,rfl⟩
    subst c
    exact ⟨M,ha,rfl,ho,by rw [cm_d_symbol L u h M ha hc]; simp⟩
  · rintro ⟨M,ha,he,ho,rfl⟩
    subst c
    exact ⟨M,ha,rfl,ho,by rw [cm_d_symbol L u h M ha hc]; simp⟩

end
end Paper20
