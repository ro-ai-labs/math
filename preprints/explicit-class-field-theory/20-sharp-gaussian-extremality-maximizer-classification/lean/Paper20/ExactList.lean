import Paper20.DiskMax

/-! The short list for a Gaussian multiple of five. We work with matrix
lifts, so both primitivity conditions are built into the two determinants. -/
namespace Paper20
open Paper7

def listLift (c : GInt) (M : SL2Zi) : Prop :=
  IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧ ∃ P : SL2Zi,
    5 ≤ gnorm P.c * gnorm (P.inv * M).c ∧ gnorm P.c * gnorm (P.inv * M).c ≤ 37

noncomputable def listMax (c : GInt) : ℝ :=
  sSup (insert ((dirBase c:ℝ)/20) {v : ℝ | ∃ M, listLift c M ∧ v = |(KPlusMat M:ℝ)|})

theorem list_le_iff (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) (t : ℝ) :
    listMax c ≤ t ↔ (dirBase c:ℝ)/20 ≤ t ∧
      ∀ M : SL2Zi, listLift c M → |(KPlusMat M:ℝ)| ≤ t := by
  let S := insert ((dirBase c:ℝ)/20) {v : ℝ | ∃ M, listLift c M ∧ v = |(KPlusMat M:ℝ)|}
  have hb : BddAbove S := by
    refine ⟨max ((dirBase c:ℝ)/20) (diskMax c), ?_⟩
    rintro _ (rfl | ⟨M,⟨ha,he,ho,_⟩,rfl⟩)
    · exact le_max_left _ _
    · exact (disk_lift_le c hc hN M ha he ho).trans (le_max_right _ _)
  constructor
  · intro ht
    exact ⟨(le_csSup hb (Set.mem_insert _ _)).trans ht, fun M hm =>
      (le_csSup hb (Set.mem_insert_of_mem _ ⟨M,hm,rfl⟩)).trans ht⟩
  rintro ⟨hl,hu⟩
  apply csSup_le (s := S) ⟨_,Set.mem_insert _ _⟩
  rintro _ (rfl | ⟨M,hm,rfl⟩)
  · exact hl
  · exact hu M hm

theorem list_base_le (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    (dirBase c:ℝ)/20 ≤ listMax c :=
  ((list_le_iff _ hc hN _).mp le_rfl).1

theorem list_lift_le (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (M : SL2Zi) (hm : listLift c M) : |(KPlusMat M:ℝ)| ≤ listMax c :=
  ((list_le_iff _ hc hN _).mp le_rfl).2 M hm

theorem list_le_disk (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    listMax c ≤ diskMax c := by
  refine (list_le_iff _ hc hN _).mpr ⟨?_,fun M h =>
    disk_lift_le c hc hN M h.1 h.2.1 h.2.2.1⟩
  obtain ⟨M,ha,he,ho,h⟩ := dir_base_attained c hc hN
  refine le_trans ?_ (disk_lift_le _ hc hN M ha he ho)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 20), mul_comm]
  exact_mod_cast h.ge

end Paper20
