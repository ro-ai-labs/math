import Paper20.ProductAxis
import Paper20.SharpClassification

/-! The second maximum, taken over actual primary matrix lifts. -/
namespace Paper20
open Paper7

noncomputable def diskMax (c : GInt) : ℝ :=
  sSup {v : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
    ¬ InS5 M.a c ∧ v = |(KPlusMat M : ℝ)|}

theorem disk_le_iff (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) (t : ℝ) :
    diskMax c ≤ t ↔ ∀ M : SL2Zi, IsPrimary M.a → M.c = c → ¬ InS5 M.a c →
      |(KPlusMat M : ℝ)| ≤ t := by
  let S := {v : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
    ¬ InS5 M.a c ∧ v = |(KPlusMat M : ℝ)|}
  have hb : BddAbove S := by
    refine ⟨(MVal c : ℝ), ?_⟩
    rintro _ ⟨M, ha, he, _, rfl⟩
    subst c
    exact_mod_cast sharp_maximum M ha hc hN.le
  constructor
  · intro ht M ha he ho
    exact (le_csSup hb (show |(KPlusMat M : ℝ)| ∈ S from ⟨M,ha,he,ho,rfl⟩)).trans ht
  intro h
  obtain ⟨M,ha,he,ho,_⟩ := dir_base_attained c hc hN
  apply csSup_le (s := S) ⟨_, M,ha,he,ho,rfl⟩
  rintro _ ⟨A,hA,hE,hO,rfl⟩
  exact h A hA hE hO

theorem disk_lift_le (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (M : SL2Zi) (ha : IsPrimary M.a) (he : M.c = c) (ho : ¬ InS5 M.a c) :
    |(KPlusMat M : ℝ)| ≤ diskMax c :=
  (disk_le_iff c hc hN _).mp le_rfl M ha he ho

theorem disk_base (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    |(c.2 : ℝ)|/4 ≤ diskMax c := by
  obtain ⟨M,ha,he,ho,h⟩ := dir_base_attained c hc hN
  apply le_trans _ (disk_lift_le c hc hN M ha he ho)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  unfold dirBase eps4 at h
  exact_mod_cast (show |c.2| ≤ |KPlusMat M| * 4 by split at h <;> omega)

-- Norms 5,13,17,37 are prime. The only possible proper divisor of 9
-- greater than one is 3, which is not a sum of two squares.
private lemma short_inverse (c w : GInt)
    (hw : gnorm w = 5 ∨ gnorm w = 9 ∨ gnorm w = 13 ∨ gnorm w = 17 ∨ gnorm w = 37)
    (hd : ¬ GDiv w c) : ∃ d : GInt, GInvCong c w d := by
  obtain ⟨h,⟨a,ha⟩,⟨b,hb⟩⟩ := egcdG_spec w c
  generalize egcdG w c = e at h ha hb
  have hn := congrArg gnorm ha
  rw [gnorm_mul] at hn
  have ht := gnorm_nonneg e.1
  have hu := gnorm_nonneg a
  have hn1 : gnorm a ≠ 1 := by
    intro he
    apply hd
    refine ⟨gmul b (gconj a), ?_⟩
    rw [hb,ha,gmul_comm e.1 b,gmul_assoc,gmul_comm e.1 a,← gmul_assoc (gconj a),
      gmul_comm (gconj a),gmul_conj_self,he,one_gmul]
  have hg : gnorm e.1 = 1 := by
    have hh : gnorm e.1 ≤ 37 := by
      have : 1 ≤ gnorm a := by
        by_contra! hz
        rw [show gnorm a = 0 by omega, mul_zero] at hn
        omega
      nlinarith [show gnorm w ≤ 37 by omega]
    have hn3 : gnorm e.1 ≠ 3 := by
      obtain ⟨⟨x,y⟩,d⟩ := e
      simp only [gnorm]
      have hsq (z : ℤ) : z*z = 0 ∨ z*z = 1 ∨ 4 ≤ z*z := by
        by_cases h : -1 ≤ z ∧ z ≤ 1
        · obtain ⟨_,_⟩ := h
          interval_cases z <;> decide
        rcases not_and_or.mp h with h | h
        · right; right; nlinarith [mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) (show 2 ≤ -z by omega)]
        · right; right; exact mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) (show 2 ≤ z by omega)
      have := hsq x
      have := hsq y
      omega
    generalize gnorm e.1 = n at *
    interval_cases n <;> omega
  refine ⟨gmul e.2.1 (gconj e.1), gneg (gmul e.2.2 (gconj e.1)), ?_⟩
  have he := congrArg (fun z => gmul z (gconj e.1)) h
  rw [gmul_conj_self,hg] at he
  ext <;> [have hh := congrArg Prod.fst he; have hh := congrArg Prod.snd he] <;>
    (simp only [gadd, gmul, gsub, gconj, gneg] at hh ⊢; linarith)

theorem disk_direct (c w : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c)
    (hw : gnorm w = 5 ∨ gnorm w = 9 ∨ gnorm w = 13 ∨ gnorm w = 17 ∨ gnorm w = 37)
    (hd : ¬ GDiv w c) :
    let v := gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)
    |((c.1*v.1+c.2*v.2 : ℤ) : ℝ)| / (4 * (gnorm w : ℝ)) ≤ diskMax c + 5 := by
  obtain ⟨M,ha,he,_,ho,h⟩ :=
    product_witness c w hc hN (by omega) (by omega) (short_inverse c w hw hd)
  exact sub_le_iff_le_add.mp (h.trans (disk_lift_le c hc (by omega) M ha he ho))

end Paper20
