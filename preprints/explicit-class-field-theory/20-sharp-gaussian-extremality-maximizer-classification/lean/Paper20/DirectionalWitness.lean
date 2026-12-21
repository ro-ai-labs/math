import Paper20.SharpFive
import Paper20.DirectionalAttainment

/-!
For moduli coprime to five above norm 32, every term in the directional
maximum has a primary witness outside S₅. At smaller admissible norms
the base term suffices. The lower bound extends to moduli for which
only the prime of the required sign is invertible. Two real progressions
realize opposite endpoint errors.
-/

namespace Paper20
open Paper7

private lemma dir_small_max (c : GInt) (hc : IsPrimary c)
    (hN : 5 < gnorm c) (h5 : gnorm c % 5 ≠ 0) (hu : gnorm c ≤ 32) :
    dirMax c = dirBase c := by
  obtain ⟨x,y⟩ := c
  obtain ⟨hx,hx'⟩ : -6 < x ∧ x < 6 := by simp only [gnorm] at hu; constructor <;> nlinarith
  obtain ⟨hy,hy'⟩ : -6 < y ∧ y < 6 := by simp only [gnorm] at hu; constructor <;> nlinarith
  interval_cases x <;> interval_cases y <;> revert hc hN h5 hu <;> decide

private def dirWitness (c : GInt) (v : ℤ) : Prop :=
  ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧ 20*|KPlusMat M| = v

private lemma dir_witness_max {c : GInt} {u v : ℤ}
    (hu : dirWitness c u) (hv : dirWitness c v) : dirWitness c (max u v) := by
  rcases le_total u v with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma dir_peak_witness (c : GInt) (hc : IsPrimary c)
    (hN : 32 < gnorm c) (hd : ¬ GDiv (1,2) c) : dirWitness c (dirPeak c) := by
  have h (inv : Bool) : dirWitness c |dirValue c inv| := by
    obtain ⟨M, ha, he, hk, hv⟩ := dir_peak_lift_of_not_dvd c hc hd inv
    refine ⟨M, ha, he, ?_, ?_⟩
    · rw [← he] at hN hk ⊢
      exact dir_peak_outside M hN inv hk
    · rw [← hv, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 20)]
  exact dir_witness_max (h false) (h true)

private lemma dir_conj_primary {c : GInt} (hc : IsPrimary c) : IsPrimary (gconj c) := by
  unfold IsPrimary at hc ⊢
  rw [idx8_gconj, hc]; decide

private lemma dir_witness_conj (c : GInt) {v : ℤ} (hc' : IsPrimary (gconj c))
    (hw : dirWitness (gconj c) v) : dirWitness c v := by
  obtain ⟨M, ha, he, hn, hv⟩ := hw
  rw [← he] at hc' hn
  obtain ⟨ha', _, hneg, hout⟩ := dir_conj_symbol M ha hc'
  have he' : (conjMat M).c = c := by
    change gconj M.c = c
    rw [he]; simp [gconj]
  refine ⟨conjMat M, ha', he', he' ▸ hout hn, ?_⟩
  rw [hneg, abs_neg, hv]

private lemma dir_coprime {c : GInt} (h5 : gnorm c % 5 ≠ 0) : ¬ GDiv (1,2) c := by
  rintro ⟨q,hq⟩
  rw [hq, gnorm_mul, show gnorm (1,2) = 5 from rfl] at h5
  omega

/-- An admissible class attains the largest candidate value. At small
norm the base witness suffices. -/
theorem dir_attained (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c)
    (h5 : gnorm c % 5 ≠ 0) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧ 20*|KPlusMat M| = dirMax c := by
  have hb : dirWitness c (dirBase c) := dir_base_attained c hc hN
  rcases le_or_gt (gnorm c) 32 with hu | hl
  · rw [dir_small_max c hc hN h5 hu]
    exact hb
  unfold dirMax
  rw [ite_eq_right (by omega)]
  refine dir_witness_max hb (dir_witness_max (dir_peak_witness c hc hl (dir_coprime h5)) ?_)
  have hc' := dir_conj_primary hc
  exact dir_witness_conj c hc' (dir_peak_witness (gconj c) hc'
    (by rwa [gnorm_conj]) (dir_coprime (by rwa [gnorm_conj])))

private lemma dir_forward (c : GInt) (hc : IsPrimary c) (hN : 32 < gnorm c)
    (hs : (c.1-1) * c.2 ≤ 0) (hd : ¬ GDiv (1,2) c) :
    ∃ v, dirWitness c v ∧ dirHeight c - 16 ≤ v := by
  have hb : dirWitness c (dirBase c) := dir_base_attained c hc (by omega)
  refine ⟨_, dir_witness_max hb (dir_peak_witness c hc hN hd), ?_⟩
  have hb' : 5 * |c.2| ≤ dirBase c := by unfold dirBase eps4; split <;> omega
  have hp : 4*|c.1-1| + 2*|c.2| - 16 ≤ dirPeak c := by
    apply le_max_of_le_left
    unfold dirValue
    simp only [Bool.false_eq_true, ite_false]
    rcases mul_nonpos_iff.mp hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      split_ifs <;> simp only [abs_eq_max_neg] <;> omega
  unfold dirHeight
  omega

/-- Only one prime above five needs to be invertible for this lower bound,
provided its sign makes the two coordinates reinforce each other. -/
theorem dir_aligned_attained (c : GInt) (hc : IsPrimary c) (hN : 32 < gnorm c)
    (hor : ((c.1-1) * c.2 ≤ 0 ∧ ¬ GDiv (1,2) c) ∨
           (0 ≤ (c.1-1) * c.2 ∧ ¬ GDiv (1,-2) c)) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      dirHeight c - 16 ≤ 20 * |KPlusMat M| := by
  suffices h : ∃ v, dirWitness c v ∧ dirHeight c - 16 ≤ v by
    obtain ⟨v, ⟨M, ha, he, hn, hv⟩, hle⟩ := h
    exact ⟨M, ha, he, hn, hv.symm ▸ hle⟩
  rcases hor with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · exact dir_forward c hc hN hs hd
  have hc' := dir_conj_primary hc
  have hs' : ((gconj c).1-1) * (gconj c).2 ≤ 0 := by
    simpa only [gconj, mul_neg, neg_nonpos] using hs
  have hd' : ¬ GDiv (1,2) (gconj c) := by
    rintro ⟨q,hq⟩
    refine hd ⟨gconj q, ?_⟩
    ext <;> [have he := congrArg Prod.fst hq; have he := congrArg Prod.snd hq] <;>
      (simp only [gconj, gmul] at he ⊢; linarith)
  obtain ⟨v, hw, hle⟩ := dir_forward (gconj c) hc' (by rwa [gnorm_conj]) hs' hd'
  exact ⟨v, dir_witness_conj c hc' hw, by simpa only [dirHeight, gconj, abs_neg] using hle⟩

private lemma dir_real (x : ℤ) (hx : x % 20 = 17) (hN : 32 < x*x) :
    let c : GInt := (x,0)
    IsPrimary c ∧ 5 < gnorm c ∧ gnorm c % 5 ≠ 0 ∧
      dirMax c = |4*(x-1)+16| ∧ dirHeight c = 4*|x-1| := by
  have hn : gnorm (x,0) = x*x := by simp [gnorm]
  have h5 : x % 5 = 2 := by omega
  have hp : IsPrimary (x,0) := by
    unfold IsPrimary
    rw [idx8_eq_mod4, show mod4Fin (x,0).1 = 1 by apply Fin.ext; unfold mod4Fin; dsimp; omega]
    rfl
  refine ⟨hp, by rw [hn]; omega, ?_, ?_, ?_⟩
  · rw [hn, Int.mul_emod, h5]
    decide
  · unfold dirMax
    rw [hn, ite_eq_right (by omega)]
    simp [dirBase, dirPeak, dirValue, eps4, gconj, h5]
  · simp [dirHeight]

/-- On the two real progressions 17 ± 20t, the errors are exactly +16 and
−16. The lower bounds by t show that both sequences have unbounded norm. -/
theorem dir_endpoints (t : ℤ) (ht : 2 ≤ t) :
    let c : GInt := (17+20*t,0)
    let d : GInt := (17-20*t,0)
    (IsPrimary c ∧ 5 < gnorm c ∧ gnorm c % 5 ≠ 0 ∧ t < gnorm c ∧
      dirMax c = dirHeight c + 16) ∧
    (IsPrimary d ∧ 5 < gnorm d ∧ gnorm d % 5 ≠ 0 ∧ t < gnorm d ∧
      dirMax d = dirHeight d - 16) := by
  obtain ⟨hc, hNc, h5c, hMc, hHc⟩ := dir_real (17+20*t) (by omega) (by nlinarith)
  obtain ⟨hd, hNd, h5d, hMd, hHd⟩ := dir_real (17-20*t) (by omega) (by nlinarith)
  refine ⟨⟨hc,hNc,h5c,?_,?_⟩, ⟨hd,hNd,h5d,?_,?_⟩⟩
  · simp only [gnorm]; nlinarith
  · rw [hMc, hHc]; simp only [abs_eq_max_neg]; omega
  · simp only [gnorm]; nlinarith
  · rw [hMd, hHd]; simp only [abs_eq_max_neg]; omega

end Paper20
