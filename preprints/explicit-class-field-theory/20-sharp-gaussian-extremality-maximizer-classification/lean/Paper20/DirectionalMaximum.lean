import Paper20.DirectionalBatch0
import Paper20.DirectionalBatch1
import Paper20.DirectionalBatch2
import Paper20.DirectionalBatch3
import Paper20.DirectionalBatch4
import Paper20.DirectionalBatch5
import Paper20.DirectionalCheck
import Paper20.DirectionalCover
import Paper20.DirectionalLarge
import Paper20.DirectionalWitness

/-! The two bounds follow from the same shortest vector. When the
modulus is coprime to five, the upper bound is attained exactly. -/
namespace Paper20
open Paper7

private lemma peak_ceiling (c : GInt) : dirPeak c ≤ 4*|c.1-1| + 2*|c.2| + 16 := by
  unfold dirPeak dirValue
  simp only [Bool.false_eq_true, ite_false, ite_true]
  split_ifs <;> simp only [abs_eq_max_neg] <;> omega

private lemma target_bounds (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    dirHeight c - 16 ≤ dirTarget c ∧ dirTarget c ≤ dirHeight c + 16 ∧
    dirBase c ≤ dirTarget c := by
  have hp := peak_ceiling c
  have hm := peak_ceiling (gconj c)
  have hb : dirBase c ≤ dirHeight c + 16 := by
    unfold dirBase eps4 dirHeight
    split <;> omega
  unfold dirTarget
  split
  · omega
  · rename_i h5
    have hh := dir_lower c hc hN h5
    refine ⟨hh, ?_⟩
    unfold dirMax dirHeight
    unfold dirHeight at hb
    simp only [gconj, abs_neg] at hm ⊢
    split <;> omega

private lemma height_length (c : GInt) :
    4 * Real.sqrt (gnorm c : ℝ) ≤ (dirHeight c : ℝ) + 4 := by
  let R := |c.1-1|
  let B := |c.2|
  have hR : 0 ≤ R := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hs : 16*(R^2+B^2) ≤ (dirHeight c)^2 := by
    change _ ≤ (max (4*R+2*B) (5*B))^2
    rcases le_total (4*R+2*B) (5*B) with h | h
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (show 0 ≤ 3*B-4*R by omega) (show 0 ≤ 3*B+4*R by omega)]
    · rw [max_eq_left h]
      nlinarith
  have ha : 4*(c.1-1) ≤ dirHeight c := by
    unfold dirHeight; have := le_abs_self (c.1-1); omega
  have he : 16*gnorm c ≤ (dirHeight c + 4)^2 := by
    unfold R B at hs
    rw [sq_abs, sq_abs] at hs
    unfold gnorm; linarith
  have hp : (0:ℝ) ≤ dirHeight c := by
    exact_mod_cast (show 0 ≤ dirHeight c by unfold dirHeight; omega)
  have hu : 16*(gnorm c : ℝ) ≤ ((dirHeight c : ℝ)+4)^2 := by exact_mod_cast he
  have hn : (0:ℝ) ≤ gnorm c := by exact_mod_cast gnorm_nonneg c
  nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (gnorm c : ℝ)]

private lemma target_conj (c : GInt) : dirTarget (gconj c) = dirTarget c := by
  have hb : dirBase (gconj c) = dirBase c := by
    simp only [dirBase, eps4, gconj, abs_neg]
    split_ifs <;> omega
  have hh : dirHeight (gconj c) = dirHeight c := by simp [dirHeight, gconj]
  have hg : gconj (gconj c) = c := by simp [gconj]
  unfold dirTarget dirMax
  rw [gnorm_conj, hb, hh, hg, max_comm (dirPeak (gconj c))]

private def bounds (M : SL2Zi) : Prop :=
  20*|KPlusMat M| ≤ dirTarget M.c ∧ (¬ InTwelve M.a M.c →
    20*|KPlusMat M| < 16 ∨ (20*|KPlusMat M|-16)^2 < 20*gnorm M.c)

private lemma large_bounds (M : SL2Zi) (hc : IsPrimary M.c) (hz : 8100 ≤ gnorm M.c)
    (h : 5 * |(KPlusMat M : ℝ)| ≤ Real.sqrt (gnorm M.c : ℝ) - 5) : bounds M := by
  constructor
  · have hh : (dirHeight M.c : ℝ) - 16 ≤ dirTarget M.c := by
      exact_mod_cast (target_bounds M.c hc (by omega)).1
    have hb : 20 * |(KPlusMat M : ℝ)| ≤ dirTarget M.c := by linarith [height_length M.c]
    exact_mod_cast hb
  · intro _
    by_cases h0 : 20*|KPlusMat M| < 16
    · exact .inl h0
    right
    have hp : (16 : ℝ) ≤ 20 * |(KPlusMat M : ℝ)| := by exact_mod_cast le_of_not_gt h0
    have hn : (8100:ℝ) ≤ gnorm M.c := by exact_mod_cast hz
    have hs : (20 * |(KPlusMat M : ℝ)| - 16)^2 < 20*(gnorm M.c : ℝ) := by
      have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hp)
        (show 20 * |(KPlusMat M : ℝ)| - 16 ≤ 4 * Real.sqrt (gnorm M.c : ℝ) by linarith) 2
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ gnorm M.c by linarith)]
    exact_mod_cast hs

private lemma small_bounds (M : SL2Zi) (hc : IsPrimary M.c) (hz : 32 < gnorm M.c)
    (ht : 20 ≤ dirTarget M.c) (h : 20 * |KPlusMat M| ≤ max 20 (dirBase M.c))
    (hr : ¬ InTwelve M.a M.c → |KPlusMat M| ≤ 1) : bounds M := by
  refine ⟨h.trans (max_le ht (target_bounds M.c hc (by omega)).2.2), ?_⟩
  intro ho
  have hu := hr ho
  by_cases hv : 20*|KPlusMat M| < 16
  · exact .inl hv
  · right; rw [show 20*|KPlusMat M|-16 = 4 by omega]; omega

private lemma prod_gap (z : GInt) (h : 5 < gnorm z) : 8 ≤ gnorm z := by
  by_contra! h'
  obtain ⟨x,y⟩ := z
  simp only [gnorm] at h h'
  obtain ⟨hx,hx'⟩ : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith
  obtain ⟨hy,hy'⟩ : -2 ≤ y ∧ y ≤ 2 := by constructor <;> nlinarith
  interval_cases x <;> interval_cases y <;> revert h h' <;> decide

private lemma upper_half (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (hnot : ¬ InS5 M.a M.c) (hy : 0 ≤ M.c.2)
    (checks : ∀ i : ℕ, i < 6 → (dirWork i).all dirDisk = true) : bounds M := by
  have choice :
      (32 < gnorm M.c ∧ 20 ≤ dirTarget M.c ∧ (8100 ≤ gnorm M.c ∨
        ∃ k : ℤ, 1 ≤ k ∧ k ≤ 16 ∧ gnorm M.c < dirCut k ∧
        20*k ≤ dirTarget M.c ∧ (20*k-16)^2 < 20*gnorm M.c)) ∨ bounds M := by
    rcases lt_or_ge (gnorm M.c) 8100 with hu | hu
    · rcases dir_cover M.c hc hN hu hy with ⟨hz,k,hk,h⟩ | ⟨hn,i,hi,n,hmem⟩
      · exact .inl ⟨hz,by linarith [h.2.2.1],.inr ⟨k,hk,h⟩⟩
      · exact .inr (dir_disk_sound M ha hc hN hnot hn n
          (List.all_eq_true.mp (checks i hi) (M.c,n) hmem))
    · have h90 : 90 ≤ Real.sqrt (gnorm M.c : ℝ) :=
        (Real.le_sqrt (by norm_num) (by exact_mod_cast (show 0 ≤ gnorm M.c by omega))).mpr
          (by norm_num; exact_mod_cast hu)
      have hd : (dirHeight M.c : ℝ) - 16 ≤ dirTarget M.c := by
        exact_mod_cast (target_bounds M.c hc hN).1
      have ht : (20 : ℝ) ≤ dirTarget M.c := by linarith [height_length M.c]
      exact .inl ⟨by omega,by exact_mod_cast ht,.inl hu⟩
  rcases choice with ⟨hz,ht,hchoice⟩ | hdone
  · have hpos : M.c ≠ (0,0) := (gnorm_pos_iff _).mp (by omega)
    obtain ⟨P, hnz, hs⟩ := exists_short_gaussian_vector M.a M.c hpos
    obtain ⟨hn, hr⟩ := short_vector_both_nonzero M P (by omega) hnz hs
    have hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
    rw [← hQ] at hr hs
    rcases lt_trichotomy (gnorm P.c * gnorm (P.inv * M).c) 5 with hl|he|hg
    · exact (dir_small M P ha hc hN hnot hn hr (by omega)).elim (small_bounds M hc hz ht)
    · obtain ⟨hu,hrd,hf⟩ := dir_five M P ha hc he
      refine ⟨?_,fun _ => ?_⟩
      · unfold dirTarget; split
        · exact hu
        · exact hf hz (by assumption)
      · omega
    rw [← gnorm_mul] at hg
    have hp := prod_gap _ hg
    rw [gnorm_mul] at hp
    rcases hchoice with hlarge | ⟨k,hk,hu,hcut,hb,hrd⟩
    · exact large_bounds M hc hlarge (dir_large M P ha hc hn hr hp hs hlarge)
    have hv : |KPlusMat M| ≤ k := by
      rcases eq_or_lt_of_le hp with he | h
      · exact le_trans (dir_eight M P ha hc he.symm) hk
      · exact dir_filter M P ha hc hn hr (by omega) hs k (by omega) hu hcut
    refine ⟨by omega,fun _ => ?_⟩
    rcases lt_or_ge (20*|KPlusMat M|) 16 with h | h
    · exact .inl h
    · exact .inr (lt_of_le_of_lt (pow_le_pow_left₀ (by omega) (by omega) 2) hrd)
  · exact hdone

private lemma all_bounds (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (hnot : ¬ InS5 M.a M.c)
    (checks : ∀ i : ℕ, i < 6 → (dirWork i).all dirDisk = true) : bounds M := by
  rcases le_total 0 M.c.2 with h | h
  · exact upper_half M ha hc hN hnot h checks
  obtain ⟨ha',hc',he,ho⟩ := dir_conj_symbol M ha hc
  have hn : 5 < gnorm (conjMat M).c := by change 5 < gnorm (gconj M.c); rwa [gnorm_conj]
  have hy : 0 ≤ (conjMat M).c.2 := neg_nonneg.mpr h
  obtain ⟨ht,hr⟩ := upper_half (conjMat M) ha' hc' hn (ho hnot) hy checks
  rw [he,abs_neg] at ht hr
  change _ ≤ dirTarget (gconj M.c) at ht
  rw [target_conj] at ht
  refine ⟨ht,fun h => ?_⟩
  have h' := hr (fun hc' => h (dir_conj_twelve _ _ hc'))
  change _ ∨ _ < 20*gnorm (gconj M.c) at h'
  rwa [gnorm_conj] at h'

private lemma checked : ∀ i : ℕ, i < 6 → (dirWork i).all dirDisk = true := by
  intro i hi
  interval_cases i
  · exact dir_batch_0
  · exact dir_batch_1
  · exact dir_batch_2
  · exact dir_batch_3
  · exact dir_batch_4
  · exact dir_batch_5

/-- Uniform direction-sensitive estimate, including factors of five. -/
theorem dir_upper (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    20 * |KPlusMat M| ≤ dirHeight M.c + 16 :=
  (all_bounds M ha hc hN hnot checked).1.trans (target_bounds _ hc hN).2.1

/-- Exact maximum outside S₅. There is no lower cutoff on |c| beyond
the condition guaranteeing that the set of classes is nonempty. -/
theorem dir_exact (c : GInt) (hc : IsPrimary c)
    (hN : 5 < gnorm c) (h5 : gnorm c % 5 ≠ 0) :
    IsGreatest {v : ℤ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧
      ¬ InS5 M.a c ∧ 20*|KPlusMat M| = v} (dirMax c) ∧
    |dirMax c - dirHeight c| ≤ 16 := by
  have hh := target_bounds c hc hN
  have he : dirTarget c = dirMax c := ite_eq_right h5
  rw [he] at hh
  refine ⟨⟨dir_attained c hc hN h5, ?_⟩, abs_le.mpr ⟨by omega,by omega⟩⟩
  rintro v ⟨M,ha,hc',ho,rfl⟩
  have hb := (all_bounds M ha (hc'.symm ▸ hc) (by rwa [hc']) (by rwa [hc']) checked).1
  rwa [hc',he] at hb

/-- Strict radial bound after removing the twelve short classes. -/
theorem dir_radial (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (ho : ¬ InTwelve M.a M.c) :
    |(KPlusMat M : ℝ)| < Real.sqrt (gnorm M.c : ℝ) / (2 * Real.sqrt 5) + 4/5 := by
  have h := (all_bounds M ha hc hN (fun hs => ho (.inl hs)) checked).2 ho
  have hn : (0 : ℝ) < gnorm M.c := by exact_mod_cast (show 0 < gnorm M.c by omega)
  have he : Real.sqrt (gnorm M.c : ℝ) / (2 * Real.sqrt 5) =
      Real.sqrt (20*(gnorm M.c : ℝ)) / 20 := by
    have hs : Real.sqrt (20:ℝ) = 2 * Real.sqrt 5 := by
      rw [show (20:ℝ) = 4*5 by norm_num, Real.sqrt_mul (by norm_num)]; norm_num
    rw [Real.sqrt_mul (by norm_num), hs]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  rw [he]
  rcases h with h | h
  · have h' : (20:ℝ)*|(KPlusMat M : ℝ)| < 16 := by exact_mod_cast h
    linarith [Real.sqrt_nonneg (20*(gnorm M.c : ℝ))]
  · have h' : (20*|(KPlusMat M : ℝ)|-16)^2 < 20*(gnorm M.c : ℝ) := by exact_mod_cast h
    have hrs := Real.sq_sqrt (show (0:ℝ) ≤ 20 * gnorm M.c by positivity)
    nlinarith [Real.sqrt_nonneg (20*(gnorm M.c : ℝ))]

end Paper20
