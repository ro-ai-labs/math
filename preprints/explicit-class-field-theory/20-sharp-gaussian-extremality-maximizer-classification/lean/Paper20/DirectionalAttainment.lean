import Paper20.DirectionalDefs
import Paper20.SharpAttainment

/-!
The inverse of 1 ± i attains the directional contribution from the
shortest nonunit denominators. A cross-difference argument separates
these classes from S₅, including at the smallest admissible norms.
-/

namespace Paper20
open Paper7

/-- Two congruent fractions have cross difference divisible by the modulus.
The extra possibility of norm ten matters only when bounding the differences
between a denominator of norm two and the two denominators ±2i. -/
private lemma dir_disjoint {a c v d v' d' : GInt} {B : ℤ}
    (hB : 5 ≤ B) (hc : B < gnorm c) (h10 : gnorm c ≠ 10)
    (h : GDiv c (gsub (gmul v a) d)) (h' : GDiv c (gsub (gmul v' a) d'))
    (hs : 0 < gnorm (gsub (gmul v d') (gmul v' d)) ∧
          (gnorm (gsub (gmul v d') (gmul v' d)) ≤ B ∨
           gnorm (gsub (gmul v d') (gmul v' d)) = 10)) : False := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  let u := gsub (gmul v' q) (gmul v q')
  have heq : gsub (gmul v d') (gmul v' d) = gmul u c := by
    calc
      _ = gsub (gmul v' (gsub (gmul v a) d)) (gmul v (gsub (gmul v' a) d')) := by
        ext <;> (simp only [gsub, gmul]; ring)
      _ = _ := by rw [hq, hq']; ext <;> (simp only [u, gsub, gmul]; ring)
  rw [heq, gnorm_mul] at hs
  have hp : 1 ≤ gnorm u := by
    have := gnorm_nonneg u
    by_contra! hlt
    rw [show gnorm u = 0 by omega, zero_mul] at hs
    omega
  rcases hs.2 with hle | he
  · nlinarith
  · have hu : gnorm u = 1 := by
      by_contra hne
      have : 2 ≤ gnorm u := by omega
      nlinarith
    rw [hu, one_mul] at he
    exact h10 he

private lemma dir_unit_den {c a u : GInt} (h : GCong c a u) :
    GDiv c (gsub (gmul (1, 0) a) u) := by
  rw [one_gmul]
  exact h

/-- Both the direct class 1 + 2i and its inverse avoid S₅ above norm 32. -/
theorem dir_peak_outside (M : SL2Zi) (hN : 32 < gnorm M.c) (inv : Bool)
    (hk : if inv then GInvCong M.c M.a (1,2) else GCong M.c M.a (1,2)) :
    ¬ InS5 M.a M.c := by
  have frac : GDiv M.c (gsub (gmul (if inv then (1,2) else (1,0)) M.a)
      (if inv then (1,0) else (1,2))) := by
    cases inv
    · simp only [Bool.false_eq_true, ite_false, one_gmul]
      exact hk
    · exact hk
  have h10 : gnorm M.c ≠ 10 := by omega
  rintro (hs | hs | hs | hs | hs) <;>
    first | apply dir_disjoint (by decide : (5:ℤ) ≤ 32) hN h10 frac (dir_unit_den hs)
          | apply dir_disjoint (by decide : (5:ℤ) ≤ 32) hN h10 frac hs
  all_goals cases inv <;> decide

private lemma dir_base_outside {a c n : GInt} (hc : IsPrimary c) (hN : 5 < gnorm c)
    (hn : n = (1,1) ∨ n = (1,-1)) (hk : GInvCong c a n) : ¬ InS5 a c := by
  obtain ⟨h4,h2⟩ := primary_coords c hc
  have h10 : gnorm c ≠ 10 := by
    have hx : c.1 % 2 = 1 := by omega
    have ho : gnorm c % 2 = 1 := by
      unfold gnorm
      rw [Int.add_emod, Int.mul_emod, Int.mul_emod c.2, hx, h2]
      decide
    omega
  rintro (hs | hs | hs | hs | hs) <;>
    first | apply dir_disjoint le_rfl hN h10 hk (dir_unit_den hs)
          | apply dir_disjoint le_rfl hN h10 hk hs
  all_goals rcases hn with rfl | rfl <;> decide

/-- Pick the sign of the inverse denominator 1 ± i to make the parity
correction reinforce the imaginary coordinate. -/
theorem dir_base_attained (c : GInt) (hc : IsPrimary c) (hN : 5 < gnorm c) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      20 * |KPlusMat M| = dirBase c := by
  obtain ⟨h4,h2⟩ := primary_coords c hc
  rcases le_or_gt 0 c.2 with hs | hs
  · let t : GInt := ((c.1 - 1 + c.2) / 2, (c.2 - (c.1 - 1)) / 2)
    have ht : gadd (gmul (1,1) t) (1,0) = c := by
      ext <;> (simp only [t, gadd, gmul]; omega)
    obtain ⟨ha,hc',hi⟩ := matInvWitness_valid (1,1) t (by rwa [ht])
    rw [ht] at hc'
    have hK := (KPlus_norm2_inv_exact _ ha (hc'.symm ▸ hc)).1 hi
    rw [hc'] at hi hK
    refine ⟨_, ha, hc', dir_base_outside hc hN (.inl rfl) hi, ?_⟩
    rw [hK]
    unfold dirBase eps4
    split_ifs <;> simp only [abs_eq_max_neg] <;> omega
  · let t : GInt := ((c.1 - 1 - c.2) / 2, (c.1 - 1 + c.2) / 2)
    have ht : gadd (gmul (1,-1) t) (1,0) = c := by
      ext <;> (simp only [t, gadd, gmul]; omega)
    obtain ⟨ha,hc',hi⟩ := matInvWitness_valid (1,-1) t (by rwa [ht])
    rw [ht] at hc'
    have hK := (KPlus_norm2_inv_exact _ ha (hc'.symm ▸ hc)).2.1 hi
    rw [hc'] at hi hK
    refine ⟨_, ha, hc', dir_base_outside hc hN (.inr rfl) hi, ?_⟩
    rw [hK]
    unfold dirBase eps4
    split_ifs <;> simp only [abs_eq_max_neg] <;> omega

private lemma dir_conj_class {a c u : GInt}
    (h : GCong (gconj c) (gconj a) u) : GCong c a (gconj u) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨gconj q, ?_⟩
  ext <;> [have he := congrArg Prod.fst hq; have he := congrArg Prod.snd hq] <;>
    (simp only [gconj, gsub, gmul] at he ⊢; linarith)

private lemma dir_conj_inv {a c u : GInt}
    (h : GInvCong (gconj c) (gconj a) u) : GInvCong c a (gconj u) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨gconj q, ?_⟩
  ext <;> [have he := congrArg Prod.fst hq; have he := congrArg Prod.snd hq] <;>
    (simp only [gconj, gsub, gmul] at he ⊢; linarith)

private lemma dir_conj_S5 {a c : GInt} (h : InS5 (gconj a) (gconj c)) : InS5 a c := by
  rcases h with h | h | h | h | h
  · exact .inl (dir_conj_class h)
  · exact .inr (.inr (.inl (dir_conj_class h)))
  · exact .inr (.inl (dir_conj_class h))
  · exact .inr (.inr (.inr (.inr (dir_conj_inv h))))
  · exact .inr (.inr (.inr (.inl (dir_conj_inv h))))

/-- Conjugation permutes the twelve short classes. -/
theorem dir_conj_twelve (a c : GInt) (h : InTwelve (gconj a) (gconj c)) : InTwelve a c := by
  rcases h with h5 | h1 | ⟨n, hn, hi⟩
  · exact .inl (dir_conj_S5 h5)
  · exact .inr (.inl (dir_conj_class h1))
  · exact .inr (.inr ⟨gconj n, by rwa [gnorm_conj], dir_conj_inv hi⟩)

/-- Conjugation preserves admissibility and reverses the signed symbol. -/
theorem dir_conj_symbol (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    IsPrimary (conjMat M).a ∧ IsPrimary (conjMat M).c ∧
    KPlusMat (conjMat M) = -KPlusMat M ∧ (¬ InS5 M.a M.c → ¬ InS5 (conjMat M).a (conjMat M).c) := by
  have conj_prim (z : GInt) (hz : IsPrimary z) : IsPrimary (gconj z) := by
    unfold IsPrimary at hz ⊢
    rw [idx8_gconj, hz]; decide
  have hca : IsPrimary (conjMat M).a := conj_prim _ ha
  have hcc : IsPrimary (conjMat M).c := conj_prim _ hc
  refine ⟨hca, hcc, ?_, fun hnot h => hnot (dir_conj_S5 h)⟩
  have h := W4g_conj SL2Mod8.one M
  rw [show SL2Mod8.one.conjMat8 = SL2Mod8.one by decide,
      W4g_one_eq_four_KPlus _ hca hcc,
      W4g_one_eq_four_KPlus _ ha hc] at h
  linarith

private lemma dir_short_cases (z : GInt) (hl : 0 < gnorm z) (hu : gnorm z ≤ 4) :
    z = (1, 0) ∨ z = (-1, 0) ∨ z = (0, 1) ∨ z = (0, -1) ∨
    z = (0, 2) ∨ z = (0, -2) ∨ z = (1, 1) ∨ z = (1, -1) ∨
    z = (-1, 1) ∨ z = (-1, -1) ∨ z = (2, 0) ∨ z = (-2, 0) := by
  obtain ⟨x, y⟩ := z
  simp only [gnorm] at hl hu
  obtain ⟨hx, hx'⟩ : -2 ≤ x ∧ x ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hy, hy'⟩ : -2 ≤ y ∧ y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  interval_cases x <;> interval_cases y <;> revert hl hu <;> decide

private lemma dir_unit_inv_cong {c a u : GInt} (h : GInvCong c a u) (hu : gnorm u = 1) :
    GCong c a (gconj u) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨gmul (gconj u) q, ?_⟩
  have h1 : gmul (gconj u) u = (1, 0) := by rw [gmul_comm, gmul_conj_self, hu]
  have h' := congrArg (gmul (gconj u)) hq
  rw [gmul_sub, ← gmul_assoc, h1, one_gmul, gmul_one, ← gmul_assoc] at h'
  exact h'

private lemma dir_small_inverse (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hnot : ¬ InS5 M.a M.c) (n : GInt) (hl : 0 < gnorm n) (hu : gnorm n ≤ 4)
    (hinv : GInvCong M.c M.a n) :
    20 * |KPlusMat M| ≤ dirBase M.c ∧ InTwelve M.a M.c := by
  rcases dir_short_cases n hl hu with rfl | rfl | rfl | rfl | rfl | rfl | h
  · have h1 := dir_unit_inv_cong hinv (by decide)
    refine ⟨?_, .inr (.inl h1)⟩
    rw [(KPlus_unit_exact M ha hc).1 h1, abs_zero]
    unfold dirBase eps4
    have := abs_nonneg M.c.2
    split <;> omega
  · exact (hnot (.inl (dir_unit_inv_cong hinv (by decide)))).elim
  · exact (hnot (.inr (.inr (.inl (dir_unit_inv_cong hinv (by decide)))))).elim
  · exact (hnot (.inr (.inl (dir_unit_inv_cong hinv (by decide))))).elim
  · exact (hnot (.inr (.inr (.inr (.inl hinv))))).elim
  · exact (hnot (.inr (.inr (.inr (.inr hinv))))).elim
  · have hn : gnorm n = 2 ∨ gnorm n = 4 := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨?_, .inr (.inr ⟨n, hn, hinv⟩)⟩
    have hK := KPlus_nonS5_norm24_bound M ha hc (by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto)
    unfold dirBase eps4
    split_ifs at hK ⊢ <;> omega

/-- At norm product below five, either the inverse denominator gives one
of the twelve short classes, or the symbol has absolute value at most one. -/
theorem dir_small (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 < gnorm M.c) (hnot : ¬ InS5 M.a M.c) (hn : P.c ≠ (0,0))
    (hr : (P.inv * M).c ≠ (0,0)) (hp : gnorm P.c * gnorm (P.inv * M).c ≤ 4) :
    20 * |KPlusMat M| ≤ max 20 (dirBase M.c) ∧ (¬ InTwelve M.a M.c → |KPlusMat M| ≤ 1) := by
  have _ := hN -- This local estimate is independent of the lower bound on the modulus.
  set Q := P.inv * M
  have hP : 1 ≤ gnorm P.c := (gnorm_pos_iff _).mpr hn
  have hQ : 1 ≤ gnorm Q.c := (gnorm_pos_iff _).mpr hr
  by_cases h : gnorm Q.c = 1
  · -- The inverse class is -conj(Q.c) * P.c since Q.c = P.a * M.c - P.c * M.a.
    let n := gneg (gmul (gconj Q.c) P.c)
    have hnorm : gnorm n = gnorm P.c := by
      unfold n
      rw [gnorm_neg, gnorm_mul, gnorm_conj, h, one_mul]
    suffices hinv : GInvCong M.c M.a n by
      obtain ⟨hK,h12⟩ := dir_small_inverse M ha hc hnot n (by omega) (by nlinarith) hinv
      exact ⟨le_max_of_le_right hK, fun h => (h h12).elim⟩
    refine ⟨gneg (gmul (gconj Q.c) P.a), ?_⟩
    have hqc : Q.c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
      ext <;> (simp only [Q, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
    have h1 : gmul (gconj Q.c) Q.c = (1, 0) := by rw [gmul_comm, gmul_conj_self, h]
    conv_lhs at h1 => rhs; rw [hqc]
    rw [gmul_sub, ← gmul_assoc, ← gmul_assoc] at h1
    ext
    · have := congrArg Prod.fst h1; simp only [n, gsub, gmul, gneg] at this ⊢; linarith
    · have := congrArg Prod.snd h1; simp only [n, gsub, gmul, gneg] at this ⊢; linarith
  · have h24 : gnorm Q.c = 2 ∨ gnorm Q.c = 4 := by
      have h4 : gnorm Q.c ≤ 4 := by nlinarith
      have h3 : gnorm Q.c ≠ 3 := by
        rcases dir_short_cases Q.c hQ h4 with h | h | h | h | h | h | h | h | h | h | h | h <;>
          rw [h] <;> decide
      omega
    have h1 : gnorm P.c = 1 := by
      have himp := norm2_norm2_impossible M P ha hc
      by_contra hne
      have h2 : 2 ≤ gnorm P.c := by omega
      have hq2 : 2 ≤ gnorm Q.c := by omega
      apply himp <;> nlinarith
    have hK := even_rprime_norm1_le_one M P ha hc h1 h24
    exact ⟨le_max_of_le_left (by omega), fun _ => hK⟩

end Paper20
