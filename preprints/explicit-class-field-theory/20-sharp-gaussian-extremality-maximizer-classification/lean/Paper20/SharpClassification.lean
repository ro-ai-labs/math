import Paper20.SharpBound

/-!
The uniform additive remainder gives the maximum at every primary
modulus. Above norm 289 it also puts every maximizer in the five classes.
Comparing the signs in their exact values then handles all five regions,
including the real axis and both boundaries.
-/

namespace Paper20

open Paper7

private lemma envelope_coords (c : GInt) (hc : IsPrimary c) :
    4 * MVal c = max (2 * |c.2|) (|c.1 - 1| + |c.2|) := by
  obtain ⟨h4,h2⟩ := primary_coords c hc
  have hsum : max |c.1 - c.2 - 1| |-c.1 - c.2 + 1| = |c.1 - 1| + |c.2| := by
    simp only [abs_eq_max_neg]
    omega
  have hdiv (x d : ℤ) (hd : 0 < d) (hm : x % d = 0) : d * (|x| / d) = |x| := by
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hm
    rw [hk, abs_mul, abs_of_pos hd, Int.mul_ediv_cancel_left _ (ne_of_gt hd)]
  have hs := hdiv c.2 2 (by decide) h2
  have hu := hdiv (c.1 - c.2 - 1) 4 (by decide) h4
  have hv := hdiv (-c.1 - c.2 + 1) 4 (by decide) (by omega)
  unfold MVal
  omega

private lemma five_values (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c) :
    (GCong M.c M.a (-1, 0) → 4 * KPlusMat M = 2 * M.c.2) ∧
    (GCong M.c M.a (0, 1) → 4 * KPlusMat M = (M.c.1 - 1) - M.c.2) ∧
    (GCong M.c M.a (0, -1) → 4 * KPlusMat M = -(M.c.1 - 1) - M.c.2) ∧
    (GInvCong M.c M.a (0, 2) → 4 * KPlusMat M = (M.c.1 - 1) - 2 * delta2Twice M.c) ∧
    (GInvCong M.c M.a (0, -2) → 4 * KPlusMat M = -(M.c.1 - 1) - 2 * delta2Twice M.c) := by
  obtain ⟨h4,h2⟩ := primary_coords M.c hc
  obtain ⟨_,h0,h1,h2'⟩ := KPlus_unit_exact M ha hc
  obtain ⟨_,_,h3,h4'⟩ := KPlus_norm4_inv_exact M ha hc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h0 h]; omega
  · rw [h1 h]; omega
  · rw [h2' h]; omega
  · rw [h3 h]; unfold delta2Twice; split_ifs <;> omega
  · rw [h4' h]; unfold delta2Twice; split_ifs <;> omega

private lemma envelope_large (c : GInt) (hc : IsPrimary c) (hN : 289 < gnorm c) :
    4 < MVal c := by
  have hr : (17 : ℝ) < Real.sqrt (gnorm c : ℝ) := by
    have hz : (289 : ℝ) < gnorm c := by exact_mod_cast hN
    rw [show (17 : ℝ) = Real.sqrt 289 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) hz
  have h : (4 : ℝ) < MVal c := by linarith [MVal_lower_bound c hc]
  exact_mod_cast h

/-- Equality in the triangle inequality is the only sign test needed for
the unit classes and the two norm-four inverses. -/
private lemma aligned (x y b : ℤ) (hy : |y| ≤ b) :
    |x - y| = max (2 * b) (|x| + b) ↔ b ≤ |x| ∧ |y| = b ∧ x * y ≤ 0 := by
  have heq : |x - y| = |x| + |y| ↔ x * y ≤ 0 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)),
        sq_abs, add_sq, sq_abs, sq_abs]
    have hm : |x * y| = |x| * |y| := abs_mul _ _
    constructor
    · intro h; linarith [abs_nonneg (x * y)]
    · intro h; rw [abs_of_nonpos h] at hm; linarith
  have htri := abs_sub x y
  omega

/-- Universal upper bound, attained by the units in MVal_attained_on_units. -/
theorem sharp_maximum (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) : |KPlusMat M| ≤ MVal M.c := by
  have henv := envelope_coords M.c hc
  by_cases hs : InS5 M.a M.c
  · obtain ⟨h0,h1,h2,_,_⟩ := five_values M ha hc
    suffices h : |4 * KPlusMat M| ≤ 4 * MVal M.c by
      rw [abs_mul, show |(4 : ℤ)| = 4 by decide] at h
      omega
    rcases hs with h | h | h | h
    · rw [h0 h, abs_mul, show |(2 : ℤ)| = 2 by decide]; omega
    · rw [h1 h, henv]
      exact (abs_sub _ _).trans (le_max_right _ _)
    · rw [h2 h, henv]
      have htri := abs_sub (-(M.c.1 - 1)) M.c.2
      rw [abs_neg] at htri
      exact htri.trans (le_max_right _ _)
    · rw [abs_mul, show |(4 : ℤ)| = 4 by decide]
      exact mul_le_mul_of_nonneg_left (KPlus_pm2i_bound M ha hc h).1 (by decide)
  · have hbound := sharp_bound M ha hc hN hs
    have hpos := abs_nonneg M.c.2
    omega

/-- The uniform remainder forces strictness outside the five classes
above norm 289. At c = 17 the four extra classes give equality. -/
theorem sharp_strict_gap (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 289 < gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    |KPlusMat M| < MVal M.c := by
  have hbound := sharp_bound M ha hc (by omega) hnot
  have hlarge := envelope_large M.c hc hN
  omega

/-- The five geometric regimes at the sharp norm threshold. Weak inequalities
include both signs when the product vanishes. -/
theorem sharp_regimes (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 289 < gnorm M.c) :
    |KPlusMat M| = MVal M.c ↔
      (GCong M.c M.a (-1, 0) ∧ |M.c.1 - 1| ≤ |M.c.2|) ∨
      (GCong M.c M.a (0, 1) ∧ |M.c.2| ≤ |M.c.1 - 1| ∧ (M.c.1 - 1) * M.c.2 ≤ 0) ∨
      (GCong M.c M.a (0, -1) ∧ |M.c.2| ≤ |M.c.1 - 1| ∧ 0 ≤ (M.c.1 - 1) * M.c.2) ∨
      (GInvCong M.c M.a (0, 2) ∧ |M.c.2| ≤ 2 ∧ (M.c.1 - 1) * delta2Twice M.c ≤ 0) ∨
      (GInvCong M.c M.a (0, -2) ∧ |M.c.2| ≤ 2 ∧ 0 ≤ (M.c.1 - 1) * delta2Twice M.c) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := five_values M ha hc
  have he := envelope_coords M.c hc
  have hbig := envelope_large M.c hc hN
  have heq : |KPlusMat M| = MVal M.c ↔
      |4 * KPlusMat M| = max (2 * |M.c.2|) (|M.c.1 - 1| + |M.c.2|) := by
    rw [abs_mul, show |(4 : ℤ)| = 4 by decide]; omega
  have hd : |2 * delta2Twice M.c| ≤ |M.c.2| ∧
      (|2 * delta2Twice M.c| = |M.c.2| ↔ |M.c.2| ≤ 2) := by
    have hs := (primary_coords M.c hc).2
    unfold delta2Twice
    split_ifs <;> simp only [abs_eq_max_neg] <;> omega
  have hu := aligned (M.c.1 - 1) M.c.2 _ (le_refl _)
  have hv := aligned (-(M.c.1 - 1)) M.c.2 _ (le_refl _)
  have hp := aligned (M.c.1 - 1) _ _ hd.1
  have hq := aligned (-(M.c.1 - 1)) _ _ hd.1
  rw [abs_neg, neg_mul] at hv hq
  rw [hd.2, show (M.c.1 - 1) * (2 * delta2Twice M.c) = 2 * ((M.c.1 - 1) * delta2Twice M.c) by ring] at hp hq
  have iff0 (h : GCong M.c M.a (-1, 0)) :
      |KPlusMat M| = MVal M.c ↔ |M.c.1 - 1| ≤ |M.c.2| := by
    rw [heq, h0 h, abs_mul, show |(2 : ℤ)| = 2 by decide]
    rw [eq_comm, max_eq_left_iff]; omega
  have iff1 (h : GCong M.c M.a (0, 1)) :
      |KPlusMat M| = MVal M.c ↔ |M.c.2| ≤ |M.c.1 - 1| ∧ (M.c.1 - 1) * M.c.2 ≤ 0 := by
    rw [heq, h1 h, hu]; simp
  have iff2 (h : GCong M.c M.a (0, -1)) :
      |KPlusMat M| = MVal M.c ↔ |M.c.2| ≤ |M.c.1 - 1| ∧ 0 ≤ (M.c.1 - 1) * M.c.2 := by
    rw [heq, h2 h, hv]; simp
  have iff3 (h : GInvCong M.c M.a (0, 2)) :
      |KPlusMat M| = MVal M.c ↔ |M.c.2| ≤ 2 ∧ (M.c.1 - 1) * delta2Twice M.c ≤ 0 := by
    rw [heq, h3 h, hp]
    clear * - he hbig
    omega
  have iff4 (h : GInvCong M.c M.a (0, -2)) :
      |KPlusMat M| = MVal M.c ↔ |M.c.2| ≤ 2 ∧ 0 ≤ (M.c.1 - 1) * delta2Twice M.c := by
    rw [heq, h4 h, hq]
    clear * - he hbig
    omega
  constructor
  · intro hmax
    have hs : InS5 M.a M.c := by
      by_contra hn
      exact (sharp_strict_gap M ha hc hN hn).ne hmax
    rcases hs with h | h | h | h | h
    · exact Or.inl ⟨h, (iff0 h).mp hmax⟩
    · exact Or.inr (Or.inl ⟨h, (iff1 h).mp hmax⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, (iff2 h).mp hmax⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, (iff3 h).mp hmax⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, (iff4 h).mp hmax⟩)))
  · rintro (⟨h,v⟩ | ⟨h,v⟩ | ⟨h,v⟩ | ⟨h,v⟩ | ⟨h,v⟩)
    · exact (iff0 h).mpr v
    · exact (iff1 h).mpr v
    · exact (iff2 h).mpr v
    · exact (iff3 h).mpr v
    · exact (iff4 h).mpr v

end Paper20
