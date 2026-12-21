import Paper20.DirectionalMaximum

/-!
The classes outside the twelve short ones lie inside the circle of radius
|c|/4 once |c| ≥ 31. Among the short classes outside S₅ only the parity
correction can cross that circle, and a norm-two inverse realizes it.
-/

namespace Paper20
open Paper7

private lemma edge_short (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 961 ≤ gnorm M.c) (hk : 16 * |KPlusMat M|^2 > gnorm M.c) :
    InTwelve M.a M.c := by
  by_contra ho
  have hr := dir_radial M ha hc (by omega) ho
  let C := Real.sqrt (gnorm M.c : ℝ)
  have hn : (961 : ℝ) ≤ gnorm M.c := by exact_mod_cast hN
  have hC : 31 ≤ C := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h5 : 125/56 ≤ Real.sqrt 5 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hquot : C / (2 * Real.sqrt 5) ≤ 28/125 * C := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hv : 4 * |(KPlusMat M : ℝ)| < C := by linarith
  have hs : C^2 = (gnorm M.c : ℝ) := Real.sq_sqrt (by linarith)
  have hk' : (gnorm M.c : ℝ) < 16 * |(KPlusMat M : ℝ)|^2 := by exact_mod_cast hk
  nlinarith [abs_nonneg (KPlusMat M : ℝ)]

private lemma edge_cases (z : GInt) (h : gnorm z = 2 ∨ gnorm z = 4) :
    z = (0,2) ∨ z = (0,-2) ∨ z = (1,1) ∨ z = (1,-1) ∨
    z = (-1,1) ∨ z = (-1,-1) ∨ z = (2,0) ∨ z = (-2,0) := by
  obtain ⟨x,y⟩ := z
  have hu : x*x + y*y ≤ 4 := by simp only [gnorm] at h; omega
  obtain ⟨hx,hx'⟩ : -2 ≤ x ∧ x ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hy,hy'⟩ : -2 ≤ y ∧ y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  interval_cases x <;> interval_cases y <;> revert h <;> decide

private lemma edge_bound (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hout : ¬ InS5 M.a M.c) (ht : InTwelve M.a M.c) :
    4 * |KPlusMat M| ≤ |M.c.2| + 2 * eps4 M.c := by
  rcases ht with h | h | ⟨z,hz,hi⟩
  · exact (hout h).elim
  · rw [(KPlus_unit_exact M ha hc).1 h, abs_zero]
    have := abs_nonneg M.c.2
    unfold eps4; split <;> omega
  rcases edge_cases z hz with rfl | rfl | h
  · exact (hout (.inr (.inr (.inr (.inl hi))))).elim
  · exact (hout (.inr (.inr (.inr (.inr hi))))).elim
  have hb := KPlus_nonS5_norm24_bound M ha hc (by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto)
  unfold eps4
  split_ifs at hb ⊢ <;> omega

/-- At radius at least 31, the strict disk threshold holds exactly in the
indicated parity class and open parabolic region. -/
theorem product_edge (c : GInt) (hc : IsPrimary c) (hN : 961 ≤ gnorm c) :
    (∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      16 * |KPlusMat M|^2 > gnorm c) ↔
    c.2 % 4 = 2 ∧ c.1^2 < 4 * (|c.2| + 1) := by
  constructor
  · rintro ⟨M, ha, he, ho, hk⟩
    rw [← he] at hc hN ho hk ⊢
    have hb := edge_bound M ha hc ho (edge_short M ha hc hN hk)
    have hs := pow_le_pow_left₀ (by positivity) hb 2
    have h2 := (primary_coords M.c hc).2
    unfold gnorm at hk
    unfold eps4 at hs
    split at hs
    · nlinarith [sq_abs M.c.2]
    · exact ⟨by omega, by nlinarith [sq_abs M.c.2]⟩
  · rintro ⟨h2,h⟩
    obtain ⟨M,ha,he,ho,hb⟩ := dir_base_attained c hc (by omega)
    refine ⟨M,ha,he,ho,?_⟩
    unfold dirBase eps4 at hb
    rw [ite_eq_right (by omega)] at hb
    have hv : 4 * |KPlusMat M| = |c.2| + 2 := by omega
    unfold gnorm
    nlinarith [congrArg (fun x : ℤ => x^2) hv, sq_abs c.2]

end Paper20
