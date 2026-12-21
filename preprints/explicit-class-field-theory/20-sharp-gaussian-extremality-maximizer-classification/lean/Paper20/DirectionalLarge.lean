import Paper20.SharpReal
import Paper20.SharpMiddle

/-!
Large-modulus bounds for the directional estimate. Write C for the
modulus and t for the product of the two denominator lengths. The
translation term vanishes when t² = 8. For 9 ≤ t² < 16 use the base
table. For t ≥ 4 use the uniform three-quarter coefficient.
-/

namespace Paper20
open Paper7

private lemma norm_eight_zero (z : GInt) (h : gnorm z = 8) : idx8 z = 0 := by
  obtain ⟨x, y⟩ := z
  simp only [gnorm] at h
  obtain ⟨hx, hx'⟩ : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith
  obtain ⟨hy, hy'⟩ : -2 ≤ y ∧ y ≤ 2 := by constructor <;> nlinarith
  interval_cases x <;> interval_cases y <;> revert h <;> decide

/-- At product eight the linear term vanishes in both orders of the
denominator norms. The remaining bound of 5/4 rounds down to one. -/
theorem dir_eight (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : gnorm P.c * gnorm (P.inv * M).c = 8) : |KPlusMat M| ≤ 1 := by
  set Q := P.inv * M
  have hn : P.c ≠ (0, 0) := by
    intro h
    rw [h, show gnorm (0, 0) = 0 by decide, zero_mul] at hp
    contradiction
  have hr : Q.c ≠ (0, 0) := by
    intro h
    rw [h, show gnorm (0, 0) = 0 by decide, mul_zero] at hp
    contradiction
  have pair := (middle_remainders M P ha hc hn hr hp.ge (hp.trans_lt (by decide))).2 hp
  have hk : |(KPlusMat M : ℝ)| ≤ |FReal SL2Mod8.one P| + |FReal (mod8 P) Q| := by
    by_cases h : gnorm Q.c % 2 = 0
    · exact splitting_even_rprime_bound M P ha hc hn hr h
    have hP : gnorm P.c = 8 := by
      have hP : 1 ≤ gnorm P.c := (gnorm_pos_iff _).mpr hn
      have hQ : 1 ≤ gnorm Q.c := (gnorm_pos_iff _).mpr hr
      have hQ' : gnorm Q.c ≤ 8 := by nlinarith
      generalize gnorm Q.c = j at h hQ hQ' hp
      interval_cases j <;> omega
    have zero : ∀ a : Fin 8, L4Col1 a 0 = (0, 0) := by decide
    have hz (z : GInt) : L4 (mod8 P) z = 0 := by
      unfold L4 L1Val4 LiVal4
      rw [show (mod8 P).c = 0 from norm_eight_zero _ hP, zero]
      simp
    rw [KPlus_splitting_identity M P ha hc hn hr, hz, Int.cast_zero, zero_div, add_zero]
    exact abs_add_le _ _
  have lt : |(KPlusMat M : ℝ)| < 2 := by linarith
  have : |KPlusMat M| < 2 := by exact_mod_cast lt
  omega

private lemma dir_real (x y C : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 90 ≤ C)
    (hlo : 4 ≤ x*y) (hhi : (x^2 + y^2)^2 ≤ 2*C^2) :
    3/4*(x+y) + C/(2*(x*y)) ≤ C/6 + 2 := by
  have term (t : ℝ) (ht : 0 < t) (h : t ≤ x*y) : C / (2*(x*y)) ≤ C / (2*t) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have ha : x+y ≤ x*y+1 := by nlinarith
  by_cases h6 : x*y ≤ 6
  · linarith [term 4 (by norm_num) hlo]
  by_cases h10 : x*y ≤ 10
  · linarith [term 6 (by norm_num) (le_of_not_ge h6)]
  have hsq : x^2 + y^2 ≤ 3/2*C := by
    nlinarith [sq_nonneg (x^2 + y^2 - 3/2*C)]
  have hs : (3/4*(x+y))^2 ≤ (7/60*C + 2)^2 := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (C-90)]
  have hu : 3/4*(x+y) ≤ 7/60*C + 2 :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq hs (by linarith))
  linarith [term 10 (by norm_num) (le_of_not_ge h10)]

/-- For every short split of norm product at least eight, when C ≥ 90
the absolute symbol is at most C/6 + 2. -/
theorem dir_large_strong (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0))
    (hp : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c)
    (hz : 8100 ≤ gnorm M.c) :
    |(KPlusMat M : ℝ)| ≤ Real.sqrt (gnorm M.c : ℝ) / 6 + 2 := by
  let C := Real.sqrt (gnorm M.c : ℝ)
  have hz' : (8100 : ℝ) ≤ gnorm M.c := by exact_mod_cast hz
  have hC : 90 ≤ C := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  change |(KPlusMat M : ℝ)| ≤ C/6 + 2
  have hk := KPlus_splitting_bound M P ha hc hn hr
  set Q := P.inv * M
  by_cases h8 : gnorm P.c * gnorm Q.c = 8
  · have h : |(KPlusMat M : ℝ)| ≤ 1 := by exact_mod_cast dir_eight M P ha hc h8
    linarith
  by_cases h16 : gnorm P.c * gnorm Q.c < 16
  · have hpair := (middle_remainders M P ha hc hn hr hp h16).1
    have h9 : (9 : ℝ) ≤ (gnorm P.c : ℝ) * gnorm Q.c := by
      exact_mod_cast (show 9 ≤ gnorm P.c * gnorm Q.c by omega)
    have ht : 3 ≤ Real.sqrt ((gnorm P.c : ℝ) * gnorm Q.c) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have ht' : C / (2 * Real.sqrt ((gnorm P.c : ℝ) * gnorm Q.c)) ≤ C/6 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith only [hk, hC, hpair, ht']
  let x := Real.sqrt (gnorm P.c : ℝ)
  let y := Real.sqrt (gnorm Q.c : ℝ)
  have hP : (1 : ℝ) ≤ gnorm P.c := by exact_mod_cast (gnorm_pos_iff _).mpr hn
  have hQ : (1 : ℝ) ≤ gnorm Q.c := by exact_mod_cast (gnorm_pos_iff _).mpr hr
  have hx : 1 ≤ x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hy : 1 ≤ y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hxy : Real.sqrt ((gnorm P.c : ℝ) * gnorm Q.c) = x*y :=
    Real.sqrt_mul (by linarith) _
  have hlo : 4 ≤ x*y := by
    have ht : (16 : ℝ) ≤ (gnorm P.c : ℝ) * gnorm Q.c := by exact_mod_cast le_of_not_gt h16
    rw [← hxy, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hhi : (x^2 + y^2)^2 ≤ 2*C^2 := by
    unfold x y C
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    exact_mod_cast hs
  rw [hxy] at hk
  have h1 : |FReal SL2Mod8.one P| ≤ 3/4*x := FReal_three_quarters _ _ hn
  have h2 : |FReal (mod8 P) Q| ≤ 3/4*y := FReal_three_quarters _ _ hr
  linarith only [hk, h1, h2, dir_real x y C hx hy hC hlo hhi]

/-- For every short split of norm product at least eight, when C ≥ 90
the scaled symbol is at most C − 5. -/
theorem dir_large (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0))
    (hp : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c)
    (hz : 8100 ≤ gnorm M.c) :
    5 * |(KPlusMat M : ℝ)| ≤ Real.sqrt (gnorm M.c : ℝ) - 5 := by
  have hz' : (8100 : ℝ) ≤ gnorm M.c := by exact_mod_cast hz
  have hC : 90 ≤ Real.sqrt (gnorm M.c : ℝ) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  linarith only [hC, dir_large_strong M P ha hc hn hr hp hs hz]

end Paper20
