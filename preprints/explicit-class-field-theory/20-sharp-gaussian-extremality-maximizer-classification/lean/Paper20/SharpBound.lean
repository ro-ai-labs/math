import Paper20.SharpSmall
import Paper20.SharpFive
import Paper20.SharpMiddle
import Paper20.SharpFilter
import Paper20.SharpCases
import Paper20.SharpAttainment

/-!
# Sharp remainder outside the five candidate classes

The shortest vector gives a split with two positive denominator norms.
Their product separates the closed forms, the four possible equality
classes, and the range where a bound on the remainders suffices.
-/

namespace Paper20
open Paper7

private lemma norm_gap (z : GInt) (h : 5 < gnorm z) : 8 ≤ gnorm z := by
  by_contra! h'
  obtain ⟨x,y⟩ := z
  simp only [gnorm] at h h'
  obtain ⟨hx,hx'⟩ : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith
  obtain ⟨hy,hy'⟩ : -2 ≤ y ∧ y ≤ 2 := by constructor <;> nlinarith
  interval_cases x <;> interval_cases y <;> revert h h' <;> decide

private lemma sharp_generic (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0,0)) (hr : (P.inv * M).c ≠ (0,0)) (hm : 12 ≤ MVal M.c)
    (hp : 16 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c) :
    5 * |KPlusMat M| < 4 * MVal M.c + 4 := by
  set Q := P.inv * M
  let x := Real.sqrt (gnorm P.c : ℝ)
  let y := Real.sqrt (gnorm Q.c : ℝ)
  let B : ℝ := 4 * (MVal M.c : ℝ) + 1
  have hP : (1:ℝ) ≤ gnorm P.c := by exact_mod_cast (gnorm_pos_iff _).mpr hn
  have hQ : (1:ℝ) ≤ gnorm Q.c := by exact_mod_cast (gnorm_pos_iff _).mpr hr
  have hx : 1 ≤ x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hy : 1 ≤ y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hb : 49 ≤ B := by
    have hm' : (12:ℝ) ≤ MVal M.c := by exact_mod_cast hm
    unfold B
    linarith
  have hC : Real.sqrt (gnorm M.c : ℝ) ≤ B := by
    unfold B
    linarith [MVal_lower_bound M.c hc]
  have hxy : Real.sqrt ((gnorm P.c : ℝ) * gnorm Q.c) = x*y :=
    Real.sqrt_mul (by linarith) _
  have hlo : 4 ≤ x*y := by
    have ht : (16:ℝ) ≤ (gnorm P.c : ℝ) * gnorm Q.c := by exact_mod_cast hp
    rw [← hxy, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hhi : (x^2 + y^2)^2 ≤ 2 * B^2 := by
    have hsq : (gnorm M.c : ℝ) ≤ B^2 := (Real.sqrt_le_iff.mp hC).2
    unfold x y
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    exact le_trans (by exact_mod_cast hs) (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hbound := sharp_real x y B hx hy hb hlo hhi
  have hk := KPlus_splitting_bound M P ha hc hn hr
  rw [hxy] at hk
  have hL := div_le_div_of_nonneg_right hC (by linarith : 0 ≤ 2*(x*y))
  have h1 : |FReal SL2Mod8.one P| ≤ 3/4*x := FReal_three_quarters _ _ hn
  have h2 : |FReal (mod8 P) Q| ≤ 3/4*y := FReal_three_quarters _ _ hr
  have h : 5 * |(KPlusMat M : ℝ)| < 4 * (MVal M.c : ℝ) + 4 := by
    unfold B at hbound hL
    linarith only [hk, h1, h2, hL, hbound]
  exact_mod_cast h

private theorem sharp_estimate (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    5 * |KPlusMat M| ≤ 4 * MVal M.c + 4 ∧
    (5 * |KPlusMat M| = 4 * MVal M.c + 4 →
      M.c.2 = 0 ∧ M.c.1 % 20 = 17 ∧ 1 < M.c.1 ∧
        (GCong M.c M.a (1, 2) ∨ GCong M.c M.a (1, -2) ∨
         GInvCong M.c M.a (1, 2) ∨ GInvCong M.c M.a (1, -2))) := by
  have hpos : M.c ≠ (0,0) := (gnorm_pos_iff _).mp (by omega)
  obtain ⟨P, hnz, hs⟩ := exists_short_gaussian_vector M.a M.c hpos
  obtain ⟨hn, hr⟩ := short_vector_both_nonzero M P hN hnz hs
  have hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  rw [← hQ] at hr hs
  rcases lt_trichotomy (gnorm P.c * gnorm (P.inv * M).c) 5 with hl|he|hg
  · have h := sharp_small M P ha hc hN hnot hn hr (by omega)
    exact ⟨h.le, fun eq => (h.ne eq).elim⟩
  · exact sharp_five M P ha hc he
  rw [← gnorm_mul] at hg
  have hp := norm_gap _ hg
  rw [gnorm_mul] at hp
  by_cases hlarge : 12 ≤ MVal M.c
  · have h : 5 * |KPlusMat M| < 4 * MVal M.c + 4 := by
      rcases lt_or_ge (gnorm P.c * gnorm (P.inv * M).c) 16 with h|h
      · exact sharp_middle M P ha hc hn hr hlarge hp h
      · exact sharp_generic M P ha hc hn hr hlarge h hs
    exact ⟨h.le, fun eq => (h.ne eq).elim⟩
  have hC := MVal_lower_bound M.c hc
  have hm : 1 ≤ MVal M.c := by
    have h5 : (5:ℝ) ≤ gnorm M.c := by exact_mod_cast hN
    have h2 : (2:ℝ) ≤ Real.sqrt (gnorm M.c : ℝ) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have h0 : (0:ℝ) < MVal M.c := by linarith
    exact_mod_cast h0
  have hu : MVal M.c ≤ 11 := by omega
  rcases lt_or_ge (gnorm M.c) (gridCut (MVal M.c)) with hz | hz
  · have h := sharp_filter M P ha hc hn hr hm hu hp hs hz
    exact ⟨h.le, fun eq => (h.ne eq).elim⟩
  have hbound : gnorm M.c ≤ 2025 := by
    have hu' : (MVal M.c : ℝ) ≤ 11 := by exact_mod_cast hu
    have h45 : Real.sqrt (gnorm M.c : ℝ) ≤ 45 := by linarith
    have h : (gnorm M.c : ℝ) ≤ 2025 := by linarith [(Real.sqrt_le_iff.mp h45).2]
    exact_mod_cast h
  obtain ⟨n,hsz,hgrid⟩ := sharp_cells M.c hc hm hu hz
  exact sharp_grid M ha hc hN hnot n hsz hbound hgrid

/-- The uniform remainder bound, with no asymptotic or external census hypothesis. -/
theorem sharp_bound (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    5 * |KPlusMat M| ≤ 4 * MVal M.c + 4 :=
  (sharp_estimate M ha hc hN hnot).1

/-- Equality occurs exactly at c = 17 + 20t, t ≥ 0, on the two classes
1 ± 2i and their inverses. -/
theorem sharp_equality_iff (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hN : 5 ≤ gnorm M.c) (hnot : ¬ InS5 M.a M.c) :
    5 * |KPlusMat M| = 4 * MVal M.c + 4 ↔
      M.c.2 = 0 ∧ M.c.1 % 20 = 17 ∧ 1 < M.c.1 ∧
        (GCong M.c M.a (1, 2) ∨ GCong M.c M.a (1, -2) ∨
         GInvCong M.c M.a (1, 2) ∨ GInvCong M.c M.a (1, -2)) := by
  refine ⟨(sharp_estimate M ha hc hN hnot).2, ?_⟩
  rintro ⟨hs,hr,hpos,hk⟩
  exact sharp_four_suffices M ha hc hs hr hpos hk

end Paper20
