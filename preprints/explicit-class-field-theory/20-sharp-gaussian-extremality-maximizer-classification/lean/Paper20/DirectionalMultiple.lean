import Paper20.DirectionalAttainment
import Paper20.DirectionalLarge
import Paper20.SharpFive

/-!
When both primes above five divide the modulus, a split of norm product
five is impossible. At product eight the translation vanishes. All
higher products give a translation term bounded by one sixth of the
modulus.
-/

namespace Paper20
open Paper7

/-- If c is a multiple of five, then N(uc − vd) ≡ N(v)N(d) mod 5. -/
private lemma multiple_norm (c u v d z : GInt) (hr : 5 ∣ c.1) (hs : 5 ∣ c.2)
    (hz : z = gsub (gmul u c) (gmul v d)) :
    5 ∣ gnorm z - gnorm v * gnorm d := by
  obtain ⟨r, hr⟩ := hr
  obtain ⟨s, hs⟩ := hs
  let w := gmul u (r, s)
  have he : gmul u c = (5*w.1, 5*w.2) := by
    ext <;> (simp only [w, gmul, hr, hs]; ring)
  rw [hz, he, ← gnorm_mul]
  set a := gmul v d
  refine ⟨5*gnorm w - 2*(w.1*a.1 + w.2*a.2), ?_⟩
  simp only [gnorm, gsub]
  ring

/-- Both denominator norms are divisible by five if either one is. -/
theorem multiple_product_dvd (M P : SL2Zi) (hr : 5 ∣ M.c.1) (hs : 5 ∣ M.c.2)
    (hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a))
    (hp : 5 ∣ gnorm P.c * gnorm (P.inv * M).c) :
    25 ∣ gnorm P.c * gnorm (P.inv * M).c := by
  set Q := P.inv * M
  have hP : P.c = gsub (gmul Q.d M.c) (gmul Q.c M.d) := by
    have h : P = M * Q.inv := by
      have hM : P * Q = M := by
        simp only [Q, ← SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.one_mul']
      rw [← hM, SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.mul_one']
    rw [h]
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  have h5 : Prime (5 : ℤ) := by norm_num
  have both : 5 ∣ gnorm P.c ∧ 5 ∣ gnorm Q.c := by
    rcases h5.dvd_or_dvd hp with h | h
    · exact ⟨h, (dvd_sub_left (dvd_mul_of_dvd_left h _)).mp (multiple_norm _ _ _ _ _ hr hs hQ)⟩
    · exact ⟨(dvd_sub_left (dvd_mul_of_dvd_left h _)).mp (multiple_norm _ _ _ _ _ hr hs hP), h⟩
  exact mul_dvd_mul both.1 both.2

private lemma multiple_not_five (M P : SL2Zi) (hr : 5 ∣ M.c.1) (hs : 5 ∣ M.c.2)
    (hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a)) :
    gnorm P.c * gnorm (P.inv * M).c ≠ 5 := by
  intro hp
  have h25 := multiple_product_dvd M P hr hs hQ (by rw [hp])
  rw [hp] at h25
  norm_num at h25

private lemma multiple_gap (z : GInt) (h : 5 < gnorm z) : 8 ≤ gnorm z := by
  by_contra! h'
  obtain ⟨x, y⟩ := z
  simp only [gnorm] at h h'
  obtain ⟨hx, hx'⟩ : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith
  obtain ⟨hy, hy'⟩ : -2 ≤ y ∧ y ≤ 2 := by constructor <;> nlinarith
  interval_cases x <;> interval_cases y <;> revert h h' <;> decide

/-- For a modulus divisible by both primes above five, the short
classes and the norm-nine slope give a uniform upper envelope. -/
theorem dir_multiple_strong (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hnot : ¬ InS5 M.a M.c) (hz : 8100 ≤ gnorm M.c) (hr : 5 ∣ M.c.1) (hs : 5 ∣ M.c.2) :
    20 * |(KPlusMat M : ℝ)| ≤
      max (dirBase M.c : ℝ) (10/3 * Real.sqrt (gnorm M.c : ℝ) + 40) := by
  have hpos : M.c ≠ (0,0) := (gnorm_pos_iff _).mp (by omega)
  obtain ⟨P, hnz, hshort⟩ := exists_short_gaussian_vector M.a M.c hpos
  obtain ⟨hn, hq⟩ := short_vector_both_nonzero M P (by omega) hnz hshort
  have hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  rw [← hQ] at hq hshort
  rcases lt_or_gt_of_ne (multiple_not_five M P hr hs hQ) with hl | hg
  · have hb : 20 * |(KPlusMat M : ℝ)| ≤ max 20 (dirBase M.c : ℝ) := by
      exact_mod_cast (dir_small M P ha hc (by omega) hnot hn hq (by omega)).1
    rw [max_comm] at hb
    exact hb.trans (max_le_max_left _ (by linarith [Real.sqrt_nonneg (gnorm M.c : ℝ)]))
  · rw [← gnorm_mul] at hg
    have hp := multiple_gap _ hg
    rw [gnorm_mul] at hp
    apply le_max_of_le_right
    linarith only [dir_large_strong M P ha hc hn hq hp hshort hz]

/-- At these moduli the non-base contribution is at most 4C − 20. -/
theorem dir_multiple (M : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hnot : ¬ InS5 M.a M.c) (hz : 8100 ≤ gnorm M.c) (hr : 5 ∣ M.c.1) (hs : 5 ∣ M.c.2) :
    20 * |(KPlusMat M : ℝ)| ≤
      max (dirBase M.c : ℝ) (4 * Real.sqrt (gnorm M.c : ℝ) - 20) := by
  have hz' : (8100 : ℝ) ≤ gnorm M.c := by exact_mod_cast hz
  have hC : 90 ≤ Real.sqrt (gnorm M.c : ℝ) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  exact (dir_multiple_strong M ha hc hnot hz hr hs).trans (max_le_max_left _ (by linarith))

end Paper20
