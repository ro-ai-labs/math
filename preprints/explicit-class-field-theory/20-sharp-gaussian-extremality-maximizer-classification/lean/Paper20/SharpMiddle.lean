import Paper20.ClosedFormsAndClassification

/-!
For norm products from eight to fifteen, the small remainder table gives
a uniform bound of two on the sum of absolute remainders. At product
eight the parity restriction reduces this to five quarters.
-/

namespace Paper20

open Paper7

/-- An integer upper bound for four times the absolute remainder at norms below sixteen. -/
private def quarterBound (n : ℤ) : ℤ :=
  if n == 1 then 1
  else if n == 2 then 3
  else if n == 4 then 6
  else if n == 5 then 5
  else if n == 8 then 4
  else if n == 9 || n == 10 || n == 13 then 7
  else 0

private lemma quarter_bound (g : SL2Mod8) (P : SL2Zi)
    (hl : 1 ≤ gnorm P.c) (hh : gnorm P.c < 16) :
    4 * |FReal g P| ≤ (quarterBound (gnorm P.c) : ℝ) := by
  have table : ∀ i : Fin 16, 0 ≤ quarterBound i ∧
      baseBoundSq i ≤ ((i : ℤ) * quarterBound i)^2 := by decide
  let i : Fin 16 := ⟨(gnorm P.c).toNat, by omega⟩
  have hi : (i : ℤ) = gnorm P.c := by simp only [i]; omega
  have ht := table i
  rw [hi] at ht
  have hsq := (F4N_base_le_20 g P hl (by omega)).trans ht.2
  have hb : |F4N g P| ≤ gnorm P.c * quarterBound (gnorm P.c) :=
    abs_le_of_sq_le_sq hsq (mul_nonneg (by omega) ht.1)
  have hc : (0 : ℝ) < gnorm P.c := by exact_mod_cast hl
  have hb' : |(F4N g P : ℝ)| ≤ (gnorm P.c : ℝ) * (quarterBound (gnorm P.c) : ℝ) := by
    exact_mod_cast hb
  unfold FReal
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (gnorm P.c : ℝ)), ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
  linarith

private lemma combined_quarters (m n : ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : 8 ≤ m*n) (hhi : m*n < 16) (he : n % 2 = 0 → m % 2 = 1) :
    quarterBound m + quarterBound n ≤ 8 ∧
    (m*n = 8 → quarterBound m + quarterBound n ≤ 5) := by
  have table : ∀ i j : Fin 16, 8 ≤ (i : ℤ)*j → (i : ℤ)*j < 16 →
      ((j : ℤ) % 2 = 0 → (i : ℤ) % 2 = 1) →
      quarterBound i + quarterBound j ≤ 8 ∧
      ((i : ℤ)*j = 8 → quarterBound i + quarterBound j ≤ 5) := by decide
  let i : Fin 16 := ⟨m.toNat, by have : m < 16 := (by nlinarith); omega⟩
  let j : Fin 16 := ⟨n.toNat, by have : n < 16 := (by nlinarith); omega⟩
  have hi : (i : ℤ) = m := by simp only [i]; omega
  have hj : (j : ℤ) = n := by simp only [j]; omega
  have ht := table i j
  rw [hi, hj] at ht
  exact ht hlo hhi he

/-- The small-norm table bounds the two remainders without a size
hypothesis on the modulus. At product eight parity saves three quarters. -/
theorem middle_remainders (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0))
    (hlo : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hhi : gnorm P.c * gnorm (P.inv * M).c < 16) :
    let u := |FReal SL2Mod8.one P| + |FReal (mod8 P) (P.inv * M)|
    u ≤ 2 ∧ (gnorm P.c * gnorm (P.inv * M).c = 8 → u ≤ 5/4) := by
  dsimp only
  set Q := P.inv * M
  have hP : 1 ≤ gnorm P.c := (gnorm_pos_iff _).mpr hn
  have hQ : 1 ≤ gnorm Q.c := (gnorm_pos_iff _).mpr hr
  have h1 := quarter_bound SL2Mod8.one P hP (by nlinarith)
  have h2 := quarter_bound (mod8 P) Q hQ (by nlinarith)
  have hpair := combined_quarters _ _ hP hQ hlo hhi (fun h =>
    (isOdd8_iff_gnorm_odd P.c).mp (even_rprime_odd_col M P ha hc h).2)
  constructor
  · have hq : (quarterBound (gnorm P.c) : ℝ) + quarterBound (gnorm Q.c) ≤ 8 := by
      exact_mod_cast hpair.1
    linarith only [h1, h2, hq]
  · intro h8
    have hq : (quarterBound (gnorm P.c) : ℝ) + quarterBound (gnorm Q.c) ≤ 5 := by
      exact_mod_cast hpair.2 h8
    linarith only [h1, h2, hq]

/-- In the intermediate range of norm products the sharp estimate is strict
as soon as the unrestricted envelope reaches twelve. -/
theorem sharp_middle (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0, 0)) (hr : (P.inv * M).c ≠ (0, 0)) (hM : 12 ≤ MVal M.c)
    (hlo : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hhi : gnorm P.c * gnorm (P.inv * M).c < 16) :
    5 * |KPlusMat M| < 4 * MVal M.c + 4 := by
  have split := KPlus_splitting_bound M P ha hc hn hr
  have pair := middle_remainders M P ha hc hn hr hlo hhi
  set Q := P.inv * M
  have hB := MVal_lower_bound M.c hc
  have hM' : (12 : ℝ) ≤ MVal M.c := by exact_mod_cast hM
  let t := Real.sqrt ((gnorm P.c : ℝ) * (gnorm Q.c : ℝ))
  have hs : (8 : ℝ) ≤ (gnorm P.c : ℝ) * (gnorm Q.c : ℝ) := by exact_mod_cast hlo
  have ht : 14/5 ≤ t := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hp : 0 < 2*t := by linarith
  have goal : 5 * |(KPlusMat M : ℝ)| < 4 * (MVal M.c : ℝ) + 4 := by
    by_cases h8 : gnorm P.c * gnorm Q.c = 8
    · have hterm : Real.sqrt (gnorm M.c : ℝ) / (2*t) ≤ (4*(MVal M.c : ℝ)+1)*5/28 := by
        rw [div_le_iff₀ hp]
        nlinarith
      linarith only [pair.2 h8, split, hterm, hM']
    · have hnine : 9 ≤ gnorm P.c * gnorm Q.c := by omega
      have h9 : (9 : ℝ) ≤ (gnorm P.c : ℝ) * (gnorm Q.c : ℝ) := by exact_mod_cast hnine
      have ht3 : 3 ≤ t := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      have hterm : Real.sqrt (gnorm M.c : ℝ) / (2*t) ≤ (4*(MVal M.c : ℝ)+1)/6 := by
        rw [div_le_iff₀ hp]
        nlinarith
      linarith only [pair.1, split, hterm, hM']
  exact_mod_cast goal

end Paper20
