import Paper20.SharpReal

/-!
The shortest-vector inequality at modulus below 90 leaves at most 53
possible denominator norms on each side. Compare the absolute remainders
in thousandths and test the remaining translation term after squaring.
Every table entry and every pair comparison is checked by the kernel.
-/

namespace Paper20

open Paper7

/-- Each pair (n,A) gives 1000 |F| ≤ A at denominator norm n. -/
def normTable : List (ℤ × ℤ) := [
  (1,250), (2,750), (4,1500), (5,1200), (8,1000), (9,1750), (10,1750),
  (13,1693), (16,2000), (17,2177), (18,1750), (20,2500), (25,3750),
  (26,3825), (29,4039), (32,4243), (34,4374), (36,4500), (37,4563),
  (40,4744), (41,4803), (45,5032), (49,5250), (50,5304), (52,5409),
  (53,5461), (58,5712), (61,5858), (64,6000), (65,6047), (68,6185),
  (72,6364), (73,6409), (74,6452), (80,6709), (81,6750), (82,6792),
  (85,6915), (89,7076), (90,7116), (97,7387), (98,7425), (100,7500),
  (101,7538), (104,7649), (106,7722), (109,7831), (113,7973),
  (116,8078), (117,8113), (121,8250), (122,8285), (125,8386)]

private lemma norm_mem (z : GInt) (hl : 1 ≤ gnorm z) (hh : gnorm z < 128) :
    ∃ a : ℤ, (gnorm z, a) ∈ normTable := by
  have covers : ∀ i j : Fin 12, 1 ≤ (i : ℤ)^2 + (j : ℤ)^2 →
      (i : ℤ)^2 + (j : ℤ)^2 < 128 →
      (normTable.any fun p => decide (p.1 = (i : ℤ)^2 + (j : ℤ)^2)) = true := by decide +kernel
  have hx : |z.1| ≤ 11 := by unfold gnorm at hh; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hy : |z.2| ≤ 11 := by unfold gnorm at hh; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  let i : Fin 12 := ⟨|z.1|.toNat, by omega⟩
  let j : Fin 12 := ⟨|z.2|.toNat, by omega⟩
  have heq : (i : ℤ)^2 + (j : ℤ)^2 = gnorm z := by
    simp only [i, j, Int.toNat_of_nonneg (abs_nonneg _), sq_abs]
    simp only [gnorm, sq]
  have h := covers i j
  rw [heq] at h
  obtain ⟨⟨n, a⟩, hmem, hna⟩ := List.any_eq_true.mp (h hl hh)
  have he : n = gnorm z := of_decide_eq_true hna
  exact ⟨a, he ▸ hmem⟩

private lemma norm_entry (n a : ℤ) (h : (n,a) ∈ normTable) :
    0 ≤ a ∧ (n ≤ 20 → 1000000 * baseBoundSq n ≤ (4*n*a)^2) ∧
    (20 < n → 9000000 * n ≤ (4*a)^2) := by
  have table : (normTable.all fun p => decide (0 ≤ p.2 ∧
      (p.1 ≤ 20 → 1000000 * baseBoundSq p.1 ≤ (4*p.1*p.2)^2) ∧
      (20 < p.1 → 9000000 * p.1 ≤ (4*p.2)^2))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp table _ h)

private def pairCheck (m : ℤ) (p q : ℤ × ℤ) : Bool :=
  let d := 1000 * ((4*m+8)/5) - p.2 - q.2
  let z := gridCut m - 1
  decide (8 ≤ p.1*q.1 → (p.1+q.1)^2 ≤ 2*z →
    0 < d ∧ (q.1 % 2 = 0 ∨ 1000000*z < d^2 * 4 * p.1 * q.1))

set_option maxHeartbeats 10000000 in
private lemma filter_ok : ∀ m : Fin 12, 1 ≤ (m : ℤ) →
    (normTable.all fun p => normTable.all (pairCheck m p)) = true := by decide +kernel

private lemma pair_bound (m i j a b : ℤ) (hm : 1 ≤ m) (hh : m ≤ 11)
    (hi : (i,a) ∈ normTable) (hj : (j,b) ∈ normTable)
    (hlo : 8 ≤ i*j) (hs : (i+j)^2 ≤ 2*(gridCut m - 1)) :
    let d := 1000 * ((4*m+8)/5) - a - b
    0 < d ∧ (j % 2 = 0 ∨ 1000000*(gridCut m - 1) < d^2 * 4 * i * j) := by
  let k : Fin 12 := ⟨m.toNat, by omega⟩
  have heq : (k : ℤ) = m := by simp only [k]; omega
  have h := filter_ok k
  rw [heq] at h
  have hrow := List.all_eq_true.mp (h hm) _ hi
  have hpair := List.all_eq_true.mp hrow _ hj
  unfold pairCheck at hpair
  exact of_decide_eq_true hpair hlo hs

private lemma scaled_remainder (g : SL2Mod8) (P : SL2Zi) (hl : 1 ≤ gnorm P.c)
    (a : ℤ) (ha : (gnorm P.c,a) ∈ normTable) :
    1000 * |FReal g P| ≤ (a : ℝ) := by
  obtain ⟨hnn, hsmall, hlarge⟩ := norm_entry _ _ ha
  have hn : (0 : ℝ) < gnorm P.c := by exact_mod_cast hl
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast hnn
  by_cases h : gnorm P.c ≤ 20
  · have hb := F4N_base_le_20 g P hl h
    have hs : (1000 * F4N g P)^2 ≤ (4 * gnorm P.c * a)^2 := by
      linarith only [hb, hsmall h]
    have hu : |1000 * F4N g P| ≤ 4 * gnorm P.c * a :=
      abs_le_of_sq_le_sq hs (by positivity)
    have hu' : |1000 * (F4N g P : ℝ)| ≤ 4 * (gnorm P.c : ℝ) * a := by exact_mod_cast hu
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1000)] at hu'
    unfold FReal
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (gnorm P.c : ℝ)), ← mul_div_assoc,
        div_le_iff₀ (by positivity)]
    linarith only [hu']
  · have hs : (9000000 : ℝ) * gnorm P.c ≤ (4 * (a : ℝ))^2 := by
      exact_mod_cast hlarge (by omega)
    have hs' : (3000 * Real.sqrt (gnorm P.c : ℝ))^2 ≤ (4 * (a : ℝ))^2 := by
      rw [mul_pow, Real.sq_sqrt hn.le]
      linarith only [hs]
    have hF := FReal_three_quarters g P ((gnorm_pos_iff _).mp hl)
    linarith only [hF, (abs_le_of_sq_le_sq hs' (by positivity)).trans' (le_abs_self _)]

private lemma scaled_translation (z i j d : ℤ) (hz : 0 ≤ z)
    (hp : 8 ≤ i*j) (hd : 0 < d) (hb : 1000000*z < d^2 * 4 * i * j) :
    1000 * (Real.sqrt (z : ℝ) / (2 * Real.sqrt ((i : ℝ) * j))) < (d : ℝ) := by
  have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp' : (0 : ℝ) < (i : ℝ) * j := by exact_mod_cast (show 0 < i * j by omega)
  have hb' : (1000000 : ℝ) * z < (d : ℝ)^2 * 4 * i * j := by exact_mod_cast hb
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  refine (abs_lt_of_sq_lt_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt hz', mul_pow, mul_pow, Real.sq_sqrt hp'.le]
  linarith only [hb']

/-- A common test for both cutoffs. The supplied inequality bounds the
scaled translation term by the unused part of the target. For even
second norm that term vanishes. -/
theorem scaled_split (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0,0)) (hr : (P.inv * M).c ≠ (0,0))
    (hlo : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hsum : gnorm P.c + gnorm (P.inv * M).c < 128) (target : ℤ)
    (test : ∀ a b : ℤ, (gnorm P.c,a) ∈ normTable → (gnorm (P.inv * M).c,b) ∈ normTable →
      let d := 1000*target - a - b
      0 < d ∧ (gnorm (P.inv * M).c % 2 = 0 ∨
        1000000 * gnorm M.c < d^2 * 4 * gnorm P.c * gnorm (P.inv * M).c)) :
    |KPlusMat M| < target := by
  set Q := P.inv * M
  have hP : 1 ≤ gnorm P.c := (gnorm_pos_iff _).mpr hn
  have hQ : 1 ≤ gnorm Q.c := (gnorm_pos_iff _).mpr hr
  obtain ⟨a, hpa⟩ := norm_mem P.c hP (by omega)
  obtain ⟨b, hqb⟩ := norm_mem Q.c hQ (by omega)
  have hprem := scaled_remainder SL2Mod8.one P hP a hpa
  have hqrem := scaled_remainder (mod8 P) Q hQ b hqb
  let d := 1000*target - a - b
  have hpairs := test a b hpa hqb
  have hpos : 0 < d := hpairs.1
  have hrem : (a : ℝ) + b + d = 1000 * (target : ℝ) := by
    exact_mod_cast (show a + b + d = 1000 * target by unfold d; omega)
  have hk : |(KPlusMat M : ℝ)| < (target : ℝ) := by
    rcases hpairs.2 with he | hu
    · have hsplit := splitting_even_rprime_bound M P ha hc hn hr he
      have hd : (0 : ℝ) < d := by exact_mod_cast hpos
      linarith only [hsplit, hprem, hqrem, hrem, hd]
    · have htr := scaled_translation (gnorm M.c) _ _ d (gnorm_nonneg _) hlo hpos hu
      have hsplit := KPlus_splitting_bound M P ha hc hn hr
      linarith only [hsplit, hprem, hqrem, hrem, htr]
  exact_mod_cast hk

/-- In the range of small envelopes, the split alone proves strictness
below the tabulated cut. -/
theorem sharp_filter (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0,0)) (hr : (P.inv * M).c ≠ (0,0))
    (hM : 1 ≤ MVal M.c) (hhi : MVal M.c ≤ 11)
    (hlo : 8 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c)
    (hz : gnorm M.c < gridCut (MVal M.c)) :
    5 * |KPlusMat M| < 4 * MVal M.c + 4 := by
  have hcut : gridCut (MVal M.c) ≤ 2026 := by
    have table : ∀ i : Fin 12, gridCut i ≤ 2026 := by decide
    let i : Fin 12 := ⟨(MVal M.c).toNat, by omega⟩
    have hi : (i : ℤ) = MVal M.c := by simp only [i]; omega
    rw [← hi]; exact table i
  have hsum : gnorm P.c + gnorm (P.inv * M).c < 128 := by nlinarith
  let target := (4*MVal M.c + 8)/5
  have h : |KPlusMat M| < target := by
    apply scaled_split M P ha hc hn hr hlo hsum
    intro a b hpa hqb
    obtain ⟨hd, he | htr⟩ := pair_bound _ _ _ a b hM hhi hpa hqb hlo (by omega)
    · exact ⟨hd, Or.inl he⟩
    · exact ⟨hd, Or.inr (lt_of_le_of_lt (by omega) htr)⟩
  unfold target at h
  omega

end Paper20
