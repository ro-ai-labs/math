import Paper20.DirectionalMultiple

/-! Uniform estimates for the part of a shortest split beyond norm product 37.
For a real multiple of 5 below length 1000, the first available prime is
17 or 13. Above that length the smaller slope 2/25 suffices. -/

namespace Paper20
open Paper7

/-- Slope selected by the first missing prime in the real case. -/
noncomputable def axisSlope (r : ℤ) : ℝ :=
  if ¬17 ∣ r then 2/17 else if ¬13 ∣ r then 5/52 else if ¬3 ∣ r then 1/12
  else if ¬37 ∣ r then 3/37 else 2/25

private lemma axis_floor (r : ℤ) : 2/25 ≤ axisSlope r := by
  unfold axisSlope
  split_ifs <;> norm_num

private lemma axis_short (r : ℤ) (hr : 5 ∣ r) (hp : 0 < |r|) (hu : |r| < 1000) :
    5/52 ≤ axisSlope r := by
  unfold axisSlope
  split
  · norm_num
  split
  · norm_num
  exfalso
  have h17 : 17 ∣ r := by tauto
  have h13 : 13 ∣ r := by tauto
  have h : 1105 ∣ r := by
    have hh := IsCoprime.mul_dvd (show IsCoprime (5:ℤ) 17 from ⟨7,-2,by norm_num⟩) hr h17
    exact IsCoprime.mul_dvd (show IsCoprime ((5:ℤ)*17) 13 from ⟨2,-13,by norm_num⟩) hh h13
  simp only [abs_eq_max_neg] at hu hp
  omega

-- For a fixed sum q of the lengths, t = xy ranges from q−1 to q²/4.
-- After clearing denominators the required difference is concave in t.
private lemma chord (q t : ℝ) (hq : 7 ≤ q) (hl : q-1 ≤ t) (hu : t ≤ q^2/4) :
    277/5*t*(q-7) ≤ (5*t-26)*(q^2-2*t) := by
  let f (z : ℝ) := (5*z-26)*(q^2-2*z)-277/5*z*(q-7)
  have hlo : 0 ≤ f (q-1) := by
    unfold f
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (q-9)), sq_nonneg (q-9-1/4)]
  have hhi : 0 ≤ f (q^2/4) := by
    have h : 0 ≤ 25*q^2-554*q+3358 := by nlinarith [sq_nonneg (25*q-277)]
    unfold f
    nlinarith only [mul_nonneg (sq_nonneg q) h]
  suffices 0 ≤ f t from sub_nonneg.mp this
  by_cases h : 0 ≤ 5*q^2+52-277/5*(q-7)-10*(q-1+q^2/4)
  · unfold f at hlo ⊢
    nlinarith only [hlo, mul_nonneg (sub_nonneg.mpr hl) h,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  · unfold f at hhi ⊢
    nlinarith only [hhi, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (le_of_not_ge h),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem axis_estimate (x y C : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 0 ≤ C)
    (ht : 25/4 ≤ x*y) (hs : (x^2+y^2)^2 ≤ 2*C^2) :
    3/4*(x+y)+C/(2*(x*y)) ≤ 5/52*C+21/4 := by
  have hc' : x^2+y^2 ≤ 71/50*C := by nlinarith [sq_nonneg (x^2+y^2-71/50*C)]
  have hp : 0 < 2*(x*y) := by linarith
  by_cases h : x+y ≤ 7
  · have hb : C/(2*(x*y)) ≤ C/(2*(25/4)) :=
      div_le_div_of_nonneg_left hc (by norm_num) (by linarith)
    rw [show C/(2*(25/4)) = 2*C/25 by ring] at hb
    linarith
  have pl : x+y-1 ≤ x*y := by nlinarith
  have pu : x*y ≤ (x+y)^2/4 := by nlinarith [sq_nonneg (x-y)]
  have hh := chord _ _ (le_of_not_ge h) pl pu
  rw [← le_sub_iff_add_le', div_le_iff₀ hp]
  nlinarith only [hh, mul_nonneg (show 0 ≤ 5*(x*y)-26 by linarith)
    (sub_nonneg.mpr hc'), mul_nonneg (show 0 ≤ x*y by linarith) (sub_nonneg.mpr (le_of_not_ge h))]

private lemma axis_large_estimate (x y C : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 1000 ≤ C)
    (ht : 158/25 ≤ x*y) (hs : (x^2+y^2)^2 ≤ 2*C^2) :
    3/4*(x+y)+C/(2*(x*y)) ≤ 2/25*C+21/4 := by
  have term (t : ℝ) (h : 0 < t) (hl : t ≤ x*y) : C/(2*(x*y)) ≤ C/(2*t) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hxy : x+y ≤ x*y+1 := by nlinarith
  by_cases h7 : x*y ≤ 7
  · have hb := term _ (by norm_num) ht
    rw [show C/(2*(158/25)) = 25*C/316 by ring] at hb
    linarith
  by_cases h13 : x*y ≤ 13
  · linarith [term 7 (by norm_num) (le_of_not_ge h7)]
  have h : x^2+y^2 ≤ 3/2*C := by nlinarith [sq_nonneg (x^2+y^2-3/2*C)]
  have h' : (x+y)^2 ≤ 3*C := by nlinarith [sq_nonneg (x-y)]
  have : 3/4*(x+y) ≤ 2/25*C+21/4-C/(2*13) := by
    nlinarith [sq_nonneg (C-1000), sq_nonneg (3/4*(x+y)-(2/25*C+21/4-C/(2*13)))]
  linarith [term 13 (by norm_num) (le_of_not_ge h13)]


theorem product_gap (z : GInt) (h : 37 < gnorm z) : 40 ≤ gnorm z := by
  by_contra! h'
  obtain ⟨x,y⟩ := z
  simp only [gnorm] at h h'
  have hx : |x| ≤ 6 := by
    by_contra! he
    nlinarith [sq_abs x, sq_nonneg y]
  have hy : |y| ≤ 6 := by
    by_contra! he
    nlinarith [sq_abs y, sq_nonneg x]
  obtain ⟨_,_⟩ := abs_le.mp hx
  obtain ⟨_,_⟩ := abs_le.mp hy
  interval_cases x <;> interval_cases y <;> revert h h' <;> decide

/-- Beyond the finite product list, the real-axis estimate follows
from the shortest-vector inequality with no size restriction. -/
theorem product_cut (M P : SL2Zi) (r : ℤ) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (he : M.c = (r,0)) (hr : 5 ∣ r) (hr0 : 0 < |r|)
    (hn : P.c ≠ (0,0)) (hd : (P.inv * M).c ≠ (0,0))
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c) :
    |(KPlusMat M : ℝ)| ≤ axisSlope r * |(r:ℝ)| + 21/4 := by
  have hk := KPlus_splitting_bound M P ha hc hn hd
  set Q := P.inv * M
  let C := |(r:ℝ)|
  have hC : Real.sqrt (gnorm M.c : ℝ) = C := by
    simp [C, he, gnorm, ← sq, Real.sqrt_sq_eq_abs]
  rw [hC] at hk
  let x := Real.sqrt (gnorm P.c : ℝ)
  let y := Real.sqrt (gnorm Q.c : ℝ)
  have hn' : (1:ℝ) ≤ gnorm P.c := by exact_mod_cast (gnorm_pos_iff _).mpr hn
  have hd' : (1:ℝ) ≤ gnorm Q.c := by exact_mod_cast (gnorm_pos_iff _).mpr hd
  have hx : 1 ≤ x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hy : 1 ≤ y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hxy : Real.sqrt ((gnorm P.c : ℝ) * gnorm Q.c) = x*y :=
    Real.sqrt_mul (by linarith) _
  have ht : 158/25 ≤ x*y := by
    rw [← gnorm_mul] at hp
    have hu := product_gap _ hp
    rw [gnorm_mul] at hu
    have hh : (40:ℝ) ≤ (gnorm P.c : ℝ) * gnorm Q.c := by exact_mod_cast hu
    rw [← hxy, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hs' : (x^2+y^2)^2 ≤ 2*C^2 := by
    unfold x y
    rw [← hC, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by exact_mod_cast gnorm_nonneg M.c)]
    exact_mod_cast hs
  rw [hxy] at hk
  have hf : |FReal SL2Mod8.one P| ≤ 3/4*x := FReal_three_quarters _ _ hn
  have hg : |FReal (mod8 P) Q| ≤ 3/4*y := FReal_three_quarters _ _ hd
  have h0 : 0 ≤ C := abs_nonneg _
  change |(KPlusMat M : ℝ)| ≤ axisSlope r * C + 21/4
  by_cases hu : |r| < 1000
  · have hh := axis_estimate x y C hx hy h0 (by linarith) hs'
    linarith only [hk, hf, hg, hh, mul_le_mul_of_nonneg_right (axis_short r hr hr0 hu) h0]
  · have hh := axis_large_estimate x y C hx hy (by unfold C; exact_mod_cast le_of_not_gt hu) ht hs'
    linarith only [hk, hf, hg, hh, mul_le_mul_of_nonneg_right (axis_floor r) h0]

end Paper20
