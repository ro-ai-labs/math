import Paper20.ProductCut
import Paper20.AngularTable

/-! Large products in a shortest split, uniformly in the angle. -/
namespace Paper20
open Paper7

private lemma large (x y C : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 190 ≤ C)
    (ht : 32/5 ≤ x*y) (hs : (x^2+y^2)^2 ≤ 2*C^2) :
    3/4*(x+y)+C/(2*(x*y)) ≤ 2/25*C+21/4 := by
  have ht' : 0 < 2*(x*y) := by linarith
  by_cases hu : x*y ≤ 13
  · have hh : x+y ≤ x*y+1 := by nlinarith
    suffices 3/4*(x*y+1)+C/(2*(x*y)) ≤ 2/25*C+21/4 by linarith
    rw [← le_sub_iff_add_le', div_le_iff₀ ht']
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ht), hc, ht]
  have h : x^2+y^2 ≤ 71/50*C := by nlinarith [sq_nonneg (x^2+y^2-71/50*C)]
  have he : x+y ≤ (71/50*C+2*(x*y)+400)/40 := by nlinarith [sq_nonneg (x+y-20)]
  have hb : x*y ≤ 71/100*C := by nlinarith [sq_nonneg (x-y)]
  have hl := le_of_not_ge hu
  suffices 3/4*((71/50*C+2*(x*y)+400)/40)+C/(2*(x*y)) ≤ 2/25*C+21/4 by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ ht']
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hl), hc, hl]

theorem angular_floor (c : GInt) : 2/25*Real.sqrt (gnorm c : ℝ) ≤ angularSupport c := by
  have ha := angular_A_le c
  have hb := angular_B_le c
  have hn := Real.sq_sqrt (show (0:ℝ) ≤ gnorm c by exact_mod_cast gnorm_nonneg c)
  simp only [gnorm, Int.cast_add, Int.cast_mul] at hn
  have he : Real.sqrt (gnorm c : ℝ)^2 = |(c.1:ℝ)|^2 + |(c.2:ℝ)|^2 := by
    simp only [sq_abs, gnorm, Int.cast_add, Int.cast_mul]; linarith
  have hx := abs_nonneg (c.1:ℝ)
  have hy := abs_nonneg (c.2:ℝ)
  by_cases h : |(c.2:ℝ)| ≤ 3*|(c.1:ℝ)|
  · have : 4 * Real.sqrt (gnorm c : ℝ) ≤ 4*|(c.1:ℝ)|+3*|(c.2:ℝ)| := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [he, mul_nonneg hy (sub_nonneg.mpr h), sq_nonneg |(c.2:ℝ)|]
    linarith
  have : Real.sqrt (gnorm c : ℝ) ≤ 2*|(c.2:ℝ)| := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [he, mul_self_le_mul_self (show 0 ≤ 3*|(c.1:ℝ)| by positivity)
      (le_of_not_ge h), sq_nonneg |(c.2:ℝ)|]
  linarith

private lemma short (c : GInt) (hc : IsPrimary c) (hr : 5 ∣ c.1) (hs : 5 ∣ c.2)
    (hC : Real.sqrt (gnorm c : ℝ) < 190) :
    5/52*Real.sqrt (gnorm c : ℝ) ≤ angularSupport c := by
  have hb := angular_B_le c
  have hn : Real.sqrt (gnorm c : ℝ)^2 = (c.1:ℝ)^2+(c.2:ℝ)^2 := by
    rw [Real.sq_sqrt (by exact_mod_cast gnorm_nonneg c)]
    simp [gnorm,sq]
  have hj : 0 ≤ angularSupport c := by linarith [abs_nonneg (c.2:ℝ)]
  have use17 (h : 8*|(c.1:ℝ)|-2*|(c.2:ℝ)| ≤ 68*angularSupport c) :
      5/52*Real.sqrt (gnorm c : ℝ) ≤ angularSupport c := by
    have hu : |(c.1:ℝ)| ≤ 19/2 * angularSupport c := by linarith
    apply le_of_sq_le_sq _ hj
    nlinarith only [hn, mul_self_le_mul_self (abs_nonneg _) hu, sq_abs (c.1:ℝ),
      mul_self_le_mul_self (abs_nonneg _) (show |(c.2:ℝ)| ≤ 4*angularSupport c by linarith),
      sq_abs (c.2:ℝ), sq_nonneg (angularSupport c), sq |(c.1:ℝ)|, sq |(c.2:ℝ)|]
  by_cases h0 : GDiv (1,4) c
  case neg =>
    have hh := angular_direct_le c (1,4) (by decide) h0
    change |((c.1*(-8) + c.2*2 : ℤ):ℝ)| / (4*(17:ℝ)) ≤ angularSupport c at hh
    push_cast at hh
    have hh' := abs_le.mp (div_le_iff₀ (by norm_num : (0:ℝ)<4*17) |>.mp hh)
    apply use17
    rw [abs_eq_max_neg, max_def]
    split <;> linarith [le_abs_self (c.2:ℝ),neg_le_abs (c.2:ℝ)]
  by_cases h1 : GDiv (1,-4) c
  case neg =>
    have hh := angular_direct_le c (1,-4) (by decide) h1
    change |((c.1*(8) + c.2*2 : ℤ):ℝ)| / (4*(17:ℝ)) ≤ angularSupport c at hh
    push_cast at hh
    have hh' := abs_le.mp (div_le_iff₀ (by norm_num : (0:ℝ)<4*17) |>.mp hh)
    apply use17
    rw [abs_eq_max_neg, max_def]
    split <;> linarith [le_abs_self (c.2:ℝ),neg_le_abs (c.2:ℝ)]
  rw [← angular_divides_iff _ _ (by decide)] at h0 h1
  obtain ⟨h4,h2⟩ := primary_coords _ hc
  simp only [angularDivides, gmul, gconj, gnorm] at h0 h1
  have ha : 17 ∣ c.1 ∧ 17 ∣ c.2 := by norm_num at h0 h1; omega
  have hdiv (x : ℤ) (hx : 5 ∣ x) (hx' : 17 ∣ x) : 85 ∣ x :=
    IsCoprime.mul_dvd (show IsCoprime (5:ℤ) 17 from ⟨7,-2,by norm_num⟩) hx hx'
  have hr' := hdiv _ hr ha.1
  have hs' := hdiv _ hs ha.2
  clear h0 h1 ha hr hs
  have hh : gnorm c < 36100 := by
    have := (Real.sqrt_lt (by exact_mod_cast gnorm_nonneg c) (by norm_num : (0:ℝ) ≤ 190)).mp hC
    norm_num at this
    exact_mod_cast this
  simp only [gnorm] at hh
  have hodd : c.1 % 2 = 1 := by omega
  clear h4
  have hl : 85 ≤ |c.1| := Int.le_of_dvd (abs_pos.mpr (by omega)) ((dvd_abs _ _).mpr hr')
  have he : c.2 = 0 := by
    by_contra h
    have hh2 : 170 ∣ c.2 := IsCoprime.mul_dvd (show IsCoprime (85:ℤ) 2 from
      ⟨1,-42,by norm_num⟩) hs' (Int.dvd_of_emod_eq_zero h2)
    have : 170 ≤ |c.2| := Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr hh2)
    nlinarith [sq_abs c.1,sq_abs c.2]
  have hu : |c.1| < 190 := by nlinarith [sq_abs c.1,sq_nonneg c.2]
  have hd : ¬ GDiv (2,3) c := by
    rintro ⟨q,hq⟩
    have hq1 := congrArg Prod.fst hq
    have hq2 := congrArg Prod.snd hq
    simp only [gmul] at hq1 hq2
    have hd : 13 ∣ c.1 := ⟨-q.1 - q.2, by linarith⟩
    have hu' : 1105 ≤ |c.1| := Int.le_of_dvd (by omega) ((dvd_abs _ _).mpr
      (IsCoprime.mul_dvd (show IsCoprime (85:ℤ) 13 from ⟨2,-13,by norm_num⟩) hr' hd))
    omega
  have hh' := angular_direct_le c (2,3) (by decide) hd
  change |((c.1*(-5)+c.2*(-1):ℤ):ℝ)| / (4*(13:ℝ)) ≤ angularSupport c at hh'
  simp [gnorm,he,← sq,Real.sqrt_sq_eq_abs,abs_mul] at hh' ⊢
  linarith

/-- The angular bound for every shortest split outside the table. -/
theorem angular_cut (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hi : 5 ∣ M.c.2)
    (hn : P.c ≠ (0,0)) (hd : (P.inv * M).c ≠ (0,0))
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c) :

    |(KPlusMat M : ℝ)| ≤ angularSupport M.c + 21/4 := by
  have hk := KPlus_splitting_bound M P ha hc hn hd
  set Q := P.inv * M
  let C := Real.sqrt (gnorm M.c : ℝ)
  have hC : Real.sqrt (gnorm M.c : ℝ) = C := rfl
  let x := Real.sqrt (gnorm P.c : ℝ)
  let y := Real.sqrt (gnorm Q.c : ℝ)
  have hn' : (1:ℝ) ≤ gnorm P.c := by exact_mod_cast (gnorm_pos_iff _).mpr hn
  have hd' : (1:ℝ) ≤ gnorm Q.c := by exact_mod_cast (gnorm_pos_iff _).mpr hd
  have hx : 1 ≤ x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hy : 1 ≤ y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hxy : Real.sqrt ((gnorm P.c : ℝ) * gnorm Q.c) = x*y :=
    Real.sqrt_mul (by linarith) _
  have ht : 32/5 ≤ x*y := by
    have h40 : gnorm P.c * gnorm Q.c ≠ 40 := by
      intro hh
      have hh' := multiple_product_dvd M P hr hi (by
        ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring))
        (show 5 ∣ gnorm P.c * gnorm Q.c by rw [hh]; decide)
      change 25 ∣ gnorm P.c * gnorm Q.c at hh'
      rw [hh] at hh'
      revert hh'
      decide
    rw [← gnorm_mul] at hp
    have hu := product_gap _ hp
    rw [gnorm_mul] at hu
    have hh : (41:ℝ) ≤ (gnorm P.c : ℝ) * gnorm Q.c := by exact_mod_cast (show 41 ≤ gnorm P.c * gnorm Q.c by omega)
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

  have h0 : 0 ≤ C := Real.sqrt_nonneg _
  by_cases hu : C < 190
  · have hh := axis_estimate x y C hx hy h0 (by linarith) hs'
    have hmid : 5/52*C ≤ angularSupport M.c := short M.c hc hr hi hu
    linarith only [hk, hf, hg, hh, hmid]
  · have hh := large x y C hx hy (le_of_not_gt hu) ht hs'
    have hmid : 2/25*C ≤ angularSupport M.c := angular_floor M.c
    linarith only [hk, hf, hg, hh, hmid]

end Paper20
