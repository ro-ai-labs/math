import Paper20.ProductCut

/-! A coarse product cutoff, expressed by two integer inequalities.
Write C for the modulus length, u = √C, and t for the product of the
two split lengths. For t ≤ 6u/5 an elementary chord suffices. For the
remaining products use q = t/u and the bound on the sum of squares. -/
namespace Paper20
open Paper7

-- The sublevel test becomes a strictly concave quadratic after
-- clearing the positive denominator.
private lemma chord_lt (a b t C K : ℝ)
    (ha : 0 < a) (hl : a ≤ t) (hu : t ≤ b)
    (h1 : 3/4*a+C/(2*a) < K) (h2 : 3/4*b+C/(2*b) < K) :
    3/4*t+C/(2*t) < K := by
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by linarith : 0 < 2*a)] at h1
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by linarith : 0 < 2*b)] at h2
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by linarith : 0 < 2*t)]
  by_cases h : 0 ≤ 2*K-3/2*(a+t)
  · nlinarith only [h1,mul_nonneg (sub_nonneg.mpr hl) h]
  · have hh : 2*K-3/2*(b+t) ≤ 0 := by linarith
    nlinarith only [h2,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hh]

private lemma coarse (x y C K : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hc : 0 < C) (ht : 32/5 ≤ x*y) (hs : (x^2+y^2)^2 ≤ 2*C^2)
    (h1 : 111/20+5*C/64 < K) (h2 : 67/50*Real.sqrt C+3/4 < K) :
    3/4*(x+y)+C/(2*(x*y)) < K := by
  let u := Real.sqrt C
  have hp : 0 < u := Real.sqrt_pos.mpr hc
  have he : u^2 = C := Real.sq_sqrt hc.le
  by_cases hu : x*y ≤ 6/5*u
  · have hxy : x+y ≤ x*y+1 := by nlinarith
    have hh : 3/4*(x*y)+C/(2*(x*y)) < K-3/4 := by
      apply chord_lt (32/5) (6/5*u) _ _ _ (by norm_num) ht hu
      · rw [show C/(2*(32/5)) = 5*C/64 by ring]; linarith only [h1]
      · have : C/(2*(6/5*u)) = 5/12*u := by
          rw [← he]
          field_simp
          ring
        rw [this]
        linarith only [h2,hp]
    linarith only [hh,hxy]
  let q := x*y/u
  have hv : q*u = x*y := div_mul_cancel₀ _ hp.ne'
  have hl : 6/5 ≤ q := (le_div_iff₀ hp).mpr (le_of_not_ge hu)
  have hc' : x^2+y^2 ≤ 71/50*C := by nlinarith [sq_nonneg (x^2+y^2-71/50*C)]
  have hr : q ≤ 71/100*u := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [hc',he,sq_nonneg (x-y)]
  have hb : x+y ≤ 143/120*u+5/6*q := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [he,hc',hv,sq_nonneg (x+y-6/5*u)]
  have hq : 0 < q := by linarith
  have hd : C/(2*(x*y)) = u/(2*q) := by
    rw [← hv,← he]
    field_simp
  have hq' : 5/8*q+u/(2*q) ≤ 71/160*u + 3/4 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < 2*q)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),hp]
  rw [hd]
  linarith only [hb,hq',h2,hp]

/-- A sufficient integer test for all shortest splits of product above 37.
Both inequalities account for rounding down to an integral symbol. -/
theorem list_coarse (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hi : 5 ∣ M.c.2)
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2*gnorm M.c)
    (k : ℤ) (hk : 1456 < 320*k) (h1 : 625*gnorm M.c < (320*k-1456)^2)
    (h2 : 134^4*gnorm M.c < (100*k+25)^4) : |KPlusMat M| ≤ k := by
  set Q := P.inv * M
  have hn : P.c ≠ (0,0) := by
    intro he
    rw [he,show gnorm (0,0) = 0 from rfl,zero_mul] at hp
    omega
  have hd : Q.c ≠ (0,0) := by
    intro he
    rw [he,show gnorm (0,0) = 0 from rfl,mul_zero] at hp
    omega
  have h5 : 5 ∣ gnorm P.c * gnorm Q.c → 25 ∣ gnorm P.c * gnorm Q.c :=
    multiple_product_dvd M P hr hi (by
      ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring))
  rw [← gnorm_mul] at hp h5
  let C := Real.sqrt (gnorm M.c : ℝ)
  let x := Real.sqrt (gnorm P.c : ℝ)
  let y := Real.sqrt (gnorm Q.c : ℝ)

  have hN : (0:ℝ) < gnorm M.c := by
    have hu : 1 ≤ gnorm P.c := (gnorm_pos_iff _).mpr hn
    have hv : 1 ≤ gnorm Q.c := (gnorm_pos_iff _).mpr hd
    exact_mod_cast (show 0 < gnorm M.c by nlinarith only [hu,hv,hs])
  have he : C^2 = (gnorm M.c:ℝ) := Real.sq_sqrt hN.le
  have hc' : 0 < C := Real.sqrt_pos.mpr hN
  have hk' : (1456:ℝ) < 320*k := by exact_mod_cast hk
  have hl : 111/20+5*C/64 < (k:ℝ)+1 := by
    have he' : 25*C < (320:ℝ)*k-1456 := by
      apply lt_of_pow_lt_pow_left₀ 2 (by linarith only [hk'])
      rw [mul_pow,he,show (25:ℝ)^2=625 by norm_num]
      exact_mod_cast h1
    linarith only [he']
  have hu : 67/50*Real.sqrt C+3/4 < (k:ℝ)+1 := by
    have he' : 134*Real.sqrt C < (100:ℝ)*k+25 := by
      apply lt_of_pow_lt_pow_left₀ 4 (by linarith only [hk'])
      rw [mul_pow,show Real.sqrt C ^ 4 = (gnorm M.c:ℝ) by
        rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt hc'.le, he]]
      exact_mod_cast h2
    linarith only [he']
  have hn' : (1:ℝ) ≤ gnorm P.c := by exact_mod_cast (gnorm_pos_iff _).mpr hn
  have hd' : (1:ℝ) ≤ gnorm Q.c := by exact_mod_cast (gnorm_pos_iff _).mpr hd
  have hx : 1 ≤ x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hy : 1 ≤ y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hxy : Real.sqrt ((gnorm P.c : ℝ) * gnorm Q.c) = x*y :=
    Real.sqrt_mul (by linarith) _
  have hf : |FReal SL2Mod8.one P| ≤ 3/4*x := FReal_three_quarters _ _ hn
  have hg : |FReal (mod8 P) Q| ≤ 3/4*y := FReal_three_quarters _ _ hd

  have ht : 32/5 ≤ x*y := by
    have hb := product_gap _ hp
    have ht : 41 ≤ gnorm (gmul P.c Q.c) := by
      by_contra! h
      have hh : gnorm (gmul P.c Q.c) = 40 := by omega
      rw [hh] at h5
      exact absurd h5 (by decide)
    rw [gnorm_mul] at ht
    have hh : (41:ℝ) ≤ (gnorm P.c:ℝ) * gnorm Q.c := by exact_mod_cast ht
    rw [← hxy, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hs' : (x^2+y^2)^2 ≤ 2*C^2 := by
    unfold x y
    rw [he, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    exact_mod_cast hs
  have hh := coarse x y C (k+1) hx hy hc' ht hs' hl hu
  have hb := KPlus_splitting_bound M P ha hc hn hd
  rw [hxy] at hb
  have hv : |(KPlusMat M:ℝ)| < (k:ℝ)+1 := by linarith only [hb,hf,hg,hh]
  exact Int.lt_add_one_iff.mp (by exact_mod_cast hv)

end Paper20
