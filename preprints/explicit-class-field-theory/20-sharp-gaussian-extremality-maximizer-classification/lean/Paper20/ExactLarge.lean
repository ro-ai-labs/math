import Paper20.ExactLower

/-!
For a shortest split beyond norm product 37 the next possibilities
are 41 and products at least 49. At 41 a rectangular estimate of the
translation is stronger than the Euclidean one. For the larger products
we clear denominators and use a concave quadratic on the initial range.
-/
namespace Paper20
open Paper7

private lemma large_gap (z : GInt) (hl : 37 < gnorm z)
    (h5 : 5 ∣ gnorm z → 25 ∣ gnorm z) :
    49 ≤ gnorm z ∨ gnorm z = 41 ∧ |z.1| ≤ 5 ∧ |z.2| ≤ 5 := by
  by_cases hu : 49 ≤ gnorm z
  · exact .inl hu
  right
  have hh : ∀ i j : Fin 13,
      let w : GInt := ((i.val:ℤ)-6, (j.val:ℤ)-6)
      37 < gnorm w → ¬ 49 ≤ gnorm w → (5 ∣ gnorm w → 25 ∣ gnorm w) →
      gnorm w = 41 ∧ |w.1| ≤ 5 ∧ |w.2| ≤ 5 := by decide
  have hx : -6 ≤ z.1 ∧ z.1 ≤ 6 := by unfold gnorm at hu; constructor <;> nlinarith
  have hy : -6 ≤ z.2 ∧ z.2 ≤ 6 := by unfold gnorm at hu; constructor <;> nlinarith
  let i : Fin 13 := ⟨(z.1+6).toNat, by omega⟩
  let j : Fin 13 := ⟨(z.2+6).toNat, by omega⟩
  have he : ((i.val:ℤ)-6, (j.val:ℤ)-6) = z := by ext <;> simp only [i,j] <;> omega
  specialize hh i j
  dsimp only at hh
  rw [he] at hh
  obtain ⟨he',hi,hj⟩ := hh hl hu h5
  exact ⟨he',by simpa only [← he] using hi,by simpa only [← he] using hj⟩

private lemma translation_41 (g : SL2Mod8) (c w : GInt)
    (hu : |w.1| ≤ 5) (hv : |w.2| ≤ 5) :
    |L4 g (gmul c (gconj w))| ≤ 10*(|c.1|+|c.2|) := by
  have h : |L1Val4 g|+|LiVal4 g| ≤ 2 := by
    have hh := LVal4_norm_bound g
    by_contra! h
    have h3 : 3 ≤ |L1Val4 g|+|LiVal4 g| := by omega
    nlinarith [sq_abs (L1Val4 g), sq_abs (LiVal4 g), sq_nonneg (|L1Val4 g|-|LiVal4 g|)]
  have bound (u v : ℤ) (h1 : |u| ≤ 5) (h2 : |v| ≤ 5) :
      |c.1*u + c.2*v| ≤ 5*(|c.1|+|c.2|) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg c.1,abs_nonneg c.2]
  have hx : |(gmul c (gconj w)).1| ≤ 5*(|c.1|+|c.2|) := by
    simpa [gmul, gconj] using bound _ _ hu hv
  have hy : |(gmul c (gconj w)).2| ≤ 5*(|c.1|+|c.2|) :=
    bound _ _ (by simpa [gconj] using hv) hu
  unfold L4
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hy (abs_nonneg _))).trans
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by linarith)

private lemma large_estimate (x y C : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hc : 1000 ≤ C) (ht : 7 ≤ x*y) (hs : (x^2+y^2)^2 ≤ 2*C^2) :
    3/4*(x+y)+C/(2*(x*y)) ≤ 2/25*C-12/5 := by
  by_cases hu : x*y ≤ 25
  · have hh : x+y ≤ x*y+1 := by nlinarith
    suffices 3/4*(x*y+1)+C/(2*(x*y)) ≤ 2/25*C-12/5 by linarith
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < 2*(x*y))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ht), hc, ht]
  have hl : C/(2*(x*y)) ≤ C/50 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have he : x^2+y^2 ≤ 3/2*C := by nlinarith [sq_nonneg (x^2+y^2-3/2*C)]
  have hb : (x+y)^2 ≤ 3*C := by nlinarith [sq_nonneg (x-y)]
  have : x+y ≤ C/16 := by nlinarith [sq_nonneg (x+y-60)]
  linarith

private lemma cutoff (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hi : 5 ∣ M.c.2) (hN : 1000000 ≤ gnorm M.c)
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2*gnorm M.c)
    (B : ℝ) (h0 : 2/25*Real.sqrt (gnorm M.c:ℝ) ≤ B + 12/5)
    (h1 : (4*|(M.c.1:ℝ)|+3*|(M.c.2:ℝ)|)/50 ≤ B + 12/5)
    (h2 : |(M.c.2:ℝ)|/4 ≤ B) :
    |(KPlusMat M:ℝ)| ≤ B := by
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
  have hc' : 1000 ≤ C := (Real.le_sqrt (by norm_num)
    (by exact_mod_cast gnorm_nonneg M.c)).mpr (by norm_num; exact_mod_cast hN)
  have hn' : (1:ℝ) ≤ gnorm P.c := by exact_mod_cast (gnorm_pos_iff _).mpr hn
  have hd' : (1:ℝ) ≤ gnorm Q.c := by exact_mod_cast (gnorm_pos_iff _).mpr hd
  have hx : 1 ≤ x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hy : 1 ≤ y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hxy : Real.sqrt ((gnorm P.c : ℝ) * gnorm Q.c) = x*y :=
    Real.sqrt_mul (by linarith) _
  have hf : |FReal SL2Mod8.one P| ≤ 3/4*x := FReal_three_quarters _ _ hn
  have hg : |FReal (mod8 P) Q| ≤ 3/4*y := FReal_three_quarters _ _ hd
  rcases large_gap _ hp h5 with h49 | ⟨h41,hu,hv⟩
  · rw [gnorm_mul] at h49
    have ht : 7 ≤ x*y := by
      have hh : (49:ℝ) ≤ (gnorm P.c : ℝ) * gnorm Q.c := by exact_mod_cast h49
      rw [← hxy, Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hs' : (x^2+y^2)^2 ≤ 2*C^2 := by
      unfold x y C
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
        Real.sq_sqrt (by exact_mod_cast gnorm_nonneg M.c)]
      exact_mod_cast hs
    have hh := large_estimate x y C hx hy hc' ht hs'
    have hk := KPlus_splitting_bound M P ha hc hn hd
    rw [hxy] at hk
    linarith only [hk,hf,hg,hh,h0]
  · rw [gnorm_mul] at h41
    have he : (gnorm P.c:ℝ)*gnorm Q.c = 41 := by exact_mod_cast h41
    have ht : x*y ≤ 7 := by
      rw [← hxy, he]
      exact Real.sqrt_le_iff.mpr (by norm_num)
    have hsum : x+y ≤ 8 := by nlinarith
    have hcap : 80 ≤ B + 12/5 := by linarith only [h0,hc']
    have hv' : |(L4 (mod8 P) (gmul M.c (gconj (gmul P.c Q.c))) : ℝ)| ≤
        10*(|(M.c.1:ℝ)|+|(M.c.2:ℝ)|) := by exact_mod_cast translation_41 _ _ _ hu hv
    have hk := KPlus_splitting_identity M P ha hc hn hd
    rw [hk,mul_assoc,he]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4*41)]
    apply (add_le_add_left (abs_add_le _ _) _).trans
    linarith only [hf,hg,hsum,hcap,hv',h1,h2]

/-- No shortest split beyond the finite list can improve its value
at a primary multiple of five of length at least 1000. -/
theorem list_large (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hi : 5 ∣ M.c.2) (hN : 1000000 ≤ gnorm M.c)
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2*gnorm M.c) :
    |(KPlusMat M:ℝ)| ≤ listMax M.c := by
  obtain ⟨h0,h1,h2⟩ := list_floor M.c hc hr hi (by omega)
  exact cutoff M P ha hc hr hi hN hp hs _ h0 h1 h2

end Paper20
