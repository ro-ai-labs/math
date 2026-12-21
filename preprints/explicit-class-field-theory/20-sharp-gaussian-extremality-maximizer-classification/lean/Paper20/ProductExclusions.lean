import Paper20.ProductSlopes

/-!
For a real modulus r, every rational prime shared by r and the product
of the two denominator norms divides both norms. The inert prime three
even divides each norm to order at least two. This removes successive
rows of the numerator table as r acquires more prime factors.
-/

namespace Paper20
open Paper7

private lemma axis_norm (q r : ℤ) (hqr : q ∣ r) (u v d z : GInt)
    (hz : z = gsub (gmul u (r,0)) (gmul v d)) :
    q ∣ gnorm z - gnorm v * gnorm d := by
  obtain ⟨k, rfl⟩ := hqr
  rw [hz, ← gnorm_mul]
  set a := gmul v d
  refine ⟨q*k^2*gnorm u - 2*k*(u.1*a.1 + u.2*a.2), ?_⟩
  simp only [gnorm, gsub, gmul]
  ring

private lemma axis_both (M P : SL2Zi) (r : ℤ) (hc : M.c = (r,0))
    (q : ℤ) (hq : Prime q) (hqr : q ∣ r)
    (hp : q ∣ gnorm P.c * gnorm (P.inv * M).c) :
    q ∣ gnorm P.c ∧ q ∣ gnorm (P.inv * M).c := by
  set Q := P.inv * M
  have hQ : Q.c = gsub (gmul P.a (r,0)) (gmul P.c M.a) := by
    rw [← hc]
    ext <;> (simp only [Q, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  have hP : P.c = gsub (gmul Q.d (r,0)) (gmul Q.c M.d) := by
    have h : P = M * Q.inv := by
      have hM : P * Q = M := by
        simp only [Q, ← SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.one_mul']
      rw [← hM, SL2Zi.mul_assoc', SL2Zi.mul_inv_self, SL2Zi.mul_one']
    rw [h, ← hc]
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  rcases hq.dvd_or_dvd hp with h | h
  · exact ⟨h, (dvd_sub_left (dvd_mul_of_dvd_left h _)).mp (axis_norm _ _ hqr _ _ _ _ hQ)⟩
  · exact ⟨(dvd_sub_left (dvd_mul_of_dvd_left h _)).mp (axis_norm _ _ hqr _ _ _ _ hP), h⟩

private lemma inert_three (z : GInt) (h : 3 ∣ gnorm z) : 9 ∣ gnorm z := by
  have he := Int.emod_eq_zero_of_dvd h
  rw [gnorm, Int.add_emod, Int.mul_emod z.1 z.1, Int.mul_emod z.2 z.2] at he
  have hx : z.1 % 3 = 0 ∧ z.2 % 3 = 0 := by
    have ha : 0 ≤ z.1 % 3 ∧ z.1 % 3 ≤ 2 := by omega
    have hb : 0 ≤ z.2 % 3 ∧ z.2 % 3 ≤ 2 := by omega
    generalize z.1 % 3 = a at he ha ⊢
    generalize z.2 % 3 = b at he hb ⊢
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    interval_cases a <;> interval_cases b <;> revert he <;> decide
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hx.1
  obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hx.2
  exact ⟨a*a + b*b, by rw [gnorm, ha, hb]; ring⟩

private lemma axis_rows (p : ℤ) (hp : 5 ≤ p) (hu : p ≤ 37) :
    productRealCap p * 17 ≤ 2 * (4*p) ∧
    (¬ 17 ∣ p → productRealCap p * 52 ≤ 5 * (4*p) ∧
    (¬ 13 ∣ p → productRealCap p * 12 ≤ 1 * (4*p) ∧
    (¬ 3 ∣ p → productRealCap p * 37 ≤ 3 * (4*p) ∧
    (¬ 37 ∣ p → productRealCap p * 25 ≤ 2 * (4*p))))) := by
  interval_cases p <;> decide

/-- Slope cap on the real axis according to the first prime among
17, 13, 3 and 37 that does not divide the modulus. -/
theorem product_axis_cap (M P : SL2Zi) (r : ℤ) (hc : M.c = (r,0)) (hr : 5 ∣ r)
    (hp : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 37) :
    let p := gnorm P.c * gnorm (P.inv * M).c
    ∀ v ∈ productSlopes p, |(v.1 : ℝ)| / (4*(p : ℝ)) ≤
      (if ¬ 17 ∣ r then 2/17 else if ¬ 13 ∣ r then 5/52 else if ¬ 3 ∣ r then 1/12
       else if ¬ 37 ∣ r then 3/37 else 2/25) := by
  dsimp only
  set p := gnorm P.c * gnorm (P.inv * M).c
  have square (q : ℤ) (hq : Prime q) (hqr : q ∣ r) (hqp : q ∣ p) : q*q ∣ p := by
    obtain ⟨hn, hd⟩ := axis_both M P r hc q hq hqr hqp
    exact mul_dvd_mul hn hd
  have h5 : p % 5 ≠ 0 ∨ p = 25 := by
    have := square 5 (by norm_num) hr
    omega
  have h3 (h : 3 ∣ r) : ¬ 3 ∣ p := by
    intro hqp
    obtain ⟨hn, hd⟩ := axis_both M P r hc 3 (by norm_num) h hqp
    have h81 : 81 ∣ p := mul_dvd_mul (inert_three _ hn) (inert_three _ hd)
    omega
  intro v hv
  have hcap := product_real_cap p hp hu h5 v hv
  have bound (a b : ℤ) (hb : 0 < b) (h : productRealCap p * b ≤ a * (4*p)) :
      |(v.1 : ℝ)| / (4*(p : ℝ)) ≤ (a : ℝ) / b := by
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    rw [div_le_div_iff₀ (by positivity) hb']
    exact_mod_cast (mul_le_mul_of_nonneg_right hcap hb.le).trans h
  obtain ⟨h, rest⟩ := axis_rows p hp hu
  split
  · simpa using bound 2 17 (by decide) h
  rename_i h17
  have := square 17 (by norm_num) (not_not.mp h17)
  obtain ⟨h, rest⟩ := rest (by omega)
  split
  · simpa using bound 5 52 (by decide) h
  rename_i h13
  have := square 13 (by norm_num) (not_not.mp h13)
  obtain ⟨h, rest⟩ := rest (by omega)
  split
  · simpa using bound 1 12 (by decide) h
  rename_i hthree
  obtain ⟨h, rest⟩ := rest (h3 (not_not.mp hthree))
  split
  · simpa using bound 3 37 (by decide) h
  rename_i h37
  have := square 37 (by norm_num) (not_not.mp h37)
  simpa using bound 2 25 (by decide) (rest (by omega))

end Paper20
