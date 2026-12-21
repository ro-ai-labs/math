import Paper20.ClosedFormsAndClassification

/-!
For a short product w coprime to c, the class −w admits a split with
denominators 1 and w. Its main term is read directly from the column
(1+w,1) modulo 2+2i. On the real axis, Bézout's identity supplies this
class whenever the rational prime under w is missing.
-/

namespace Paper20
open Paper7

/-- A nonzero difference between a vector of squared length at most
148 and a unit cannot be a multiple of a modulus of length above 14. -/
private lemma short_difference {c x v : GInt} (hN : 196 < gnorm c)
    (hx : 5 ≤ gnorm x) (hu : gnorm x ≤ 148) (hv : gnorm v = 1) :
    ¬ GDiv c (gsub x v) := by
  rintro ⟨q,hq⟩
  have he : x ≠ v := by intro h; rw [h] at hx; omega
  have hn : q ≠ (0,0) := by
    intro h
    rw [h, zero_gmul] at hq
    apply he
    ext <;> [have ht := congrArg Prod.fst hq; have ht := congrArg Prod.snd hq] <;>
      (simp only [gsub] at ht; omega)
  have hdiff : gnorm (gsub x v) ≤ 190 := by
    have := gnorm_nonneg (gadd x (gmul (4,0) v))
    simp only [gnorm, gsub, gmul, gadd] at hu hv this ⊢
    linarith
  rw [hq, gnorm_mul] at hdiff
  have hp : 1 ≤ gnorm q := (gnorm_pos_iff q).mpr hn
  nlinarith

private lemma product_outside {a c w : GInt} (hN : 196 < gnorm c)
    (hl : 5 ≤ gnorm w) (hu : gnorm w ≤ 37) (hk : GCong c a (gneg w)) :
    ¬ InS5 a c := by
  have sep (u v : GInt) (hu' : 1 ≤ gnorm u ∧ gnorm u ≤ 4) (hv : gnorm v = 1) :
      ¬ GDiv c (gsub (gmul u a) v) := by
    obtain ⟨m, hm⟩ := hk
    rintro ⟨q, hq⟩
    apply short_difference (x := gmul u (gneg w)) hN _ _ hv
    · refine ⟨gsub q (gmul u m), ?_⟩
      rw [gmul_comm _ c, gmul_sub, gmul_comm c q, gmul_comm c (gmul u m),
          gmul_assoc, ← hq, ← hm]
      ext <;> (simp only [gsub, gmul]; ring)
    · rw [gnorm_mul, gnorm_neg]; nlinarith [hu'.1]
    · rw [gnorm_mul, gnorm_neg]; nlinarith [hu'.2]
  have unit (v : GInt) (hv : gnorm v = 1) : ¬ GCong c a v := by
    have h := sep (1,0) v (by decide) hv
    rw [one_gmul] at h
    exact h
  rintro (h | h | h | h | h)
  · exact unit _ (by decide) h
  · exact unit _ (by decide) h
  · exact unit _ (by decide) h
  · exact sep _ _ (by decide) (by decide) h
  · exact sep _ _ (by decide) (by decide) h

/-- A direct witness for a prescribed product of norm at most 37.
The coefficient vector is w times the slope at the first split column. -/
theorem product_witness (c w : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c)
    (hl : 5 ≤ gnorm w) (hu : gnorm w ≤ 37) (hcop : ∃ d : GInt, GInvCong c w d) :
    let v := gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ GCong c M.a (gneg w) ∧ ¬ InS5 M.a c ∧
      |((c.1*v.1 + c.2*v.2 : ℤ) : ℝ)| / (4 * (gnorm w : ℝ)) - 5 ≤ |(KPlusMat M : ℝ)| := by
  obtain ⟨d,q,hq⟩ := hcop
  let m := gadd (1,0) w
  let a := gsub (gmul m c) w
  let b := gsub q (gmul m d)
  have hdet : gsub (gmul a (gneg d)) (gmul b c) = (1,0) := by
    ext <;> [have he := congrArg Prod.fst hq; have he := congrArg Prod.snd hq] <;>
      (simp only [a, b, gsub, gmul, gneg] at he ⊢; linarith)
  let M : SL2Zi := ⟨a,b,c,gneg d,hdet⟩
  let P : SL2Zi := ⟨m,(-1,0),(1,0),(0,0), by ext <;> simp [gsub, gmul]⟩
  have ha : IsPrimary M.a := by
    change idx8 (gsub (gmul (gadd (1,0) w) c) w) = 1
    rw [idx8_gsub, idx8_gmul, idx8_gadd, show idx8 c = 1 from hc]
    generalize idx8 w = i
    revert i; decide
  have hk : GCong c M.a (gneg w) := by
    refine ⟨m, ?_⟩
    ext <;> simp [M, a, gsub, gneg]
  refine ⟨M, ha, rfl, hk, product_outside hN hl hu hk, ?_⟩
  have hQ : (P.inv * M).c = w := by
    ext <;> (simp only [P, M, a, SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gmul, gsub, gadd, gneg]; ring)
  have hne : (P.inv * M).c ≠ (0,0) := by
    rw [hQ]; exact (gnorm_pos_iff w).mp (by omega)
  have hP : P.c = (1,0) := rfl
  have hMc : M.c = c := rfl
  have hid := KPlus_splitting_identity M P ha hc (by rw [hP]; decide) hne
  rw [hMc, hP, hQ, one_gmul, show gnorm (1,0) = 1 by decide, Int.cast_one, mul_one] at hid
  let v := gmul w (L4Col1 (idx8 m) 1)
  have hL : L4 (mod8 P) (gmul c (gconj w)) = c.1*v.1 + c.2*v.2 := by
    change (gmul c (gconj w)).1 * (L4Col1 (idx8 m) 1).1 +
      (gmul c (gconj w)).2 * (L4Col1 (idx8 m) 1).2 = _
    simp only [v, gmul, gconj]
    ring
  rw [hL] at hid
  have hrem : |FReal SL2Mod8.one P + FReal (mod8 P) (P.inv * M)| ≤ 5 := by
    have h1 := abs_FReal_bound_N1 SL2Mod8.one P (by rw [hP]; decide)
    have h2 := FReal_three_quarters (mod8 P) (P.inv * M) hne
    rw [hQ] at h2
    have hs : Real.sqrt (gnorm w : ℝ) ≤ 19/3 := by
      have hw : (gnorm w : ℝ) ≤ 37 := by exact_mod_cast hu
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    exact (abs_add_le _ _).trans (by linarith)
  have htri := abs_sub_le (KPlusMat M : ℝ) 0 (FReal SL2Mod8.one P + FReal (mod8 P) (P.inv * M))
  have hpos : (0 : ℝ) < gnorm w := by exact_mod_cast (show 0 < gnorm w by omega)
  rw [sub_zero, zero_sub, abs_neg, hid, add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 * (gnorm w : ℝ)),
      ← hid] at htri
  change |((c.1*v.1 + c.2*v.2 : ℤ) : ℝ)| / (4 * (gnorm w : ℝ)) - 5 ≤ _
  linarith only [htri,hrem]

private lemma real_product_coprime (w : GInt) (r : ℤ)
    (h : IsCoprime (gnorm w) r) : ∃ d : GInt, GInvCong (r,0) w d := by
  obtain ⟨x,y,hxy⟩ := h
  refine ⟨gmul (x,0) (gconj w), (-y,0), ?_⟩
  rw [gmul_assoc, gmul_comm (gconj w), gmul_conj_self]
  ext <;> (simp only [gsub, gmul]; linarith)

private lemma real_product (r : ℤ) (hc : IsPrimary (r,0)) (hN : 196 < r*r)
    (w : GInt) (a b : ℤ) (α : ℝ) (hl : 5 ≤ gnorm w) (hu : gnorm w ≤ 37)
    (hn : gnorm w = b) (ha : |(gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)).1| = a)
    (hcop : IsCoprime (gnorm w) r) (hα : α = (a : ℝ) / (4*b)) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (r,0) ∧ GCong (r,0) M.a (gneg w) ∧
      ¬ InS5 M.a (r,0) ∧ α * |(r : ℝ)| - 5 ≤ |(KPlusMat M : ℝ)| := by
  obtain ⟨M, hp, he, hk, hs, hv⟩ := product_witness (r,0) w hc
    (by simpa [gnorm] using hN) hl hu (real_product_coprime w r hcop)
  refine ⟨M, hp, he, hk, hs, ?_⟩
  simp only [zero_mul, add_zero, Int.cast_mul, abs_mul, ← Int.cast_abs, ha, hn] at hv ⊢
  rw [hα, div_mul_eq_mul_div, mul_comm (a : ℝ)]
  exact hv

/-- The four real-axis slopes from the direct classes. Each individual
bound only requires the corresponding rational prime to be absent. -/
theorem product_real_witness (r : ℤ) (hc : IsPrimary (r,0)) (hN : 196 < r*r) :
    let witness (w : GInt) (α : ℝ) := ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (r,0) ∧
      GCong (r,0) M.a (gneg w) ∧ ¬ InS5 M.a (r,0) ∧ α * |(r : ℝ)| - 5 ≤ |(KPlusMat M : ℝ)|
    (¬ 17 ∣ r → witness (1,4) (2/17)) ∧ (¬ 13 ∣ r → witness (2,3) (5/52)) ∧
    (¬ 3 ∣ r → witness (0,3) (1/12)) ∧ (¬ 37 ∣ r → witness (-1,6) (3/37)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hp : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have hcop : IsCoprime (gnorm (1,4)) r := hp.coprime_iff_not_dvd.mpr h
    exact real_product r hc hN (1,4) 8 17 _ (by decide) (by decide) (by decide)
      (by decide) hcop (by norm_num)
  · have hp : Prime (13 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have hcop : IsCoprime (gnorm (2,3)) r := hp.coprime_iff_not_dvd.mpr h
    exact real_product r hc hN (2,3) 5 13 _ (by decide) (by decide) (by decide)
      (by decide) hcop (by norm_num)
  · have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have hcop : IsCoprime ((3:ℤ)^2) r := (hp.coprime_iff_not_dvd.mpr h).pow_left
    exact real_product r hc hN (0,3) 3 9 _ (by decide) (by decide) (by decide)
      (by decide) hcop (by norm_num)
  · have hp : Prime (37 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have hcop : IsCoprime (gnorm (-1,6)) r := hp.coprime_iff_not_dvd.mpr h
    exact real_product r hc hN (-1,6) 12 37 _ (by decide) (by decide) (by decide)
      (by decide) hcop (by norm_num)

end Paper20
