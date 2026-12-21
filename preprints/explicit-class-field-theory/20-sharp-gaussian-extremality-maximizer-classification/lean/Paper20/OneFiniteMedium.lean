import Paper20.ProductSlopes

/-! Products 9, 10 and 13 need the direction of the translation.
The two remainders together cost at most two. -/
namespace Paper20
open Paper7

-- Twentieths of a unit suffice here.
private def price (i : ℤ) : ℤ :=
  if i = 1 then 5 else if i = 2 then 15 else if i = 3 ∨ i = 6 then 0
  else if i = 4 then 30 else if i = 5 then 24 else 35

private lemma cost (g : SL2Mod8) (P : SL2Zi) (hl : 1 ≤ gnorm P.c) (hu : gnorm P.c ≤ 13) :
    20 * |FReal g P| ≤ (price (gnorm P.c) : ℝ) := by
  have bound : ∀ i : Fin 14, 0 ≤ price i ∧ 25 * baseBoundSq i ≤ (i * price i : ℤ)^2 :=
    by decide
  let i : Fin 14 := ⟨(gnorm P.c).toNat, by omega⟩
  have hi : (i : ℤ) = gnorm P.c := by simp only [i]; omega
  have h := bound i
  rw [hi] at h
  have hf := F4N_base_le_20 g P hl (by omega)
  have he : |5 * F4N g P| ≤ gnorm P.c * price (gnorm P.c) := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg (by omega) h.1)
    nlinarith only [hf,h.2]
  have hr : |5 * (F4N g P : ℝ)| ≤ (gnorm P.c:ℝ) * price (gnorm P.c) := by exact_mod_cast he
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5)] at hr
  have hp : (0:ℝ) < gnorm P.c := by exact_mod_cast hl
  rw [FReal,abs_div,abs_of_pos (by positivity : 0 < 4 * (gnorm P.c:ℝ)),
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem one_medium (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : 9 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c ≤ 13) :
    let p := gnorm P.c * gnorm (P.inv * M).c
    ∃ v ∈ productSlopes p, |(KPlusMat M : ℝ)| ≤
      |((v.1*M.c.1 + v.2*M.c.2 : ℤ) : ℝ)| / (4*(p : ℝ)) + 2 := by
  obtain ⟨v,hv,he⟩ := product_slopes M P ha hc (by omega)
  refine ⟨v,hv,?_⟩
  set Q := P.inv * M
  have hn : P.c ≠ (0,0) := by
    intro h
    rw [h, show gnorm (0,0) = 0 by decide, zero_mul] at hp
    omega
  have hd : Q.c ≠ (0,0) := by
    intro h
    rw [h, show gnorm (0,0) = 0 by decide, mul_zero] at hp
    omega
  have hi : 1 ≤ gnorm P.c := (gnorm_pos_iff _).mpr hn
  have hj : 1 ≤ gnorm Q.c := (gnorm_pos_iff _).mpr hd
  have hi' : gnorm P.c ≤ 13 := by nlinarith
  have hj' : gnorm Q.c ≤ 13 := by nlinarith
  have hsum : (price (gnorm P.c) : ℝ) + price (gnorm Q.c) ≤ 40 := by
    have table : ∀ i j : Fin 14, 9 ≤ (i:ℤ)*j → (i:ℤ)*j ≤ 13 →
        price i + price j ≤ 40 := by decide
    let i : Fin 14 := ⟨(gnorm P.c).toNat, by omega⟩
    let j : Fin 14 := ⟨(gnorm Q.c).toNat, by omega⟩
    have h := table i j
    rw [show (i:ℤ) = gnorm P.c by simp only [i]; omega,
        show (j:ℤ) = gnorm Q.c by simp only [j]; omega] at h
    exact_mod_cast h hp hu
  have hf := cost SL2Mod8.one P hi hi'
  have hg := cost (mod8 P) Q hj hj'
  rw [KPlus_splitting_identity M P ha hc hn hd, he, Int.cast_mul, ← mul_assoc]
  refine (abs_add_le _ _).trans ?_
  have hpos : (0 : ℝ) < 4 * (gnorm P.c : ℝ) * gnorm Q.c :=
    by exact_mod_cast (show 0 < 4 * gnorm P.c * gnorm Q.c by positivity)
  rw [abs_div,abs_of_pos hpos]
  linarith only [hsum,hf,hg,abs_add_le (FReal SL2Mod8.one P) (FReal (mod8 P) Q)]

end Paper20
