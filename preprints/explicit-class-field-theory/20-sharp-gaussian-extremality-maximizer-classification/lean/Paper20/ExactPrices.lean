import Paper20.OneFinitePrices
import Paper20.DirectionalMultiple

/-! The sharper prices for individual factors suffice to eliminate all
products above 37 in the stated ranges of the squared modulus. -/

namespace Paper20
open Paper7

/-- Exclusive cutoffs indexed by the target integer bound, capped at 13. -/
def listCut (k : ℤ) : ℤ :=
  [113,113,113,145,365,584,1250,2017,3487,5357,7627,10215,12968,14450].getD (min 13 k.toNat) 0

private def safePair (k : ℤ) (p q : ℤ × ℤ) : Bool :=
  let d := 1000*(k+1)-p.2-q.2
  let z := listCut k-1
  decide ((p.1 + q.1)^2 ≤ 2*z → 37 < p.1*q.1 → (q.1 % 2 = 0 → p.1 % 2 = 1) →
    (5 ∣ p.1*q.1 → 25 ∣ p.1*q.1) → 0 < d ∧ 1000000*z < d^2 * 4 * p.1 * q.1)

set_option maxHeartbeats 21000000 in
private lemma safe_pairs : ∀ i : Fin 14,
    (onePrices.all fun a => onePrices.all (safePair i a)) = true := by decide +kernel

private lemma translation (z i j d : ℤ) (hz : 0 ≤ z)
    (hp : 37 < i*j) (hd : 0 < d) (hb : 1000000*z < d^2 * 4 * i * j) :
    1000 * (Real.sqrt (z : ℝ) / (2 * Real.sqrt ((i : ℝ) * j))) < (d : ℝ) := by
  have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp' : (0 : ℝ) < (i : ℝ) * j := by exact_mod_cast (show 0 < i * j by omega)
  have hb' : (1000000 : ℝ) * z < (d : ℝ)^2 * 4 * i * j := by exact_mod_cast hb
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  refine (abs_lt_of_sq_lt_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt hz', mul_pow, mul_pow, Real.sq_sqrt hp'.le]
  linarith only [hb']

/-- For a short vector outside the product list, the scaled price table
precludes a symbol of absolute value at least k+1 below listCut k. -/
theorem list_price_bound (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hr : 5 ∣ M.c.1) (hi : 5 ∣ M.c.2)
    (hp : 37 < gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2*gnorm M.c)
    (k : ℤ) (hk : 0 ≤ k) (hz : gnorm M.c < listCut k) : |KPlusMat M| ≤ k := by
  let l : Fin 14 := ⟨min 13 k.toNat,by omega⟩
  have heq : listCut (l:ℤ) = listCut k := by
    have he : min 13 (l:ℤ).toNat = min 13 k.toNat := by dsimp only [l]; omega
    unfold listCut
    rw [he]
  have hl : (l:ℤ) ≤ k := by dsimp [l]; omega
  rw [← heq] at hz
  have hcut : listCut (l:ℤ) ≤ 14450 := by
    have table : ∀ i : Fin 14, listCut i ≤ 14450 := by decide
    exact table l
  let Q := P.inv * M
  have hsum : gnorm P.c + gnorm Q.c ≤ 169 := by
    change (gnorm P.c + gnorm Q.c)^2 ≤ 2*gnorm M.c at hs
    by_contra! h
    have : 170 ≤ gnorm P.c + gnorm Q.c := by omega
    nlinarith
  have hn : 1 ≤ gnorm P.c := by
    by_contra h
    rw [show gnorm P.c = 0 by have := gnorm_nonneg P.c; omega,zero_mul] at hp
    omega
  have hd : 1 ≤ gnorm Q.c := by
    by_contra h
    change 37 < gnorm P.c * gnorm Q.c at hp
    rw [show gnorm Q.c = 0 by have := gnorm_nonneg Q.c; omega,mul_zero] at hp
    omega
  obtain ⟨a,hta,ha'⟩ := one_price SL2Mod8.one P hn (by omega)
  obtain ⟨b,htb,hb'⟩ := one_price (mod8 P) Q hd (by omega)
  have ht := List.all_eq_true.mp (List.all_eq_true.mp (safe_pairs l) _ hta) _ htb
  have hp2 (h : gnorm Q.c % 2 = 0) : gnorm P.c % 2 = 1 :=
    (isOdd8_iff_gnorm_odd P.c).mp (even_rprime_odd_col M P ha hc h).2
  have hQ : Q.c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [Q,SL2Zi.mul_def,SL2Zi.mul,SL2Zi.inv,gadd,gsub,gmul,gneg]; ring)
  have hs' : (gnorm P.c + gnorm Q.c)^2 ≤ 2*(listCut (l:ℤ)-1) :=
    hs.trans (by omega)
  unfold safePair at ht
  obtain ⟨hpos,htr⟩ := of_decide_eq_true ht hs' hp hp2 (multiple_product_dvd M P hr hi hQ)
  let d := 1000*((l:ℤ)+1)-a-b
  have hu := translation (gnorm M.c) (gnorm P.c) (gnorm Q.c) d (gnorm_nonneg _) hp hpos
    (lt_of_le_of_lt (by omega) htr)
  have hsplit := KPlus_splitting_bound M P ha hc
    ((gnorm_pos_iff _).mp hn) ((gnorm_pos_iff _).mp hd)
  have hrem : (a:ℝ) + b + d = 1000 * ((l:ℝ)+1) := by
    exact_mod_cast (show a + b + d = 1000 * ((l:ℤ)+1) by unfold d; omega)
  have hu' : |(KPlusMat M:ℝ)| < (l:ℝ)+1 := by
    unfold Q at hb' hu
    linarith only [hsplit,ha',hb',hu,hrem]
  have : |KPlusMat M| < (l:ℤ)+1 := by exact_mod_cast hu'
  omega

end Paper20
