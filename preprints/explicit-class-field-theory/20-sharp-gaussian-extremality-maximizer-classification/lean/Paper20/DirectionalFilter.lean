import Paper20.SharpFilter

/-!
For each integer bound k ≤ 16 the split proves |K| ≤ k below the indicated
cutoff in the squared modulus. The parity condition excludes two even
denominator norms. No cancellation of the translation term is needed.
-/

namespace Paper20
open Paper7

/-- Exclusive cutoffs in the squared modulus, indexed by the target bound. -/
def dirCut (k : ℤ) : ℤ :=
  [25,25,41,85,324,386,722,1250,1764,2304,2916,3600,4356,5184,6084,7056,8100].getD k.toNat 0

private def dirCheck (k : ℤ) (p q : ℤ × ℤ) : Bool :=
  let d := 1000 * (k+1) - p.2 - q.2
  let z := dirCut k - 1
  decide ((p.1 + q.1)^2 ≤ 2*z → 9 ≤ p.1*q.1 → (q.1 % 2 = 0 → p.1 % 2 = 1) →
    0 < d ∧ 1000000*z < d^2 * 4 * p.1 * q.1)

set_option maxHeartbeats 15000000 in
private lemma dir_check_ok : ∀ k : Fin 17,
    (normTable.all fun p => normTable.all (dirCheck k p)) = true := by decide +kernel

/-- Below the directional cutoff the comparison of the two small
remainders and the translation term suffices. -/
theorem dir_filter (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0,0)) (hr : (P.inv * M).c ≠ (0,0))
    (hp : 9 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c)
    (k : ℤ) (hk : 0 ≤ k) (hu : k ≤ 16) (hz : gnorm M.c < dirCut k) :
    |KPlusMat M| ≤ k := by
  let l : Fin 17 := ⟨k.toNat, by omega⟩
  have heq : (l : ℤ) = k := by simp only [l]; omega
  have hcut : dirCut k ≤ 8100 := by
    have table : ∀ i : Fin 17, dirCut i ≤ 8100 := by decide
    rw [← heq]; exact table l
  have hsum : gnorm P.c + gnorm (P.inv * M).c < 128 := by nlinarith
  have parity (h : gnorm (P.inv * M).c % 2 = 0) : gnorm P.c % 2 = 1 :=
    (isOdd8_iff_gnorm_odd P.c).mp (even_rprime_odd_col M P ha hc h).2
  suffices h : |KPlusMat M| < k+1 by omega
  apply scaled_split M P ha hc hn hr (by omega) hsum
  intro a b hpa hqb
  have h := dir_check_ok l
  rw [heq] at h
  have hrow := List.all_eq_true.mp h _ hpa
  have hpair := List.all_eq_true.mp hrow _ hqb
  unfold dirCheck at hpair
  have hs' : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2*(dirCut k - 1) := by omega
  obtain ⟨hd, htr⟩ := of_decide_eq_true hpair hs' hp parity
  exact ⟨hd, Or.inr (lt_of_le_of_lt (by omega) htr)⟩

end Paper20
