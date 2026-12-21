import Paper3.SevenPoints

/-! The kernel of 2τ consists of the doubling kernel and its translate
by U, since τ kills exactly the origin and T₂. -/
namespace Paper3
open Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

private lemma half_kernel (L : PeriodPair) :
    fib L 2 0 = {0,sevenT L 0,sevenT L 1,sevenT L 2} := by
  have h2 : (2 : endRing L) ≠ 0 := by norm_num
  have hcard : (fib L 2 0).card = 4 := by
    apply Nat.cast_injective (R := ℂ)
    rw [card_fib L 2 h2,show ((2:endRing L):ℂ) = 2 from map_ofNat (endRing L).subtype 2]
    norm_num
  have h := seven_half L
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [mem_fib L 2 h2,two_smul]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · simp
    · exact (h.2 0).2
    · exact (h.2 1).2
    · exact (h.2 2).2
  · have hh (i : Fin 3) : (0 : Torus L) ≠ sevenT L i := (h.2 i).1.symm
    rw [hcard,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_pair]
    · exact h.1.ne (by decide)
    · simp [h.1.eq_iff]
    · simp [hh]

theorem seven_norm (τ : ℂ) (ht : τ^2 = τ-2) : τ*star τ = 2 := by
  rw [seven_conj τ ht]
  linear_combination -ht

theorem seven_tau_kernel (L : PeriodPair) (τ : endRing L) (ht : (τ:ℂ)^2 = (τ:ℂ)-2)
    (hs : L.ω₂ = (τ:ℂ)*L.ω₁) : fib L τ 0 = {0,sevenT L 2} := by
  have hn := seven_norm _ ht
  have hτ : τ ≠ 0 := by intro h; norm_num [h] at hn
  have hcard : (fib L τ 0).card = 2 := by
    exact_mod_cast (card_fib L τ hτ 0).trans hn
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [mem_fib L τ hτ]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact smul_zero _
    · exact (seven_action L τ ht hs).2.2
  · rw [hcard,Finset.card_pair ((seven_half L).2 2).1.symm]

theorem seven_support (L : PeriodPair) (τ : endRing L) (ht : (τ:ℂ)^2 = (τ:ℂ)-2)
    (hs : L.ω₂ = (τ:ℂ)*L.ω₁) :
    fib L (2*τ) 0 = {0,sevenT L 0,sevenT L 1,sevenT L 2,
      sevenU L,-sevenU L,sevenV L,-sevenV L} := by
  have h2 : (2 : endRing L) ≠ 0 := by norm_num
  have hτ : τ ≠ 0 := by intro h; norm_num [h] at ht
  have h (x : Torus L) : x ∈ fib L (2*τ) 0 ↔
      x ∈ fib L 2 0 ∨ x-sevenU L ∈ fib L 2 0 := by
    rw [mem_fib _ _ (mul_ne_zero h2 hτ),mul_comm,mul_smul,← mem_fib L τ hτ,
      seven_tau_kernel L τ ht hs,Finset.mem_insert,Finset.mem_singleton,
      mem_fib L 2 h2,mem_fib L 2 h2,smul_sub,sub_eq_zero,two_smul (endRing L) (sevenU L),
      (seven_double L).1]
  have h₁ : sevenT L 1 + sevenU L = -sevenV L := by
    rw [eq_neg_iff_add_eq_zero,add_assoc,(seven_double L).2.2]
    exact ((seven_half L).2 1).2
  have h₂ : sevenT L 2 + sevenU L = -sevenU L := by
    rw [eq_neg_iff_add_eq_zero,add_assoc,(seven_double L).1]
    exact ((seven_half L).2 2).2
  ext x
  rw [h,half_kernel]
  simp only [Finset.mem_insert,Finset.mem_singleton,sub_eq_iff_eq_add,zero_add,h₁,h₂,
    show sevenT L 0 + sevenU L = sevenV L from add_comm _ _]
  simp only [or_assoc,or_left_comm,or_comm]

end
end Paper3
