import Paper3.FourthDivision
import Paper3.SevenAbscissae
import Paper3.SevenDenominators

/-! Exact values of the completed functions and residues in Proposition 3.1.
Only abscissae occur in the computation of products, including the sign of
the mixed product. -/
namespace Paper3
noncomputable section

theorem seven_products (L : PeriodPair) (τ : ℂ) (ht : τ^2 = τ-2)
    (hs : L.ω₂ = τ*L.ω₁) (hg : G L = 1) :
    (Z L (sevenU L))^2 = (4 + 6*τ)/8 ∧
    (Z L (sevenV L))^2 = (44 - 18*τ)/8 ∧
    Z L (sevenU L) * Z L (sevenV L) = (20 + 2*τ)/8 ∧
    F₂ L (sevenU L) = (12 - 10*τ)/16 ∧ F₂ L (sevenV L) = (-28 + 14*τ)/16 := by
  obtain ⟨hu,hv,hsum⟩ := seven_double L
  have hh := (seven_half L).2
  have hd : sevenU L - sevenV L = sevenT L 0 := by
    rw [sevenV,sub_add_eq_sub_sub,sub_self,zero_sub,neg_eq_iff_add_eq_zero.mpr (hh 0).2]
  obtain ⟨e₀,e₁,e₂⟩ := seven_half_values L τ ht hs hg
  obtain ⟨xu,xv⟩ := seven_abscissae L τ ht hs hg
  have h₁ := fourth_square (sevenU L) (by rw [hu]; exact (hh 2).1) (by rw [hu]; exact (hh 2).2)
  have h₂ := fourth_square (sevenV L) (by rw [hv]; exact (hh 2).1) (by rw [hv]; exact (hh 2).2)
  have h₃ := fourth_product (sevenU L) (sevenV L)
    (by rw [hsum]; exact (hh 1).1) (by rw [hd]; exact (hh 0).1)
    (by rw [hsum]; exact (hh 1).2) (by rw [hd]; exact (hh 0).2)
  rw [hu,e₂,xu] at h₁
  rw [hv,e₂,xv] at h₂
  rw [hsum,hd,e₁,e₀] at h₃
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination h₁/4
  · linear_combination h₂/4
  · linear_combination h₃/4
  · rw [F₂,xu]; linear_combination h₁/8
  · rw [F₂,xv]; linear_combination h₂/8

theorem seven_residues (L : PeriodPair) (τ : ℂ) (ht : τ^2 = τ-2)
    (hs : L.ω₂ = τ*L.ω₁) (hg : G L = 1) :
    residue (sevenT L) (sevenU L) = sevenR τ := by
  obtain ⟨e₀,e₁,e₂⟩ := seven_half_values L τ ht hs hg
  have xu := (seven_abscissae L τ ht hs hg).1
  have hg₂ : L.g₂ = 140 := by rw [(seven_invariants L τ ht hs).1,hg]; norm_num
  funext j
  rw [residue,div_eq_iff (residue_denominator (seven_half L) j),xu,hg₂]
  fin_cases j <;> norm_num [sevenR,e₀,e₁,e₂]
  · ring
  · rw [show (3+τ)^2 = 7+7*τ by linear_combination ht]
    linear_combination (15:ℂ)/8*ht
  · rw [show (4-τ)^2 = 14-7*τ by linear_combination ht]
    linear_combination (9:ℂ)/4*ht

end
end Paper3
