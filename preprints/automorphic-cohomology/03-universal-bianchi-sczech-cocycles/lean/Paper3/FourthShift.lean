import Paper3.FourthDivision

/-! Taking sums and differences along one fibre of doubling produces
square roots of differences of half-period abscissae. -/
namespace Paper3
noncomputable section

variable {L : PeriodPair}

private lemma fourth_diff (P V : Torus L) (hp : P+P ≠ 0) (hp4 : (P+P)+(P+P) = 0)
    (hv : V+V = P+P) (hs : P+V ≠ 0) :
    (Z L P - Z L V)^2 = wpStar L (P+P) - wpStar L (P+V) := by
  have hn : P ≠ 0 := by rintro rfl; simp at hp
  have hn' : V ≠ 0 := by rintro rfl; simp at hv; exact hp hv.symm
  have h := half_sum_product P V hn hn' hs (by rw [add_add_add_comm,hv,hp4])
  have hv' := fourth_square V (by rwa [hv]) (by rwa [hv])
  rw [hv] at hv'
  unfold F₂ at h
  linear_combination -h + (fourth_square P hp hp4)/2 + hv'/2

/-- Both signs are specified once the two points in the fibre are chosen. -/
theorem fourth_shift (P S : Torus L) (hp : P+P ≠ 0) (hp4 : (P+P)+(P+P) = 0)
    (hs : S ≠ 0) (hs₂ : S+S = 0) (hne : P+P ≠ S) :
    (Z L P + Z L (P+S))^2 = wpStar L (P+P) - wpStar L S ∧
    (Z L P - Z L (P+S))^2 = wpStar L (P+P) - wpStar L (P+P+S) := by
  have hv : (P+S)+(P+S) = P+P := by rw [add_add_add_comm,hs₂,add_zero]
  have hd : P + -(P+S) = S := by
    rw [neg_add,← add_assoc,add_neg_cancel,zero_add,neg_eq_iff_add_eq_zero.mpr hs₂]
  have hv' : -(P+S) + -(P+S) = P+P := by
    rw [← neg_add,hv,neg_eq_iff_add_eq_zero.mpr hp4]
  have h := fourth_diff P (-(P+S)) hp hp4 hv' (by rwa [hd])
  rw [hd,Z_neg,sub_neg_eq_add] at h
  refine ⟨h,?_⟩
  rw [add_assoc P P S]
  apply fourth_diff P (P+S) hp hp4 hv
  intro he
  exact hne ((eq_neg_iff_add_eq_zero.mpr (by rwa [add_assoc])).trans
    (neg_eq_iff_add_eq_zero.mpr hs₂))

end
end Paper3
