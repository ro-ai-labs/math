import Paper3.FourthAlgebra
import Paper3.FourthRectangle
import Paper3.FourthShift

/-! Products for an ordered pair of points with distinct nonzero doubles
in the two-torsion group. The order fixes a square root of −1. -/
namespace Paper3
noncomputable section

variable {L : PeriodPair}

def fourthSign (P Q : Torus L) : ℂ :=
  (Z L Q + Z L (Q+(P+P))) / (Z L P + Z L (P+(Q+Q)))

/-- The nonzero half-periods have distinct abscissae. -/
private lemma distinct_half_x (T S : Torus L) (ht : T ≠ 0) (hs : S ≠ 0)
    (hs₂ : S+S = 0) (hne : T ≠ S) : wpStar L T ≠ wpStar L S := by
  rw [ne_eq,wpStar_fiber _ _ ht hs,neg_eq_iff_add_eq_zero.mpr hs₂,or_self]
  exact hne

theorem fourth_sign_regular (P Q : Torus L) (hp : P+P ≠ 0) (hq : Q+Q ≠ 0)
    (hp4 : (P+P)+(P+P) = 0) (hq4 : (Q+Q)+(Q+Q) = 0) (hne : P+P ≠ Q+Q) :
    Z L P + Z L (P+(Q+Q)) ≠ 0 := by
  have hv := (fourth_shift P (Q+Q) hp hp4 hq hq4 hne).1
  intro h
  rw [h,zero_pow (by decide : 2 ≠ 0)] at hv
  exact distinct_half_x _ _ hp hq hq4 hne (sub_eq_zero.mp hv.symm)

/-- Together with fourth_square and fourth_product this gives all
quadratic products on E[4]. -/
theorem fourth_mixed (P Q : Torus L) (hp : P+P ≠ 0) (hq : Q+Q ≠ 0)
    (hp4 : (P+P)+(P+P) = 0) (hq4 : (Q+Q)+(Q+Q) = 0) (hne : P+P ≠ Q+Q) :
    fourthSign P Q ^ 2 = -1 ∧
    4 * Z L P * Z L Q = fourthSign P Q * (wpStar L P - wpStar L Q) +
      (wpStar L (P+Q) - wpStar L (P-Q))/2 ∧
    Z L (P+Q) - Z L (P-Q) = fourthSign P Q * (Z L P - Z L (P+(Q+Q))) := by
  obtain ⟨hu,hv⟩ := fourth_shift P (Q+Q) hp hp4 hq hq4 hne
  obtain ⟨hl,hw⟩ := fourth_shift Q (P+P) hq hq4 hp hp4 hne.symm
  rw [add_comm (Q+Q) (P+P)] at hw
  obtain ⟨hj,hm,hz⟩ := fourth_algebra _ _ _ _ _ _ _ _ _ _ _
    (distinct_half_x _ _ hp hq hq4 hne) hu hv hl hw
    (fourth_rectangle P Q hp hq hp4 hq4 hne)
    (fourth_rectangle_sub P Q hp hq hp4 hq4 hne)
    (fourth_square P hp hp4) (fourth_square Q hq hq4)
  refine ⟨hj,?_,hz⟩
  have h₁ : (P+Q)+(P+Q) = (P+P)+(Q+Q) := add_add_add_comm P Q P Q
  have h₂ : (P-Q)+(P-Q) = (P+P)+(Q+Q) := by
    rw [sub_eq_add_neg,add_add_add_comm,← neg_add,neg_eq_iff_add_eq_zero.mpr hq4]
  have hn : (P+P)+(Q+Q) ≠ 0 := fun h =>
    hne ((eq_neg_iff_add_eq_zero.mpr h).trans (neg_eq_iff_add_eq_zero.mpr hq4))
  have hd : (P+P)+(Q+Q)+((P+P)+(Q+Q)) = 0 := by
    rw [add_add_add_comm,hp4,hq4,zero_add]
  have hr := fourth_square (P+Q) (by rwa [h₁]) (by rwa [h₁])
  have hh := fourth_square (P-Q) (by rwa [h₂]) (by rwa [h₂])
  rw [h₁] at hr
  rw [h₂] at hh
  unfold fourthSign
  linear_combination hm + (hr-hh)/4

/-- Swapping a basis reverses the sign. Adding the first basis point
to the second leaves it fixed. -/
theorem fourth_sign_changes (P Q : Torus L) (hp : P+P ≠ 0) (hq : Q+Q ≠ 0)
    (hp4 : (P+P)+(P+P) = 0) (hq4 : (Q+Q)+(Q+Q) = 0) (hne : P+P ≠ Q+Q) :
    fourthSign Q P = -fourthSign P Q ∧ fourthSign P (P+Q) = fourthSign P Q := by
  obtain ⟨hj,_,hz⟩ := fourth_mixed P Q hp hq hp4 hq4 hne
  constructor
  · have hin : fourthSign Q P = (fourthSign P Q)⁻¹ := by rw [fourthSign,fourthSign,inv_div]
    rw [hin,inv_eq_of_mul_eq_one_right (show fourthSign P Q * -fourthSign P Q = 1 by
      rw [mul_neg,← pow_two,hj,neg_neg])]
  · have hs : P+Q+(P+Q) = P+P+(Q+Q) := add_add_add_comm P Q P Q
    have hs' : (P+P+(Q+Q))+(P+P+(Q+Q)) = 0 := by
      rw [add_add_add_comm,hp4,hq4,zero_add]
    have hn : P+P+(Q+Q) ≠ 0 := fun h =>
      hne ((eq_neg_iff_add_eq_zero.mpr h).trans (neg_eq_iff_add_eq_zero.mpr hq4))
    have hne' : P+P ≠ P+P+(Q+Q) := by simpa using hq
    have hden := fourth_sign_regular P (P+Q) hp (by rwa [hs]) hp4 (by rwa [hs]) (by rwa [hs])
    have h₀ : P+(P+P) = -P := eq_neg_iff_add_eq_zero.mpr (by
      rw [add_assoc,add_comm (P+P) P,← add_assoc,hp4])
    have h₁ : P+Q+(P+P) = -(P-Q) := by
      rw [add_right_comm,h₀,neg_sub,sub_eq_add_neg,add_comm]
    have h₂ : P+((P+Q)+(P+Q)) = -(P+(Q+Q)) := by
      rw [hs,← add_assoc,neg_add,neg_eq_iff_add_eq_zero.mpr hq4]
      rw [h₀]
    rw [fourthSign,div_eq_iff hden,h₁,h₂,Z_neg,Z_neg,← sub_eq_add_neg,← sub_eq_add_neg]
    exact hz

end
end Paper3
