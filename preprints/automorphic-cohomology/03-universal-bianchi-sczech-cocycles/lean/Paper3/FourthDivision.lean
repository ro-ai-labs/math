import Paper3.HalfPeriods

/-! Quadratic products of the completed zeta function at fourth-division
points. All coordinates live on the quotient by the period lattice. -/
namespace Paper3
noncomputable section

variable {L : PeriodPair}

/-- At a nonzero half-period the mixed term in the addition law vanishes. -/
theorem half_sum_product (P Q : Torus L) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hs : P+Q ≠ 0) (hh : (P+Q)+(P+Q) = 0) :
    2 * Z L P * Z L Q = wpStar L (P+Q) - 2*F₂ L P - 2*F₂ L Q := by
  have h := addition (L:=L) P Q
  simp only [F,F₂,delta,ite_eq_right hp,ite_eq_right hq,ite_eq_right hs,Z_half _ hh] at h
  unfold F₂
  linear_combination -2*h

/-- The diagonal product uses only the abscissae of P and its double. -/
theorem fourth_square (P : Torus L) (hp : P+P ≠ 0) (hh : (P+P)+(P+P) = 0) :
    4 * (Z L P)^2 = 2*wpStar L P + wpStar L (P+P) := by
  have hn : P ≠ 0 := by rintro rfl; simp at hp
  have h := half_sum_product P P hn hn hp hh
  unfold F₂ at h
  linear_combination h

/-- Polarization at distinct points up to sign above one nonzero
half-period. Neither individual zeta value nor a choice of sign is needed. -/
theorem fourth_product (P Q : Torus L) (hs : P+Q ≠ 0) (hd : P-Q ≠ 0)
    (hs₂ : (P+Q)+(P+Q) = 0) (hd₂ : (P-Q)+(P-Q) = 0) :
    4 * Z L P * Z L Q = wpStar L (P+Q) - wpStar L (P-Q) := by
  by_cases hp : P = 0
  · subst P; simp [Z_half,wpStar_neg]
  by_cases hq : Q = 0
  · subst Q; simp [Z_half]
  have h := half_sum_product P Q hp hq hs hs₂
  rw [sub_eq_add_neg P Q] at hd hd₂ ⊢
  have k := half_sum_product P (-Q) hp (neg_ne_zero.mpr hq) hd hd₂
  unfold F₂ at h k
  rw [wpStar_neg,Z_neg] at k
  linear_combination h - k

end
end Paper3
