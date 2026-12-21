import Paper3.FourthDivision

/-! A bilinear identity across different fibres of doubling.
In the four addition laws the sums agree up to sign, so all terms
involving the even function F₂ cancel. -/
namespace Paper3
noncomputable section

variable {L : PeriodPair}

theorem F₂_neg (P : Torus L) : F₂ L (-P) = F₂ L P := by
  rw [F₂,F₂,Z_neg,wpStar_neg,neg_sq]

theorem addition_regular (P Q : Torus L) (hp : P ≠ 0) (hq : Q ≠ 0) (hs : P+Q ≠ 0) :
    (Z L P + Z L Q) * Z L (P+Q) - Z L P * Z L Q =
      F₂ L P + F₂ L Q + F₂ L (P+Q) := by
  simpa [F,delta,hp,hq,hs] using addition (L:=L) P Q

theorem fourth_sum_ne_zero (P Q : Torus L) (hq4 : (Q+Q)+(Q+Q) = 0)
    (hne : P+P ≠ Q+Q) : P+Q ≠ 0 := by
  intro h
  apply hne
  rw [eq_neg_iff_add_eq_zero.mpr h,← neg_add,neg_eq_iff_add_eq_zero.mpr hq4]

theorem fourth_translate_double (P Q : Torus L) (hq4 : (Q+Q)+(Q+Q) = 0) :
    P+(Q+Q)+(P+(Q+Q)) = P+P := by
  rw [add_add_add_comm,hq4,add_zero]

theorem fourth_translate_ne_zero (P Q : Torus L) (hp : P+P ≠ 0)
    (hq4 : (Q+Q)+(Q+Q) = 0) : P+(Q+Q) ≠ 0 := by
  intro h
  apply hp
  rw [← fourth_translate_double P Q hq4,h,zero_add]

/-- At points over distinct nonzero half-periods, the four translated
values determine a bilinear relation with the value at the sum. -/
theorem fourth_rectangle (P Q : Torus L) (hp : P+P ≠ 0) (hq : Q+Q ≠ 0)
    (hp4 : (P+P)+(P+P) = 0) (hq4 : (Q+Q)+(Q+Q) = 0) (hne : P+P ≠ Q+Q) :
    2 * ((Z L P - Z L (P+(Q+Q))) + (Z L Q - Z L (Q+(P+P)))) * Z L (P+Q) =
      (Z L P + Z L (P+(Q+Q))) * (Z L Q + Z L (Q+(P+P))) := by
  let P' := P+(Q+Q)
  let Q' := Q+(P+P)
  have hp₀ : P ≠ 0 := by rintro rfl; simp at hp
  have hq₀ : Q ≠ 0 := by rintro rfl; simp at hq
  have hp' : P' ≠ 0 := fourth_translate_ne_zero P Q hp hq4
  have hq' : Q' ≠ 0 := fourth_translate_ne_zero Q P hq hp4
  have hs := fourth_sum_ne_zero P Q hq4 hne
  have h₂ : P'+Q' = -(P+Q) := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      _ = ((P+P)+(P+P))+((Q+Q)+(Q+Q)) := by unfold P' Q'; abel
      _ = 0 := by rw [hp4,hq4,zero_add]
  have h₃ : P + -Q' = -(P+Q) := by unfold Q'; abel
  have h₄ : P' + -Q = P+Q := by unfold P'; abel
  have a := addition_regular P Q hp₀ hq₀ hs
  have b := addition_regular P' Q' hp' hq' (by rwa [h₂,neg_ne_zero])
  have c := addition_regular P (-Q') hp₀ (neg_ne_zero.mpr hq') (by rwa [h₃,neg_ne_zero])
  have d := addition_regular P' (-Q) hp' (neg_ne_zero.mpr hq₀) (by rwa [h₄])
  rw [h₂,Z_neg,F₂_neg] at b
  rw [h₃,Z_neg,Z_neg,F₂_neg,F₂_neg] at c
  rw [h₄,Z_neg,F₂_neg] at d
  simp only [P',Q'] at b c d
  linear_combination a + b - c - d

/-- The companion identity for the difference follows by negating Q. -/
theorem fourth_rectangle_sub (P Q : Torus L) (hp : P+P ≠ 0) (hq : Q+Q ≠ 0)
    (hp4 : (P+P)+(P+P) = 0) (hq4 : (Q+Q)+(Q+Q) = 0) (hne : P+P ≠ Q+Q) :
    2 * ((Z L P - Z L (P+(Q+Q))) - (Z L Q - Z L (Q+(P+P)))) * Z L (P-Q) =
      -(Z L P + Z L (P+(Q+Q))) * (Z L Q + Z L (Q+(P+P))) := by
  have h : -Q + -Q = Q+Q := by rw [← neg_add,neg_eq_iff_add_eq_zero.mpr hq4]
  have he : -Q+(P+P) = -(Q+(P+P)) := by
    rw [neg_add,neg_eq_iff_add_eq_zero.mpr hp4]
  have hh := fourth_rectangle P (-Q) hp (by rwa [h]) hp4 (by rwa [h]) (by rwa [h])
  rw [h,he,Z_neg,Z_neg] at hh
  rw [sub_eq_add_neg P Q]
  linear_combination hh

end
end Paper3
