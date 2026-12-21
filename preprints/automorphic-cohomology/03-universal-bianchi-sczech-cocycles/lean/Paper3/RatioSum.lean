import Paper3.RatioDefs

/-! Reduction of the 27 weighted translates to products on a single
kernel. At the final endpoint the exceptional contribution depends
on where the numerator sends the marked point. -/
namespace Paper3
open scoped ComplexConjugate Classical
noncomputable section

variable {L : PeriodPair}

private lemma factor3 (r w v : Fin 3 → ℂ) (A B : Fin 3 → Fin 3 → ℂ) :
    (∑ j, ∑ i, ∑ k, r j * w i * v k * (A i j * B i k)) =
      ∑ i, w i * (∑ j, r j * A i j) * (∑ k, v k * B i k) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Coefficient of d/c in the endpoint correction. -/
def columnSlope (a : endRing L) (U : Torus L) : ℂ :=
  if a • U = U ∨ a • U = -U then 0 else if a • U = 0 then 3 else 1

private lemma indicator_sum (a : endRing L) (U : Torus L) (hU : U+U ≠ 0) :
    (∑ i : Fin 3, ![(2:ℂ),-1,-1] i * ![(1:ℂ),-2,-2] i *
      (∑ k : Fin 3, ![(-2:ℂ),1,1] k * delta (a • marks U i + marks U k))) =
      -4 * columnSlope a U := by
  have hn : U ≠ 0 := by intro h; simp [h] at hU
  have hh : -U + -U ≠ 0 := by rw [← neg_add]; exact neg_ne_zero.mpr hU
  rw [columnSlope]
  by_cases ha : a • U = U ∨ a • U = -U
  · rw [ite_eq_left ha]
    rcases ha with ha | ha <;> norm_num [Fin.sum_univ_three,marks,delta,ha,hn,hU,hh]
  rw [ite_eq_right ha]
  by_cases h0 : a • U = 0
  · norm_num [Fin.sum_univ_three,marks,delta,h0,hn]
  have h₁ : a • U + U ≠ 0 := fun h => ha (.inr (eq_neg_of_add_eq_zero_left h))
  have h₂ : a • U + -U ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (not_or.mp ha).1
  have h₃ : -(a • U) + U ≠ 0 := by rw [add_comm]; simpa using neg_ne_zero.mpr h₂
  have h₄ : -(a • U) + -U ≠ 0 := by rw [← neg_add]; exact neg_ne_zero.mpr h₁
  norm_num [Fin.sum_univ_three,marks,delta,h0,hn,h₁,h₂,h₃,h₄]

private lemma shift_fibre (a c : endRing L) (hc : c ≠ 0) (t w v : Torus L) :
    (∑ z ∈ fib L c (c • (w-t)), Z L z * Z L (a • z + (a • t + v))) =
      ∑ p ∈ fib L c 0, Z L (p+w-t) * Z L (a • (p+w) + v) := by
  refine Finset.sum_bij' (fun z _ => z-(w-t)) (fun p _ => p+(w-t)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_fib L c hc] at hz ⊢
    rw [smul_sub,hz,sub_self]
  · intro p hp
    rw [mem_fib L c hc] at hp ⊢
    rw [smul_add,hp,zero_add]
  · intro z _
    rw [sub_add_cancel]
  · intro p _
    rw [add_sub_cancel_right]
  · intro z _
    rw [show z-(w-t)+w=z+t by abel,add_sub_cancel_right,smul_add,add_assoc]

private lemma shifted_row (P : SL L) (t w v : Torus L) (hc : P 1 0 ≠ 0)
    (hi : P 1 0 • (w-t) ≠ 0)
    (he : P 1 0 • (P 0 0 • w + v) = 0 ↔ P 0 0 • w + v = 0) :
    let a := P 0 0
    let c := P 1 0
    let q := (P 1 1 : ℂ) / (c:ℂ)
    shifted P (c • (w-t),a • t+v) =
      (1 / (c:ℂ)) * (∑ p ∈ fib L c 0, Z L (p+w-t) * Z L (a • (p+w)+v)) -
      conj ((a:ℂ)/(c:ℂ)) * F₂ L (c • (w-t)) -
      (conj q * F₂ L (c • (a • w+v)) - delta (a • w+v) * ((q-conj q) * G L) +
        q * (wpStar L (t-w) * delta (a • w+v))) := by
  intro a c q
  let b := P 0 1
  let d := P 1 1
  have hd : a*d-b*c = 1 := (Matrix.det_fin_two P.val).symm.trans P.property
  have h₁ : a • (c • (w-t)) + c • (a • t+v) = c • (a • w+v) := by module
  have h₂ : b • (c • (w-t)) + d • (a • t+v) = t-w + d • (a • w+v) := by
    calc
      _ = (a*d-b*c) • (t-w) + d • (a • w+v) := by module
      _ = _ := by rw [hd,one_smul]
  have hact : act (c • (w-t),a • t+v) P = (c • (a • w+v), t-w + d • (a • w+v)) :=
    Prod.ext h₁ h₂
  have hstart : delta (c • (w-t)) = 0 := ite_eq_right hi
  have hfinish : delta (c • (a • w+v)) = delta (a • w+v) := by rw [delta,delta,he]
  have hwp : delta (a • w+v) * wpStar L (t-w + d • (a • w+v)) =
      delta (a • w+v) * wpStar L (t-w) := by
    by_cases h : a • w+v = 0 <;> simp [h,delta]
  rw [shifted,ite_eq_right hc,hact]
  dsimp only [endpoint]
  rw [shift_fibre a c hc t w v,hstart,hfinish]
  dsimp only [q]
  linear_combination -(P 1 1 : ℂ)/(c:ℂ)*hwp

private lemma reorder {α : Type} (s : Finset α) (H : Fin 3 → Fin 3 → Fin 3 → α → ℂ) :
    (∑ j, ∑ i, ∑ k, ∑ p ∈ s, H j i k p) = ∑ p ∈ s, ∑ j, ∑ i, ∑ k, H j i k p := by
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- The two separate endpoint terms vanish by the two zero weight
sums. Only the exceptional term requires the three special values. -/
private lemma collect {α : Type} (s : Finset α) (c q slope : ℂ)
    (r w v : Fin 3 → ℂ) (A B : α → Fin 3 → Fin 3 → ℂ)
    (H J X D : Fin 3 → Fin 3 → ℂ)
    (hr : ∑ j, r j = 0) (hv : ∑ k, v k = 0)
    (he : (∑ i, w i * (∑ j, r j * X i j) * (∑ k, v k * D i k)) = -4 * slope) :
    (∑ j, ∑ i, ∑ k, r j * w i * v k / 4 *
      (1 / c * (∑ p ∈ s, A p i j * B p i k) - H i j -
        (J i k + q * (X i j * D i k)))) =
      1 / (4*c) * (∑ p ∈ s, ∑ i, w i * (∑ j, r j * A p i j) * (∑ k, v k * B p i k)) +
      q * slope := by
  have hh : (∑ j, ∑ i, ∑ k, r j * w i * v k * H i j) = 0 := by
    simpa only [mul_one,hv,mul_zero,Finset.sum_const_zero] using
      factor3 r w v H (fun _ _ => 1)
  have hj : (∑ j, ∑ i, ∑ k, r j * w i * v k * J i k) = 0 := by
    simpa only [one_mul,mul_one,hr,mul_zero,zero_mul,Finset.sum_const_zero] using
      factor3 r w v (fun _ _ => 1) J
  have hx := (factor3 r w v X D).trans he
  have hp : (∑ j, ∑ i, ∑ k, r j * w i * v k * ∑ p ∈ s, A p i j * B p i k) =
      ∑ p ∈ s, ∑ i, w i * (∑ j, r j * A p i j) * (∑ k, v k * B p i k) := by
    conv_lhs => simp only [Finset.mul_sum]
    rw [reorder]
    exact Finset.sum_congr rfl fun p _ => factor3 r w v (A p) (B p)
  calc
    _ = 1/(4*c) * (∑ j, ∑ i, ∑ k, r j * w i * v k * ∑ p ∈ s, A p i j * B p i k) -
        1/4 * (∑ j, ∑ i, ∑ k, r j * w i * v k * H i j) -
        (1/4 * (∑ j, ∑ i, ∑ k, r j * w i * v k * J i k) +
         q/4 * (∑ j, ∑ i, ∑ k, r j * w i * v k * (X i j * D i k))) := by
      conv_rhs => simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => ?_
      simp only [← Finset.mul_sum]
      ring
    _ = _ := by rw [hp,hh,hj,hx]; ring

/-- The two weighted zeta factors multiply at each marked translate
of a kernel point. The remaining endpoint term is the column slope times d/c. -/
theorem weighted_product (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (r : Fin 3 → ℂ) (hu : U+U ≠ 0) (hc : P 1 0 ≠ 0)
    (hinit : ∀ i j, P 1 0 • (marks U i-T j) ≠ 0)
    (hend : ∀ i k, P 1 0 • (P 0 0 • marks U i + marks U k) = 0 ↔
      P 0 0 • marks U i + marks U k = 0)
    (hr : ∑ j, r j = 0)
    (hx : ∀ i, ∑ j, r j * wpStar L (T j - marks U i) = ![(1:ℂ),-2,-2] i) :
    weighted (P 0 0) (P 1 0) T U r P =
      (1 / (4 * (P 1 0 : ℂ))) * (∑ p ∈ fib L (P 1 0) 0, ∑ i : Fin 3,
        ![(2:ℂ),-1,-1] i * (∑ j, r j * Z L ((p+marks U i)-T j)) *
        (∑ k : Fin 3, ![(-2:ℂ),1,1] k * Z L (P 0 0 • (p+marks U i) + marks U k))) +
      (P 1 1 : ℂ) / (P 1 0 : ℂ) * columnSlope (P 0 0) U := by
  let a := P 0 0
  let c := P 1 0
  let q := (P 1 1 : ℂ) / (c:ℂ)
  have he :
      (∑ i : Fin 3, ![(2:ℂ),-1,-1] i * (∑ j, r j * wpStar L (T j - marks U i)) *
        (∑ k : Fin 3, ![(-2:ℂ),1,1] k * delta (a • marks U i + marks U k))) =
        -4 * columnSlope a U := by
    simp only [hx]
    exact indicator_sum a U hu
  have hw (j i k : Fin 3) := shifted_row P (T j) (marks U i) (marks U k)
    hc (hinit i j) (hend i k)
  simp only [weighted,Fintype.sum_prod_type,weight,markedRow,hw]
  exact collect (fib L c 0) (c:ℂ) q (columnSlope a U) r ![2,-1,-1] ![-2,1,1]
    (fun p i j => Z L (p + marks U i - T j))
    (fun p i k => Z L (a • (p + marks U i) + marks U k))
    (fun i j => conj ((a:ℂ)/(c:ℂ)) * F₂ L (c • (marks U i-T j)))
    (fun i k => conj q * F₂ L (c • (a • marks U i + marks U k)) -
      delta (a • marks U i + marks U k) * ((q-conj q) * G L))
    (fun i j => wpStar L (T j - marks U i))
    (fun i k => delta (a • marks U i + marks U k))
    hr (by norm_num [Fin.sum_univ_three]) he

end
end Paper3
