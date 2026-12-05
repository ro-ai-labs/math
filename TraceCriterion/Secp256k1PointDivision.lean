import TraceCriterion.Secp256k1Order

/-! The two inverse questions associated with scalar multiplication on secp256k1. -/
namespace TraceCriterion.Secp256k1

/-- Every point has a unique coefficient modulo the order of the SEC 2 generator. -/
theorem generator_coefficients_bijective :
    Function.Bijective (fun k : Fin n => k.val • generator) := by
  let : Finite curve.Point := Nat.finite_of_card_ne_zero (curve_order.trans_ne (by decide))
  let := Fintype.ofFinite curve.Point
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b he
    apply Fin.ext
    apply nsmul_injOn_Iio_addOrderOf (x := generator) _ _ he
    · simpa only [Set.mem_Iio, generator_order] using a.isLt
    · simpa only [Set.mem_Iio, generator_order] using b.isLt
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, curve_order]

/-- A known scalar and its inverse modulo the group order act by inverse maps. -/
theorem inverse_scalar_action (a b : ℕ) (hab : (a*b) % n = 1) (Q : curve.Point) :
    a • (b • Q) = Q := by
  have hn : n • Q = 0 := curve_order ▸ card_nsmul_eq_zero'
  rw [← mul_nsmul, Nat.mul_comm b a, ← Nat.mod_add_div (a*b) n, add_nsmul, hab,
    one_nsmul, mul_nsmul, hn, nsmul_zero, add_zero]

/-- The unique rational half of Q. -/
theorem half_point_iff (P Q : curve.Point) :
    2 • P = Q ↔ P = ((n+1)/2) • Q := by
  have h : (2*((n+1)/2)) % n = 1 := by decide
  constructor
  · intro he
    exact (inverse_scalar_action ((n+1)/2) 2 (by decide) P).symm.trans
      (congrArg (fun R : curve.Point => ((n+1)/2) • R) he)
  · intro he
    exact (congrArg (fun R : curve.Point => 2 • R) he).trans (inverse_scalar_action _ _ h Q)

open Function in
/-- If the current label determines the next label after adding the generator,
then the label is constant or identifies each point uniquely. -/
theorem generator_label_constant_or_injective {S : Type*}
    (label : curve.Point → S) (step : S → S)
    (update : ∀ P, label (P + generator) = step (label P)) :
    (∀ P, label P = label 0) ∨ Injective label := by
  let : Fact n.Prime := ⟨order_prime⟩
  have iter (i : ℕ) : label (i • generator) = step^[i] (label 0) := by
    induction i with
    | zero => simp
    | succ i ih => rw [succ_nsmul, update, ih, iterate_succ_apply']
  have period : IsPeriodicPt step n (label 0) := by
    change step^[n] (label 0) = label 0
    rw [← iter, generator_nsmul]
  by_cases fixed : IsFixedPt step (label 0)
  · left
    intro P
    obtain ⟨i,rfl⟩ := generator_coefficients_bijective.surjective P
    exact (iter i.val).trans (fixed.iterate i.val)
  · right
    have length : minimalPeriod step (label 0) = n := minimalPeriod_eq_prime period fixed
    intro P Q he
    obtain ⟨i,rfl⟩ := generator_coefficients_bijective.surjective P
    obtain ⟨j,rfl⟩ := generator_coefficients_bijective.surjective Q
    have before_repeat (k : Fin n) : k.val ∈ Set.Iio (minimalPeriod step (label 0)) := by
      simpa only [Set.mem_Iio, length] using k.isLt
    have same := iterate_injOn_Iio_minimalPeriod (before_repeat i) (before_repeat j)
      ((iter i.val).symm.trans (he.trans (iter j.val)))
    exact congrArg (fun k : ℕ => k • generator) same

end TraceCriterion.Secp256k1
