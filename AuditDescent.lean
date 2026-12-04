import TraceCriterion.QuinticDescent

open TraceCriterion TraceCriterion.Results

#check (six_point_frobenius_descent :
  ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (x y : Fin 6 → K), Function.Injective x →
    (∀ i, x i ∈ Set.range (algebraMap (ZMod p) K)) →
    (∀ i, y i ∈ Set.range (algebraMap (ZMod p) K)) →
    (∀ i, y i ^ 2 = x i ^ 3 + 7) →
    ∀ c : Fin 5 → K,
      (∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0) →
      ∃ c₀ : Fin 5 → ZMod p, ∀ j, algebraMap (ZMod p) K (c₀ j) = c j)

#check quintic_conic_coefficients_descend
#print axioms sqrt_mem_primeField
#print axioms six_point_frobenius_descent
#print axioms quintic_conic_coefficients_descend
