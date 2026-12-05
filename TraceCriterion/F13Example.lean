import TraceCriterion.RelationConverse
import Mathlib.FieldTheory.KummerPolynomial

/-! A split squarefree norm on E₇ over F₁₃² with three nonrational residual ordinates.
All field and polynomial data below are explicit. -/

namespace TraceCriterion.F13Example

open Polynomial Results

abbrev F := ZMod 13

instance : Fact (Nat.Prime 13) := ⟨by decide⟩

noncomputable def modulus : F[X] := X ^ 2 - C 2

theorem modulus_irreducible : Irreducible modulus :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_two (by decide : ∀ a : F, a ^ 2 ≠ 2)

instance : Fact (Irreducible modulus) := ⟨modulus_irreducible⟩

abbrev L := AdjoinRoot modulus

noncomputable def α : L := AdjoinRoot.root modulus

local notation "ι" => algebraMap F L

theorem alpha_sq : α ^ 2 = 2 := by
  apply sub_eq_zero.mp
  have h := AdjoinRoot.eval₂_root modulus
  change (X ^ 2 - C (2 : F)).eval₂ (AdjoinRoot.of modulus) α = 0 at h
  rwa [eval₂_sub, eval₂_X_pow, eval₂_C, map_ofNat] at h

theorem extension_degree : Module.finrank F L = 2 := calc
  _ = modulus.natDegree := finrank_quotient_span_eq_natDegree
  _ = 2 := natDegree_X_pow_sub_C _

theorem alpha_not_in_base (a : F) : ι a ≠ α := by
  intro h
  have ha : ι (a ^ 2) = ι 2 := by simp only [map_pow, map_ofNat, h, alpha_sq]
  exact (by decide : ∀ t : F, t ^ 2 ≠ 2) a ((algebraMap F L).injective ha)

def roots : Fin 5 → F := ![8, 11, 2, 5, 6]
def xs : Fin 6 → F := Fin.cons 7 roots
noncomputable def ys (i : Fin 6) : L := if i.val < 3 then 5 else α

noncomputable def coefficients : Fin 5 → L := ![0, 0, 7 + 5 * α, 0, -(5 + α)]

noncomputable def residual : F[X] := Targets.splitPoly roots

/-- The normalized function is exactly the product of the horizontal lines on E₇. -/
theorem two_line_identity (x y : L) (hy : y^2 = x^3+7) :
    (Targets.conicA coefficients).eval x + (Targets.conicB coefficients).eval x * y =
      (y-5)*(y-α) := by
  simp [Targets.conicA, Targets.conicB, coefficients]
  linear_combination -hy

theorem base_no_two_torsion (P : (shortWeierstrassSeven F).toAffine.Point) (h : P = -P) :
    P = 0 := by
  cases P with
  | zero => rfl
  | some x y hP =>
    rw [WeierstrassCurve.Affine.Point.neg_some] at h
    have hy : y = -y := by
      simpa [shortWeierstrassSeven] using (WeierstrassCurve.Affine.Point.some.inj h).2
    have heq : y ^ 2 = x ^ 3 + 7 := by
      simpa [WeierstrassCurve.Affine.equation_iff, shortWeierstrassSeven] using hP.1
    exact False.elim ((by decide : ∀ a b : F, b^2 = a^3+7 → b ≠ -b) x y heq hy)

theorem xs_distinct : Function.Injective xs := by
  change ∀ ⦃i j : Fin 6⦄, xs i = xs j → i = j
  decide

private theorem cubic_values (i : Fin 6) :
    ι (xs i) ^ 3 + 7 = if i.val < 3 then (5 : L) ^ 2 else 2 := by
  have h : ∀ j : Fin 6, xs j ^ 3 + 7 = if j.val < 3 then (5 : F) ^ 2 else 2 := by decide
  simpa only [map_add, map_pow, map_ofNat, apply_ite ι] using congrArg ι (h i)

theorem signed_points (i : Fin 6) : ys i ^ 2 = ι (xs i) ^ 3 + 7 ∧
    (Targets.conicA coefficients).eval (ι (xs i)) +
      (Targets.conicB coefficients).eval (ι (xs i)) * ys i = 0 := by
  have heval : (Targets.conicA coefficients).eval (ι (xs i)) =
      (ι (xs i) ^ 3 + 7) + 5 * α := by simp [Targets.conicA, coefficients]; ring
  have hb : (Targets.conicB coefficients).eval (ι (xs i)) = -(5 + α) := by
    simp [Targets.conicB, coefficients]
  rw [heval, hb, cubic_values]
  by_cases h : i.val < 3
  · simp [ys, h]; ring
  · simp [ys, h, alpha_sq]; linear_combination -alpha_sq

theorem signed_anchor :
    ((-5 : L) ^ 2 = (7 : L) ^ 3 + 7) ∧
    (Targets.conicA coefficients).eval 7 - (-5 : L) * (Targets.conicB coefficients).eval 7 = 0 := by
  have h := signed_points 0
  have hx : ι (xs 0) = 7 := map_ofNat ι 7
  have hy : ys 0 = 5 := rfl
  simpa only [hx, hy, neg_sq, neg_mul, sub_neg_eq_add, mul_comm] using h

/-- The first three points are rational and the last three are not. -/
theorem rational_iff (i : Fin 6) : ys i ∈ Set.range ι ↔ i.val < 3 := by
  by_cases h : i.val < 3
  · simp only [ys, h, ite_true, iff_true]
    exact ⟨5, map_ofNat _ _⟩
  · simpa only [ys, h, ite_false, iff_false, Set.mem_range, not_exists] using alpha_not_in_base

theorem frobenius_signs (i : Fin 6) :
    (ys i) ^ 13 = if i.val < 3 then ys i else -(ys i) := by
  have h₅ : (5 : L) ^ 13 = 5 := by
    simpa only [map_pow, map_ofNat] using congrArg ι (by decide : (5 : F) ^ 13 = 5)
  have h₂ : (2 : L) ^ 6 = -1 := by
    simpa only [map_pow, map_neg, map_one, map_ofNat] using congrArg ι (by decide : (2 : F) ^ 6 = -1)
  by_cases h : i.val < 3
  · simpa only [ys, h, ite_true] using h₅
  · simp only [ys, h, ite_false]
    calc α^13 = (α^2)^6 * α := by ring
         _ = -α := by rw [alpha_sq, h₂]; ring

/-- All six reconstructed signs are the two line ordinates indicated by `ys`. -/
theorem signed_ordinates (i : Fin 6) :
    (Targets.conicB coefficients).eval (ι (xs i)) ≠ 0 ∧
      signedOrdinate (Targets.conicA coefficients) (Targets.conicB coefficients) (ι (xs i)) = ys i := by
  have hb : (Targets.conicB coefficients).eval (ι (xs i)) ≠ 0 := by
    simp only [Targets.conicB, coefficients, Matrix.cons_val, eval_add, eval_mul, eval_C, eval_X]
    change 0 * ι (xs i) + -(5 + α) ≠ 0
    simp only [zero_mul, zero_add, neg_ne_zero]
    intro h
    apply alpha_not_in_base (-5)
    simpa only [map_neg, map_ofNat] using (neg_eq_of_add_eq_zero_right h)
  refine ⟨hb, ((eq_div_iff hb).mpr ?_).symm⟩
  rw [mul_comm (ys i), eq_neg_iff_add_eq_zero, add_comm]
  exact (signed_points i).2

private theorem factor_cubics :
    (X - C 7) * (X - C 8) * (X - C 11) = (X ^ 3 - C 5 : F[X]) ∧
    (X - C 2) * (X - C 5) * (X - C 6) = (X ^ 3 - C 8 : F[X]) := by
  have triple (a b c k : F) (h₁ : a+b+c = 0) (h₂ : a*b+a*c+b*c = 0) (h₃ : a*b*c = k) :
      (X-C a)*(X-C b)*(X-C c) = X^3-C k := calc
    _ = X^3 - C (a+b+c)*X^2 + C (a*b+a*c+b*c)*X - C (a*b*c) := by
      simp only [map_add, map_mul]; ring
    _ = _ := by simp [h₁, h₂, h₃]
  exact ⟨triple _ _ _ _ (by decide) (by decide) (by decide),
    triple _ _ _ _ (by decide) (by decide) (by decide)⟩

private theorem split_map :
    Targets.splitPoly (fun i => ι (xs i)) = (Targets.splitPoly xs).map ι := by
  simp [Targets.splitPoly, Polynomial.map_prod]

theorem norm_factorization :
    conicNorm coefficients = (X - C 7) * residual.map ι ∧
    conicNorm coefficients = (X ^ 3 - C 5) * (X ^ 3 - C 8) := by
  have hn := conic_norm_eq_splitPoly_of_incidence coefficients (fun i => ι (xs i)) ys
    ((algebraMap F L).injective.comp xs_distinct) (fun i => (signed_points i).1) (fun i => (signed_points i).2)
  rw [split_map] at hn
  have hsplit : Targets.splitPoly xs = (X - C 7) * residual := by
    simp only [Targets.splitPoly, xs, residual, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  refine ⟨by simpa only [hsplit, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
    (show ι (7 : F) = 7 from map_ofNat _ _)] using hn,
    hn.trans ?_⟩
  have h : Targets.splitPoly xs = (X ^ 3 - C 5) * (X ^ 3 - C 8) := by
    rw [← factor_cubics.1, ← factor_cubics.2]
    simp [Targets.splitPoly, xs, roots, Fin.prod_univ_succ]
    ring
  rw [h, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow,
    map_X, map_C, map_C, (show ι (5 : F) = 5 from map_ofNat _ _),
    (show ι (8 : F) = 8 from map_ofNat _ _)]

private theorem roots_distinct : Function.Injective roots :=
  xs_distinct.comp (Fin.succ_injective 5)

theorem residual_guards : residual.Monic ∧ residual.natDegree = 5 ∧ residual.Splits ∧
    Squarefree residual ∧ residual.eval 7 ≠ 0 ∧
    ∀ x : F, residual.IsRoot x → x ^ 3 + 7 ≠ 0 := by
  have hs : residual.Splits := by
    unfold residual Targets.splitPoly
    exact Splits.prod fun i _ => Splits.X_sub_C (roots i)
  refine ⟨monic_prod_X_sub_C roots Finset.univ, ?_, hs,
    (separable_prod_X_sub_C_iff.mpr roots_distinct).squarefree, ?_, ?_⟩
  · change (Lagrange.nodal Finset.univ roots).natDegree = 5
    rw [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  · simp only [residual, Targets.splitPoly, eval_prod, eval_sub, eval_X, eval_C,
      Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
    decide
  · intro x hx
    obtain ⟨i, _, hi⟩ := (isRoot_prod _ (fun j => X - C (roots j)) x).mp hx
    obtain rfl : x = roots i := sub_eq_zero.mp (by simpa [IsRoot] using hi)
    exact (by decide : ∀ j, roots j ^ 3 + 7 ≠ 0) i

/-- The trace in the quintic quotient is −1. -/
theorem residual_trace : Algebra.trace F (AdjoinRoot residual)
    (AdjoinRoot.mk residual (X ^ 3 + C (7 : F)) ^ 6) = -1 := by
  rw [← map_pow, residual, split_quotient_trace F 5 (by decide) roots roots_distinct]
  simp only [eval_pow, eval_add, eval_X, eval_C]
  decide

theorem extension_trace : Algebra.trace L (AdjoinRoot (residual.map ι))
    (AdjoinRoot.mk (residual.map ι) (X ^ 3 + C (7 : L)) ^ 6) = -1 := by
  have h := adjoinRoot_trace_map (K := L) residual_guards.1 ((X ^ 3 + C (7 : F)) ^ 6)
  simpa only [Polynomial.map_pow, Polynomial.map_add, map_X, map_C,
    (show ι (7 : F) = 7 from map_ofNat _ _), map_pow, residual_trace, map_neg, map_one] using h

/-- The six explicit signed points over the quadratic field form a projective zero-sum. -/
theorem projective_relation :
    ∃ hΔ : (shortWeierstrassSeven L).Δ ≠ 0,
      (∑ i, shortWeierstrassSevenPoint hΔ (signed_points i).1) = 0 := by
  have hΔ : (shortWeierstrassSeven L).Δ ≠ 0 := by
    rw [shortWeierstrassSeven_discriminant]
    have h : -((2 : F)^4 * 3^3 * 7^2) ≠ 0 := by decide
    simpa only [map_neg, map_mul, map_pow, map_ofNat, map_zero] using (algebraMap F L).injective.ne h
  let V := (shortWeierstrassSeven L).toAffine
  let z := fun i => ι (xs i)
  have hx : Function.Injective z := (algebraMap F L).injective.comp xs_distinct
  have hn := conic_norm_eq_splitPoly_of_incidence coefficients z ys hx
    (fun i => (signed_points i).1) (fun i => (signed_points i).2)
  have hm : (Targets.splitPoly z).Monic := monic_prod_X_sub_C z Finset.univ
  have hdegree : (Targets.splitPoly z).natDegree = Fintype.card (Fin 6) := by
    change (Lagrange.nodal Finset.univ z).natDegree = _
    rw [Lagrange.natDegree_nodal, Finset.card_univ]
  have hz := affine_incidence_points_sum_zero V (Targets.conicA coefficients)
    (Targets.conicB coefficients) z ys hx (fun i => short_curve_nonsingular hΔ (signed_points i).1)
    (fun i => (signed_points i).2) (by rw [short_curve_norm, hn]; exact hm.ne_zero)
    (by rwa [short_curve_norm, hn])
  let e := (WeierstrassCurve.Projective.Point.toAffineAddEquiv (shortWeierstrassSeven L).toProjective).symm
  refine ⟨hΔ, ?_⟩
  change (∑ i, e (.some (z i) (ys i) (short_curve_nonsingular hΔ (signed_points i).1))) = 0
  simpa only [map_sum, map_zero] using congrArg e hz

end TraceCriterion.F13Example
