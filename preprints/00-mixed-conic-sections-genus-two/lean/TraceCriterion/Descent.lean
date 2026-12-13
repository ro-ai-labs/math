import TraceCriterion.Results
import Mathlib.FieldTheory.Finite.Basic

open Polynomial

namespace TraceCriterion.Results

/-- Every square root of the image of a prime-field square lies in the prime field. -/
theorem sqrt_mem_primeField {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] {z : K} (a : ZMod p)
    (h : z ^ 2 = (algebraMap (ZMod p) K a) ^ 2) :
    z ∈ Set.range (algebraMap (ZMod p) K) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨a, h.symm⟩
  · exact ⟨-a, by rw [map_neg, h]⟩

/-- A normalized conic through six prime-field points with distinct abscissae
has coefficients in the prime field. Frobenius preserves its normalization
and its incidences, so six-point uniqueness fixes the coefficients. -/
theorem six_point_frobenius_descent {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] (x y : Fin 6 → K) (hx : Function.Injective x)
    (hxrat : ∀ i, x i ∈ Set.range (algebraMap (ZMod p) K))
    (hyrat : ∀ i, y i ∈ Set.range (algebraMap (ZMod p) K))
    (hcurve : ∀ i, y i ^ 2 = x i ^ 3 + 7) (c : Fin 5 → K)
    (hc : ∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0) :
    ∃ c₀ : Fin 5 → ZMod p, ∀ j, algebraMap (ZMod p) K (c₀ j) = c j := by
  let Frob := FiniteField.frobeniusAlgHom (ZMod p) K
  let d : Fin 5 → K := fun j => Frob (c j)
  have hxfix (i : Fin 6) : Frob (x i) = x i := by
    obtain ⟨a, ha⟩ := hxrat i
    rw [← ha, Frob.commutes]
  have hyfix (i : Fin 6) : Frob (y i) = y i := by
    obtain ⟨a, ha⟩ := hyrat i
    rw [← ha, Frob.commutes]
  have hd (i : Fin 6) :
      (Targets.conicA d).eval (x i) + (Targets.conicB d).eval (x i) * y i = 0 := by
    simpa only [Targets.conicA, Targets.conicB, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      map_add, map_mul, map_pow, map_zero, hxfix i, hyfix i, d] using congrArg Frob (hc i)
  have hcd : c = d := six_point_normalized_uniqueness K x y hx hcurve c d hc hd
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hcast : ZMod.castHom (m := p) dvd_rfl K = algebraMap (ZMod p) K := Subsingleton.elim _ _
  have hrange : (algebraMap (ZMod p) K).fieldRange = ⊥ := by
    simpa only [hcast] using (ZMod.fieldRange_castHom_eq_bot p (K := K))
  have hcoeff (j : Fin 5) : c j ∈ (algebraMap (ZMod p) K).fieldRange := by
    have hpow : c j ^ p = c j := by
      simpa only [d, Frob, FiniteField.coe_frobeniusAlgHom, ZMod.card] using
        (congrFun hcd j).symm
    rw [hrange]
    exact (Subfield.mem_bot_iff_pow_eq_self K p).mpr hpow
  exact Classical.axiomOfChoice hcoeff

end TraceCriterion.Results
