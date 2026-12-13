module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card

/-! A cardinality bound for one-variable, quantifier-free polynomial zero tests. -/

public section

namespace UnivariateZeroTests

open Finset Polynomial
open scoped BigOperators

/-- A set identified by any Boolean combination of a finite family of univariate
zero tests is constant off the roots of the nonzero tests. Consequently the
smaller of the set and its complement has size at most the total degree.
An identically zero test is allowed and contributes degree zero. -/
theorem smaller_side_le_total_degree {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    (f : ι → K[X]) (rule : (ι → Prop) → Prop) (S : Finset K)
    (defines : ∀ x, x ∈ S ↔ rule (fun i => (f i).eval x = 0)) :
    min S.card (Fintype.card K - S.card) ≤ ∑ i, (f i).natDegree := by
  classical
  let roots := univ.biUnion (fun i => (f i).roots.toFinset)
  have size : roots.card ≤ ∑ i, (f i).natDegree := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    exact (f i).roots.toFinset_card_le.trans (card_roots' (f i))
  have outside {x : K} (hx : x ∉ roots) : x ∈ S ↔ rule (fun i => f i = 0) := by
    have same : (fun i => (f i).eval x = 0) = (fun i => f i = 0) := by
      funext i
      apply propext
      constructor
      · intro h
        by_contra hn
        apply hx
        exact mem_biUnion.mpr ⟨i, mem_univ _, Multiset.mem_toFinset.mpr ((mem_roots hn).mpr h)⟩
      · intro h
        simp [h]
    rw [defines x, same]
  by_cases base : rule (fun i => f i = 0)
  · have sub : Sᶜ ⊆ roots := by
      intro x hx
      by_contra hn
      exact (mem_compl.mp hx) ((outside hn).mpr base)
    exact (min_le_right _ _).trans (by simpa only [card_compl] using (card_le_card sub).trans size)
  · have sub : S ⊆ roots := by
      intro x hx
      by_contra hn
      exact base ((outside hn).mp hx)
    exact (min_le_left _ _).trans ((card_le_card sub).trans size)

/-- In particular, r tests of degree at most d leave at most r*d exceptional values. -/
theorem smaller_side_le_number_mul_degree {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    (f : ι → K[X]) (rule : (ι → Prop) → Prop) (S : Finset K)
    (defines : ∀ x, x ∈ S ↔ rule (fun i => (f i).eval x = 0))
    (d : ℕ) (degree_bound : ∀ i, (f i).natDegree ≤ d) :
    min S.card (Fintype.card K - S.card) ≤ Fintype.card ι * d := by
  apply (smaller_side_le_total_degree f rule S defines).trans
  simpa using sum_le_sum (s := (univ : Finset ι)) (fun i _ => degree_bound i)

end UnivariateZeroTests

#print axioms UnivariateZeroTests.smaller_side_le_number_mul_degree
