import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Splitting an abelian group by a reflection

In the degree-19 descent of Paper 07, the rotation σ and reflection c
act on an abelian group. Bijectivity of σ − σ⁻¹ gives a decomposition
into the fixed subgroup and its translate by σ, without dividing by two.
Pairing opposite rotations also gives a preimage under the reflection
norm of any fixed element killed by the rotation norm.
-/

namespace ReflectionSplit

variable {A : Type*} [AddCommGroup A] (σ c : A ≃+ A)

/-- Elements fixed by the reflection. -/
abbrev Fixed (c : A ≃+ A) := {x : A // c x = x}

/-- The difference between x and its reflection determines the second
coordinate z. Then the first coordinate is x − σ z. -/
theorem split_bijective (invol : ∀ x, c (c x) = x)
    (dihedral : ∀ x, c (σ x) = σ.symm (c x))
    (diff : Function.Bijective (fun z => σ z - σ.symm z)) :
    Function.Bijective (fun p : Fixed c × Fixed c => p.1.val + σ p.2.val) := by
  have recover (y z : Fixed c) :
      y.val + σ z.val - c (y.val + σ z.val) = σ z.val - σ.symm z.val := by
    rw [map_add, dihedral, y.property, z.property, add_sub_add_left_eq_sub]
  constructor
  · rintro ⟨y, z⟩ ⟨u, v⟩ eq
    change y.val + σ z.val = u.val + σ v.val at eq
    have hz : z = v := by
      apply Subtype.ext
      apply diff.injective
      change σ z.val - σ.symm z.val = σ v.val - σ.symm v.val
      rw [← recover y z, ← recover u v, eq]
    subst v
    exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl
  · intro x
    obtain ⟨z, hz⟩ := diff.surjective (x - c x)
    change σ z - σ.symm z = x - c x at hz
    have fixed : c z = z := by
      have inv : c (σ.symm z) = σ (c z) := by
        apply c.injective
        rw [invol, dihedral, invol]
      have h := congrArg c hz
      rw [map_sub, map_sub, dihedral, inv, invol] at h
      apply diff.injective
      change σ (c z) - σ.symm (c z) = σ z - σ.symm z
      rw [hz, ← neg_sub, h, neg_sub]
    have hy : c (x - σ z) = x - σ z := by
      rw [map_sub, dihedral, fixed]
      exact (sub_eq_sub_iff_sub_eq_sub.mpr hz.symm).symm
    exact ⟨(⟨_, hy⟩, ⟨z, fixed⟩), sub_add_cancel x (σ z)⟩

/-- For a fixed element of rotation norm zero, the negative sum of the
first n positive rotations is a preimage under the reflection norm.
For a rotation of order 19 take n = 9. -/
theorem fixed_is_norm (dihedral : ∀ x, c (σ x) = σ.symm (c x))
    (x : A) (fixed : c x = x) (n : ℕ)
    (zero : x + ∑ j ∈ Finset.range n, (σ^[j + 1] x + σ.symm^[j + 1] x) = 0) :
    ∃ y : A, y + c y = x := by
  have pair (j : ℕ) : c (σ^[j] x) = σ.symm^[j] x := by
    induction j with
    | zero => exact fixed
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dihedral, ih]
  refine ⟨-(∑ j ∈ Finset.range n, σ^[j + 1] x), ?_⟩
  rw [map_neg, map_sum, ← neg_add, ← Finset.sum_add_distrib]
  simp only [pair]
  exact (eq_neg_of_add_eq_zero_left zero).symm

#print axioms split_bijective
#print axioms fixed_is_norm

end ReflectionSplit
