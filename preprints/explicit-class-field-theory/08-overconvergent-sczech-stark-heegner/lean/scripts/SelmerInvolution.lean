import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-!
# Transfer and involutions in the dihedral Selmer descent

The paper identifies the invariant subspace of the 2-Selmer group by
local and global descent. Here we prove the linear algebra over any
field of characteristic two. In the application the map 1 + τ is
restriction following corestriction for a quadratic extension.
-/

namespace SelmerInvolution

open Module

variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]

private theorem twice_zero (k : Type*) [Field k] [CharP k 2] [Module k V] (x : V) :
    x + x = 0 := by
  have h := congrArg (fun t : k => t • x) (CharTwo.add_self_eq_zero (1 : k))
  simpa only [add_smul, one_smul, zero_smul] using h

variable {τ : End k V}

theorem mem_kernel (x : V) : x ∈ LinearMap.ker (1 + τ) ↔ τ x = x := by
  change x + τ x = 0 ↔ τ x = x
  rw [← twice_zero k x, add_right_inj]

theorem image_le_kernel (hτ : Function.Involutive τ) :
    LinearMap.range (1 + τ) ≤ LinearMap.ker (1 + τ) := by
  rintro _ ⟨x, rfl⟩
  rw [mem_kernel]
  change τ (x + τ x) = x + τ x
  rw [map_add, hτ x, add_comm]

section Dimension

variable [FiniteDimensional k V]

theorem dimension_bound (hτ : Function.Involutive τ) :
    finrank k V ≤ 2 * finrank k (LinearMap.ker (1 + τ)) := by
  rw [← LinearMap.finrank_range_add_finrank_ker (1 + τ), two_mul]
  exact Nat.add_le_add_right (Submodule.finrank_mono (image_le_kernel hτ)) _

theorem equality_iff (hτ : Function.Involutive τ) :
    finrank k V = 2 * finrank k (LinearMap.ker (1 + τ)) ↔
      LinearMap.range (1 + τ) = LinearMap.ker (1 + τ) := by
  rw [← LinearMap.finrank_range_add_finrank_ker (1 + τ), two_mul, add_left_inj]
  exact ⟨Submodule.eq_of_le_of_finrank_eq (image_le_kernel hτ), fun h => by rw [h]⟩

/-- In the equality case each invariant class is a norm. -/
theorem norm_surjective (hτ : Function.Involutive τ)
    (hd : finrank k V = 2 * finrank k (LinearMap.ker (1 + τ)))
    (x : V) (hx : τ x = x) : ∃ y : V, y + τ y = x := by
  rw [← mem_kernel, ← (equality_iff hτ).mp hd] at hx
  exact hx

end Dimension

/-- On the trace-zero summand of a three-cycle, a transposition
conjugates the cycle to its inverse. Each fixed vector x has the
explicit preimage σ x under 1 + τ. -/
theorem trace_zero_image (hτ : Function.Involutive τ) (σ : End k V)
    (hconj : ∀ x, τ (σ x) = σ (σ (τ x)))
    (htrace : ∀ x, x + (σ x + σ (σ x)) = 0) :
    LinearMap.range (1 + τ) = LinearMap.ker (1 + τ) := by
  refine le_antisymm (image_le_kernel hτ) ?_
  intro x hx
  rw [mem_kernel] at hx
  refine ⟨σ x, ?_⟩
  change σ x + τ (σ x) = x
  rw [hconj, hx]
  exact add_left_cancel ((htrace x).trans (twice_zero k x).symm)

/-- Inversion on a finite group of odd order pairs its nonidentity
elements. On a representation killed by the group trace, summing over
one representative of each pair gives a preimage of every fixed vector. -/
theorem odd_trace_zero {G : Type*} [Group G] [Fintype G] [FiniteDimensional k V]
    (hodd : Odd (Fintype.card G)) (hτ : Function.Involutive τ) (ρ : G →* End k V)
    (hconj : ∀ g x, τ (ρ g x) = ρ g⁻¹ (τ x))
    (htrace : ∀ x, ∑ g, ρ g x = 0) :
    LinearMap.range (1 + τ) = LinearMap.ker (1 + τ) ∧
      finrank k V = 2 * finrank k (LinearMap.ker (1 + τ)) := by
  classical
  suffices heq : LinearMap.range (1 + τ) = LinearMap.ker (1 + τ) from
    ⟨heq, (equality_iff hτ).mpr heq⟩
  refine le_antisymm (image_le_kernel hτ) ?_
  intro x hx
  rw [mem_kernel] at hx
  let e := Fintype.equivFin G
  let y (g : G) := if e g < e g⁻¹ then ρ g x else 0
  have pair (g : G) : y g + τ (y g⁻¹) = ρ g x + if g = 1 then x else 0 := by
    by_cases hg : g = 1
    · subst g
      simp [y, twice_zero k]
    have hne : e g ≠ e g⁻¹ := by
      intro he
      have hsq : g ^ 2 = 1 := by
        rw [sq, ← eq_inv_iff_mul_eq_one]
        exact e.injective he
      obtain ⟨n, hn⟩ := hodd
      have hpow : g ^ Fintype.card G = 1 := pow_card_eq_one
      rw [hn, pow_succ, pow_mul, hsq, one_pow, one_mul] at hpow
      exact hg hpow
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [y, hlt, not_lt_of_ge hlt.le, hg]
    · simp [y, hgt, not_lt_of_ge hgt.le, hg, hconj, hx]
  have reindex : ∑ g, τ (y g) = ∑ g, τ (y g⁻¹) :=
    Fintype.sum_equiv (Equiv.inv G) _ _ (by simp)
  refine ⟨∑ g, y g, ?_⟩
  change (∑ g, y g) + τ (∑ g, y g) = x
  rw [map_sum, reindex, ← Finset.sum_add_distrib]
  simp_rw [pair]
  simp [Finset.sum_add_distrib, htrace]

/-- The three transpositions are ρ, σρ, σ²ρ. Subtract the cyclic
trace of ρ x from the sum of the three quadratic traces. -/
theorem transfer (ρ σ : End k V) (x : V) :
    (x + ρ x) + (x + σ (ρ x)) + (x + σ (σ (ρ x))) -
      (ρ x + σ (ρ x) + σ (σ (ρ x))) = x := by
  calc
    _ = x + x + x := by abel
    _ = x := by rw [twice_zero k, zero_add]

/-- If the traces from the cubic subfields and the quadratic subfield
lie in a given subspace, the original class also lies in it. -/
theorem transfer_mem (ρ σ : End k V) (x : V) (U : Submodule k V)
    (h₁ : x + ρ x ∈ U) (h₂ : x + σ (ρ x) ∈ U) (h₃ : x + σ (σ (ρ x)) ∈ U)
    (h₀ : ρ x + σ (ρ x) + σ (σ (ρ x)) ∈ U) : x ∈ U := by
  simpa only [transfer ρ σ x] using U.sub_mem (U.add_mem (U.add_mem h₁ h₂) h₃) h₀

#print axioms SelmerInvolution.mem_kernel
#print axioms SelmerInvolution.image_le_kernel
#print axioms SelmerInvolution.dimension_bound
#print axioms SelmerInvolution.equality_iff
#print axioms SelmerInvolution.norm_surjective
#print axioms SelmerInvolution.trace_zero_image
#print axioms SelmerInvolution.odd_trace_zero
#print axioms SelmerInvolution.transfer
#print axioms SelmerInvolution.transfer_mem

end SelmerInvolution
