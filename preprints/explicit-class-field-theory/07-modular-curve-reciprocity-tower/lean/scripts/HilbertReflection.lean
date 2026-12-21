import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Reflection descent for an odd cyclic rotation group

For a rotation σ of odd period m and a reflection c, pair the terms
of the norm indexed by j and m − j. This gives an explicit primitive
for an anti-invariant element of norm zero, without division by two.
We apply it to Mathlib's first group cohomology of a group of order two.

In Paper 07 the module over ℤ is E(J_m). The arithmetic input that
the rotation-fixed group E(K) has no nonzero anti-invariant elements,
and the subsequent inflation–restriction argument, are separate.
-/

namespace HilbertReflection

section Norm

variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
  (σ : Module.End k M) (m : ℕ)

/-- Sum of the m rotations, starting at the identity. -/
def norm (x : M) : M := ∑ j ∈ Finset.range m, (σ ^ j) x

/-- Sum of the rotations with exponents 1 through ⌊m/2⌋. -/
def halfSum (x : M) : M := ∑ j ∈ Finset.range (m / 2), (σ ^ (j + 1)) x

theorem norm_fixed (period : σ ^ m = 1) (x : M) :
    σ (norm σ m x) = norm σ m x := by
  have h := Finset.sum_range_succ' (fun j => (σ ^ j) x) m
  rw [Finset.sum_range_succ, period, pow_zero] at h
  unfold norm
  rw [map_sum]
  simpa only [pow_succ', mul_apply_eq_comp] using (add_right_cancel h).symm

variable (c : Module.End k M)

private theorem pair (period : σ ^ m = 1)
    (dihedral : ∀ x, σ (c (σ x)) = c x) (x : M) (j : ℕ) (hj : j ≤ m) :
    c ((σ ^ j) x) = (σ ^ (m - j)) (c x) := by
  have cancel (i : ℕ) : (σ ^ i) (c ((σ ^ i) x)) = c x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_apply_eq_comp, ← pow_succ σ i, pow_succ' σ i,
        mul_apply_eq_comp, dihedral, ih]
  have h := congrArg (σ ^ (m - j)) (cancel j)
  rwa [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hj, period,
    one_apply_eq_self] at h

/-- The norm splits into the identity and two halves exchanged by c. -/
theorem norm_split (odd : Odd m) (period : σ ^ m = 1)
    (invol : ∀ x, c (c x) = x) (dihedral : ∀ x, σ (c (σ x)) = c x) (x : M) :
    norm σ m x = x + (halfSum σ m x + c (halfSum σ m (c x))) := by
  obtain ⟨n, hn⟩ := odd
  have hm : m = n + n + 1 := by omega
  unfold norm halfSum
  rw [show m / 2 = n by omega, hm, Finset.sum_range_succ', pow_zero, one_apply_eq_self,
    add_comm, Finset.sum_range_add, map_sum]
  congr 2
  rw [← Finset.sum_range_reflect (fun j => (σ ^ (n + j + 1)) x) n]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain hj := Finset.mem_range.mp hj
  rw [pair σ m c period dihedral (c x) (j + 1) (by omega), invol,
    show m - (j + 1) = n + (n - 1 - j) + 1 by omega]

/-- Reflection commutes with the norm. -/
theorem reflect_norm (odd : Odd m) (period : σ ^ m = 1)
    (invol : ∀ x, c (c x) = x) (dihedral : ∀ x, σ (c (σ x)) = c x) (x : M) :
    c (norm σ m x) = norm σ m (c x) := by
  rw [norm_split σ m c odd period invol dihedral,
    norm_split σ m c odd period invol dihedral (c x), map_add, map_add, invol, invol,
    add_comm (c (halfSum σ m x))]

/-- The half-sum computes the difference between an anti-invariant
element and its norm, even when the norm does not vanish. -/
theorem halfSum_identity (odd : Odd m) (period : σ ^ m = 1)
    (invol : ∀ x, c (c x) = x) (dihedral : ∀ x, σ (c (σ x)) = c x)
    (x : M) (anti : c x = -x) :
    c (halfSum σ m x) - halfSum σ m x = x - norm σ m x := by
  have neg : halfSum σ m (-x) = -halfSum σ m x := by simp [halfSum]
  rw [norm_split σ m c odd period invol dihedral, anti, neg, map_neg, ← sub_eq_add_neg,
    sub_add_cancel_left, neg_sub]

/-- An explicit coboundary in the convention d⁰(y)(c) = c(y) − y.
Equivalently x = (1 − c)(−halfSum σ m x). -/
theorem explicit_coboundary (odd : Odd m) (period : σ ^ m = 1)
    (invol : ∀ x, c (c x) = x) (dihedral : ∀ x, σ (c (σ x)) = c x)
    (fixed : ∀ x, σ x = x → c x = -x → x = 0) (x : M) (anti : c x = -x) :
    c (halfSum σ m x) - halfSum σ m x = x := by
  have hn : norm σ m x = 0 := by
    apply fixed _ (norm_fixed σ m period x)
    rw [reflect_norm σ m c odd period invol dihedral, anti]
    simp [norm]
  rw [halfSum_identity σ m c odd period invol dihedral x anti, hn, sub_zero]

end Norm

open groupCohomology

/-- Vanishing of H¹ of the reflection subgroup. Its unique nonidentity
element acts by c and inverts the rotation σ. -/
theorem H1_eq_zero {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
    (order : Nat.card G = 2) (c : G) (hc : c ≠ 1)
    (σ : Module.End k A) (m : ℕ) (odd : Odd m) (period : σ ^ m = 1)
    (dihedral : ∀ x, σ (A.ρ c (σ x)) = A.ρ c x)
    (fixed : ∀ x, σ x = x → A.ρ c x = -x → x = 0) (z : H1 A) : z = 0 := by
  have unique := (Nat.card_eq_two_iff' (1 : G)).mp order
  have inv : c⁻¹ = c := unique.unique (inv_ne_one.mpr hc) hc
  have invol (x : A) : A.ρ c (A.ρ c x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, show c * c = 1 by
      simpa only [inv] using mul_inv_cancel c, map_one, one_apply_eq_self]
  induction z using H1_induction_on with
  | h f =>
    apply (H1π_eq_zero_iff f).mpr
    refine ⟨halfSum σ m (f c), ?_⟩
    funext g
    change A.ρ g (halfSum σ m (f c)) - halfSum σ m (f c) = f g
    by_cases hg : g = 1
    · rw [hg, map_one, one_apply_eq_self, sub_self, cocycles₁_map_one]
    rw [unique.unique hg hc]
    apply explicit_coboundary σ m (A.ρ c) odd period invol dihedral fixed
    simpa only [inv] using cocycles₁_map_inv f c

/-- A nonzero stable subspace of the norm kernel has a nonzero
reflection-fixed vector whenever m is invertible in the field.
This includes characteristic two. -/
theorem exists_fixed_of_norm_zero {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (σ c : Module.End k M) (m : ℕ) (odd : Odd m) (unit : (m : k) ≠ 0)
    (period : σ ^ m = 1) (invol : ∀ x, c (c x) = x)
    (dihedral : ∀ x, σ (c (σ x)) = c x)
    (K : Submodule k M) (nonzero : K ≠ ⊥)
    (rot : ∀ x ∈ K, σ x ∈ K) (ref : ∀ x ∈ K, c x ∈ K)
    (ker : ∀ x ∈ K, norm σ m x = 0) :
    ∃ x ∈ K, x ≠ 0 ∧ c x = x := by
  by_contra noFixed
  have anti (x : M) (hx : x ∈ K) : c x = -x := by
    rw [← add_eq_zero_iff_eq_neg]
    by_contra h
    exact noFixed ⟨_, K.add_mem (ref x hx) hx, h, by rw [map_add, invol, add_comm]⟩
  apply nonzero
  apply eq_bot_iff.mpr
  intro x hx
  have square : (σ ^ 2) x = x := by
    have h := dihedral x
    rw [anti _ (rot x hx), anti _ hx, map_neg, neg_inj] at h
    rw [pow_two, mul_apply_eq_comp, h]
  have fixed : σ x = x := by
    obtain ⟨n, hn⟩ := odd
    have h : (σ ^ m) x = x := by rw [period, one_apply_eq_self]
    rwa [hn, pow_succ', pow_mul, mul_apply_eq_comp, pow_apply_eq_iterate (σ ^ 2),
      Function.iterate_fixed square] at h
  have hz : (m : k) • x = 0 := by
    have h := ker x hx
    simpa only [norm, pow_apply_eq_iterate, Function.iterate_fixed fixed, Finset.sum_const,
      Finset.card_range, Nat.cast_smul_eq_nsmul] using h
  exact (smul_eq_zero.mp hz).resolve_left unit

#print axioms norm_fixed
#print axioms norm_split
#print axioms reflect_norm
#print axioms halfSum_identity
#print axioms explicit_coboundary
#print axioms H1_eq_zero
#print axioms exists_fixed_of_norm_zero

end HilbertReflection
