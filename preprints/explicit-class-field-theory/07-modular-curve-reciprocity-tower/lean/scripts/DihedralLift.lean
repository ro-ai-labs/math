import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Integral lifts for a dihedral group ring

Choose one member of each nontrivial inverse pair and correct the
coefficient at the identity to obtain augmentation zero. The resulting
lift has an explicit inverse and a two-dimensional determinant formula.
Neither step requires 2 to be invertible. The ring argument assumes the
central unit relation supplied by the rotation subring.
-/

namespace DihedralLift

section Coefficients

variable {A R : Type*} [Group A] [Fintype A] [DecidableEq A] [CommRing R]

/-- Every symmetric coefficient function of augmentation one on an
odd-order group is the identity plus a symmetrized augmentation-zero
function. The ordering used to split pairs has no algebraic role. -/
theorem augmentation_split (odd : Odd (Nat.card A)) (u : A → R)
    (symm : ∀ g, u g⁻¹ = u g) (aug : ∑ g, u g = 1) :
    ∃ r : A → R, (∑ g, r g) = 0 ∧
      ∀ g, u g = (if g = 1 then 1 else 0) + r g + r g⁻¹ := by
  let e := Fintype.equivFin A
  let f (g : A) := if e g < e g⁻¹ then u g else 0
  let r (g : A) := f g - if g = 1 then ∑ x, f x else 0
  have hr : ∑ g, r g = 0 := by simp [r, Finset.sum_sub_distrib]
  refine ⟨r, hr, ?_⟩
  let v (g : A) := (if g = 1 then 1 else 0) + r g + r g⁻¹
  have pair (g : A) (hg : g ≠ 1) : u g = v g := by
    have ne : e g ≠ e g⁻¹ := by
      intro h
      have square : g ^ 2 = 1 := by
        simpa only [pow_two, ← e.injective h] using mul_inv_cancel g
      obtain ⟨n, hn⟩ := odd
      have hp : g ^ Nat.card A = 1 := pow_card_eq_one'
      rw [hn, pow_succ, pow_mul, square, one_pow, one_mul] at hp
      exact hg hp
    rcases lt_or_gt_of_ne ne with h | h <;>
      simp [v, r, f, hg, h, h.not_gt, symm]
  have invsum : ∑ g, r g⁻¹ = 0 := (Equiv.sum_comp (Equiv.inv A) r).trans hr
  have total : ∑ g, (u g - v g) = 0 := by
    simp [v, Finset.sum_sub_distrib, Finset.sum_add_distrib, aug, hr, invsum]
  rw [Finset.sum_eq_single 1 (fun g _ hg => sub_eq_zero.mpr (pair g hg))
    (by simp)] at total
  intro g
  by_cases hg : g = 1
  · subst g
    exact sub_eq_zero.mp total
  exact pair g hg

end Coefficients

section Lift

variable {B : Type*} [Ring B]

/-- The quadratic relation for the increment of the lift follows from
the reflection identity and centrality of the symmetrization. -/
theorem lift_square (r c u : B) (hc : c * c = 1)
    (hu : u = 1 + r + c * r * c) (central : ∀ y, Commute u y) :
    (r * (1 + c)) ^ 2 = (u - 1) * (r * (1 + c)) := by
  have fix : c * (1 + c) = 1 + c := by rw [mul_add, mul_one, hc, add_comm]
  have middle : (1 + c) * r * (1 + c) = (u - 1) * (1 + c) := by
    rw [hu, add_assoc, add_sub_cancel_left, add_mul, one_mul, add_mul, add_mul,
      mul_assoc (c * r) c, fix]
  have h := (central r).sub_left (Commute.one_left r)
  rw [pow_two, mul_assoc r, ← mul_assoc (1 + c), middle, ← mul_assoc, ← h.eq, mul_assoc]

/-- The two-sided inverse of the lift is defined over the same ring.
Here u is the central unit in the rotation subring. -/
theorem lift_inverse (r c : B) (u : Bˣ) (hc : c * c = 1)
    (hu : (u : B) = 1 + r + c * r * c) (central : ∀ y, Commute (u : B) y) :
    let x := r * (1 + c)
    (1 + x) * (1 - (↑u⁻¹ : B) * x) = 1 ∧
    (1 - (↑u⁻¹ : B) * x) * (1 + x) = 1 := by
  let x := r * (1 + c)
  have square : x * x = (u : B) * x - x := by
    simpa only [pow_two, sub_mul, one_mul] using lift_square r c u hc hu central
  have left : (1 + x) * x = (u : B) * x := by
    rw [add_mul, one_mul, square, add_sub_cancel]
  have right : x * (1 + x) = (u : B) * x := by
    rw [mul_add, mul_one, square, add_sub_cancel]
  constructor
  · rw [mul_one_sub, ← mul_assoc, ← (central (1 + x)).units_inv_left.eq, mul_assoc, left,
      ← mul_assoc, u.inv_mul, one_mul, add_sub_cancel_right]
  · rw [one_sub_mul, mul_assoc, right, ← mul_assoc, u.inv_mul, one_mul, add_sub_cancel_right]

/-- A central unit of the displayed form therefore lifts to a unit. -/
theorem lift_isUnit (r c : B) (hc : c * c = 1)
    (unit : IsUnit (1 + r + c * r * c))
    (central : ∀ y, Commute (1 + r + c * r * c) y) :
    IsUnit (1 + r * (1 + c)) := by
  obtain ⟨hl, hr⟩ := lift_inverse r c unit.unit hc unit.unit_spec central
  exact ⟨⟨_, _, hl, hr⟩, rfl⟩

end Lift

section Representation

variable {R : Type*} [CommRing R]

/-- The lift on a pair of lines exchanged by the reflection. -/
theorem lift_matrix (a b : R) :
    1 + !![a, 0; 0, b] * (1 + !![0, 1; 1, 0]) = !![1 + a, a; b, 1 + b] := by
  rw [mul_add, mul_one, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The determinant recovers the symmetrized value. -/
theorem lift_det (a b : R) :
    Matrix.det !![1 + a, a; b, 1 + b] = 1 + a + b := by
  rw [Matrix.det_fin_two_of]
  ring

/-- Apply the determinant calculation to a matrix representation in
which the rotation term is diagonal and the reflection interchanges
the two basis vectors. -/
theorem lift_det_map {B : Type*} [Ring B] (ρ : B →+* Matrix (Fin 2) (Fin 2) R)
    (r c : B) (a b : R) (hr : ρ r = !![a, 0; 0, b]) (hc : ρ c = !![0, 1; 1, 0]) :
    Matrix.det (ρ (1 + r * (1 + c))) = 1 + a + b := by
  rw [map_add, map_one, map_mul, map_add, map_one, hr, hc, lift_matrix, lift_det]

end Representation

/-- For either 2 or 431, the first six powers and their negatives
are precisely the invertible residue classes modulo 21. -/
theorem signed_powers_mod21 (x : ZMod 21) :
    (IsUnit x ↔ ∃ i : Fin 6, x = 2 ^ i.val ∨ x = -(2 ^ i.val)) ∧
    (IsUnit x ↔ ∃ i : Fin 6, x = 431 ^ i.val ∨ x = -(431 ^ i.val)) := by
  have table : ∀ a : ZMod 21,
      (a.val.Coprime 21 ↔ ∃ i : Fin 6, a = 2 ^ i.val ∨ a = -(2 ^ i.val)) ∧
      (a.val.Coprime 21 ↔ ∃ i : Fin 6, a = 431 ^ i.val ∨ a = -(431 ^ i.val)) := by
    decide +kernel
  simpa only [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val] using table x

#print axioms augmentation_split
#print axioms lift_square
#print axioms lift_inverse
#print axioms lift_isUnit
#print axioms lift_matrix
#print axioms lift_det
#print axioms lift_det_map
#print axioms signed_powers_mod21

end DihedralLift
