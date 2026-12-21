import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# A central extension for the reflection pairing at two

We write the target of the pairing additively. A swap of the two copies
of the source acts on the extension with a correction in the central
coordinate. The product of two lifts then gives one cross term in the
polarization formula. The final calculation treats the cup square of a
cyclic character with trivial action.

The Weil pairing, Shapiro's lemma, the local conditions and Brauer
reciprocity in Paper 07 are separate arithmetic inputs.
-/

namespace HeegnerQuadratic

section Extension

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]

/-- Two copies of the source and one copy of the target. -/
structure H (e : V →+ V →+ Z) where
  x : V
  y : V
  z : Z

variable {e : V →+ V →+ Z}

/-- Heisenberg multiplication for the biadditive pairing e. -/
def product (a b : H e) : H e :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z + e a.x b.y⟩

/-- The two ways of multiplying three lifts give the same central term. -/
theorem product_assoc (a b c : H e) :
    product (product a b) c = product a (product b c) := by
  simp [product, add_assoc]
  abel

instance : Group (H e) where
  mul := product
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.x, -a.y, e a.x a.y - a.z⟩
  mul_assoc := product_assoc
  one_mul a := by change product ⟨0, 0, 0⟩ a = a; simp [product]
  mul_one a := by change product a ⟨0, 0, 0⟩ = a; simp [product]
  inv_mul_cancel a := by
    change product ⟨-a.x, -a.y, e a.x a.y - a.z⟩ a = ⟨0, 0, 0⟩
    simp [product]

/-- Inclusion of the central coordinate. -/
def central (e : V →+ V →+ Z) (z : Z) : H e := ⟨0, 0, z⟩

theorem central_mul (u v : Z) :
    central e (u + v) = central e u * central e v := by
  change central e _ = product _ _
  simp [central, product]

theorem central_commutes (u : Z) (a : H e) :
    central e u * a = a * central e u := by
  change product _ _ = product _ _
  simp [central, product, add_comm u]

/-- The projection is a surjective homomorphism, and the central
inclusion is injective. -/
theorem extension_maps (e : V →+ V →+ Z) :
    Function.Injective (central e) ∧
    Function.Surjective (fun a : H e => (a.x, a.y)) ∧
    ∀ a b : H e, ((a * b).x, (a * b).y) = (a.x, a.y) + (b.x, b.y) := by
  refine ⟨fun _ _ h => congrArg H.z h, ?_, fun _ _ => rfl⟩
  rintro ⟨x, y⟩
  exact ⟨⟨x, y, 0⟩, rfl⟩

/-- Exactness on the middle term of the extension. -/
theorem central_iff (a : H e) :
    (∃ z, central e z = a) ↔ (a.x, a.y) = (0, 0) := by
  cases a
  simp [central, eq_comm (a := (0 : V))]

/-- The correction for exchanging the two copies of V. -/
def swap (a : H e) : H e := ⟨a.y, a.x, a.z + e a.y a.x⟩

variable (skew : ∀ u v, e u v = -e v u)
include skew

theorem swap_involutive : Function.Involutive (swap (e := e)) := by
  intro a
  simp [swap, skew a.y a.x]

theorem swap_mul (a b : H e) : swap (a * b) = swap a * swap b := by
  change swap (product a b) = product (swap a) (swap b)
  simp [swap, product, skew a.x b.y]
  abel

/-- The commutator is the sum of the two cross pairings. -/
theorem commute_lifts (a b : H e) :
    a * b = central e (e a.x b.y + e a.y b.x) * (b * a) := by
  change product a b = product (central e _) (product b a)
  simp [central, product, skew b.x a.y, add_comm b.x a.x, add_comm b.y a.y]
  abel

/-- For two lifted cocycles take a,b,c to be the lifts at σ, the
σ-translate at τ, and the lift at στ. Use r,s,t for the second
cocycle. Multiplying the lifts in reverse order gives the polar term
with coefficient one. -/
theorem polar_lifts (a b c r s t : H e) (u v : Z)
    (ha : a * b = central e u * c) (hr : r * s = central e v * t) :
    (r * a) * (s * b) = central e (e a.x s.y + e a.y s.x + u + v) * (t * c) := by
  rw [mul_assoc, ← mul_assoc a s, commute_lifts skew a s, mul_assoc (central e _),
    mul_assoc s a, ha, ← mul_assoc r, ← central_commutes, mul_assoc,
    ← mul_assoc r, hr, mul_assoc (central e v), ← mul_assoc t,
    ← central_commutes u, mul_assoc, ← mul_assoc (central e v), ← central_mul,
    add_comm v u, ← mul_assoc, ← central_mul, ← add_assoc]

omit skew

variable {V' Z' : Type*} [AddCommGroup V'] [AddCommGroup Z']
  {e' : V' →+ V' →+ Z'} (f : V →+ V') (h : Z →+ Z')

/-- For a change from level 2d to d, f and h are doubling on torsion
points and on the additive form of the roots of unity, respectively. -/
def transition (a : H e) : H e' := ⟨f a.x, f a.y, h a.z⟩

variable (compat : ∀ x y, e' (f x) (f y) = h (e x y))
include compat

theorem transition_mul (a b : H e) :
    transition (e' := e') f h (a * b) = transition f h a * transition f h b := by
  change transition f h (product a b) = product _ _
  simp [product, transition, compat]

theorem transition_swap (a : H e) :
    transition (e' := e') f h (swap a) = swap (transition f h a) := by
  simp [transition, swap, compat]

/-- On lifted cocycles the defect passes through h. In the change of
level this gives the factor two on the obstruction. -/
theorem transition_defect (a b c : H e) (u : Z) (ha : a * b = central e u * c) :
    transition f h a * transition f h b = central e' (h u) * transition f h c := by
  rw [← transition_mul f h compat, ha, transition_mul f h compat]
  simp [transition, central]

end Extension

/-- The integral polarization of the second binomial coefficient. -/
theorem choose_two_add (i j : ℕ) :
    (i + j).choose 2 = i.choose 2 + j.choose 2 + i * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ _ 1, Nat.choose_succ_succ j 1,
      Nat.choose_one_right, Nat.choose_one_right, ih, Nat.mul_succ]
    ac_rfl

/-- The negative sign uses the differential b(i)+b(j)−b(i+j). -/
def binomial (d : ℕ) {m : ℕ} (a : ZMod m) : ZMod d := -(a.val.choose 2 : ZMod d)

/-- On a cyclic group of order m divisible by 2d the square of the
reduction character with values in Z/d is a coboundary. This includes
the case of even d. -/
theorem binomial_coboundary {m d : ℕ} [NeZero m] (h : 2 * d ∣ m) (a b : ZMod m) :
    let χ := ZMod.castHom ((dvd_mul_left d 2).trans h) (ZMod d)
    binomial d a + binomial d b - binomial d (a + b) = χ a * χ b := by
  have hm : (m : ZMod d) = 0 :=
    (ZMod.natCast_eq_zero_iff m d).mpr ((dvd_mul_left d 2).trans h)
  have hc : (m.choose 2 : ZMod d) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.choose_two_right]
    obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_assoc 2 d k, Nat.mul_assoc 2 (d * k), Nat.mul_div_cancel_left _ Nat.zero_lt_two]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have wrap : ((a + b).val.choose 2 : ZMod d) = ((a.val + b.val).choose 2 : ZMod d) := by
    rcases lt_or_ge (a.val + b.val) m with hs | hs
    · rw [ZMod.val_add_of_lt hs]
    · rw [ZMod.val_add_val_of_le hs, choose_two_add]
      simp only [Nat.cast_add, Nat.cast_mul, hm, hc, mul_zero, add_zero]
  simp only [binomial, wrap, choose_two_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_val,
    ZMod.castHom_apply]
  abel

#print axioms product_assoc
#print axioms central_mul
#print axioms central_commutes
#print axioms extension_maps
#print axioms central_iff
#print axioms swap_involutive
#print axioms swap_mul
#print axioms commute_lifts
#print axioms polar_lifts
#print axioms transition_mul
#print axioms transition_swap
#print axioms transition_defect
#print axioms choose_two_add
#print axioms binomial_coboundary

end HeegnerQuadratic
