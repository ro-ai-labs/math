import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # Counting mixed starting triples
Cubing identifies each orbit under multiplication by cubic roots of unity with
one element of the subgroup of cubes. The definitions count one starting orbit
even when the two orbits form the same unordered support in the opposite order.
-/

namespace TraceCriterion.MarkedScales

open scoped BigOperators
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A nonzero cubed abscissa, equivalently a rotation orbit. -/
abbrev CubeOrbit (F : Type*) [Field F] := ↥(powMonoidHom 3 : Fˣ →* Fˣ).range

/-- Count starting orbits at which the two ordinates have different square classes. -/
noncomputable def marked (b : F) (c : CubeOrbit F) : ℕ :=
  Nat.card {u : CubeOrbit F // ¬ (IsSquare (b + (u.val : F)) ↔
    IsSquare (b + ((c * u).val : F)))}

omit [DecidableEq F] in
/-- The size of the subgroup of cubed abscissae. -/
theorem orbit_card (h₃ : 3 ∣ Fintype.card F - 1) :
    Nat.card (CubeOrbit F) = (Fintype.card F - 1) / 3 := by
  rw [IsCyclic.card_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card,
    Nat.gcd_eq_right h₃]

/-- Counting sign changes of a two-colouring around a finite permutation gives an even number. -/
theorem even_changes {A : Type*} [Fintype A] (P : A → Prop) (e : Equiv.Perm A) :
    Even (Nat.card {a // ¬ (P a ↔ P (e a))}) := by
  classical
  let f (a : A) : ℕ := if P a then 1 else 0
  let both (a : A) : ℕ := if P a ∧ P (e a) then 1 else 0
  have h (a : A) : (if ¬ (P a ↔ P (e a)) then 1 else 0) + 2 * both a = f a + f (e a) := by
    by_cases h₁ : P a <;> by_cases h₂ : P (e a) <;> simp [h₁, h₂, f, both]
  have hs := Finset.sum_congr (s₁ := (univ : Finset A)) rfl (fun a _ => h a)
  rw [sum_add_distrib, ← mul_sum, sum_boole, sum_add_distrib, Equiv.sum_comp e f] at hs
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcount : (univ.filter (fun a => ¬ (P a ↔ P (e a)))).card +
      2 * (∑ a, both a) = (∑ a, f a) + (∑ a, f a) := hs
  refine ⟨(∑ a, f a) - (∑ a, both a), ?_⟩
  omega

theorem marked_even (b : F) (c : CubeOrbit F) : Even (marked b c) := by
  classical
  exact even_changes (fun u : CubeOrbit F => IsSquare (b + (u.val : F))) (Equiv.mulLeft c)

/-- Summing over all relative scales counts each ordered pair of opposite
rationality types once. The identity scale contributes zero. -/
theorem sum_marked (b : F) :
    ∑ c : CubeOrbit F, marked b c =
      2 * Nat.card {u : CubeOrbit F // IsSquare (b + (u.val : F))} *
          Nat.card {u : CubeOrbit F // ¬IsSquare (b + (u.val : F))} := by
  classical
  let P (u : CubeOrbit F) := IsSquare (b + (u.val : F))
  let cross (u v : CubeOrbit F) : ℕ := if ¬ (P u ↔ P v) then 1 else 0
  let U := (univ.filter P).card
  let V := (univ.filter (fun u => ¬ P u)).card
  have row (u : CubeOrbit F) : (∑ c, cross u (c*u)) = if P u then V else U := by
    rw [show (∑ c, cross u (c*u)) = ∑ v, cross u v from Equiv.sum_comp (Equiv.mulRight u) (cross u)]
    by_cases h : P u
    · simp only [cross, h, true_iff, ite_true]
      exact Finset.sum_boole (fun v => ¬ P v) univ
    · simp only [cross, h, false_iff, not_not, ite_false]
      exact Finset.sum_boole P univ
  have entry (u : CubeOrbit F) : (if P u then V else U) =
      (if P u then 1 else 0)*V+(if ¬P u then 1 else 0)*U := by
    by_cases h : P u <;> simp [h]
  have count (c : CubeOrbit F) : marked b c = ∑ u, cross u (c*u) := by
    rw [marked, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (Finset.sum_boole _ _).symm
  simp_rw [count]
  rw [sum_comm]
  simp_rw [row, entry]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_boole, sum_boole]
  change U*V+V*U=_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  change U*V+V*U=2*U*V
  ring

/-- At orders congruent to seven modulo twelve, no cubed scale has exactly half mixed. -/
theorem marked_ne_half (b : F) (c : CubeOrbit F) (hq : Fintype.card F % 12 = 7) :
    2 * marked b c ≠ Nat.card (CubeOrbit F) := by
  have h₃ : 3 ∣ Fintype.card F - 1 := by omega
  rw [orbit_card h₃]
  obtain ⟨k, hk⟩ := marked_even b c
  omega

/-- Number of rational ordinates above an affine abscissa or in the chart at infinity. -/
noncomputable def fiberSize (s : F) : ℤ := ({y : F | y ^ 2 = s}.toFinset.card : ℤ)

/-- Count the affine points of v²=(b+x³)(b+c x³) together with its ordinates at infinity.
In the chart u=1/x, w=v/x³ these ordinates satisfy w²=c. -/
noncomputable def sexticPoints (b c : F) : ℤ :=
  (∑ x : F, fiberSize ((b + x^3) * (b + c * x^3))) + fiberSize c

noncomputable def sexticTrace (b c : F) : ℤ := Fintype.card F + 1 - sexticPoints b c

theorem sum_zero_units (f : F → ℤ) :
    ∑ x, f x = f 0 + ∑ x : Fˣ, f (x : F) := by
  let : Fintype (WithZero Fˣ) := inferInstanceAs (Fintype (Option Fˣ))
  have h := (WithZero.withZeroUnitsEquiv (G := F)).toEquiv.sum_comp f
  change (∑ x : Option Fˣ, _) = _ at h
  rw [Fintype.sum_option] at h
  exact h.symm

theorem sum_cubes (h₃ : 3 ∣ Fintype.card F - 1) (f : CubeOrbit F → ℤ) :
    (∑ x : Fˣ, f ((powMonoidHom 3 : Fˣ →* Fˣ).rangeRestrict x)) =
      3 * ∑ u, f u := by
  classical
  let g := (powMonoidHom 3 : Fˣ →* Fˣ)
  have hc (u : CubeOrbit F) : Fintype.card {x : Fˣ // g.rangeRestrict x = u} = 3 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (g.rangeRestrict ⁻¹' ({u} : Set (CubeOrbit F))) = 3
    rw [Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective g.rangeRestrict_surjective u),
      MonoidHom.ker_rangeRestrict, IsCyclic.card_powMonoidHom_ker, Nat.card_units,
      Nat.card_eq_fintype_card, Nat.gcd_eq_right h₃]
  rw [← Fintype.sum_fiberwise' g.rangeRestrict f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp [hc u]

/-- The projective point count yields the marked mixed count, including the contribution at
infinity and removing the zero abscissa. -/
theorem six_mul_marked (b : F) (c : CubeOrbit F) (h₂ : ringChar F ≠ 2)
    (h₃ : 3 ∣ Fintype.card F - 1) (hb : b ≠ 0)
    (hn : ∀ u : CubeOrbit F, b + (u.val : F) ≠ 0) :
    6 * (marked b c : ℤ) = Fintype.card F + quadraticChar F (c.val : F) +
      sexticTrace b (c.val : F) := by
  classical
  let ch := quadraticChar F
  let prodChar (u : CubeOrbit F) := ch ((b + (u.val : F)) * (b + ((c*u).val : F)))
  let mixed (u : CubeOrbit F) := ¬ (IsSquare (b + (u.val : F)) ↔ IsSquare (b + ((c*u).val : F)))
  have sign (z : F) (hz : z ≠ 0) :
      ch z = if IsSquare z then 1 else -1 := by
    split_ifs with h
    · exact (quadraticChar_one_iff_isSquare hz).2 h
    · exact quadraticChar_neg_one_iff_not_isSquare.2 h
  have term (u : CubeOrbit F) : prodChar u = 1 - 2 * (if mixed u then 1 else 0 : ℤ) := by
    dsimp only [prodChar]
    rw [map_mul, sign _ (hn u), sign _ (hn (c*u))]
    by_cases h₁ : IsSquare (b + (u.val : F)) <;>
      by_cases h₂ : IsSquare (b + ((c*u).val : F)) <;> simp only [mixed, h₁, h₂, iff_true, iff_false, not_true, not_false_eq_true, ite_true, ite_false] <;> norm_num
  have hs : (∑ u, prodChar u) = (Nat.card (CubeOrbit F) : ℤ) - 2 * marked b c := by
    simp_rw [term]
    rw [sum_sub_distrib, ← mul_sum, sum_boole]
    simp [marked, mixed, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have aff (x : F) : fiberSize ((b + x^3) * (b + (c.val : F) * x^3)) =
      ch ((b + x^3) * (b + (c.val : F) * x^3)) + 1 := quadraticChar_card_sqrts h₂ _
  have inf : fiberSize (c.val : F) = ch (c.val : F) + 1 := quadraticChar_card_sqrts h₂ _
  have hzero : ch (b*b) = 1 := by
    simpa only [ch, sq] using quadraticChar_sq_one' hb
  have hu := sum_cubes h₃ prodChar
  change (∑ x : Fˣ, ch ((b + (x : F)^3) * (b + (c.val : F)*(x : F)^3))) = _ at hu
  rw [hs] at hu
  rw [sexticTrace, sexticPoints, inf]
  simp_rw [aff]
  rw [sum_add_distrib, sum_zero_units]
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero, hzero, hu, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
  rw [orbit_card h₃]
  have hpos := Fintype.card_pos (α := F)
  dsimp only [ch]
  omega

end TraceCriterion.MarkedScales
