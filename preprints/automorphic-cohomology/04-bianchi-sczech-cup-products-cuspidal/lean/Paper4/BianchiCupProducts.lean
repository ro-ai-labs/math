import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

import Paper3.UniversalSczech

/-!
# Paper 04 — Integral Sczech Cup Products and Cuspidal Cohomology of Bianchi Manifolds

Cross-paper Lean 4 module: imports `Paper3.UniversalSczech` from Paper 03.
-/

namespace Paper4.BianchiCupProducts

/-!
## Orbit-Averaged Sczech Homomorphisms, Direct Bar-Resolution `H²` Hecke Action,
Rotation-Dilation Boundary Dichotomy, Central-Involution Parity, Dwyer `UT₄` Massey Products,
and Non-Base-Change Elliptic-Curve Invariants

The original twelve supporting lemmas are listed below. The section on ordered cups
also checks the signed relator correction, the factor of two on cycles and the
compatibility of Hecke transfer with coboundaries.
1. `orbit_avg_right_cocycle_hom`: Any finite right-action orbit average `Φ_O(M) = ∑_{x ∈ O} W(M; x)`
   of a right `1`-cocycle `W(M N; x) = W(M; x) + W(N; x · M)` is an exact group homomorphism;
2. `orbit_avg_transfer_collapse`: Exact collapse of the group-theoretic transfer
   `∑_{r ∈ R} W(r M π_M(r)⁻¹; x) = ∑_{r ∈ R} W(M; x · r)` when `h_r` fixes `x`;
3. `hom_kills_order_two_center`: Any homomorphism `Φ : G → (ℤ, +)` vanishes on order-`2`
   elements `z` (`z * z = 1`), hence descends to `G / {1, z}`;
4. `aw_antisym_cup_skew_and_inv_zero`: Exact skew-symmetry, bilinearity, and inverse-vanishing
   `ω(x, x⁻¹) = 0` of the antisymmetrized Alexander-Whitney cup `2`-cocycle;
5. `aw_cup_free_cancellation_invariance`: Exact invariance of the relator cup evaluation under
   adjacent inverse-pair insertion/cancellation `(x, x⁻¹)` inside any word;
6. `bar_hecke_2cocycle_condition`: Exact bar-resolution `2`-cocycle closure for the Hecke transfer
   `(T_α c)(x, y) = ∑_j c(x_j, y_{j · x})` under right-coset cocycle action;
7. `rotation_dilation_boundary_obstruction`: Exact `2 × 2` determinant dichotomy showing why
   rational inert `p ∈ ℤ` preserves `∑ det(u_k, p v_k) = p ∑ det(u_k, v_k) = 0`, whereas non-real
   `a + b i` (`b ≠ 0`) adds the rotation shear `b ∑ (u_{k,1} v_{k,1} + u_{k,2} v_{k,2})`;
8. `central_involution_cup_parity`: Simultaneous negation preserves the alternating expression;
9. `dwyer_ut4_assoc_and_inv`: Exact associativity and exact unitriangular inverse `M · M⁻¹ = I₄`
   for Dwyer's `UT₄` triple Massey product representation;
10. `dwyer_ut4_center_conjugation_invariance`: Central `(0, 0, μ, 0, 0, 0) ∈ Z(UT₄)` commutes with
    every element of `UT₄`, certifying cyclic-shift invariance of relator Massey evaluations;
11. `e4_plus_i_discriminant_and_j_nonrational`: Exact certification of the non-base-change curve
    `E_{4+i}/ℚ(i): y² = x³ + (-1 + 2i)x² - x` (`c₄ = -64i`, `Δ = 16 - 64i = -16i(4 + i)`,
    `N(Δ) = 4352 = 2⁸ · 17`, `17 j = -65536 + 16384 i ∉ ℚ`);
12. `o7_nonbasechange_curves_discriminants`: Exact certification of both non-base-change curves over
    `ℚ(√-7)` at level `1 + 2τ₇` (`N = 11`): `E^{(1)}: y² + xy = x³ + (1 - τ₇)x² + x + 1`
    (`Δ = 84 - 316 τ₇`, `N(Δ) = 2¹⁴ · 11`) and `E^{(2)}: y² + τ₇ xy + τ₇ y = x³ - τ₇ x + (1 - τ₇)`
    (`Δ = 384 + 64 τ₇`, `N(Δ) = 2¹⁴ · 11`), both divisible by `1 + 2τ₇` and coprime to `3 - 2τ₇`.
-/
section BianchiCupProductsAndDirectHecke

/-- **Orbit-Averaged Right `1`-Cocycle Homomorphism Theorem (Paper 4 Theorem 2.1)**:
Let `G` be a monoid acting on the right on a finite set `O : Finset X` (so `x ↦ x · g` is a
bijection of `O` for every `g : G`), and let `W : G → X → A` satisfy the right `1`-cocycle law
`W (g * h) x = W g x + W h (act x g)` into an additive commutative monoid `A`. Then the orbit
average `Φ(g) := ∑ x ∈ O, W g x` is an exact homomorphism `Φ (g * h) = Φ g + Φ h`. -/
theorem orbit_avg_right_cocycle_hom {G X A : Type*} [Mul G] [AddCommMonoid A]
    (O : Finset X) (act : X → G → X) (W : G → X → A)
    (hcocycle : ∀ g h x, W (g * h) x = W g x + W h (act x g))
    (hbij : ∀ g : G, Set.BijOn (fun x => act x g) (↑O : Set X) (↑O : Set X))
    (g h : G) :
    (∑ x ∈ O, W (g * h) x) = (∑ x ∈ O, W g x) + (∑ x ∈ O, W h x) := by
  have h1 : (∑ x ∈ O, W (g * h) x) = (∑ x ∈ O, W g x) + (∑ x ∈ O, W h (act x g)) := by
    simp_rw [hcocycle, Finset.sum_add_distrib]
  rw [h1]
  congr 1
  exact Finset.sum_bij (fun x _ => act x g)
    (fun x hx => (hbij g).mapsTo hx)
    (fun x₁ hx₁ x₂ hx₂ hEq => (hbij g).injOn hx₁ hx₂ hEq)
    (fun y hy => by
      rcases (hbij g).surjOn hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩)
    (fun _ _ => rfl)

/-- **Exact Collapse of Group-Theoretic Transfer to Orbit Averaging (Paper 4 Proposition 2.2)**:
Let `W : G → X → A` be a right `1`-cocycle into an abelian group `A` (`W (a * b) x = W a x + W b (act x a)`,
`W 1 x = 0`, `act (act x a) b = act x (a * b)`). For a finite coset set `R : Finset G`, a permutation
`π : G → G` of `R`, and elements `h r := r * g * (π r)⁻¹` satisfying `act x (h r) = x` for every `r ∈ R`,
the transfer sum `∑ r ∈ R, W (r * g * (π r)⁻¹) x` collapses identically to the orbit sum
`∑ r ∈ R, W g (act x r)`. -/
theorem orbit_avg_transfer_collapse {G X A : Type*} [Group G] [AddCommGroup A]
    (R : Finset G) (act : X → G → X) (W : G → X → A)
    (hcocycle : ∀ a b x, W (a * b) x = W a x + W b (act x a))
    (hone : ∀ x, W 1 x = 0)
    (hact_mul : ∀ x a b, act (act x a) b = act x (a * b))
    (g : G) (π : G → G) (x : X)
    (hπ : Set.BijOn π (↑R : Set G) (↑R : Set G))
    (hfix : ∀ r ∈ R, act x (r * g * (π r)⁻¹) = x) :
    (∑ r ∈ R, W (r * g * (π r)⁻¹) x) = ∑ r ∈ R, W g (act x r) := by
  have hinv : ∀ a : G, W a⁻¹ (act x a) = -W a x := by
    intro a
    have h0 : W (a * a⁻¹) x = W a x + W a⁻¹ (act x a) := hcocycle a a⁻¹ x
    rw [mul_inv_cancel, hone] at h0
    exact eq_neg_of_add_eq_zero_right h0.symm
  have hterm : ∀ r ∈ R,
      W (r * g * (π r)⁻¹) x = W r x + W g (act x r) - W (π r) x := by
    intro r hr
    rw [hcocycle (r * g) (π r)⁻¹ x, hcocycle r g x]
    have harg : act x (r * g) = act x (π r) := by
      have hf := hfix r hr
      calc act x (r * g) = act x ((r * g * (π r)⁻¹) * π r) := by simp [mul_assoc]
        _ = act (act x (r * g * (π r)⁻¹)) (π r) := (hact_mul x _ _).symm
        _ = act x (π r) := by rw [hf]
    rw [harg, hinv (π r)]
    abel
  calc (∑ r ∈ R, W (r * g * (π r)⁻¹) x)
      = ∑ r ∈ R, (W r x + W g (act x r) - W (π r) x) := Finset.sum_congr rfl hterm
    _ = (∑ r ∈ R, W r x) + (∑ r ∈ R, W g (act x r)) - (∑ r ∈ R, W (π r) x) := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ r ∈ R, W g (act x r) := by
        have hperm : (∑ r ∈ R, W (π r) x) = ∑ r ∈ R, W r x :=
          Finset.sum_bij (fun r _ => π r)
            (fun r hr => hπ.mapsTo hr)
            (fun r₁ hr₁ r₂ hr₂ hEq => hπ.injOn hr₁ hr₂ hEq)
            (fun y hy => by rcases hπ.surjOn hy with ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩)
            (fun _ _ => rfl)
        rw [hperm]
        abel

/-- **Automatic Descent of `ℤ`-Valued Homomorphisms Modulo Central `{±I}`**:
If `Φ : G → ℤ` satisfies `Φ (a * b) = Φ a + Φ b` and `z * z = 1`, then `Φ z = 0` and
`Φ (z * g) = Φ g` for all `g : G`. -/
theorem hom_kills_order_two_center {G : Type*} [Monoid G] (Φ : G → ℤ)
    (hmul : ∀ a b, Φ (a * b) = Φ a + Φ b) (z : G) (hz : z * z = 1) :
    Φ z = 0 ∧ ∀ g : G, Φ (z * g) = Φ g := by
  have h1 : Φ 1 = 0 := by
    have h := hmul 1 1
    rw [one_mul] at h
    omega
  have hz0 : Φ z = 0 := by
    have h := hmul z z
    rw [hz, h1] at h
    omega
  exact ⟨hz0, fun g => by rw [hmul, hz0, zero_add]⟩

/-- **Antisymmetrized Alexander-Whitney Cup `2`-Cocycle Properties**:
For `ω(φ₁, φ₂)(x, y) := φ₁(x) * φ₂(y) - φ₂(x) * φ₁(y)` over any commutative ring `R`,
1. `ω(φ₂, φ₁)(x, y) = -ω(φ₁, φ₂)(x, y)` (skew-symmetry);
2. `ω(φ₁, φ₂)(x, y) = -ω(φ₁, φ₂)(y, x)` (argument antisymmetry);
3. For additive homomorphisms (`φ_i(x⁻¹) = -φ_i(x)`), `ω(φ₁, φ₂)(x, x⁻¹) = 0` and the bar
   `2`-cocycle identity `ω(y, z) - ω(x y, z) + ω(x, y z) - ω(x, y) = 0` holds identically. -/
theorem aw_antisym_cup_skew_and_inv_zero {R : Type*} [CommRing R]
    (a1 b1 c1 a2 b2 c2 : R) :
    let ω : R → R → R → R → R := fun u1 u2 v1 v2 => u1 * v2 - u2 * v1
    ω a2 a1 b2 b1 = -ω a1 a2 b1 b2 ∧
      ω b1 b2 a1 a2 = -ω a1 a2 b1 b2 ∧
      ω a1 a2 (-a1) (-a2) = 0 ∧
      ω b1 b2 c1 c2 - ω (a1 + b1) (a2 + b2) c1 c2 +
        ω a1 a2 (b1 + c1) (b2 + c2) - ω a1 a2 b1 b2 = 0 := by
  intro ω
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp only [ω]; ring)

/-- **Free-Cancellation Invariance of Relator Cup-Product Evaluation**:
Inserting an adjacent inverse pair `(g, g⁻¹)` with homomorphism values `(v₁, v₂)` and `(-v₁, -v₂)`
between prefix sums `(P₁, P₂)` and suffix sums `(S₁, S₂)` leaves the antisymmetrized Alexander-Whitney
relator sum `∑_{s < t} (φ₁(g_s) φ₂(g_t) - φ₂(g_s) φ₁(g_t))` identically unchanged. -/
theorem aw_cup_free_cancellation_invariance {R : Type*} [CommRing R]
    (P1 P2 S1 S2 v1 v2 : R) :
    (P1 * v2 - P2 * v1) +
      ((P1 + v1) * (-v2) - (P2 + v2) * (-v1)) +
      ((P1 + v1 - v1) * S2 - (P2 + v2 - v2) * S1) =
      P1 * S2 - P2 * S1 := by
  ring

/-! ## Ordered cups and signed relators over a commutative ring -/

section OrderedCups

variable {G R : Type*} [Group G] [CommRing R]

def orderedCup (φ ψ : G → R) (x y : G) : R := φ x * ψ y

def alternatingCup (φ ψ : G → R) (x y : G) : R :=
  orderedCup φ ψ x y - orderedCup ψ φ x y

def barCoboundary (b : G → R) (x y : G) : R := b y - b (x * y) + b x

/-- The ordered cup is a cocycle. The alternating difference equals twice that
cup plus the coboundary of the pointwise product, even in characteristic two. -/
theorem aw_ordered_cup_coboundary (φ ψ : G → R)
    (hφ : ∀ x y, φ (x * y) = φ x + φ y) (hψ : ∀ x y, ψ (x * y) = ψ x + ψ y) (x y : G) :
    (∀ z, orderedCup φ ψ y z - orderedCup φ ψ (x * y) z +
      orderedCup φ ψ x (y * z) - orderedCup φ ψ x y = 0) ∧
    alternatingCup φ ψ x y =
      2 * orderedCup φ ψ x y + barCoboundary (fun g => φ g * ψ g) x y := by
  constructor
  · intro z
    simp only [orderedCup, hφ, hψ]
    ring
  · simp only [alternatingCup, orderedCup, barCoboundary, hφ, hψ]
    ring

/-- In a signed word the Boolean flag is true for an inverse letter. -/
def signedLetter (x : G × Bool) : G := if x.2 then x.1⁻¹ else x.1

def signedSum (b : G → R) (w : List (G × Bool)) : R :=
  (w.map (fun x => if x.2 then -b x.1 else b x.1)).sum

/-- Pair a normalized cochain with the bar chain starting at prefix `p`.
Subtracting `[g | g⁻¹]` for inverse letters corrects the signed boundary. -/
def barEvaluation (c : G → G → R) (p : G) : List (G × Bool) → R
  | [] => 0
  | x :: w => c p (signedLetter x) - (if x.2 then c x.1 x.1⁻¹ else 0) +
      barEvaluation c (p * signedLetter x) w

private theorem character_inv (f : G → R) (hf : ∀ x y, f (x * y) = f x + f y) (g : G) :
    f g⁻¹ = -f g := by
  have h1 : f 1 = 0 := add_eq_left.mp (by simpa only [one_mul] using (hf 1 1).symm)
  exact eq_neg_of_add_eq_zero_right (by rw [← hf, mul_inv_cancel, h1])

/-- The inverse correction for the ordered cup contributes `+φ(g)ψ(g)`. -/
theorem aw_ordered_inverse_correction (φ ψ : G → R)
    (hψ : ∀ x y, ψ (x * y) = ψ x + ψ y) (p g : G) (w : List (G × Bool)) :
    barEvaluation (orderedCup φ ψ) p ((g, true) :: w) =
      φ p * ψ g⁻¹ + φ g * ψ g + barEvaluation (orderedCup φ ψ) (p * g⁻¹) w := by
  simp [barEvaluation, signedLetter, orderedCup, character_inv ψ hψ]

/-- Either orientation of an adjacent inverse pair cancels in the corrected
ordered sum, without any division by two. -/
theorem aw_ordered_free_cancellation (φ ψ : G → R)
    (hφ : ∀ x y, φ (x * y) = φ x + φ y) (hψ : ∀ x y, ψ (x * y) = ψ x + ψ y)
    (p g : G) (w : List (G × Bool)) (e : Bool) :
    barEvaluation (orderedCup φ ψ) p ((g, e) :: (g, !e) :: w) =
      barEvaluation (orderedCup φ ψ) p w := by
  cases e <;> simp [barEvaluation, signedLetter, orderedCup, hφ,
    character_inv φ hφ, character_inv ψ hψ] <;> ring

/-- A cochain difference of the form `c - a d = δb` telescopes along every
signed word, leaving the signed edge sum and two endpoint terms. -/
theorem bar_word_coboundary (c d : G → G → R) (a : R) (b : G → R) (hb : b 1 = 0)
    (hcd : ∀ x y, c x y = a * d x y + barCoboundary b x y)
    (p : G) (w : List (G × Bool)) :
    barEvaluation c p w =
      a * barEvaluation d p w + signedSum b w + b p - b (p * (w.map signedLetter).prod) := by
  induction w generalizing p with
  | nil => simp [barEvaluation, signedSum]
  | cons x w ih =>
    obtain ⟨g, neg⟩ := x
    cases neg <;>
      simp [barEvaluation, ih, hcd, signedSum, signedLetter, barCoboundary, hb, mul_assoc] <;> ring

/-- On a cycle of relators, pairing the alternating difference is exactly twice
pairing the ordered cup. The boundary condition says every signed edge sum vanishes. -/
theorem aw_cycle_pairing {ι : Type*} [Fintype ι] (w : ι → List (G × Bool)) (n : ι → R)
    (hrel : ∀ i, ((w i).map signedLetter).prod = 1)
    (hcycle : ∀ b : G → R, (∑ i, n i * signedSum b (w i)) = 0)
    (φ ψ : G → R) (hφ : ∀ x y, φ (x * y) = φ x + φ y) (hψ : ∀ x y, ψ (x * y) = ψ x + ψ y) :
    (∑ i, n i * barEvaluation (alternatingCup φ ψ) 1 (w i)) =
      2 * ∑ i, n i * barEvaluation (orderedCup φ ψ) 1 (w i) := by
  have h1 : φ 1 = 0 := add_eq_left.mp (by simpa only [one_mul] using (hφ 1 1).symm)
  let b := fun g => φ g * ψ g
  have hb : b 1 = 0 := by simp [b, h1]
  have hw := bar_word_coboundary (alternatingCup φ ψ) (orderedCup φ ψ) 2 b hb
    (fun x y => (aw_ordered_cup_coboundary φ ψ hφ hψ x y).2)
  simp only [hw, hrel, one_mul, hb, add_zero, sub_zero, mul_add, Finset.sum_add_distrib, hcycle]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The same finite coset action used for Hecke cocycles takes coboundaries
to coboundaries, so the transfer preserves the cohomology class relation. -/
theorem bar_hecke_coboundary {H J : Type*} [Group H]
    (s : Finset J) (step : J → G → J) (fac : J → G → H) (b : H → R)
    (hfac : ∀ j x y, fac j (x * y) = fac j x * fac (step j x) y)
    (hbij : ∀ x, Set.BijOn (fun j => step j x) (↑s : Set J) (↑s : Set J)) (x y : G) :
    (∑ j ∈ s, barCoboundary b (fac j x) (fac (step j x) y)) =
      barCoboundary (fun z => ∑ j ∈ s, b (fac j z)) x y := by
  have hsum : (∑ j ∈ s, b (fac (step j x) y)) = ∑ j ∈ s, b (fac j y) :=
    Finset.sum_bij (fun j _ => step j x) (fun _ hj => (hbij x).mapsTo hj)
      (fun _ hi _ hj h => (hbij x).injOn hi hj h)
      (fun k hk => by obtain ⟨j, hj, rfl⟩ := (hbij x).surjOn hk; exact ⟨j, hj, rfl⟩)
      (fun _ _ => rfl)
  simp only [barCoboundary, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, hfac]

end OrderedCups

/-- **Bar-Resolution `2`-Cocycle Closure of the Direct Hecke Transfer `T_α` (Paper 4 Theorem 5.1)**:
Given a right coset action `step : J → G → J` (`step (step j x) y = step j (x * y)`) and cocycle
factor `fac : J → G → H` (`fac j (x * y) = fac j x * fac (step j x) y`), if `c : H → H → A` is
a `2`-cocycle (`c y z - c (x * y) z + c x (y * z) - c x y = 0`), then the Hecke transfer
`(T_α c)(x, y) := ∑ j ∈ s, c (fac j x) (fac (step j x) y)` satisfies the exact `2`-cocycle identity
`(T_α c)(y, z) - (T_α c)(x * y, z) + (T_α c)(x, y * z) - (T_α c)(x, y) = 0`. -/
theorem bar_hecke_2cocycle_condition {G H J A : Type*} [Mul G] [Mul H] [AddCommGroup A]
    (s : Finset J) (step : J → G → J) (fac : J → G → H) (c : H → H → A)
    (hstep : ∀ j x y, step (step j x) y = step j (x * y))
    (hfac : ∀ j x y, fac j (x * y) = fac j x * fac (step j x) y)
    (hc : ∀ u v w : H, c v w - c (u * v) w + c u (v * w) - c u v = 0)
    (hbij : ∀ x : G, Set.BijOn (fun j => step j x) (↑s : Set J) (↑s : Set J))
    (x y z : G) :
    (∑ j ∈ s, c (fac j y) (fac (step j y) z)) -
      (∑ j ∈ s, c (fac j (x * y)) (fac (step j (x * y)) z)) +
      (∑ j ∈ s, c (fac j x) (fac (step j x) (y * z))) -
      (∑ j ∈ s, c (fac j x) (fac (step j x) y)) = 0 := by
  have hshift :
      (∑ j ∈ s, c (fac j y) (fac (step j y) z)) =
        ∑ j ∈ s, c (fac (step j x) y) (fac (step (step j x) y) z) := by
    symm
    exact Finset.sum_bij (fun j _ => step j x)
      (fun j hj => (hbij x).mapsTo hj)
      (fun j₁ hj₁ j₂ hj₂ hEq => (hbij x).injOn hj₁ hj₂ hEq)
      (fun k hk => by rcases (hbij x).surjOn hk with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩)
      (fun _ _ => rfl)
  rw [hshift]
  have hcomb :
      (∑ j ∈ s, c (fac (step j x) y) (fac (step (step j x) y) z)) -
        (∑ j ∈ s, c (fac j (x * y)) (fac (step j (x * y)) z)) +
        (∑ j ∈ s, c (fac j x) (fac (step j x) (y * z))) -
        (∑ j ∈ s, c (fac j x) (fac (step j x) y)) =
        ∑ j ∈ s,
          (c (fac (step j x) y) (fac (step (step j x) y) z) -
            c (fac j (x * y)) (fac (step j (x * y)) z) +
            c (fac j x) (fac (step j x) (y * z)) -
            c (fac j x) (fac (step j x) y)) := by
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcomb]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [← hstep j x y, hfac j x y, hfac (step j x) y z]
  exact hc (fac j x) (fac (step j x) y) (fac (step (step j x) y) z)

/-- **Rotation-Dilation Boundary Rank Dichotomy Identity (Paper 4 Theorem 3.1 Core)**:
On a cusp torus `H₁(T_k) ≅ ℤ²` with lattice action `M(a, b) = [[a, -b], [b, a]]` (representing
multiplication by `a + b i` on `ℤ[i]`, and analogously `[[a, -2b], [b, a + b]]` on `𝒪_{-7}` or
`[[a, -b], [b, a - b]]` on `ℤ[ω]`):
1. For `b = 0` (rational inert level `p = a ∈ ℤ`), `det(u, M(a, 0) v) = a * det(u, v)`, so any
   zero-sum base family `∑_{k} det(u_k, v_k) = 0` forces `∑_{k} det(u_k, M(a, 0) v_k) = 0`;
2. For general `(a, b)`, `det(u, M(a, b) v) = a * det(u, v) + b * (u₁ v₁ + u₂ v₂)`, isolating
   the rotation shear `b * ⟨u, v⟩` that breaks the boundary sum obstruction whenever `b ≠ 0`. -/
theorem rotation_dilation_boundary_obstruction {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (u1 u2 v1 v2 : ι → R) (a b : R)
    (hsum0 : (∑ k ∈ s, (u1 k * v2 k - u2 k * v1 k)) = 0) :
    (∀ k, u1 k * (b * v1 k + a * v2 k) - u2 k * (a * v1 k - b * v2 k) =
      a * (u1 k * v2 k - u2 k * v1 k) + b * (u1 k * v1 k + u2 k * v2 k)) ∧
    (∑ k ∈ s, (u1 k * (b * v1 k + a * v2 k) - u2 k * (a * v1 k - b * v2 k))) =
      b * ∑ k ∈ s, (u1 k * v1 k + u2 k * v2 k) := by
  have hpt : ∀ k, u1 k * (b * v1 k + a * v2 k) - u2 k * (a * v1 k - b * v2 k) =
      a * (u1 k * v2 k - u2 k * v1 k) + b * (u1 k * v1 k + u2 k * v2 k) := fun k => by ring
  refine ⟨hpt, ?_⟩
  calc (∑ k ∈ s, (u1 k * (b * v1 k + a * v2 k) - u2 k * (a * v1 k - b * v2 k)))
      = ∑ k ∈ s, (a * (u1 k * v2 k - u2 k * v1 k) + b * (u1 k * v1 k + u2 k * v2 k)) :=
        Finset.sum_congr rfl (fun k _ => hpt k)
    _ = (∑ k ∈ s, a * (u1 k * v2 k - u2 k * v1 k)) + (∑ k ∈ s, b * (u1 k * v1 k + u2 k * v2 k)) :=
        Finset.sum_add_distrib
    _ = a * (∑ k ∈ s, (u1 k * v2 k - u2 k * v1 k)) + b * (∑ k ∈ s, (u1 k * v1 k + u2 k * v2 k)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = b * ∑ k ∈ s, (u1 k * v1 k + u2 k * v2 k) := by rw [hsum0, mul_zero, zero_add]

/-- **Central-Involution `L* = +1` Parity Selection Identity (Paper 4 Theorem 3.3 Core)**:
If an involution `L` acts by `-1` on two `1`-cocycles (`φ₁(L x) = -φ₁(x)` and `φ₂(L x) = -φ₂(x)`),
then `L` acts by `+1` on their antisymmetrized Alexander-Whitney cup product `ω(φ₁, φ₂)`.
This is the sign identity used for the rational parity argument in the manuscript. -/
theorem central_involution_cup_parity {R : Type*} [CommRing R]
    (a1 a2 b1 b2 : R) :
    (-a1) * (-b2) - (-a2) * (-b1) = a1 * b2 - a2 * b1 := by
  ring

/-- **Dwyer `UT₄` Unitriangular Multiplication Associativity & Exact Inverse (Paper 4 Theorem 6.1)**:
Representing `M ∈ UT₄(R)` by its six strictly upper-triangular coordinates `(a01, a02, a03, a12, a13, a23)`,
`ut4mul` is strictly associative and `ut4inv` satisfies `ut4mul A (ut4inv A) = I₄` and
`ut4mul (ut4inv A) A = I₄` over every commutative ring `R`. -/
theorem dwyer_ut4_assoc_and_inv {R : Type*} [CommRing R]
    (A B C : R × R × R × R × R × R) :
    let ut4mul : (R × R × R × R × R × R) → (R × R × R × R × R × R) → (R × R × R × R × R × R) :=
      fun x y =>
        (x.1 + y.1,
         x.2.1 + x.1 * y.2.2.2.1 + y.2.1,
         x.2.2.1 + x.1 * y.2.2.2.2.1 + x.2.1 * y.2.2.2.2.2 + y.2.2.1,
         x.2.2.2.1 + y.2.2.2.1,
         x.2.2.2.2.1 + x.2.2.2.1 * y.2.2.2.2.2 + y.2.2.2.2.1,
         x.2.2.2.2.2 + y.2.2.2.2.2)
    let ut4inv : (R × R × R × R × R × R) → (R × R × R × R × R × R) :=
      fun x =>
        (-x.1,
         -x.2.1 + x.1 * x.2.2.2.1,
         -x.2.2.1 + x.1 * x.2.2.2.2.1 + x.2.1 * x.2.2.2.2.2 - x.1 * x.2.2.2.1 * x.2.2.2.2.2,
         -x.2.2.2.1,
         -x.2.2.2.2.1 + x.2.2.2.1 * x.2.2.2.2.2,
         -x.2.2.2.2.2)
    let I4 : R × R × R × R × R × R := (0, 0, 0, 0, 0, 0)
    ut4mul (ut4mul A B) C = ut4mul A (ut4mul B C) ∧
      ut4mul A (ut4inv A) = I4 ∧
      ut4mul (ut4inv A) A = I4 := by
  intro ut4mul ut4inv I4
  refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [ut4mul, ut4inv, I4]; ext <;> dsimp only <;> ring)

/-- **Dwyer `UT₄` Center Conjugation Invariance (Cyclic-Shift Invariance of Triple Massey Relator)**:
Any purely `(0, 3)`-supported element `Z(μ) = (0, 0, μ, 0, 0, 0) ∈ Z(UT₄(R))` commutes with every
`A ∈ UT₄(R)` (`ut4mul A (Z μ) = ut4mul (Z μ) A`), certifying cyclic-shift invariance of the
relator evaluation `μ(R)` for the Borromean Rings triple Massey product. -/
theorem dwyer_ut4_center_conjugation_invariance {R : Type*} [CommRing R]
    (A : R × R × R × R × R × R) (μ : R) :
    let ut4mul : (R × R × R × R × R × R) → (R × R × R × R × R × R) → (R × R × R × R × R × R) :=
      fun x y =>
        (x.1 + y.1,
         x.2.1 + x.1 * y.2.2.2.1 + y.2.1,
         x.2.2.1 + x.1 * y.2.2.2.2.1 + x.2.1 * y.2.2.2.2.2 + y.2.2.1,
         x.2.2.2.1 + y.2.2.2.1,
         x.2.2.2.2.1 + x.2.2.2.1 * y.2.2.2.2.2 + y.2.2.2.2.1,
         x.2.2.2.2.2 + y.2.2.2.2.2)
    let Zμ : R × R × R × R × R × R := (0, 0, μ, 0, 0, 0)
    ut4mul A Zμ = ut4mul Zμ A := by
  intro ut4mul Zμ
  dsimp only [ut4mul, Zμ]
  ext <;> dsimp only <;> ring

/-- **Exact Invariants of the Non-Base-Change Elliptic Curve `E_{4+i} / ℚ(i)` (Paper 4 Theorem 5.2)**:
For `E_{4+i}: y² = x³ + (-1 + 2i) x² - x` over any commutative ring `R` with `i² = -1`:
1. `c₄ = -64 i` and `Δ = 16 - 64 i = -16 i (4 + i)` (supported strictly on `1 + i` and `4 + i`,
   coprime to `4 - i`);
2. Gaussian norm `N(16 - 64 i) = 4352 = 2⁸ · 17`;
3. `17 * c₄³ = (-65536 + 16384 i) * Δ`, certifying `j(E_{4+i}) = (-65536 + 16384 i)/17 ∉ ℚ`. -/
theorem e4_plus_i_discriminant_and_j_nonrational {R : Type*} [CommRing R]
    {i : R} (hi : i ^ 2 = -1) :
    let a2 : R := -1 + 2 * i
    let a4 : R := -1
    let b2 : R := 4 * a2
    let b4 : R := 2 * a4
    let c4 : R := b2 ^ 2 - 24 * b4
    let Δ : R := 16 * a4 ^ 2 * (a2 ^ 2 - 4 * a4)
    c4 = -64 * i ∧
      Δ = 16 - 64 * i ∧
      Δ = -16 * i * (4 + i) ∧
      (16 : ℤ) ^ 2 + (-64 : ℤ) ^ 2 = 2 ^ 8 * 17 ∧
      17 * c4 ^ 3 = (-65536 + 16384 * i) * Δ := by
  intro a2 a4 b2 b4 c4 Δ
  refine ⟨?_, ?_, ?_, by norm_num, ?_⟩
  · dsimp only [c4, b2, b4, a2, a4]; linear_combination 64 * hi
  · dsimp only [Δ, a2, a4]; linear_combination 64 * hi
  · dsimp only [Δ, a2, a4]; linear_combination 80 * hi
  · have hc4 : c4 = -64 * i := by dsimp only [c4, b2, b4, a2, a4]; linear_combination 64 * hi
    have hΔ : Δ = 16 - 64 * i := by dsimp only [Δ, a2, a4]; linear_combination 64 * hi
    have hi3 : i ^ 3 = -i := by linear_combination i * hi
    rw [hc4, hΔ]
    ring_nf; simp only [hi3, hi]; ring

/-- **Exact Invariants of Both Non-Base-Change Elliptic Curves `E_{1+2τ₇}^{(1)}, E_{1+2τ₇}^{(2)} / ℚ(√-7)`**:
In any commutative ring `R` with `τ² = τ - 2` (`τ = τ₇ = (1 + √-7)/2`):
1. `E^{(1)}: y² + x y = x³ + (1 - τ) x² + x + 1` has `c₄ = -55 - 24 τ`, `Δ₁ = 84 - 316 τ = (1 + 2τ) * (-92 - 44 τ)`,
   and `N₇(84 - 316 τ) = 180224 = 2¹⁴ · 11`, with `84 + (-316) · 7 ≡ 6 ≠ 0 (mod 11)` (good reduction at `3 - 2τ₇`);
2. `E^{(2)}: y² + τ x y + τ y = x³ - τ x + (1 - τ)` has `c₄ = 50 + 21 τ`, `Δ₂ = 384 + 64 τ = (1 + 2τ) * (128 - 64 τ)`,
   and `N₇(384 + 64 τ) = 180224 = 2¹⁴ · 11`, with `384 + 64 · 7 ≡ 7 ≠ 0 (mod 11)` (good reduction at `3 - 2τ₇`). -/
theorem o7_nonbasechange_curves_discriminants {R : Type*} [CommRing R]
    {τ : R} (hτ : τ ^ 2 = τ - 2) :
    let disc (a1 a2 a3 a4 a6 : R) : R :=
      let b2 := a1 ^ 2 + 4 * a2;
      let b4 := 2 * a4 + a1 * a3;
      let b6 := a3 ^ 2 + 4 * a6;
      let b8 := a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2;
      -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
    let c4f (a1 a2 a3 a4 : R) : R :=
      (a1 ^ 2 + 4 * a2) ^ 2 - 24 * (2 * a4 + a1 * a3)
    c4f 1 (1 - τ) 0 1 = -55 - 24 * τ ∧
      disc 1 (1 - τ) 0 1 1 = 84 - 316 * τ ∧
      (1 + 2 * τ) * (-92 - 44 * τ) = 84 - 316 * τ ∧
      ((84 : ℤ) ^ 2 + 84 * (-316) + 2 * (-316) ^ 2 = 2 ^ 14 * 11 ∧ (84 + (-316) * 7 : ℤ) % 11 ≠ 0) ∧
      c4f τ 0 τ (-τ) = 50 + 21 * τ ∧
      disc τ 0 τ (-τ) (1 - τ) = 384 + 64 * τ ∧
      (1 + 2 * τ) * (128 - 64 * τ) = 384 + 64 * τ ∧
      ((384 : ℤ) ^ 2 + 384 * 64 + 2 * 64 ^ 2 = 2 ^ 14 * 11 ∧ (384 + 64 * 7 : ℤ) % 11 ≠ 0) := by
  intro disc c4f
  have hτ3 : τ ^ 3 = -τ - 2 := by linear_combination (τ + 1) * hτ
  have hτ4 : τ ^ 4 = -3 * τ + 2 := by linear_combination (τ ^ 2 + τ - 1) * hτ
  have hτ5 : τ ^ 5 = -τ + 6 := by linear_combination (τ ^ 3 + τ ^ 2 - τ - 3) * hτ
  have hτ6 : τ ^ 6 = 5 * τ + 2 := by linear_combination (τ ^ 4 + τ ^ 3 - τ ^ 2 - 3 * τ - 1) * hτ
  refine ⟨?_, ?_, ?_, by norm_num, ?_, ?_, ?_, by norm_num⟩
  · dsimp only [c4f]; linear_combination 16 * hτ
  · dsimp only [disc]; ring_nf; simp only [hτ3, hτ]; ring
  · linear_combination -88 * hτ
  · dsimp only [c4f]; ring_nf; simp only [hτ4, hτ]; ring
  · dsimp only [disc]; ring_nf; simp only [hτ6, hτ5, hτ4, hτ3, hτ]; ring
  · linear_combination -128 * hτ

end BianchiCupProductsAndDirectHecke

end Paper4.BianchiCupProducts
