import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic
import Paper15.CompactCocycleAndDescent

/-!
# Paper 15: Finite-Support Rigid Divisors, Orbit Descent, and Invariant Vanishing

Formalizes the algebraic and orbit-descent core of Theorem 2
(vanishing of `H^1(Δ, Div_lf(Ω^{d-1}, E)(η))` and its `S`-arithmetic extension):
1. Restricting a divisor cocycle to a `G`-invariant subset `S` (the union of `G`-orbits
   meeting a compact affinoid `K_0`) preserves the 1-cocycle equation.
2. If every `G`-orbit on `X` is infinite, then for ANY unit-valued character `η : G → Eˣ`,
   the twisted `G`-invariants on finitely supported divisors `(X →₀ E)` are identically zero.
3. Consequently, finite-support primitives are unique, and any `S`-arithmetic cocycle
   vanishing on `Δ` vanishes identically on `G` whenever every `Δ ∩ g Δ g⁻¹`-orbit is infinite.
4. Any group containing a `ℤ`-subgroup acting freely on `X` (e.g. elementary translations
   `I + m E_{i0}` on the Drinfeld complement `Ω^{d-1}`) has only infinite orbits.
-/

namespace Paper15

section TwistedAction

variable {G X E : Type*} [Group G] [MulAction G X] [CommRing E]

/-- Left action of `G` on finitely supported `E`-valued divisors `(X →₀ E)` twisted by
    a group homomorphism `η : G →* Eˣ`:
    `(g ·_η d)(x) = η(g) * d(g⁻¹ • x)`. -/
noncomputable def twistedFinsuppAct (η : G →* Eˣ) (g : G) (d : X →₀ E) : X →₀ E :=
  ((η g : E) • d).comapDomain (fun x => g⁻¹ • x)
    (fun _ _ _ _ h => (MulAction.bijective g⁻¹).injective h)

@[simp]
theorem twistedFinsuppAct_apply (η : G →* Eˣ) (g : G) (d : X →₀ E) (x : X) :
    twistedFinsuppAct η g d x = (η g : E) * d (g⁻¹ • x) :=
  rfl

theorem twistedFinsuppAct_props (η : G →* Eˣ) :
    LeftActionProps G (X →₀ E) (twistedFinsuppAct η) where
  act_one d := by
    ext x
    simp
  act_mul g h d := by
    ext x
    simp [mul_assoc, mul_smul]
  act_add g d₁ d₂ := by
    ext x
    simp [mul_add]

/-- Support of a twisted translate is the translated support:
    `x ∈ (g ·_η d).support ↔ g⁻¹ • x ∈ d.support`. -/
theorem mem_support_twistedFinsuppAct (η : G →* Eˣ) (g : G) (d : X →₀ E) (x : X) :
    x ∈ (twistedFinsuppAct η g d).support ↔ g⁻¹ • x ∈ d.support := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, twistedFinsuppAct_apply]
  constructor
  · intro h h0
    exact h (by rw [h0, mul_zero])
  · intro h h0
    have hmul : ((η g)⁻¹ : Eˣ) * ((η g : E) * d (g⁻¹ • x)) = 0 := by rw [h0, mul_zero]
    rw [← mul_assoc] at hmul
    have hinv : ((η g)⁻¹ : Eˣ) * (η g : E) = 1 := by exact_mod_cast (η g).inv_mul
    rw [hinv, one_mul] at hmul
    exact h hmul

/-- **Zero Twisted Invariants on Infinite-Orbit Spaces:**
    If every `G`-orbit on `X` is infinite, then ANY finitely supported divisor `d : X →₀ E`
    fixed by `twistedFinsuppAct η` is identically zero (for EVERY character `η`, including `η = 1`!). -/
theorem finsupp_invariant_zero_of_infinite_orbits (η : G →* Eˣ)
    (hinf : ∀ x : X, (Set.range (fun g : G => g • x)).Infinite)
    {d : X →₀ E} (hinv : ∀ g : G, twistedFinsuppAct η g d = d) :
    d = 0 := by
  by_contra hd
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hd
  have hsub : Set.range (fun g : G => g • x) ⊆ (d.support : Set X) := by
    rintro _ ⟨g, rfl⟩
    have hmem : g • x ∈ (twistedFinsuppAct η g d).support := by
      rw [mem_support_twistedFinsuppAct]
      simpa using hx
    rw [hinv g] at hmem
    exact hmem
  exact (hinf x) ((d.support.finite_toSet).subset hsub)

/-- Uniqueness of finite-support coboundary primitives under infinite orbits. -/
theorem finsupp_coboundary_unique (η : G →* Eˣ)
    (hinf : ∀ x : X, (Set.range (fun g : G => g • x)).Infinite)
    {b₁ b₂ : X →₀ E}
    (h : ∀ g : G, twistedFinsuppAct η g b₁ - b₁ = twistedFinsuppAct η g b₂ - b₂) :
    b₁ = b₂ := by
  apply sub_eq_zero.mp
  apply finsupp_invariant_zero_of_infinite_orbits η hinf
  intro g
  have hact := twistedFinsuppAct_props (X := X) η
  rw [act_sub hact]
  have hg := h g
  calc twistedFinsuppAct η g b₁ - twistedFinsuppAct η g b₂
      = (twistedFinsuppAct η g b₁ - b₁) - (twistedFinsuppAct η g b₂ - b₂) + (b₁ - b₂) := by abel
    _ = 0 + (b₁ - b₂) := by rw [hg, sub_self]
    _ = b₁ - b₂ := zero_add _

/-- **S-Arithmetic Descent for Locally-Finite / Finite-Support Divisors:**
    If a twisted 1-cocycle `f : G → (X →₀ E)` vanishes on a subgroup `Δ ≤ G`, and for
    every `g ∈ G` the intersection `Δ ∩ g Δ g⁻¹` has only infinite orbits on `X`, then
    `f g = 0` for ALL `g ∈ G` (even for trivial character `η = 1`!). -/
theorem finsupp_s_arithmetic_descent (η : G →* Eˣ)
    {f : G → (X →₀ E)} (hf : IsOneCocycle (twistedFinsuppAct η) f)
    (Δ : Subgroup G) (hΔ : ∀ γ ∈ Δ, f γ = 0)
    (g : G)
    (hinf : ∀ x : X, (Set.range (fun γ : ↥(Δ ⊓ Δ.map (MulAut.conj g)) => (γ : G) • x)).Infinite) :
    f g = 0 := by
  let H : Subgroup G := Δ ⊓ Δ.map (MulAut.conj g)
  let _ : MulAction H X := MulAction.compHom X H.subtype
  let ηH : H →* Eˣ := η.comp H.subtype
  apply finsupp_invariant_zero_of_infinite_orbits (G := H) ηH hinf
  intro γ
  have hγΔ : (γ : G) ∈ Δ := γ.2.1
  have hconjΔ : g⁻¹ * (γ : G) * g ∈ Δ := by
    rcases γ.2.2 with ⟨δ, hδΔ, hδeq⟩
    have heq : g * δ * g⁻¹ = (γ : G) := hδeq
    have hinv : g⁻¹ * (γ : G) * g = δ := by
      rw [← heq]; group
    rw [hinv]
    exact hδΔ
  have h1 : f ((γ : G) * g) = twistedFinsuppAct η (γ : G) (f g) := by
    rw [hf (γ : G) g, hΔ (γ : G) hγΔ, zero_add]
  have h2 : (γ : G) * g = g * (g⁻¹ * (γ : G) * g) := by group
  have h3 : f ((γ : G) * g) = f g := by
    rw [h2, hf g (g⁻¹ * (γ : G) * g), hΔ _ hconjΔ, act_zero (twistedFinsuppAct_props η), add_zero]
  ext x
  change twistedFinsuppAct η (γ : G) (f g) x = f g x
  rw [← h1, h3]

/-- **Invariant-Subset / Orbit-Restriction Cocycle Lemma:**
    Restricting a twisted 1-cocycle on arbitrary functions `X → E` to a `G`-invariant
    subset `S ⊆ X` (e.g. the union of `G`-orbits meeting an affinoid `K_0`) preserves the
    1-cocycle equation. -/
noncomputable def restrictToInv {X E : Type*} [Zero E] (S : Set X) (d : X → E) : X → E :=
  fun x => by classical exact if x ∈ S then d x else 0

theorem restrictToInv_cocycle (η : G →* Eˣ)
    (S : Set X) (hS : ∀ (g : G) (x : X), x ∈ S ↔ g⁻¹ • x ∈ S)
    {f : G → (X → E)}
    (hf : ∀ g h x, f (g * h) x = f g x + (η g : E) * f h (g⁻¹ • x)) :
    ∀ g h x, restrictToInv S (f (g * h)) x =
      restrictToInv S (f g) x + (η g : E) * restrictToInv S (f h) (g⁻¹ • x) := by
  intro g h x
  classical
  simp only [restrictToInv]
  by_cases hx : x ∈ S
  · have hgx : g⁻¹ • x ∈ S := (hS g x).mp hx
    simp [hx, hgx, hf g h x]
  · have hgx : g⁻¹ • x ∉ S := fun hmem => hx ((hS g x).mpr hmem)
    simp [hx, hgx]

/-- **Elementary-Translation Infinite-Orbit Criterion:**
    If a group `G` contains an element `τ` whose powers `τ^m` (`m : ℤ`) act without
    fixed points on `x ∈ X` (i.e. `m ↦ τ^m • x` is injective), then the `G`-orbit of `x`
    is infinite. -/
theorem infinite_orbit_of_free_z_action (x : X) (τ : G)
    (hfree : Function.Injective (fun m : ℤ => (τ ^ m) • x)) :
    (Set.range (fun g : G => g • x)).Infinite := by
  have hsub : Set.range (fun m : ℤ => (τ ^ m) • x) ⊆ Set.range (fun g : G => g • x) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨τ ^ m, rfl⟩
  exact (Set.infinite_range_of_injective hfree).mono hsub

end TwistedAction

end Paper15
