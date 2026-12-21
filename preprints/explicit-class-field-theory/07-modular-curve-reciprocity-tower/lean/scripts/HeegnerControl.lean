import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Control by fixed vectors in characteristic p

Let a finite p-group act on a finite-dimensional vector space over the
prime field. A linear map separating fixed vectors separates the whole
space once we take all translates. In particular an independent regular
orbit spans the space if its span contains every fixed vector.

In Paper 07 the independent family comes from HeegnerOrbit.lean.
The arithmetic identification of the fixed vectors is a separate input.
-/

namespace HeegnerControl

variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G]
  [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]

/-- A stable kernel is zero if it contains no nonzero fixed vector. -/
theorem injective_of_fixed (hG : IsPGroup p G) (A : G →* Module.End (ZMod p) V)
    {U : Type*} [AddCommGroup U] [Module (ZMod p) U] (Y : V →ₗ[ZMod p] U)
    (stable : ∀ (g : G) (x : V), Y x = 0 → Y (A g x) = 0)
    (detect : ∀ x : V, (∀ g : G, A g x = x) → Y x = 0 → x = 0) :
    Function.Injective Y := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  by_contra hne
  let K := Y.ker
  let _ : Nontrivial K := ⟨⟨⟨x, hx⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  let _ : MulAction G K :=
    { smul := fun g v => ⟨A g v.val, stable g v.val v.property⟩
      one_smul := by
        intro v
        apply Subtype.ext
        change A 1 v.val = v.val
        rw [map_one, one_apply_eq_self]
      mul_smul := by
        intro g h v
        apply Subtype.ext
        change A (g * h) v.val = A g (A h v.val)
        rw [map_mul, mul_apply_eq_comp] }
  let _ : Finite K := Module.finite_of_finite (ZMod p)
  have hd : p ∣ Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := K)).ne'
  have hz : (0 : K) ∈ MulAction.fixedPoints G K := by
    intro g
    exact Subtype.ext (map_zero (A g))
  obtain ⟨b, hb, hne'⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hd hz
  have fixed : ∀ g : G, A g b.val = b.val := fun g => congrArg Subtype.val (hb g)
  exact hne' (Subtype.ext (detect b.val fixed b.property).symm)

variable [Fintype G]

/-- Project to any subspace containing all invariants, then take all
translates of that projection. The resulting injection bounds the rank. -/
theorem finrank_bound (hG : IsPGroup p G) (A : G →* Module.End (ZMod p) V)
    (W : Submodule (ZMod p) V) (fixed : ∀ v : V, (∀ g : G, A g v = v) → v ∈ W) :
    Module.finrank (ZMod p) V ≤ Fintype.card G * Module.finrank (ZMod p) W := by
  classical
  obtain ⟨L, hL⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let Y : V →ₗ[ZMod p] (G → W) := LinearMap.pi fun g => L.comp (A g)
  have inj : Function.Injective Y := by
    apply injective_of_fixed hG A Y
    · intro g x hx
      funext i
      change L (A i (A g x)) = 0
      rw [← mul_apply_eq_comp, ← map_mul]
      exact congrFun hx (i * g)
    · intro x hfix hx
      let v : W := ⟨x, fixed x hfix⟩
      have hv : L x = v := LinearMap.congr_fun hL v
      have hz : L (A 1 x) = 0 := congrFun hx 1
      rw [hfix, hv] at hz
      exact congrArg Subtype.val hz
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_pi_fintype] using h

omit [Module.Finite (ZMod p) V] in
/-- The coefficient of the identity on the regular orbit extends to the
ambient space. Its translates recover every coefficient. -/
theorem orbit_coordinates (A : G →* Module.End (ZMod p) V) (Q : G → V)
    (act : ∀ g i : G, A g (Q i) = Q (g * i)) (ind : LinearIndependent (ZMod p) Q) :
    ∃ L : V →ₗ[ZMod p] ZMod p,
      ∀ (c : G → ZMod p) (g : G), L (A g⁻¹ (∑ i, c i • Q i)) = c g := by
  classical
  let T := Fintype.linearCombination (ZMod p) Q
  have ht : T.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change ∑ i, x i • Q i = 0 at hx
    exact funext ((Fintype.linearIndependent_iff.mp ind) x hx)
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective ht
  let L : V →ₗ[ZMod p] ZMod p := (LinearMap.proj 1).comp R
  refine ⟨L, ?_⟩
  intro c g
  let d : G → ZMod p := fun i => c (g * i)
  have he : A g⁻¹ (∑ i, c i • Q i) = T d := by
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    simp [T, d, map_sum, act, Fintype.linearCombination_apply]
  rw [he]
  change R (T d) 1 = c g
  have hr : R (T d) = d := LinearMap.congr_fun hR d
  simp [hr, d]

/-- If every fixed vector belongs to the regular orbit span, that span
is the whole module. No splitting hypothesis on the inclusion is needed. -/
theorem regular_orbit_control (hG : IsPGroup p G) (A : G →* Module.End (ZMod p) V)
    (Q : G → V) (act : ∀ g i : G, A g (Q i) = Q (g * i))
    (ind : LinearIndependent (ZMod p) Q)
    (fixed : ∀ v : V, (∀ g : G, A g v = v) → v ∈ Submodule.span (ZMod p) (Set.range Q)) :
    Submodule.span (ZMod p) (Set.range Q) = ⊤ := by
  classical
  obtain ⟨L, hL⟩ := orbit_coordinates A Q act ind
  let Y : V →ₗ[ZMod p] (G → ZMod p) := LinearMap.pi fun g => L.comp (A g⁻¹)
  have hy : ∀ c : G → ZMod p, Y (∑ i, c i • Q i) = c := fun c => funext (hL c)
  have inj : Function.Injective Y := by
    apply injective_of_fixed hG A Y
    · intro g x hx
      funext i
      change L (A i⁻¹ (A g x)) = 0
      rw [← mul_apply_eq_comp, ← map_mul]
      have h : L (A (g⁻¹ * i)⁻¹ x) = 0 := congrFun hx (g⁻¹ * i)
      simpa using h
    · intro x hfix hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp (fixed x hfix)
      have hz : c = 0 := (hy c).symm.trans (hc.symm ▸ hx)
      simpa [hz] using hc.symm
  apply top_unique
  intro x _
  refine (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mpr ⟨Y x, ?_⟩
  exact inj (hy (Y x))

/-- The orbit therefore gives the exact dimension of the ambient space. -/
theorem finrank_of_regular_orbit (hG : IsPGroup p G) (A : G →* Module.End (ZMod p) V)
    (Q : G → V) (act : ∀ g i : G, A g (Q i) = Q (g * i))
    (ind : LinearIndependent (ZMod p) Q)
    (fixed : ∀ v : V, (∀ g : G, A g v = v) → v ∈ Submodule.span (ZMod p) (Set.range Q)) :
    Module.finrank (ZMod p) V = Fintype.card G :=
  Module.finrank_eq_card_basis
    (Module.Basis.mk ind (regular_orbit_control hG A Q act ind fixed).ge)

#print axioms injective_of_fixed
#print axioms finrank_bound
#print axioms orbit_coordinates
#print axioms regular_orbit_control
#print axioms finrank_of_regular_orbit

end HeegnerControl
