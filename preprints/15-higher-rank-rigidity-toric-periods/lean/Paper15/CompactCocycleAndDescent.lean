import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Paper 15: Generalized Central-Scalar Cocycle Rigidity and S-Arithmetic Descent

Formalizes the group-cohomological and algebraic core of Theorem 1
(higher-rank congruence rigidity for arbitrary nontrivial central scalars `ζ ≠ 1`,
finite-group averaging vanishing, and `S`-arithmetic descent across invariant projections).
-/

namespace Paper15

/-- Left group action axioms on an additive commutative group `M`. -/
structure LeftActionProps (G M : Type*) [Group G] [AddCommGroup M] (act : G → M → M) : Prop where
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  act_add : ∀ g x y, act g (x + y) = act g x + act g y

/-- A 1-cocycle `f : G → M` with respect to `act`. -/
def IsOneCocycle {G M : Type*} [Group G] [AddCommGroup M] (act : G → M → M) (f : G → M) : Prop :=
  ∀ g h, f (g * h) = f g + act g (f h)

/-- A 1-coboundary `f(g) = act g b - b`. -/
def IsCoboundary {G M : Type*} [Group G] [AddCommGroup M] (act : G → M → M) (f : G → M) : Prop :=
  ∃ b : M, ∀ g, f g = act g b - b

theorem act_zero {G M : Type*} [Group G] [AddCommGroup M] {act : G → M → M}
    (hact : LeftActionProps G M act) (g : G) : act g 0 = 0 := by
  have h := hact.act_add g 0 0
  rw [add_zero] at h
  have h0 : act g 0 + act g 0 = 0 + act g 0 := by rw [zero_add]; exact h.symm
  exact add_right_cancel h0

theorem act_neg {G M : Type*} [Group G] [AddCommGroup M] {act : G → M → M}
    (hact : LeftActionProps G M act) (g : G) (x : M) : act g (-x) = -act g x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hact.act_add, neg_add_cancel, act_zero hact]

theorem act_sub {G M : Type*} [Group G] [AddCommGroup M] {act : G → M → M}
    (hact : LeftActionProps G M act) (g : G) (x y : M) : act g (x - y) = act g x - act g y := by
  rw [sub_eq_add_neg, hact.act_add, act_neg hact, sub_eq_add_neg]

theorem cocycle_one {G M : Type*} [Group G] [AddCommGroup M] {act : G → M → M}
    (hact : LeftActionProps G M act) {f : G → M} (hf : IsOneCocycle act f) : f 1 = 0 := by
  have h := hf 1 1
  rw [one_mul, hact.act_one] at h
  have h0 : f 1 + f 1 = 0 + f 1 := by rw [zero_add]; exact h.symm
  exact add_right_cancel h0

theorem cocycle_inv {G M : Type*} [Group G] [AddCommGroup M] {act : G → M → M}
    (hact : LeftActionProps G M act) {f : G → M} (hf : IsOneCocycle act f) (g : G) :
    f g⁻¹ = -act g⁻¹ (f g) := by
  have h := hf g⁻¹ g
  rw [inv_mul_cancel, cocycle_one hact hf] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **Generalized Central Scalar Rigidity:** If a central element `c ∈ G` acts on an
    `E`-linear representation `M` as scalar multiplication by `ζ ≠ 1`, then EVERY
    1-cocycle `f : G → M` is a coboundary with primitive `b = (ζ - 1)⁻¹ • f c`. -/
theorem central_scalar_coboundary {G E M : Type*} [Group G] [Field E]
    [AddCommGroup M] [Module E M] {act : G → M → M}
    (hlin : ∀ (g : G) (a : E) (x : M), act g (a • x) = a • act g x)
    {f : G → M} (hf : IsOneCocycle act f)
    {c : G} (hcent : ∀ g : G, g * c = c * g)
    {ζ : E} (hζ : ζ ≠ 1) (hc : ∀ x : M, act c x = ζ • x) :
    ∀ g : G, f g = act g ((ζ - 1)⁻¹ • f c) - (ζ - 1)⁻¹ • f c := by
  intro g
  have h1 := hf g c
  have h2 := hf c g
  rw [hcent g] at h1
  have h3 : f g + act g (f c) = f c + ζ • f g := by
    rw [← h1, h2, hc]
  have h4 : (ζ - 1) • f g = act g (f c) - f c := by
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq (by
      calc ζ • f g - f g + f c = (f c + ζ • f g) - f g := by abel
      _ = (f g + act g (f c)) - f g := by rw [← h3]
      _ = act g (f c) := by abel)
  have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ
  calc f g = (ζ - 1)⁻¹ • ((ζ - 1) • f g) := by rw [inv_smul_smul₀ hne]
    _ = (ζ - 1)⁻¹ • (act g (f c) - f c) := by rw [h4]
    _ = (ζ - 1)⁻¹ • act g (f c) - (ζ - 1)⁻¹ • f c := smul_sub _ _ _
    _ = act g ((ζ - 1)⁻¹ • f c) - (ζ - 1)⁻¹ • f c := by rw [hlin]

/-- Uniqueness of the coboundary primitive whenever a central (or single) element acts as `ζ ≠ 1`. -/
theorem central_scalar_coboundary_unique {G E M : Type*} [Group G] [Field E]
    [AddCommGroup M] [Module E M] {act : G → M → M}
    {c : G} {ζ : E} (hζ : ζ ≠ 1) (hc : ∀ x : M, act c x = ζ • x)
    {b₁ b₂ : M} (h : ∀ g : G, act g b₁ - b₁ = act g b₂ - b₂) : b₁ = b₂ := by
  have hc' := h c
  rw [hc b₁, hc b₂] at hc'
  have hsub : (ζ - 1) • (b₁ - b₂) = 0 := by
    rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]
    exact sub_eq_zero.mpr hc'
  have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hne)

/-- **S-Arithmetic Descent for Arbitrary Nontrivial Scalar `ζ ≠ 1`:**
    If a 1-cocycle `f : G → M` vanishes on a subgroup `Δ`, and `π : M →ₗ[E] V` is an `E`-linear
    projection such that for `g ∈ G` there exists `γ ∈ Δ` with `g⁻¹ * γ * g ∈ Δ` and
    `π (act γ x) = ζ • π x` (`ζ ≠ 1`), then `π (f g) = 0`. -/
theorem s_arithmetic_descent_of_central_scalar {G E M V : Type*} [Group G] [Field E]
    [AddCommGroup M] [Module E M] [AddCommGroup V] [Module E V]
    {act : G → M → M} (hact : LeftActionProps G M act)
    {f : G → M} (hf : IsOneCocycle act f)
    (Δ : Set G) (hΔ : ∀ γ ∈ Δ, f γ = 0)
    (π : M →ₗ[E] V) {ζ : E} (hζ : ζ ≠ 1)
    (g : G) (hw : ∃ γ ∈ Δ, g⁻¹ * γ * g ∈ Δ ∧ ∀ x : M, π (act γ x) = ζ • π x) :
    π (f g) = 0 := by
  rcases hw with ⟨γ, hγΔ, hconjΔ, hπγ⟩
  have h1 : f (γ * g) = act γ (f g) := by
    rw [hf γ g, hΔ γ hγΔ, zero_add]
  have h2 : γ * g = g * (g⁻¹ * γ * g) := by group
  have h3 : f (γ * g) = f g := by
    rw [h2, hf g (g⁻¹ * γ * g), hΔ _ hconjΔ, act_zero hact, add_zero]
  have h4 : π (act γ (f g)) = π (f g) := by
    rw [← h1, h3]
  rw [hπγ (f g)] at h4
  have h5 : (ζ - 1) • π (f g) = 0 := by
    rw [sub_smul, one_smul]
    exact sub_eq_zero.mpr h4
  exact (smul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hζ)

/-- If a separating family of projections `{π_i}` all annihilate `f g`, then `f g = 0`. -/
theorem compatible_family_vanishes {ι M V : Type*} [Zero M] [Zero V]
    (π : ι → M → V) (hsep : ∀ x : M, (∀ i, π i x = 0) → x = 0)
    {x : M} (hx : ∀ i, π i x = 0) : x = 0 :=
  hsep x hx

/-- **Finite-Group Averaging Vanishing:** For any finite group `H` acting linearly on a
    vector space `M` over a field `E` with `(Fintype.card H : E) ≠ 0`, every 1-cocycle
    `f : H → M` is a coboundary (with explicit primitive `b = -(card H)⁻¹ • ∑ h, f h`). -/
theorem finite_group_cocycle_coboundary {H E M : Type*} [Group H] [Fintype H] [Field E]
    [AddCommGroup M] [Module E M] {act : H → M → M}
    (hact : LeftActionProps H M act) (hlin : ∀ (g : H) (a : E) (x : M), act g (a • x) = a • act g x)
    (hcard : (Fintype.card H : E) ≠ 0)
    {f : H → M} (hf : IsOneCocycle act f) :
    IsCoboundary act f := by
  classical
  let S : M := Finset.univ.sum f
  refine ⟨-((Fintype.card H : E)⁻¹ • S), ?_⟩
  intro g
  have hsum_act : act g S = Finset.univ.sum (fun h => act g (f h)) :=
    map_sum (AddMonoidHom.mk' (act g) (hact.act_add g)) f Finset.univ
  have hshift : Finset.univ.sum (fun h : H => f (g * h)) = S := by
    exact Equiv.sum_comp (Equiv.mulLeft g) f
  have hkey : S = (Fintype.card H : E) • f g + act g S := by
    calc S = Finset.univ.sum (fun h : H => f (g * h)) := hshift.symm
      _ = Finset.univ.sum (fun h : H => f g + act g (f h)) := by
            refine Finset.sum_congr rfl (fun h _ => hf g h)
      _ = Finset.univ.sum (fun _ : H => f g) + Finset.univ.sum (fun h : H => act g (f h)) :=
            Finset.sum_add_distrib
      _ = (Fintype.card H : E) • f g + act g S := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E, hsum_act]
  have hfg : (Fintype.card H : E) • f g = S - act g S := by
    exact eq_sub_of_add_eq hkey.symm
  calc f g = (Fintype.card H : E)⁻¹ • ((Fintype.card H : E) • f g) := by
        rw [inv_smul_smul₀ hcard]
    _ = (Fintype.card H : E)⁻¹ • (S - act g S) := by rw [hfg]
    _ = (Fintype.card H : E)⁻¹ • S - (Fintype.card H : E)⁻¹ • act g S := smul_sub _ _ _
    _ = -(act g ((Fintype.card H : E)⁻¹ • S)) + (Fintype.card H : E)⁻¹ • S := by
        rw [hlin]; abel
    _ = act g (-((Fintype.card H : E)⁻¹ • S)) - (-((Fintype.card H : E)⁻¹ • S)) := by
        rw [act_neg hact]; abel

/-- For a finite group `H` with `(card H : E) ≠ 0`, every additive homomorphism `H → M`
    into an `E`-vector space vanishes identically. -/
theorem finite_group_hom_zero {H E M : Type*} [Group H] [Fintype H] [Field E]
    [AddCommGroup M] [Module E M] (hcard : (Fintype.card H : E) ≠ 0)
    {φ : H → M} (hφ : ∀ g h, φ (g * h) = φ g + φ h) (g : H) : φ g = 0 := by
  have hact : LeftActionProps H M (fun _ x => x) :=
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rcases finite_group_cocycle_coboundary (act := fun (_ : H) (x : M) => x) hact
      (fun _ _ _ => rfl) hcard hφ with ⟨b, hb⟩
  simpa using hb g

end Paper15
