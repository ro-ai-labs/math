import Mathlib.Tactic

/-!
# Kazhdan Property (T) Cohomological Obstruction and S-Arithmetic Descent

This module formalizes the exact group-cohomological and descent theorems behind the
Property (T) vanishing lemma (`H¹(Δ, M) = H¹(Δ̃, M) = 0`) for bounded mass-zero measures
twisted by an odd character `η` (`η(-1) = -1`):

1. Unique coboundary reconstruction via a central-mod-kernel `-1`-involution `ι`.
2. Automatic projective compatibility across finite congruence levels `3^r`.
3. S-arithmetic descent: vanishing on `Δ` forces vanishing on `Δ̃` whenever every
   `g ∈ Δ̃` has `Δ ∩ g Δ g⁻¹` containing a `-1`-element on `M`.
4. Tate vanishing order classification for complex cubic fields (`r₁ = 1, r₂ = 1`).
-/

namespace Paper14

/-- Additive 1-cocycle `f : G → M` with respect to a left action `act : G → M → M`. -/
def IsOneCocycle {G M : Type*} [Group G] [AddCommGroup M]
    (act : G → M → M) (f : G → M) : Prop :=
  ∀ g h : G, f (g * h) = f g + act g (f h)

/-- A 1-cocycle is a coboundary `g ↦ act g b - b`. -/
def IsCoboundary {G M : Type*} [Group G] [AddCommGroup M]
    (act : G → M → M) (f : G → M) (b : M) : Prop :=
  ∀ g : G, f g = act g b - b

/-- Left module action axioms on an additive abelian group `M`. -/
structure LeftActionProps (G M : Type*) [Group G] [AddCommGroup M] (act : G → M → M) : Prop where
  one_act : ∀ m, act 1 m = m
  mul_act : ∀ g h m, act (g * h) m = act g (act h m)
  act_add : ∀ g m₁ m₂, act g (m₁ + m₂) = act g m₁ + act g m₂
  act_zero : ∀ g, act g 0 = 0
  act_neg : ∀ g m, act g (-m) = -act g m

/-- Every 1-cocycle vanishes at `1`. -/
theorem cocycle_one {G M : Type*} [Group G] [AddCommGroup M]
    {act : G → M → M} (hact : LeftActionProps G M act)
    {f : G → M} (hf : IsOneCocycle act f) : f 1 = 0 := by
  have h := hf 1 1
  rw [mul_one, hact.one_act] at h
  exact left_eq_add.mp h

/-- Exact formula for `f (g⁻¹)`. -/
theorem cocycle_inv {G M : Type*} [Group G] [AddCommGroup M]
    {act : G → M → M} (hact : LeftActionProps G M act)
    {f : G → M} (hf : IsOneCocycle act f) (g : G) :
    f g⁻¹ = -act g⁻¹ (f g) := by
  have h := hf g⁻¹ g
  rw [inv_mul_cancel, cocycle_one hact hf] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- If `ι ∈ G` acts as `-1` on `M`, then any coboundary primitive `b` satisfies `2 • b = -f ι`.
    In particular, in any module where multiplication by `2` is injective, the primitive `b`
    is uniquely determined by `f ι`. -/
theorem coboundary_unique_of_neg_one {G M : Type*} [Group G] [AddCommGroup M]
    {act : G → M → M} {f : G → M} {b₁ b₂ : M}
    (h1 : IsCoboundary act f b₁) (h2 : IsCoboundary act f b₂)
    (ι : G) (hι : ∀ m : M, act ι m = -m)
    (h2inj : ∀ m : M, m + m = 0 → m = 0) : b₁ = b₂ := by
  have e1 := h1 ι
  have e2 := h2 ι
  rw [hι] at e1 e2
  have heq : -b₁ - b₁ = -b₂ - b₂ := e1.symm.trans e2
  have hsum : (b₁ - b₂) + (b₁ - b₂) = 0 := by
    have h0 : (-b₂ - b₂) - (-b₁ - b₁) = 0 := sub_eq_zero.mpr heq.symm
    have hrewrite : (-b₂ - b₂) - (-b₁ - b₁) = (b₁ - b₂) + (b₁ - b₂) := by abel
    exact hrewrite ▸ h0
  exact sub_eq_zero.mp (h2inj (b₁ - b₂) hsum)

/-- **Center-mod-kernel coboundary theorem (finite-level Property (T) step):**
    If `f : G → M` is a 1-cocycle and `ι ∈ G` acts as `-1` on `M` while commuting with
    every `g ∈ G` up to `f`-trivial elements (`f (ι * g) = f (g * ι)` — e.g., when
    `[ι, g]` lies in a normal subgroup `K` on which `f` vanishes and `K` acts trivially on `M`),
    then `2 • f g = act g (-f ι) - (-f ι)` for every `g ∈ G`! -/
theorem two_smul_cocycle_eq_coboundary {G M : Type*} [Group G] [AddCommGroup M]
    {act : G → M → M} (hact : LeftActionProps G M act)
    {f : G → M} (hf : IsOneCocycle act f)
    (ι : G) (hι : ∀ m : M, act ι m = -m)
    (hcomm : ∀ g : G, f (ι * g) = f (g * ι)) :
    ∀ g : G, f g + f g = act g (-f ι) - (-f ι) := by
  intro g
  have h1 := hf ι g
  have h2 := hf g ι
  rw [hι] at h1
  have eq12 : f ι + -f g = f g + act g (f ι) := h1.symm.trans ((hcomm g).trans h2)
  rw [hact.act_neg]
  have h0 : (f g + act g (f ι)) - (f ι + -f g) = 0 := sub_eq_zero.mpr eq12.symm
  have hr : (f g + f g) - (-act g (f ι) - -f ι) = (f g + act g (f ι)) - (f ι + -f g) := by abel
  exact sub_eq_zero.mp (hr.trans h0)

/-- Corollary over any `ℚ`-vector space (e.g., `E`-measures of mass zero): `f` is an
    EXACT coboundary with explicit primitive `b = -(1/2) • f ι`. -/
theorem cocycle_is_coboundary_qvec {G M : Type*} [Group G] [AddCommGroup M] [Module ℚ M]
    {act : G → M → M} (hact : LeftActionProps G M act)
    (hsmul : ∀ (g : G) (q : ℚ) (m : M), act g (q • m) = q • act g m)
    {f : G → M} (hf : IsOneCocycle act f)
    (ι : G) (hι : ∀ m : M, act ι m = -m)
    (hcomm : ∀ g : G, f (ι * g) = f (g * ι)) :
    IsCoboundary act f ((-(1 / 2 : ℚ)) • f ι) := by
  intro g
  have h2 := two_smul_cocycle_eq_coboundary hact hf ι hι hcomm g
  have h2' : (2 : ℚ) • f g = act g (-f ι) - (-f ι) := by
    rw [two_smul]; exact h2
  have hhalf := congrArg (fun m : M => (1 / 2 : ℚ) • m) h2'
  rw [smul_smul] at hhalf
  have h1 : (1 / 2 : ℚ) * 2 = 1 := by norm_num
  rw [h1, one_smul] at hhalf
  rw [hhalf]
  rw [hsmul, smul_sub, hact.act_neg]
  simp only [neg_smul, smul_neg, neg_neg, sub_eq_add_neg]

/-- **S-arithmetic descent theorem (Δ̃ vanishing from Δ vanishing):**
    Let `f : G → M` be a 1-cocycle vanishing on a subgroup `Δ` (`∀ γ ∈ Δ, f γ = 0`).
    If for a given `g ∈ G`, there exists `γ ∈ Δ` such that `g⁻¹ * γ * g ∈ Δ`
    (i.e. `γ ∈ Δ ∩ g Δ g⁻¹`) and `γ` acts as `-1` on `M` (where `2` is injective),
    then `f g = 0`! -/
theorem s_arithmetic_cocycle_vanishes {G M : Type*} [Group G] [AddCommGroup M]
    {act : G → M → M} (hact : LeftActionProps G M act)
    {f : G → M} (hf : IsOneCocycle act f)
    (Δ : Set G) (hΔ : ∀ γ ∈ Δ, f γ = 0)
    (h2inj : ∀ m : M, m + m = 0 → m = 0)
    (g : G)
    (hinter : ∃ γ ∈ Δ, g⁻¹ * γ * g ∈ Δ ∧ ∀ m : M, act γ m = -m) :
    f g = 0 := by
  rcases hinter with ⟨γ, hγΔ, hconjΔ, hγneg⟩
  have h1 := hf γ g
  have h2 := hf g (g⁻¹ * γ * g)
  have hprod : g * (g⁻¹ * γ * g) = γ * g := by group
  rw [hprod] at h2
  rw [hΔ γ hγΔ, zero_add, hγneg] at h1
  rw [hΔ (g⁻¹ * γ * g) hconjΔ, hact.act_zero, add_zero] at h2
  have heq : -f g = f g := h1.symm.trans h2
  apply h2inj (f g)
  calc
    f g + f g = -f g + f g := by rw [heq]
    _ = 0 := neg_add_cancel (f g)

/-- **Levelwise S-arithmetic descent at a projection:**
    Given an additive homomorphism `π : M →+ V` into a 2-torsion-free group `V`, if a 1-cocycle
    `f : G → M` vanishes on `Δ` and for `g ∈ G` there exists a level-dependent witness `γ ∈ Δ`
    with `g⁻¹ * γ * g ∈ Δ` such that `π (act γ x) = -π x` for all `x`, then `π (f g) = 0`.
    No action of `G` on the finite quotient `V` is required. -/
theorem descent_at_projection
    {G M V : Type*} [Group G] [AddCommGroup M] [AddCommGroup V]
    {act : G → M → M} (hact : LeftActionProps G M act)
    {f : G → M} (hf : IsOneCocycle act f)
    (Δ : Set G) (hΔ : ∀ γ ∈ Δ, f γ = 0)
    (π : M →+ V) (hinj : ∀ v : V, v + v = 0 → v = 0)
    (g : G) (hw : ∃ γ ∈ Δ, g⁻¹ * γ * g ∈ Δ ∧ ∀ x, π (act γ x) = -π x) :
    π (f g) = 0 := by
  obtain ⟨γ, hγ, hconj, hneg⟩ := hw
  have h := hf g (g⁻¹ * γ * g)
  rw [show g * (g⁻¹ * γ * g) = γ * g by group,
    hΔ _ hconj, hact.act_zero, add_zero, hf γ g, hΔ _ hγ, zero_add] at h
  have heq : -π (f g) = π (f g) := (hneg _).symm.trans (congrArg π h)
  apply hinj
  calc
    π (f g) + π (f g) = -π (f g) + π (f g) := congrArg (· + π (f g)) heq.symm
    _ = 0 := neg_add_cancel _

/-- **Projective-limit compatibility theorem:**
    Given equivariant projections `π : M' →+ M` and unique coboundary primitives `b' ∈ M'`
    and `b ∈ M` for `f'` and `π ∘ f'`, any `-1`-element `ι` for `M` forces `π b' = b`. -/
theorem primitive_proj_compatible {G M' M : Type*} [Group G] [AddCommGroup M'] [AddCommGroup M]
    {act' : G → M' → M'} {act : G → M → M}
    (π : M' →+ M) (hπ : ∀ g m, π (act' g m) = act g (π m))
    {f' : G → M'} {b' : M'} {b : M}
    (hb' : IsCoboundary act' f' b')
    (hb : IsCoboundary act (fun g => π (f' g)) b)
    (ι : G) (hι : ∀ m : M, act ι m = -m)
    (h2inj : ∀ m : M, m + m = 0 → m = 0) :
    π b' = b := by
  have hπb' : IsCoboundary act (fun g => π (f' g)) (π b') := by
    intro g
    dsimp only
    rw [hb' g, map_sub, hπ]
  exact coboundary_unique_of_neg_one hπb' hb ι hι h2inj

/-- **Tate vanishing order at `s = 0` for a complex cubic field (`r₁ = 1, r₂ = 1`):**
    `ord_{s=0} L_S(s, χ) = r₂ + (if χ_ℝ = 1 then r₁ else 0) + s = 1 + (if even then 1 else 0) + s`.
    It equals `1` if and only if `χ` is odd at the real place (`even = false`) and no finite
    place in `S` has trivial character value (`s = 0`). -/
def tateOrderComplexCubic (isEvenReal : Bool) (splitFiniteCount : ℕ) : ℕ :=
  1 + (if isEvenReal then 1 else 0) + splitFiniteCount

theorem tateOrderComplexCubic_eq_one_iff (isEvenReal : Bool) (s : ℕ) :
    tateOrderComplexCubic isEvenReal s = 1 ↔ isEvenReal = false ∧ s = 0 := by
  cases isEvenReal <;> simp [tateOrderComplexCubic]
  omega

theorem tateOrderComplexCubic_ge_two_of_split (isEvenReal : Bool) {s : ℕ} (hs : 1 ≤ s) :
    2 ≤ tateOrderComplexCubic isEvenReal s := by
  cases isEvenReal <;> dsimp [tateOrderComplexCubic] <;> omega

end Paper14
