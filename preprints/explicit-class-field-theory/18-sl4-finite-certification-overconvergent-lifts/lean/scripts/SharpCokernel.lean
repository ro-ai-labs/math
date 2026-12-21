import Lean
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.LinearMap.End

/-!
# The remaining elementary divisor (Paper 18, Theorem A2′)

The lattice argument works for any prime p. The analytic input gives injectivity
and pΛ ⊆ AΛ. The cellular input supplies a primitive v with A v = p w spanning
the reduced kernel. In the application p = 3 and B consists of integral
cocycles that are rational coboundaries. No topological assumption on B is used.
-/

namespace SharpCokernel

variable {Λ : Type*} [AddCommGroup Λ]

/-- Hypotheses on the integral endomorphism and a lift of the residual kernel line. -/
structure Data (p : ℕ) (A : Λ →+ Λ) (v w : Λ) : Prop where
  cancel : Function.Injective (fun x : Λ => p • x)
  injective : Function.Injective A
  covers : ∀ x : Λ, ∃ u, A u = p • x
  primitive : ∀ y : Λ, v ≠ p • y
  lift : A v = p • w
  line : ∀ u : Λ, (∃ x, A u = p • x) → ∃ (k : ℤ) (y : Λ), u = k • v + p • y

variable {p : ℕ} {A : Λ →+ Λ} {v w : Λ}

/-- Divide A u by p after writing u as a multiple of v modulo p. -/
theorem representatives (h : Data p A v w) (x : Λ) :
    ∃ (k : ℤ) (y : Λ), x = k • w + A y := by
  obtain ⟨u, hu⟩ := h.covers x
  obtain ⟨k, y, hy⟩ := h.line u ⟨x, hu⟩
  refine ⟨k, y, h.cancel ?_⟩
  change p • x = p • (k • w + A y)
  rw [← hu, hy, map_add, map_zsmul, map_nsmul, h.lift, smul_add, smul_comm k p w]

/-- The cokernel has order p, with explicit generator [w] = [A v / p]. -/
theorem cyclic_cokernel [Fact p.Prime] (h : Data p A v w) :
    Nat.card (Λ ⧸ A.range) = p ∧
      ∃ e : ZMod p ≃+ (Λ ⧸ A.range), e 1 = QuotientAddGroup.mk' A.range w := by
  let q := QuotientAddGroup.mk' A.range
  have zero_iff (x : Λ) : q x = 0 ↔ x ∈ A.range := QuotientAddGroup.eq_zero_iff x
  have generates : ∀ z, z ∈ AddSubgroup.zmultiples (q w) := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective A.range z
    obtain ⟨k, y, rfl⟩ := representatives h x
    have hz : q (A y) = 0 := (zero_iff _).mpr ⟨y, rfl⟩
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    change k • q w = q (k • w + A y)
    rw [map_add, map_zsmul, hz, add_zero]
  have killed : p • q w = 0 := by
    rw [← map_nsmul]
    exact (zero_iff _).mpr ⟨v, h.lift⟩
  have nonzero : q w ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := (zero_iff w).mp hz
    exact h.primitive y (h.injective (by rw [h.lift, map_nsmul, hy]))
  have card : Nat.card (Λ ⧸ A.range) = p :=
    (addOrderOf_eq_card_of_forall_mem_zmultiples generates).symm.trans
      (addOrderOf_eq_prime killed nonzero)
  exact ⟨card, zmodAddEquivOfGenerator generates card,
    zmodAddEquivOfGenerator_apply_one generates card⟩

/-- B is saturated at p, invariant under A and contains every integral
preimage of its elements. The primitive v is a rational coboundary. -/
structure Boundaries (p : ℕ) (A : Λ →+ Λ) (v : Λ) (B : AddSubgroup Λ) : Prop where
  saturated : ∀ x : Λ, p • x ∈ B → x ∈ B
  stable : ∀ x : Λ, A x ∈ B ↔ x ∈ B
  exactLift : v ∈ B

variable {B : AddSubgroup Λ}

/-- The restriction of A to the lattice of rational coboundaries. -/
def restrict (b : Boundaries p A v B) : B →+ B :=
  (A.domRestrict B).codRestrict B fun x => (b.stable x.val).mpr x.property

/-- The endomorphism of the image of the integral lattice in cohomology. -/
def onClasses (b : Boundaries p A v B) : (Λ ⧸ B) →+ (Λ ⧸ B) :=
  QuotientAddGroup.map B B A (fun x hx => (b.stable x).mpr hx)

/-- Every lattice element is congruent to a rational boundary modulo AΛ. -/
theorem boundary_representatives (h : Data p A v w) (b : Boundaries p A v B) (x : Λ) :
    ∃ (z : B) (y : Λ), x = z.val + A y := by
  have hw : w ∈ B := b.saturated w (by rw [← h.lift]; exact (b.stable v).mpr b.exactLift)
  obtain ⟨k, y, hy⟩ := representatives h x
  exact ⟨⟨k • w, B.zsmul_mem hw k⟩, y, hy⟩

/-- Inclusion induces an isomorphism B / A B ≃ Λ / A Λ. -/
theorem inclusion_equiv (h : Data p A v w) (b : Boundaries p A v B) :
    ∃ e : (B ⧸ (restrict b).range) ≃+ (Λ ⧸ A.range),
      ∀ x : B, e (QuotientAddGroup.mk' (restrict b).range x) =
        QuotientAddGroup.mk' A.range x.val := by
  let q := QuotientAddGroup.mk' A.range
  let f := q.domRestrict B
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective A.range z
    obtain ⟨u, y, rfl⟩ := boundary_representatives h b x
    refine ⟨u, ?_⟩
    have hz : q (A y) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨y, rfl⟩
    change q u.val = q (u.val + A y)
    rw [map_add, hz, add_zero]
  have kernel : (restrict b).range = f.ker := by
    ext x
    rw [AddMonoidHom.mem_ker]
    change x ∈ (restrict b).range ↔ (x.val : Λ ⧸ A.range) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, rfl⟩
    · rintro ⟨y, hy⟩
      have hyB : y ∈ B := (b.stable y).mp (by rw [hy]; exact x.property)
      exact ⟨⟨y, hyB⟩, Subtype.ext hy⟩
  exact ⟨QuotientAddGroup.liftEquiv _ onto kernel, fun x =>
    QuotientAddGroup.liftEquiv_mk _ onto kernel x⟩

/-- No denominator is lost on the image of integral cocycles in cohomology. -/
theorem bijective_on_classes (h : Data p A v w) (b : Boundaries p A v B) :
    Function.Bijective (onClasses b) := by
  constructor
  · intro x y
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective B x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective B y
    change (A u : Λ ⧸ B) = (A t : Λ ⧸ B) → (u : Λ ⧸ B) = (t : Λ ⧸ B)
    rw [QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
    exact (b.stable _).mp
  · intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective B z
    obtain ⟨u, y, rfl⟩ := boundary_representatives h b x
    refine ⟨QuotientAddGroup.mk' B y, ?_⟩
    change (A y : Λ ⧸ B) = (u.val + A y : Λ)
    symm
    rw [QuotientAddGroup.eq_iff_sub_mem, add_sub_cancel_right]
    exact u.property

section Separated

/-- On any invariant quotient where U has finite image, equality under
1 − U forces equality modulo the subgroup. The quotient can be infinite. -/
theorem agree_modulo (U : Λ →+ Λ) (onto : Function.Surjective (AddMonoidHom.id Λ - U))
    (N : AddSubgroup Λ) (stable : ∀ x ∈ N, U x ∈ N)
    (finite : Set.Finite (Set.range fun x => QuotientAddGroup.mk' N (U x)))
    {x y : Λ} (equal : (AddMonoidHom.id Λ - U) x = (AddMonoidHom.id Λ - U) y) :
    x - y ∈ N := by
  let q := QuotientAddGroup.mk' N
  let T := AddMonoidHom.id Λ - U
  have preserves : N ≤ N.comap T := fun a ha => N.sub_mem ha (stable a ha)
  let F := QuotientAddGroup.map N N T preserves
  let S := Set.range fun a => q (U a)
  have comm (a : Λ) : F (q (U a)) = q (U (T a)) := by
    change q (U a - U (U a)) = q (U (a - U a))
    rw [map_sub U]
  have maps : Set.MapsTo F S S := by
    rintro _ ⟨a, rfl⟩
    exact ⟨T a, (comm a).symm⟩
  have surj : Set.SurjOn F S S := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := onto a
    exact ⟨q (U b), ⟨b, rfl⟩, (comm b).trans (congrArg (fun z => q (U z)) hb)⟩
  have inj := ((finite.surjOn_iff_bijOn_of_mapsTo maps).mp surj).injOn
  have same : q (U x) = q (U y) := by
    apply inj ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [comm, comm, show T x = T y from equal]
  have eq := congrArg q equal
  change q (x - U x) = q (y - U y) at eq
  rw [map_sub, map_sub, same] at eq
  exact QuotientAddGroup.eq_iff_sub_mem.mp (sub_left_inj.mp eq)

/-- The subgroup pⁿΛ, with no freeness assumption on Λ. -/
def powerSubgroup (Λ : Type*) [AddCommGroup Λ] (p n : ℕ) : AddSubgroup Λ :=
  ((p ^ n) • AddMonoidHom.id Λ).range

/-- Surjectivity of 1 − U implies injectivity if the group is p-adically
separated and the image of U is finite modulo every pⁿ. -/
theorem injective_of_finite_reductions (p : ℕ) (U : Λ →+ Λ)
    (onto : Function.Surjective (AddMonoidHom.id Λ - U))
    (separated : ∀ z : Λ, (∀ n : ℕ, ∃ t : Λ, p ^ n • t = z) → z = 0)
    (finite : ∀ n : ℕ, Set.Finite (Set.range fun x =>
      QuotientAddGroup.mk' (powerSubgroup Λ p n) (U x))) :
    Function.Injective (AddMonoidHom.id Λ - U) := by
  intro x y heq
  apply sub_eq_zero.mp
  apply separated
  intro n
  have stable : ∀ z ∈ powerSubgroup Λ p n, U z ∈ powerSubgroup Λ p n := by
    rintro _ ⟨t, rfl⟩
    exact ⟨U t, (U.map_nsmul (p ^ n) t).symm⟩
  exact agree_modulo U onto _ stable (finite n) heq

end Separated

section RankOne

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Multiply the coordinate along b by p and fix the kernel of θ. -/
def scaleCoordinate (p : R) (b : M) (θ : M →ₗ[R] R) : M →ₗ[R] M :=
  LinearMap.id + ((p - 1) • θ).smulRight b

/-- Removing the elementary divisor gives a linear automorphism. The
correction has image in Rb and its coefficient is given explicitly. -/
theorem rank_one_correction (p : R) (regular : Function.Injective (fun r : R => p * r))
    (b : M) (θ : M →ₗ[R] R) (hb : θ b = 1) (A : M →ₗ[R] M)
    (inj : Function.Injective A) (image : ∀ y, y ∈ LinearMap.range A ↔ p ∣ θ y) :
    Function.Injective (scaleCoordinate p b θ) ∧
    LinearMap.range A = LinearMap.range (scaleCoordinate p b θ) ∧
    ∃ E : M ≃ₗ[R] M, ∀ x, scaleCoordinate p b θ (E x) = A x ∧
      A x - E x = ((p - 1) * θ (E x)) • b := by
  let T := scaleCoordinate p b θ
  have formula (x : M) : T x = x + ((p - 1) * θ x) • b := rfl
  have coord (x : M) : θ (T x) = p * θ x := by
    rw [formula, map_add, map_smul, hb, smul_eq_mul, mul_one, sub_mul, one_mul,
      add_comm, sub_add_cancel]
  have injT : Function.Injective T := by
    intro x y heq
    have same : θ x = θ y :=
      regular ((coord x).symm.trans ((congrArg θ heq).trans (coord y)))
    rw [formula, formula, same] at heq
    exact add_right_cancel heq
  have ranges : LinearMap.range A = LinearMap.range T := by
    ext y
    rw [image]
    constructor
    · rintro ⟨k, hk⟩
      have hθ : θ (y - ((p - 1) * k) • b) = k := by
        rw [map_sub, map_smul, hb, smul_eq_mul, mul_one, hk, sub_mul, one_mul,
          sub_sub_cancel]
      exact ⟨y - ((p - 1) * k) • b, by rw [formula, hθ, sub_add_cancel]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨θ x, coord x⟩
  let E := ((LinearEquiv.ofInjective A inj).trans
    (LinearEquiv.ofEq _ _ ranges)).trans (LinearEquiv.ofInjective T injT).symm
  refine ⟨injT, ranges, E, fun x => ?_⟩
  have fac : T (E x) = A x := by
    unfold E
    rw [LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply]
    rfl
  exact ⟨fac, by rw [← fac, formula, add_sub_cancel_left]⟩

end RankOne

#print axioms SharpCokernel.cyclic_cokernel
#print axioms SharpCokernel.inclusion_equiv
#print axioms SharpCokernel.bijective_on_classes
#print axioms SharpCokernel.injective_of_finite_reductions
#print axioms SharpCokernel.rank_one_correction

end SharpCokernel

-- This script has its own theorem list, outside the five-module Paper18 inventory.
open Lean in
#eval show MetaM Unit from do
  let names : List Name := [
    `SharpCokernel.representatives,
    `SharpCokernel.cyclic_cokernel,
    `SharpCokernel.boundary_representatives,
    `SharpCokernel.inclusion_equiv,
    `SharpCokernel.bijective_on_classes,
    `SharpCokernel.agree_modulo,
    `SharpCokernel.injective_of_finite_reductions,
    `SharpCokernel.rank_one_correction]
  unless names.length == 8 && names.eraseDups.length == 8 do
    throwError "SharpCokernel requires eight distinct theorem names"
  let env ← getEnv
  for decl in names do
    unless (env.find? decl).any (fun c => c matches .thmInfo _) do
      throwError "SharpCokernel theorem {decl} is missing"
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{decl} depends on disallowed axiom {ax}"
  IO.println s!"SharpCokernel checked the axioms of {names.length} named theorems."
