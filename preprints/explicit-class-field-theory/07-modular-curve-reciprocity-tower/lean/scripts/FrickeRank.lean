import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Fricke projections of the two weight-one products

This companion to Paper 07 uses formal q-expansions over a field. In the
application V is a space of weight-one cusp forms, S is a weight-two space,
and Z is the target of the correction map. The trace computation placing
products in the new space, the Fricke action and the criterion for the
projection to retain the positive eigenspace are inputs.
-/

namespace FrickeRank

open PowerSeries

variable {K : Type*} [Field K]

/-- At the cusp the two summands have orders n and at least ℓn.
The uncancelled order n works for either choice of sign. -/
theorem order_mixed_products (ℓ : ℕ) (lower : 2 ≤ ℓ) (E h : PowerSeries K) (c : K)
    (unit : constantCoeff E ≠ 0) (cusp : constantCoeff h = 0) (hn : h ≠ 0) :
    (h * expand ℓ (by omega) E + c • (expand ℓ (by omega) h * E)).order = h.order := by
  have E0 : E.order = 0 := by
    by_contra hE
    exact unit (order_ne_zero_iff_constCoeff_eq_zero.mp hE)
  have finite : h.order ≠ ⊤ := order_eq_top.not.mpr hn
  have positive : 0 < h.order :=
    pos_iff_ne_zero.mpr (order_ne_zero_iff_constCoeff_eq_zero.mpr cusp)
  have first : (h * expand ℓ (by omega) E).order = h.order := by
    rw [order_mul, order_expand, E0, smul_zero, add_zero]
  have second : h.order < (c • (expand ℓ (by omega) h * E)).order := by
    apply lt_of_lt_of_le _ le_order_smul
    rw [order_mul, order_expand, E0, add_zero]
    apply lt_of_lt_of_le _ (nsmul_le_nsmul_left positive.le lower)
    rw [two_smul]
    simpa only [add_zero] using (ENat.add_lt_add_iff_left finite).mpr positive
  have strict := first.trans_lt second
  rw [order_add_of_order_ne _ _ strict.ne, inf_eq_left.mpr strict.le, first]

variable {V S Z : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S] [AddCommGroup Z] [Module K Z]
  {ℓ : ℕ} {F H : V →ₗ[K] S}

/-- The Fourier data F(h) = h(q)E(q^ℓ), H(h) = h(q^ℓ)E(q). -/
structure Products (ℓ : ℕ) (F H : V →ₗ[K] S) where
  lower : 2 ≤ ℓ
  q : V →ₗ[K] PowerSeries K
  q₂ : S →ₗ[K] PowerSeries K
  E : PowerSeries K
  faithful : Function.Injective q
  unit : constantCoeff E ≠ 0
  cusp : ∀ x, constantCoeff (q x) = 0
  first : ∀ x, q₂ (F x) = q x * expand ℓ (by omega) E
  second : ∀ x, q₂ (H x) = expand ℓ (by omega) (q x) * E

/-- Both Fricke combinations are injective, even before imposing
a Fricke transformation law. -/
theorem mixed_injective (d : Products ℓ F H) (c : K) :
    Function.Injective (F + c • H) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hn
  have nonzero : d.q x ≠ 0 := fun h => hn (d.faithful (h.trans (map_zero d.q).symm))
  have eq := congrArg d.q₂ hx
  change d.q₂ (F x + c • H x) = d.q₂ 0 at eq
  rw [map_add, map_smul, d.first, d.second, map_zero] at eq
  have ord := order_mixed_products ℓ d.lower d.E (d.q x) c d.unit (d.cusp x) nonzero
  rw [eq, order_zero] at ord
  exact nonzero (order_eq_top.mp ord.symm)

/-- Fricke interchanges the products with a minus sign. Consequently
F − H lies on the positive side and F + H on the negative side. -/
theorem fricke_combinations (d : Products ℓ F H) (W : S →ₗ[K] S)
    (first : ∀ x, W (F x) = -H x) (second : ∀ x, W (H x) = -F x) :
    (Function.Injective (F - H) ∧ ∀ x, W ((F - H) x) = (F - H) x) ∧
    (Function.Injective (F + H) ∧ ∀ x, W ((F + H) x) = -(F + H) x) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [neg_one_smul, sub_eq_add_neg] using mixed_injective d (-1)
  · intro x
    simp only [LinearMap.sub_apply, map_sub, first, second, neg_sub_neg]
  · simpa only [one_smul] using mixed_injective d 1
  · intro x
    simp only [LinearMap.add_apply, map_add, first, second, neg_add_rev]

/-- If the first product is new and the projection has only Fricke-negative
kernel there, the projected product retains all of V. The scalar a allows
for the normalization of the Eisenstein series and of the projection. -/
theorem projected_rank (d : Products ℓ F H) (W : S →ₗ[K] S)
    (first : ∀ x, W (F x) = -H x) (N : Submodule K S) (isNew : ∀ x, F x ∈ N)
    (P : S →ₗ[K] Z) (negative : ∀ y ∈ N, P y = 0 → W y = -y)
    (Θ : V →ₗ[K] Z) (a : K) (ha : a ≠ 0) (formula : ∀ x, Θ x = a • P (F x)) :
    Function.Injective Θ ∧ Module.finrank K (LinearMap.range Θ) = Module.finrank K V := by
  have inj : Function.Injective Θ := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    rw [formula, smul_eq_zero] at hx
    have h := negative (F x) (isNew x) (hx.resolve_left ha)
    rw [first, neg_inj] at h
    apply mixed_injective d (-1)
    rw [map_zero, LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul, h, add_neg_cancel]
  exact ⟨inj, LinearMap.finrank_range_of_inj inj⟩

/-- If the positive Fricke component of every lost product is old,
the rank loss is at most the dimension of that old subspace. -/
theorem rank_modulo_old [Module.Finite K V] (d : Products ℓ F H) (W : S →ₗ[K] S)
    (first : ∀ x, W (F x) = -H x) (O : Submodule K S) [Module.Finite K O]
    (Θ : V →ₗ[K] Z) (old : ∀ x, Θ x = 0 → F x + W (F x) ∈ O) :
    Module.finrank K V ≤ Module.finrank K (LinearMap.range Θ) + Module.finrank K O := by
  have land (x : LinearMap.ker Θ) : (F + (-1 : K) • H) x.val ∈ O := by
    simpa only [first, LinearMap.add_apply, neg_one_smul, LinearMap.neg_apply]
      using old x.val x.property
  let j := ((F + (-1 : K) • H).domRestrict (LinearMap.ker Θ)).codRestrict O land
  have inj : Function.Injective j := by
    intro x y heq
    exact Subtype.ext (mixed_injective d (-1) (congrArg Subtype.val heq))
  rw [← Θ.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective inj) _

/-- If the projection and its translate by T separate points, the translate
embeds the lost directions into the image of the projection. When T vanishes
there are no lost directions. -/
theorem rank_from_translate [Module.Finite K V] (Θ : V →ₗ[K] Z) (T : V →ₗ[K] V)
    (separate : ∀ x, Θ x = 0 → Θ (T x) = 0 → x = 0) :
    Module.finrank K V ≤ 2 * Module.finrank K (LinearMap.range Θ) ∧
      (T = 0 → Module.finrank K (LinearMap.range Θ) = Module.finrank K V) := by
  constructor
  · let j := (Θ.rangeRestrict.comp T).domRestrict (LinearMap.ker Θ)
    have inj : Function.Injective j := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      exact Subtype.ext (separate x.val x.property (congrArg Subtype.val hx))
    rw [← Θ.finrank_range_add_finrank_ker, two_mul]
    exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective inj) _
  · intro hT
    apply LinearMap.finrank_range_of_inj
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    exact fun x hx => separate x hx (by rw [hT, LinearMap.zero_apply, map_zero])

section Fourier

/-- Coefficients after substituting q^m for q. -/
def dilate (m : ℕ) (u : ℕ → K) (n : ℕ) : K :=
  if m ∣ n then u (n / m) else 0

/-- The old lift (1 + pV_p)u. -/
def oldLift (p : ℕ) (u : ℕ → K) (n : ℕ) : K := u n + p * dilate p u n

/-- The coefficient rule with second coefficient a. In weight one take
a = χ(t) and in weight two with trivial character take a = t. -/
def hecke (t : ℕ) (a : K) (u : ℕ → K) (n : ℕ) : K := u (t * n) + a * dilate t u n

/-- The Fourier expansion of the form R in the valence argument. -/
def residual (t : ℕ) (χ : K) (u v : ℕ → K) (n : ℕ) : K :=
  hecke t (t : K) u n - ((t : K) - χ) * dilate t u n - v n

private theorem dilate_twice (p t : ℕ) (u : ℕ → K) (n : ℕ) :
    dilate p (dilate t u) n = dilate (p * t) u n := by
  by_cases hp : p ∣ n
  · simp only [dilate, ite_eq_left hp, Nat.dvd_div_iff_mul_dvd hp, Nat.div_div_eq_div_mul]
  · have hpt : ¬p * t ∣ n := fun h => hp (dvd_trans (dvd_mul_right p t) h)
    simp only [dilate, ite_eq_right hp, ite_eq_right hpt]

/-- Commutation with the old lift on coefficients uses coprimality only
for the term involving the coefficient of index tn. -/
theorem old_residual (p t : ℕ) (cop : Nat.Coprime p t) (χ : K) (u v : ℕ → K) (n : ℕ) :
    oldLift p (residual t χ u v) n = hecke t χ (oldLift p u) n - oldLift p v n := by
  have lhs : dilate p (residual t χ u v) n =
      dilate p u (t * n) + χ * dilate p (dilate t u) n - dilate p v n := by
    by_cases hp : p ∣ n
    · simp only [dilate, cop.dvd_mul_left, ite_eq_left hp, Nat.mul_div_assoc t hp, residual, hecke]
      ring
    · simp [dilate, cop.dvd_mul_left, hp]
  have rhs : dilate t (oldLift p u) n =
      dilate t u n + p * dilate t (dilate p u) n := by
    by_cases ht : t ∣ n <;> simp [dilate, oldLift, ht]
  rw [oldLift, lhs, hecke, rhs, dilate_twice, dilate_twice, Nat.mul_comm p t]
  unfold oldLift residual hecke
  ring

/-- Matching coefficients below ℓ gives ord R ≥ ⌈ℓ/t⌉. We first prove
vanishing for the old lift and then descend from n to n/p. -/
theorem low_coefficients (p t ℓ : ℕ) (hp : 1 < p) (ht : 0 < t) (cop : Nat.Coprime p t)
    (χ c : K) (h u v : ℕ → K) (u0 : u 0 = 0) (v0 : v 0 = 0)
    (hu : ∀ i < ℓ, oldLift p u i = c * h i)
    (hv : ∀ i < ℓ, oldLift p v i = c * hecke t χ h i)
    (n : ℕ) (low : t * n < ℓ) : residual t χ u v n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [residual, hecke, dilate, u0, v0]
    have small : n < ℓ := lt_of_le_of_lt (Nat.le_mul_of_pos_left n ht) low
    have matchV : dilate t (oldLift p u) n = c * dilate t h n := by
      by_cases htn : t ∣ n
      · simp only [dilate, ite_eq_left htn]
        exact hu _ (lt_of_le_of_lt (Nat.div_le_self n t) small)
      · simp [dilate, htn]
    have zero : oldLift p (residual t χ u v) n = 0 := by
      rw [old_residual p t cop, hv n small, hecke, hu _ low, matchV, hecke]
      ring
    have prev : dilate p (residual t χ u v) n = 0 := by
      have lt := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp
      have step := ih (n / p) lt (lt_of_le_of_lt (Nat.mul_le_mul_left t lt.le) low)
      simp [dilate, step]
    simpa only [oldLift, prev, mul_zero, add_zero] using zero

/-- The total order at two cusps with this lower bound, plus one at
each of the two remaining cusps, exceeds the weight-two valence budget.
The inequality is multiplied by six to avoid rounding the right side. -/
theorem valence_inequality (ℓ t : ℕ) (small : t = 2 ∨ t = 3) :
    (t + 1) * (ℓ + 1) < 6 * (2 * ((ℓ + t - 1) / t) + 2) := by
  rcases small with rfl | rfl <;> omega

end Fourier

#print axioms FrickeRank.order_mixed_products
#print axioms FrickeRank.mixed_injective
#print axioms FrickeRank.fricke_combinations
#print axioms FrickeRank.projected_rank
#print axioms FrickeRank.rank_modulo_old
#print axioms FrickeRank.rank_from_translate
#print axioms FrickeRank.old_residual
#print axioms FrickeRank.low_coefficients
#print axioms FrickeRank.valence_inequality

end FrickeRank
