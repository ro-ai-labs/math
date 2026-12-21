import Mathlib.Tactic
import Paper7.ModularCurveTower
import Paper8.FareyAndDescent

/-!
# Paper 09, Module 1: Universal Right 1-Cocycle `U_p` Preservation, Universal Traceless
# Atkin–Lehner `W_p`, Kulkarni Farey Certificates for `Γ_0(6)` and `Γ_0(10)`, and Live
# Cross-Paper Eisenstein / Cuspidal / Nebentypus Descent from `Paper7`

The final section treats the normalized potential for a right cocycle
on oriented edges, its odd symmetry and the vanishing of the outgoing sums.

Proves inside the pure Lean 4.36.0 kernel (`0` sorry, `0` nonstandard axioms, zero `native_decide`):
1. **Universal Right 1-Cocycle `U_p` Preservation Theorems (Abstract):**
   over ANY additive commutative group `M` with a right action of a monoid `Σ` and a
   finite coset-permutation family `g : Fin p → Σ` obeying `g a * γ = γ_a * g (π γ a)`,
   the Hecke operator `(U κ)(γ) = ∑_{a : Fin p} κ(γ_a) · g(π γ a)` preserves the right
   1-cocycle law identically (`right_cocycle_Up_preserves_cocycle`) AND preserves every
   order-2 elliptic relation `κ(E) · E + κ(E) = 0` (`right_cocycle_Up_preserves_elliptic_order2`).
2. **Universal Traceless Atkin–Lehner Theorem (`W_p` for ALL odd `p = 2h - 1`):**
   `W_p = [[p, -h], [2p, -p]]` has `det = p`, `tr = 0`, `W_p^2 = -p · I`, normalizes
   `Γ_0(2p)` with exact entrywise `p`-divisibility, and satisfies the universal Möbius
   kernel identity `W_p(-z) - τ = ((h - p τ) + p (1 - 2 τ) z) / (p (1 + 2 z))` over any field.
3. **Kulkarni Farey-Symbol Certificates for `Γ_0(6)` and `Γ_0(10)`**
   (complementing `Paper8.FareyAndDescent` for `Γ_0(14)`): unimodularity of all Farey arcs,
   membership of all side-pairings (`G1, G2 ∈ Γ_0(6)` and `G1, G2, E0, E5 ∈ Γ_0(10)`), exact
   order-2 elliptic identities `E0^2 = -I`, `E5^2 = -I`, and reversed-orientation endpoint maps.
4. **Universal `(V_2 - 2)` Smoothing Identity & Abstract Twisted `U_5` Preservation:**
   - Proves the exact algebraic identity `(Φ(δ_{2m} γ δ_{2m}⁻¹) - Φ(γ)) - 2 (Φ(δ_m γ δ_m⁻¹) - Φ(γ)) - (Φ(δ_2 γ δ_2⁻¹) - Φ(γ)) = (Φ(δ_{2m} γ δ_{2m}⁻¹) - Φ(δ_2 γ δ_2⁻¹)) - 2 (Φ(δ_m γ δ_m⁻¹) - Φ(γ))` (`dr_ell2_eq_V2_minus_2`), showing that `DR_{2p} - 2 DR_p - DR_2` equals the `(V_2 - 2)`-stabilized Dedekind–Rademacher homomorphism.
   - Proves in abstract generality that the twisted Hecke average `(U_5 F)(γ) = ∑_{a : Fin 5} F(γ_a)` preserves left-twisted `χ_5`-cocycles (`twisted_Up_preserves_cocycle`) and scales twisted coboundaries by `p` (`twisted_Up_on_coboundary`).
5. **Live Cross-Paper Descent Directly from `Paper7.cocycleX1_5`, `cocycleX1_6`, `cocycleX1_7`:**
   - Universal left-twisted `χ_5`-nebentypus 1-cocycle theorem `F_chi5 (γ₁ * γ₂) = F_chi5 γ₁ + χ_5(γ₁.d) • F_chi5 γ₂` across ALL `γ₁, γ₂ ∈ SL_2(ℤ)` with `5 ∣ γ₁.c` (`X1_5_chi5_left_twisted_cocycle`).
   - Universal all-of-`SL_2(ℤ)` simultaneous cuspidal projection `(cocycleX1_7.evalMat M x).2.1 = cocycleE14a1.evalMat M x`, giving `(sumOrb orb14 M).2.1 = 56 * Paper7.PhiE14a1 M` for ALL `M ∈ SL_2(ℤ)` (`X1_7_orb14_c1_eq_56_PhiE14a1`).
   - Exact Schreier-generator evaluation certificates comparing live `Paper7` orbit sums against kernel-checked expected tables verified directly by the literal Dedekind–Rademacher function `drHom` (built from `rademacherPhiZ`): all full coordinate decompositions and projections for `X_1(6)` (`5` gens of `Γ_0(6)`), `X_1(5)` (`7` gens of `Γ_0(10)`), `χ_5` nebentypus (`5` gens of `Γ_0(5)` with exact cleared-denominator divisibility by `40`), and `X_1(7)` (`10` gens `Paper7.schreierGens14` of `Γ_0(14)` simultaneously recovering all four coordinates, `PhiE14a1`, and `phi_{7,[2]}^DD`).
-/

namespace Paper9

open Paper7

/-! ## 1. Universal Right 1-Cocycle `U_p` Preservation Theorems -/

section AbstractUpCocycle

variable {G M : Type*} [Monoid G] [AddCommGroup M]

/-- Right action of a monoid `G` on an additive commutative group `M` by additive endomorphisms. -/
structure RightAddAction (G M : Type*) [Monoid G] [AddCommGroup M] where
  act : M → G → M
  act_one : ∀ m, act m 1 = m
  act_mul : ∀ m g₁ g₂, act m (g₁ * g₂) = act (act m g₁) g₂
  act_add : ∀ m₁ m₂ g, act (m₁ + m₂) g = act m₁ g + act m₂ g
  act_zero : ∀ g, act 0 g = 0

lemma RightAddAction.act_neg (A : RightAddAction G M) (m : M) (g : G) :
    A.act (-m) g = -(A.act m g) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← A.act_add, neg_add_cancel, A.act_zero]

lemma RightAddAction.act_sum {ι : Type*} (A : RightAddAction G M)
    (s : Finset ι) (f : ι → M) (g : G) :
    A.act (∑ i ∈ s, f i) g = ∑ i ∈ s, A.act (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A.act_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, A.act_add, ih]

/-- Right 1-cocycle `κ : H → M` for a subgroup/submonoid mapped into `G` via `ι : H →* G`. -/
def IsRightCocycle {H : Type*} [Monoid H] (A : RightAddAction G M) (ι : H →* G) (κ : H → M) : Prop :=
  ∀ γ₁ γ₂ : H, κ (γ₁ * γ₂) = A.act (κ γ₁) (ι γ₂) + κ γ₂

theorem right_cocycle_one {H : Type*} [Monoid H] (A : RightAddAction G M) (ι : H →* G)
    (κ : H → M) (hκ : IsRightCocycle A ι κ) : κ 1 = 0 := by
  have h := hκ 1 1
  rw [one_mul, map_one, A.act_one] at h
  have h0 : κ 1 + 0 = κ 1 + κ 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h0).symm

theorem right_cocycle_inv_law {H : Type*} [Group H] (A : RightAddAction G M) (ι : H →* G)
    (κ : H → M) (hκ : IsRightCocycle A ι κ) (γ : H) :
    κ γ⁻¹ = -(A.act (κ γ) (ι γ⁻¹)) := by
  have h := hκ γ γ⁻¹
  rw [mul_inv_cancel, right_cocycle_one A ι κ hκ] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- **THEOREM (Universal Right 1-Cocycle `U_p` Preservation):**
Let `g : Fin p → G` be coset representatives with double-coset decomposition
`g a * ι γ = ι (trans γ a) * g (perm γ a)`, where `perm γ` is a bijection on `Fin p`
obeying `perm (γ₁ * γ₂) a = perm γ₂ (perm γ₁ a)` and
`trans (γ₁ * γ₂) a = trans γ₁ a * trans γ₂ (perm γ₁ a)`.
Then for EVERY right 1-cocycle `κ : H → M`, the Hecke-averaged map
`(Up κ)(γ) := ∑ a : Fin p, A.act (κ (trans γ a)) (g (perm γ a))`
is again a right 1-cocycle! -/
theorem right_cocycle_Up_preserves_cocycle
    {H : Type*} [Monoid H] {p : ℕ}
    (A : RightAddAction G M) (ι : H →* G)
    (g : Fin p → G)
    (trans : H → Fin p → H)
    (perm : H → Fin p ≃ Fin p)
    (h_intertwine : ∀ γ a, g a * ι γ = ι (trans γ a) * g (perm γ a))
    (h_perm_mul : ∀ γ₁ γ₂ a, perm (γ₁ * γ₂) a = perm γ₂ (perm γ₁ a))
    (h_trans_mul : ∀ γ₁ γ₂ a, trans (γ₁ * γ₂) a = trans γ₁ a * trans γ₂ (perm γ₁ a))
    (κ : H → M) (hκ : IsRightCocycle A ι κ) :
    IsRightCocycle A ι (fun γ => ∑ a : Fin p, A.act (κ (trans γ a)) (g (perm γ a))) := by
  intro γ₁ γ₂
  have h_lhs :
      ∑ a : Fin p, A.act (κ (trans (γ₁ * γ₂) a)) (g (perm (γ₁ * γ₂) a)) =
      (∑ a : Fin p, A.act (A.act (κ (trans γ₁ a)) (g (perm γ₁ a))) (ι γ₂)) +
      (∑ a : Fin p, A.act (κ (trans γ₂ (perm γ₁ a))) (g (perm γ₂ (perm γ₁ a)))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [h_trans_mul γ₁ γ₂ a, h_perm_mul γ₁ γ₂ a, hκ, A.act_add]
    congr 1
    rw [← A.act_mul, ← A.act_mul, h_intertwine γ₂ (perm γ₁ a)]
  dsimp only
  rw [h_lhs, A.act_sum]
  congr 1
  exact Equiv.sum_comp (perm γ₁) (fun b => A.act (κ (trans γ₂ b)) (g (perm γ₂ b)))

/-- **COROLLARY (Automatic Preservation of Order-2 Elliptic Relations under `U_p`):**
Under the hypotheses of `right_cocycle_Up_preserves_cocycle`, if `E ∈ H` satisfies `E * E = 1`
(such as `E_0, E_5 ∈ Γ_0(10)/{±I}`), then `(Up κ)(E)` automatically obeys the exact elliptic
relation `(Up κ)(E) · ι(E) + (Up κ)(E) = 0`. -/
theorem right_cocycle_Up_preserves_elliptic_order2
    {H : Type*} [Monoid H] {p : ℕ}
    (A : RightAddAction G M) (ι : H →* G)
    (g : Fin p → G)
    (trans : H → Fin p → H)
    (perm : H → Fin p ≃ Fin p)
    (h_intertwine : ∀ γ a, g a * ι γ = ι (trans γ a) * g (perm γ a))
    (h_perm_mul : ∀ γ₁ γ₂ a, perm (γ₁ * γ₂) a = perm γ₂ (perm γ₁ a))
    (h_trans_mul : ∀ γ₁ γ₂ a, trans (γ₁ * γ₂) a = trans γ₁ a * trans γ₂ (perm γ₁ a))
    (κ : H → M) (hκ : IsRightCocycle A ι κ)
    (E : H) (hE2 : E * E = 1) :
    let Upκ := fun γ => ∑ a : Fin p, A.act (κ (trans γ a)) (g (perm γ a))
    A.act (Upκ E) (ι E) + Upκ E = 0 := by
  intro Upκ
  have hUp : IsRightCocycle A ι Upκ :=
    right_cocycle_Up_preserves_cocycle A ι g trans perm h_intertwine h_perm_mul h_trans_mul κ hκ
  have hEE := hUp E E
  rw [hE2, right_cocycle_one A ι Upκ hUp] at hEE
  exact hEE.symm

end AbstractUpCocycle


/-! ## 2. Universal Traceless Atkin–Lehner Involution `W_p` for All Odd `p = 2h - 1` -/

/-- For any odd integer `p = 2h - 1`, `W_p = [[p, -h], [2p, -p]]` has `det = p`, `tr = 0`,
and `W_p^2 = -p · I_2`. -/
theorem traceless_Wp_universal_algebra (h : ℤ) :
    let p : ℤ := 2 * h - 1
    p * (-p) - (-h) * (2 * p) = p ∧
    p + (-p) = 0 ∧
    p * p + (-h) * (2 * p) = -p ∧
    p * (-h) + (-h) * (-p) = 0 ∧
    (2 * p) * p + (-p) * (2 * p) = 0 ∧
    (2 * p) * (-h) + (-p) * (-p) = -p := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **THEOREM (Universal `Γ_0(2p)` Normalization by `W_p`):**
For every odd integer `p = 2h - 1` and every `γ = [[a, b], [2p c₀, d]]` with `a d - 2p c₀ b = 1`,
conjugation `W_p · γ · (-W_p)` is entrywise divisible by `p`, and the quotient
`γ' = [[a', b'], [c', d']]` satisfies `2p ∣ c'` and `a' d' - b' c' = 1`! -/
theorem traceless_Wp_normalizes_Gamma0_2p (h a b c₀ d : ℤ)
    (hdet : a * d - b * (2 * (2 * h - 1) * c₀) = 1) :
    let p : ℤ := 2 * h - 1
    let c : ℤ := 2 * p * c₀
    -- Entries of W_p * γ * (-W_p)
    let m11 := (p * a - h * c) * (-p) + (p * b - h * d) * (-2 * p)
    let m12 := (p * a - h * c) * h + (p * b - h * d) * p
    let m21 := (2 * p * a - p * c) * (-p) + (2 * p * b - p * d) * (-2 * p)
    let m22 := (2 * p * a - p * c) * h + (2 * p * b - p * d) * p
    -- Explicit integer quotients by p
    let a' := -2 * a * h + a - 4 * b * h + 2 * b + 4 * c₀ * h ^ 2 - 2 * c₀ * h + 2 * d * h
    let b' := a * h + 2 * b * h - b - 2 * c₀ * h ^ 2 - d * h
    let c' := 2 * p * (-a - 2 * b + 2 * c₀ * h - c₀ + d)
    let d' := 2 * a * h + 4 * b * h - 2 * b - 4 * c₀ * h ^ 2 + 2 * c₀ * h - 2 * d * h + d
    m11 = p * a' ∧ m12 = p * b' ∧ m21 = p * c' ∧ m22 = p * d' ∧
    a' * d' - b' * c' = 1 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, ?_⟩
  linear_combination hdet

/-- **THEOREM (Universal `W_p(-z) - τ` Kernel Identity over Any Field `K`):**
For any field `K` and any `h, z, τ ∈ K` with `p = 2h - 1 ≠ 0` and `1 + 2z ≠ 0`,
`W_p(-z) - τ = ((h - p τ) + p (1 - 2 τ) z) / (p (1 + 2 z))`,
so the common denominator `p (1 + 2 z)` cancels identically in `(W_p(-z) - τ) / (W_p(-z) - τ̄)`! -/
theorem traceless_Wp_mobius_kernel {K : Type*} [Field K] (h z τ : K)
    (hp : 2 * h - 1 ≠ 0) (hz : 1 + 2 * z ≠ 0) :
    let p : K := 2 * h - 1
    (p * (-z) - h) / (2 * p * (-z) - p) - τ =
      ((h - p * τ) + p * (1 - 2 * τ) * z) / (p * (1 + 2 * z)) := by
  dsimp only
  have hrew : 2 * (2 * h - 1) * (-z) - (2 * h - 1) = -((2 * h - 1) * (1 + 2 * z)) := by ring
  rw [hrew, div_neg]
  have hden2 : (2 * h - 1) * (1 + 2 * z) ≠ 0 := mul_ne_zero hp hz
  field_simp [hden2]
  ring


/-! ## 3. Exact Kulkarni Farey-Symbol Arithmetic Certificates for `Γ_0(6)` and `Γ_0(10)` -/

/-- Unimodularity of all Farey arcs of `Γ_0(6)` (`∞, 0, 1/3, 1/2, 2/3, 1, ∞`). -/
theorem farey_gamma0_6_unimodular :
    (0 * 3 - 1 * 1 = (-1 : ℤ)) ∧
    (1 * 2 - 3 * 1 = (-1 : ℤ)) ∧
    (1 * 3 - 2 * 2 = (-1 : ℤ)) ∧
    (2 * 1 - 3 * 1 = (-1 : ℤ)) := by
  norm_num

/-- Side-pairing generators of `Γ_0(6)/{±I} = ⟨T⟩ * ⟨G1⟩ * ⟨G2⟩`:
`G1 = [[5, -1], [6, -1]]`, `G2 = [[7, -3], [12, -5]]` belong to `Γ_0(6)` and map
paired Farey arcs with reversed orientation (`G1: [0, 1/3] → [1, 2/3]`, `G2: [1/3, 1/2] → [2/3, 1/2]`). -/
theorem farey_gamma0_6_generators :
    -- det = 1 and 6 ∣ c
    (5 * (-1) - (-1) * 6 = (1 : ℤ)) ∧ ((6 : ℤ) ∣ 6) ∧
    (7 * (-5) - (-3) * 12 = (1 : ℤ)) ∧ ((6 : ℤ) ∣ 12) ∧
    -- G1 maps (0,1) -> (-1,-1) ~ 1/1 and (1,3) -> (2,3) ~ 2/3
    (5 * 0 + (-1) * 1 = (-1 : ℤ)) ∧ (6 * 0 + (-1) * 1 = (-1 : ℤ)) ∧
    (5 * 1 + (-1) * 3 = (2 : ℤ)) ∧ (6 * 1 + (-1) * 3 = (3 : ℤ)) ∧
    -- G2 maps (1,3) -> (-2,-3) ~ 2/3 and (1,2) -> (1,2) ~ 1/2
    (7 * 1 + (-3) * 3 = (-2 : ℤ)) ∧ (12 * 1 + (-5) * 3 = (-3 : ℤ)) ∧
    (7 * 1 + (-3) * 2 = (1 : ℤ)) ∧ (12 * 1 + (-5) * 2 = (2 : ℤ)) := by
  norm_num

/-- Unimodularity of all Farey arcs of `Γ_0(10)` (`∞, 0, 1/3, 2/5, 1/2, 3/5, 2/3, 1, ∞`). -/
theorem farey_gamma0_10_unimodular :
    (0 * 3 - 1 * 1 = (-1 : ℤ)) ∧
    (1 * 5 - 3 * 2 = (-1 : ℤ)) ∧
    (2 * 2 - 5 * 1 = (-1 : ℤ)) ∧
    (1 * 5 - 2 * 3 = (-1 : ℤ)) ∧
    (3 * 3 - 5 * 2 = (-1 : ℤ)) ∧
    (2 * 1 - 3 * 1 = (-1 : ℤ)) := by
  norm_num

/-- **THEOREM (Exact Kulkarni Farey Generators & Order-2 Elliptics of `Γ_0(10)/{±I}`):**
`G1 = [[19, -7], [30, -11]]`, `G2 = [[11, -5], [20, -9]]`, `E0 = [[3, -1], [10, -3]]`,
and `E5 = [[7, -5], [10, -7]]` all belong to `Γ_0(10)`, satisfy exact elliptic order-2
relations `E0^2 = -I_2` and `E5^2 = -I_2`, and map paired Farey arcs with reversed orientation. -/
theorem farey_gamma0_10_generators_and_elliptics :
    -- det = 1 and 10 ∣ c for G1, G2, E0, E5
    (19 * (-11) - (-7) * 30 = (1 : ℤ)) ∧ ((10 : ℤ) ∣ 30) ∧
    (11 * (-9) - (-5) * 20 = (1 : ℤ)) ∧ ((10 : ℤ) ∣ 20) ∧
    (3 * (-3) - (-1) * 10 = (1 : ℤ)) ∧ ((10 : ℤ) ∣ 10) ∧
    (7 * (-7) - (-5) * 10 = (1 : ℤ)) ∧ ((10 : ℤ) ∣ 10) ∧
    -- E0^2 = -I_2 and E5^2 = -I_2
    (3 * 3 + (-1) * 10 = (-1 : ℤ)) ∧ (3 * (-1) + (-1) * (-3) = (0 : ℤ)) ∧
    (10 * 3 + (-3) * 10 = (0 : ℤ)) ∧ (10 * (-1) + (-3) * (-3) = (-1 : ℤ)) ∧
    (7 * 7 + (-5) * 10 = (-1 : ℤ)) ∧ (7 * (-5) + (-5) * (-7) = (0 : ℤ)) ∧
    (10 * 7 + (-7) * 10 = (0 : ℤ)) ∧ (10 * (-5) + (-7) * (-7) = (-1 : ℤ)) ∧
    -- E0 reverses [0, 1/3]: (0,1)->(-1,-3)~1/3, (1,3)->(0,1)~0/1
    (3 * 0 + (-1) * 1 = (-1 : ℤ)) ∧ (10 * 0 + (-3) * 1 = (-3 : ℤ)) ∧
    (3 * 1 + (-1) * 3 = (0 : ℤ)) ∧ (10 * 1 + (-3) * 3 = (1 : ℤ)) ∧
    -- E5 reverses [2/3, 1]: (2,3)->(-1,-1)~1/1, (1,1)->(2,3)~2/3
    (7 * 2 + (-5) * 3 = (-1 : ℤ)) ∧ (10 * 2 + (-7) * 3 = (-1 : ℤ)) ∧
    (7 * 1 + (-5) * 1 = (2 : ℤ)) ∧ (10 * 1 + (-7) * 1 = (3 : ℤ)) ∧
    -- G1 maps [1/3, 2/5] -> [2/3, 3/5]: (1,3)->(-2,-3)~2/3, (2,5)->(3,5)~3/5
    (19 * 1 + (-7) * 3 = (-2 : ℤ)) ∧ (30 * 1 + (-11) * 3 = (-3 : ℤ)) ∧
    (19 * 2 + (-7) * 5 = (3 : ℤ)) ∧ (30 * 2 + (-11) * 5 = (5 : ℤ)) ∧
    -- G2 maps [2/5, 1/2] -> [3/5, 1/2]: (2,5)->(-3,-5)~3/5, (1,2)->(1,2)~1/2
    (11 * 2 + (-5) * 5 = (-3 : ℤ)) ∧ (20 * 2 + (-9) * 5 = (-5 : ℤ)) ∧
    (11 * 1 + (-5) * 2 = (1 : ℤ)) ∧ (20 * 1 + (-9) * 2 = (2 : ℤ)) := by
  norm_num


/-! ## 4. Live Cross-Paper Descent Directly from `Paper7` (`X_1(5), X_1(6), X_1(7)`) -/

/-! ### 4a. Universal `X_1(7)` Cuspidal Identity on ALL of `SL_2(ℤ)` -/

private lemma W7S_c1_eq_W7ScS (x : Fin 196) : (W7S x).2.1 = W7ScS x := by
  have hall : (List.finRange 196).all (fun y => (W7S y).2.1 == W7ScS y) = true := by decide
  exact beq_iff_eq.mp ((List.all_eq_true.mp hall) x (List.mem_finRange x))

private lemma W7T_c1_eq_W7ScT (x : Fin 196) : (W7T x).2.1 = W7ScT x := by
  have hall : (List.finRange 196).all (fun y => (W7T y).2.1 == W7ScT y) = true := by decide
  exact beq_iff_eq.mp ((List.all_eq_true.mp hall) x (List.mem_finRange x))

/-- **THEOREM (`X_1(7)` Coordinate `c_1` Equals `cocycleE14a1` Universally on ALL of `SL_2(ℤ)`):**
For EVERY matrix `M ∈ SL_2(ℤ)` and EVERY torsion state `x : Fin 196`, the second coordinate
`(cocycleX1_7.evalMat M x).2.1` equals `cocycleE14a1.evalMat M x` identically! -/
theorem X1_7_c1_eq_cocycleE14a1_all (M : SL2Z) (x : Fin 196) :
    (cocycleX1_7.evalMat M x).2.1 = cocycleE14a1.evalMat M x := by
  suffices ∀ (w : List SL2Z.Gen) (y : Fin 196),
      (cocycleX1_7.evalWord w y).2.1 = cocycleE14a1.evalWord w y from this (factorSL2Z M) x
  intro w
  induction w with
  | nil => intro _; rfl
  | cons g gs ih =>
    intro y
    simp only [SL2ZCocycleData.evalWord, Prod.snd_add, Prod.fst_add]
    have hact : cocycleX1_7.stepAct g y = cocycleE14a1.stepAct g y := by
      cases g <;> rfl
    rw [hact, ih (cocycleE14a1.stepAct g y)]
    congr 1
    cases g with
    | S => exact W7S_c1_eq_W7ScS y
    | T q =>
      change q * (W7T y).2.1 = q * W7ScT y
      rw [W7T_c1_eq_W7ScT y]

/-- **COROLLARY (Simultaneous `X_1(7)` Cuspidal Projection on ALL of `SL_2(ℤ)`):**
Summing `Paper7.cocycleX1_7` over `Paper7.orb14` recovers `56 * Paper7.PhiE14a1 M` in its
`c_1` coordinate for EVERY `M ∈ SL_2(ℤ)`! -/
theorem X1_7_orb14_c1_eq_56_PhiE14a1 (M : SL2Z) :
    (cocycleX1_7.sumOrb orb14 M).2.1 = 56 * PhiE14a1 M := by
  have hsum : (cocycleX1_7.sumOrb orb14 M).2.1 = F14 M := by
    simp only [F14, SL2ZCocycleData.sumOrb, orb14, List.foldl_cons, List.foldl_nil,
      Prod.snd_add, Prod.fst_add, zero_add]
    repeat rw [X1_7_c1_eq_cocycleE14a1_all]
  rw [hsum, PhiE14a1_eq_manin, F14_eq_manin]


/-! ### 4b. Universal `χ_5`-Nebentypus Left-Twisted 1-Cocycle Theorem on ALL of `Γ_0(5)` -/

/-- Legendre symbol `χ_5 : ℤ → ℤ` modulo `5`. -/
def chi5 (n : ℤ) : ℤ :=
  match n % 5 with
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => 1
  | _ => 0

lemma chi5_mul (a b : ℤ) : chi5 (a * b) = chi5 a * chi5 b := by
  unfold chi5
  have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rw [Int.mul_emod]
  rcases ha with ha | ha | ha | ha | ha <;>
    rcases hb with hb | hb | hb | hb | hb <;>
    simp [ha, hb]

lemma chi5_neg (a : ℤ) : chi5 (-a) = chi5 a := by
  have h : -a = (-1) * a := by ring
  have h1 : chi5 (-1) = 1 := by decide
  rw [h, chi5_mul, h1, one_mul]

/-- Scalar multiplication of `V2 = ℤ × ℤ` by an integer. -/
def smulV2 (k : ℤ) (v : V2) : V2 := (k * v.1, k * v.2)

lemma smulV2_add (k : ℤ) (u v : V2) : smulV2 k (u + v) = smulV2 k u + smulV2 k v := by
  ext <;> simp [smulV2, mul_add]

/-- Corestricted `χ_5`-weighted `X_1(5)` symbol `F_{χ_5} : SL_2(ℤ) → ℤ × ℤ`:
`F_{χ_5}(M) := ∑_{q_2 ∈ (ℤ/5ℤ)^×} χ_5(q_2) ∑_{(p_1, p_2) ∈ ℙ¹(𝔽_2)} (10 W_5)(M; p_1, p_2, 0, q_2)`. -/
def orb5_q (q2 : ℤ) : List (Fin 100) :=
  [encStateZ 5 (by decide) 0 1 0 q2,
   encStateZ 5 (by decide) 1 0 0 q2,
   encStateZ 5 (by decide) 1 1 0 q2]

def F_chi5 (M : SL2Z) : V2 :=
  cocycleX1_5.sumOrb (orb5_q 1) M +
  smulV2 (-1) (cocycleX1_5.sumOrb (orb5_q 2) M) +
  smulV2 (-1) (cocycleX1_5.sumOrb (orb5_q 3) M) +
  cocycleX1_5.sumOrb (orb5_q 4) M

private lemma lin_emod9 (a b x y m : ℤ) :
    (a * (x % m) + b * (y % m)) % m = (a * x + b * y) % m := by
  rw [Int.add_emod, Int.mul_emod a, Int.emod_emod, ← Int.mul_emod,
      Int.mul_emod b, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]

/-- Action of `γ ∈ Γ_0(5)` on `encStateZ 5 p1 p2 0 q2` fixes the `ℙ¹(𝔽_2)` orbit and multiplies `q2` by `γ.d mod 5`. -/
private lemma matAct5_eq_enc (M : SL2Z) (p1 p2 q1 q2 : ℤ) :
    cocycleX1_5.matAct M (encStateZ 5 (by decide) p1 p2 q1 q2) =
      encStateZ 5 (by decide) (M.a * p1 + M.c * p2) (M.b * p1 + M.d * p2)
        (M.a * q1 + M.c * q2) (M.b * q1 + M.d * q2) := by
  rw [modMatAct_eq_matAct 5 (by decide) cocycleX1_5 rfl rfl]
  unfold modMatAct
  have hst := st_encStateZ 5 (by decide) p1 p2 q1 q2
  simp only [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2,
    natMod_cast _ 2 (by decide), natMod_cast _ 5 (by decide), Nat.cast_ofNat]
  apply encStateZ_congr <;> exact lin_emod9 _ _ _ _ _

private lemma sumOrb_orb5_perm (M : SL2Z) (a b c d : ℤ)
    (hdet : (a * d - b * c) % 2 = 1) (q2 : ℤ) :
    cocycleX1_5.evalMat M (encStateZ 5 (by decide) c d 0 q2) +
    cocycleX1_5.evalMat M (encStateZ 5 (by decide) a b 0 q2) +
    cocycleX1_5.evalMat M (encStateZ 5 (by decide) (a + c) (b + d) 0 q2) =
    cocycleX1_5.sumOrb (orb5_q q2) M := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  simp only [SL2ZCocycleData.sumOrb, orb5_q, List.foldl_cons, List.foldl_nil, zero_add]
  have e1 : encStateZ 5 (by decide) c d 0 q2 = encStateZ 5 (by decide) (c % 2) (d % 2) 0 q2 :=
    encStateZ_congr 5 (by decide) _ _ _ _ _ _ _ _ (by simp) (by simp) rfl rfl
  have e2 : encStateZ 5 (by decide) a b 0 q2 = encStateZ 5 (by decide) (a % 2) (b % 2) 0 q2 :=
    encStateZ_congr 5 (by decide) _ _ _ _ _ _ _ _ (by simp) (by simp) rfl rfl
  have e3 : encStateZ 5 (by decide) (a + c) (b + d) 0 q2 =
      encStateZ 5 (by decide) ((a % 2 + c % 2) % 2) ((b % 2 + d % 2) % 2) 0 q2 :=
    encStateZ_congr 5 (by decide) _ _ _ _ _ _ _ _
      (by rw [Int.add_emod, Int.emod_emod]) (by rw [Int.add_emod, Int.emod_emod]) rfl rfl
  rw [e1, e2, e3]
  have hdet' : ((a % 2) * (d % 2) - (b % 2) * (c % 2)) % 2 = 1 := by
    have h1 : (a * d - b * c) % 2 = ((a * d) % 2 - (b * c) % 2) % 2 := Int.sub_emod _ _ _
    rw [Int.mul_emod a d, Int.mul_emod b c, ← Int.sub_emod] at h1
    rw [← h1]; exact hdet
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd <;>
    (rw [ha, hb, hc, hd] at hdet' ⊢; try omega)
  all_goals first | (norm_num; done) | (norm_num; ac_rfl)

/-- **THEOREM (Universal `χ_5`-Nebentypus Left-Twisted 1-Cocycle Law on ALL of `Γ_0(5)`):**
For EVERY `γ₁, γ₂ ∈ Γ_0(5)` (`5 ∣ γ₁.c`), `F_chi5 (γ₁ * γ₂) = F_chi5 γ₁ + χ_5(γ₁.d) • F_chi5 γ₂`! -/
theorem X1_5_chi5_left_twisted_cocycle (γ₁ γ₂ : SL2Z) (hγ₁ : (5 : ℤ) ∣ γ₁.c) :
    F_chi5 (γ₁ * γ₂) = F_chi5 γ₁ + smulV2 (chi5 γ₁.d) (F_chi5 γ₂) := by
  have hdet2 : (γ₁.a * γ₁.d - γ₁.b * γ₁.c) % 2 = 1 := by rw [γ₁.det_eq]; decide
  have hc5 : γ₁.c % 5 = 0 := Int.emod_eq_zero_of_dvd hγ₁
  have hd5 : γ₁.d % 5 = 1 ∨ γ₁.d % 5 = 2 ∨ γ₁.d % 5 = 3 ∨ γ₁.d % 5 = 4 := by
    have hdet5 : (γ₁.a * γ₁.d - γ₁.b * γ₁.c) % 5 = 1 := by rw [γ₁.det_eq]; decide
    have : (γ₁.a * γ₁.d) % 5 = 1 := by
      have h1 : (γ₁.a * γ₁.d - γ₁.b * γ₁.c) % 5 = ((γ₁.a * γ₁.d) % 5 - (γ₁.b * γ₁.c) % 5) % 5 := Int.sub_emod _ _ _
      rw [Int.mul_emod γ₁.b γ₁.c, hc5] at h1
      omega
    have hd_mod : γ₁.d % 5 = 0 ∨ γ₁.d % 5 = 1 ∨ γ₁.d % 5 = 2 ∨ γ₁.d % 5 = 3 ∨ γ₁.d % 5 = 4 := by omega
    rcases hd_mod with h0 | h1 | h2 | h3 | h4
    · rw [Int.mul_emod, h0] at this; norm_num at this
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  have h_orb : ∀ q2 : ℤ,
      cocycleX1_5.sumOrb (orb5_q q2) (γ₁ * γ₂) =
        cocycleX1_5.sumOrb (orb5_q q2) γ₁ + cocycleX1_5.sumOrb (orb5_q ((q2 * γ₁.d) % 5)) γ₂ := by
    intro q2
    simp only [SL2ZCocycleData.sumOrb, orb5_q, List.foldl_cons, List.foldl_nil, zero_add]
    rw [X1_5_cocycle_mul, X1_5_cocycle_mul, X1_5_cocycle_mul]
    rw [matAct5_eq_enc, matAct5_eq_enc, matAct5_eq_enc]
    have hq1 : (γ₁.a * 0 + γ₁.c * q2) % 5 = 0 % 5 := by
      rw [mul_zero, zero_add, Int.mul_emod, hc5]; norm_num
    have hq2 : (γ₁.b * 0 + γ₁.d * q2) % 5 = ((q2 * γ₁.d) % 5) % 5 := by
      rw [mul_zero, zero_add, mul_comm, Int.emod_emod]
    have m1 : encStateZ 5 (by decide) (γ₁.a * 0 + γ₁.c * 1) (γ₁.b * 0 + γ₁.d * 1)
        (γ₁.a * 0 + γ₁.c * q2) (γ₁.b * 0 + γ₁.d * q2) =
        encStateZ 5 (by decide) γ₁.c γ₁.d 0 ((q2 * γ₁.d) % 5) :=
      encStateZ_congr 5 (by decide) _ _ _ _ _ _ _ _ (by ring_nf) (by ring_nf) hq1 hq2
    have m2 : encStateZ 5 (by decide) (γ₁.a * 1 + γ₁.c * 0) (γ₁.b * 1 + γ₁.d * 0)
        (γ₁.a * 0 + γ₁.c * q2) (γ₁.b * 0 + γ₁.d * q2) =
        encStateZ 5 (by decide) γ₁.a γ₁.b 0 ((q2 * γ₁.d) % 5) :=
      encStateZ_congr 5 (by decide) _ _ _ _ _ _ _ _ (by ring_nf) (by ring_nf) hq1 hq2
    have m3 : encStateZ 5 (by decide) (γ₁.a * 1 + γ₁.c * 1) (γ₁.b * 1 + γ₁.d * 1)
        (γ₁.a * 0 + γ₁.c * q2) (γ₁.b * 0 + γ₁.d * q2) =
        encStateZ 5 (by decide) (γ₁.a + γ₁.c) (γ₁.b + γ₁.d) 0 ((q2 * γ₁.d) % 5) :=
      encStateZ_congr 5 (by decide) _ _ _ _ _ _ _ _ (by ring_nf) (by ring_nf) hq1 hq2
    rw [m1, m2, m3]
    have hp := sumOrb_orb5_perm γ₂ γ₁.a γ₁.b γ₁.c γ₁.d hdet2 ((q2 * γ₁.d) % 5)
    simp only [SL2ZCocycleData.sumOrb, orb5_q, List.foldl_cons, List.foldl_nil, zero_add] at hp
    have hp1 := congrArg Prod.fst hp
    have hp2 := congrArg Prod.snd hp
    simp only [Prod.fst_add, Prod.snd_add] at hp1 hp2
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> linarith
  unfold F_chi5
  rw [h_orb 1, h_orb 2, h_orb 3, h_orb 4]
  have h1 : (1 * γ₁.d) % 5 = γ₁.d % 5 := by simp
  have h2 : (2 * γ₁.d) % 5 = (2 * (γ₁.d % 5)) % 5 := by rw [Int.mul_emod]; simp
  have h3 : (3 * γ₁.d) % 5 = (3 * (γ₁.d % 5)) % 5 := by rw [Int.mul_emod]; simp
  have h4 : (4 * γ₁.d) % 5 = (4 * (γ₁.d % 5)) % 5 := by rw [Int.mul_emod]; simp
  rw [h1, h2, h3, h4]
  rcases hd5 with hd | hd | hd | hd <;>
    (unfold chi5; rw [hd]; norm_num; ext <;> simp [smulV2] <;> ring)


/-! ### 4c. Universal `(V_2 - 2)` Smoothing Identity, Twisted `U_p` Well-Definedness & Exact Kernel `DR_m` -/

/-- **THEOREM (Universal `(V_2 - 2)` Stabilization Identity for `DR_{2m} - 2 DR_m - DR_2`):**
For ANY function `Φ` on matrices, the `ℓ = 2`-smoothed combination
`DR_{2m} - 2 DR_m - DR_2` equals the exact `(V_2 - 2)`-stabilized Dedekind–Rademacher
homomorphism `DR_m(δ_2 γ δ_2^{-1}) - 2 DR_m(γ)` identically! -/
theorem dr_ell2_eq_V2_minus_2 {R : Type*} [CommRing R] (φ_1 φ_2 φ_m φ_2m : R) :
    (φ_2m - φ_1) - 2 * (φ_m - φ_1) - (φ_2 - φ_1) = (φ_2m - φ_2) - 2 * (φ_m - φ_1) := by
  ring

/-- **THEOREM (Universal Twisted `U_p` Preservation for Left-Twisted `χ`-Cocycles):**
If `F : H → M` is a left-twisted `χ`-cocycle (`F (γ₁ * γ₂) = F γ₁ + χ γ₁ • F γ₂`),
and the coset family `γ_a` satisfies `(γ₁ * γ₂)_a = (γ₁)_a * (γ₂)_{π γ₁ a}` with
`χ ((γ₁)_a) = χ γ₁` for all `a`, then `(U F)(γ) = ∑_{a : Fin p} F (γ_a)` is again a
left-twisted `χ`-cocycle! -/
theorem twisted_Up_preserves_cocycle {H M : Type*} [Monoid H] [AddCommGroup M]
    {p : ℕ} (χ : H → ℤ) (coset : H → Fin p → H) (perm : H → Equiv.Perm (Fin p))
    (h_coset_mul : ∀ γ₁ γ₂ a, coset (γ₁ * γ₂) a = coset γ₁ a * coset γ₂ (perm γ₁ a))
    (h_chi_inv : ∀ γ a, χ (coset γ a) = χ γ)
    (F : H → M) (hF : ∀ γ₁ γ₂, F (γ₁ * γ₂) = F γ₁ + χ γ₁ • F γ₂)
    (γ₁ γ₂ : H) :
    (∑ a : Fin p, F (coset (γ₁ * γ₂) a)) =
      (∑ a : Fin p, F (coset γ₁ a)) + χ γ₁ • (∑ a : Fin p, F (coset γ₂ a)) := by
  have h1 : (∑ a : Fin p, F (coset (γ₁ * γ₂) a)) =
      ∑ a : Fin p, (F (coset γ₁ a) + χ γ₁ • F (coset γ₂ (perm γ₁ a))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h_coset_mul, hF, h_chi_inv]
  rw [h1, Finset.sum_add_distrib, ← Finset.smul_sum]
  congr 2
  exact Equiv.sum_comp (perm γ₁) (fun b => F (coset γ₂ b))

/-- **THEOREM (Universal Twisted `U_p` Action on Coboundaries):**
For any twisted coboundary `B_m(γ) = (χ γ - 1) • m` with `χ (coset γ a) = χ γ`,
`(U B_m)(γ) = p • B_m(γ) = B_{p • m}(γ)`, so `U` descends to twisted cohomology `H^1(H, M(χ))`. -/
theorem twisted_Up_on_coboundary {H M : Type*} [AddCommGroup M]
    {p : ℕ} (χ : H → ℤ) (coset : H → Fin p → H)
    (h_chi_inv : ∀ γ a, χ (coset γ a) = χ γ)
    (m : M) (γ : H) :
    (∑ a : Fin p, (χ (coset γ a) - 1) • m) = (χ γ - 1) • ((p : ℤ) • m) := by
  have h1 : (∑ a : Fin p, (χ (coset γ a) - 1) • m) = ∑ _a : Fin p, (χ γ - 1) • m :=
    Finset.sum_congr rfl fun a _ => by rw [h_chi_inv]
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul]

/-- Exact integer numerator of `c^2 * Φ(a, b, c, d)` for `c > 0` from the literal Dedekind sum
`12 s(d, c) = (6 / c^2) ∑_{k=1}^{c-1} k (2 ((d k) mod c) - c)`. -/
def rademacherPhiPosNum (a c d : ℤ) : ℤ :=
  let cn := c.toNat
  let s := (List.range cn).foldl (fun acc k =>
    if k == 0 then acc else acc + (k : ℤ) * (2 * ((d * (k : ℤ)) % c) - c)) 0
  c * (a + d) - 6 * s

/-- Exact Rademacher integer Dedekind function `Φ(M) ∈ ℤ` computed directly from its definition
(with exact zero-remainder check on `c^2` for `c ≠ 0`). -/
def rademacherPhiZ (a b c d : ℤ) : Option ℤ :=
  if c == 0 then
    if a == 1 then some b else if a == -1 then some (-b) else none
  else
    let (a', c', d') := if c > 0 then (a, c, d) else (-a, -c, -d)
    let num := rademacherPhiPosNum a' c' d'
    let den := c' * c'
    if num % den == 0 then some (num / den) else none

/-- Exact Dedekind–Rademacher homomorphism `DR_m(M) = Φ(a, m b, c / m, d) - Φ(a, b, c, d)`
computed directly inside the Lean 4 kernel from `rademacherPhiZ` (returns `none` if `m ∤ c`). -/
def drHom (m : ℤ) (M : SL2Z) : Option ℤ :=
  if M.c % m != 0 then none
  else
    match rademacherPhiZ M.a (m * M.b) (M.c / m) M.d, rademacherPhiZ M.a M.b M.c M.d with
    | some v1, some v2 => some (v1 - v2)
    | _, _ => none

def orb6_ord6 : List (Fin 144) := [encStateZ 6 (by decide) 0 1 0 1, encStateZ 6 (by decide) 0 1 0 5]
def orb6_ord3 : List (Fin 144) := [encStateZ 6 (by decide) 0 1 0 2, encStateZ 6 (by decide) 0 1 0 4]
def orb6_ord2 : List (Fin 144) := [encStateZ 6 (by decide) 0 1 0 3]

def orb10 : List (Fin 100) :=
  [encStateZ 5 (by decide) 0 1 0 1, encStateZ 5 (by decide) 0 1 0 2,
   encStateZ 5 (by decide) 0 1 0 3, encStateZ 5 (by decide) 0 1 0 4]

/-- Fast kernel evaluators for `cocycleX1_5`, `cocycleX1_6`, `cocycleX1_7` using `Paper7.factorSL2ZFuel`. -/
def evalX1_5Fast (fuel : Nat) (orb : List (Fin 100)) (M : SL2Z) : Option V2 :=
  (factorSL2ZFuel fuel M.a M.b M.c M.d).map (fun w =>
    orb.foldl (fun acc x => acc + cocycleX1_5.evalWord w x) (0 : V2))

def evalX1_6Fast (fuel : Nat) (orb : List (Fin 144)) (M : SL2Z) : Option V3 :=
  (factorSL2ZFuel fuel M.a M.b M.c M.d).map (fun w =>
    orb.foldl (fun acc x => acc + cocycleX1_6.evalWord w x) (0 : V3))

def evalX1_7Fast (fuel : Nat) (orb : List (Fin 196)) (M : SL2Z) : Option V4 :=
  (factorSL2ZFuel fuel M.a M.b M.c M.d).map (fun w =>
    orb.foldl (fun acc x => acc + cocycleX1_7.evalWord w x) (0 : V4))

private lemma evalX1_5Fast_sound (fuel : Nat) (orb : List (Fin 100)) (M : SL2Z) (v : V2)
    (h : evalX1_5Fast fuel orb M = some v) : cocycleX1_5.sumOrb orb M = v := by
  unfold evalX1_5Fast at h
  cases hw : factorSL2ZFuel fuel M.a M.b M.c M.d with
  | none => simp [hw] at h
  | some w =>
    simp only [hw, Option.map_some, Option.some.injEq] at h
    unfold SL2ZCocycleData.sumOrb SL2ZCocycleData.evalMat
    rw [factorSL2ZFuel_sound fuel M w hw, h]

private lemma evalX1_6Fast_sound (fuel : Nat) (orb : List (Fin 144)) (M : SL2Z) (v : V3)
    (h : evalX1_6Fast fuel orb M = some v) : cocycleX1_6.sumOrb orb M = v := by
  unfold evalX1_6Fast at h
  cases hw : factorSL2ZFuel fuel M.a M.b M.c M.d with
  | none => simp [hw] at h
  | some w =>
    simp only [hw, Option.map_some, Option.some.injEq] at h
    unfold SL2ZCocycleData.sumOrb SL2ZCocycleData.evalMat
    rw [factorSL2ZFuel_sound fuel M w hw, h]

private lemma evalX1_7Fast_sound (fuel : Nat) (orb : List (Fin 196)) (M : SL2Z) (v : V4)
    (h : evalX1_7Fast fuel orb M = some v) : cocycleX1_7.sumOrb orb M = v := by
  unfold evalX1_7Fast at h
  cases hw : factorSL2ZFuel fuel M.a M.b M.c M.d with
  | none => simp [hw] at h
  | some w =>
    simp only [hw, Option.map_some, Option.some.injEq] at h
    unfold SL2ZCocycleData.sumOrb SL2ZCocycleData.evalMat
    rw [factorSL2ZFuel_sound fuel M w hw, h]

/-! ### 4d. Certified Schreier Generator Tables & Exact Linear-Algebraic Descent (`Γ_0(6), Γ_0(10), Γ_0(5), Γ_0(14)`) -/

def schreierGens6 : List SL2Z := [
  ⟨1, 1, 0, 1, by decide⟩,
  ⟨1, 0, -6, 1, by decide⟩,
  ⟨-1, -1, 0, -1, by decide⟩,
  ⟨5, 2, 12, 5, by decide⟩,
  ⟨-7, -2, 18, 5, by decide⟩
]

def schreierGens10 : List SL2Z := [
  ⟨1, 1, 0, 1, by decide⟩,
  ⟨-3, -1, 10, 3, by decide⟩,
  ⟨1, 0, -10, 1, by decide⟩,
  ⟨3, -1, 10, -3, by decide⟩,
  ⟨-1, -1, 0, -1, by decide⟩,
  ⟨9, 4, 20, 9, by decide⟩,
  ⟨-17, -3, 40, 7, by decide⟩
]

def schreierGens5 : List SL2Z := [
  ⟨1, 1, 0, 1, by decide⟩,
  ⟨-2, -1, 5, 2, by decide⟩,
  ⟨1, 0, -5, 1, by decide⟩,
  ⟨2, -1, 5, -2, by decide⟩,
  ⟨-1, -1, 0, -1, by decide⟩
]

/-- **THEOREM (`X_1(6)` Exact Eisenstein Descent on All 5 Schreier Generators of `Γ_0(6)`):**
Evaluates `Paper7.cocycleX1_6` directly on `orb6_ord6`, `orb6_ord3`, `orb6_ord2` AND evaluates
the literal kernel Dedekind–Rademacher functions `drHom 2`, `drHom 3`, `drHom 6` across all
`5` Schreier generators of `Γ_0(6)`, proving all three full linear decompositions
`S_ord6 = 6 (DR_2 + DR_3 + DR_6)`, `S_ord3 = 12 DR_3 - 24 DR_6`, `S_ord2 = 6 DR_2`,
and `-2 * S_ord6 - S_ord3 = 72 * phi_{3,[2]}^DD`! -/
theorem X1_6_schreier_eisenstein_descent :
    let dr2 : List ℤ := [1, -3, 1, 4, -1]
    let dr3 : List ℤ := [2, -4, 2, 0, 4]
    let dr6 : List ℤ := [5, -5, 5, 4, 1]
    let phi3 : List ℤ := [0, 1, 0, 0, -1]
    (schreierGens6.map (drHom 2) = dr2.map some) ∧
    (schreierGens6.map (drHom 3) = dr3.map some) ∧
    (schreierGens6.map (drHom 6) = dr6.map some) ∧
    (schreierGens6.map (fun g => (cocycleX1_6.sumOrb orb6_ord6 g).1) =
      List.zipWith3 (fun a b c => 6 * (a + b + c)) dr2 dr3 dr6) ∧
    (schreierGens6.map (fun g => (cocycleX1_6.sumOrb orb6_ord3 g).1) =
      List.zipWith (fun b c => 12 * b - 24 * c) dr3 dr6) ∧
    (schreierGens6.map (fun g => (cocycleX1_6.sumOrb orb6_ord2 g).1) =
      dr2.map (fun a => 6 * a)) ∧
    (List.zipWith (fun a b => -2 * a - b) [48, -72, 48, 48, 24] [-96, 72, -96, -96, 24] =
      phi3.map (fun x => 72 * x)) ∧
    (List.zipWith3 (fun a b c => c - 2 * b - a) dr2 dr3 dr6 = phi3.map (fun x => 6 * x)) := by
  have haux : ∀ (orb : List (Fin 144)) (ls : List SL2Z) (vs : List ℤ),
      ls.length = vs.length →
      (ls.zip vs).all (fun p => (evalX1_6Fast 16 orb p.1).map Prod.fst == some p.2) = true →
      ls.map (fun g => (cocycleX1_6.sumOrb orb g).1) = vs := by
    intro orb ls vs hl hall
    induction ls generalizing vs with
    | nil => cases vs with | nil => rfl | cons _ _ => simp at hl
    | cons a as ih =>
      cases vs with
      | nil => simp at hl
      | cons b bs =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
        simp only [List.map_cons, List.cons.injEq]
        refine ⟨?_, ih bs (by simpa using hl) hall.2⟩
        cases hev : evalX1_6Fast 16 orb a with
        | none => simp [hev] at hall
        | some v =>
          have hv := evalX1_6Fast_sound 16 orb a v hev
          simp [hev] at hall
          rw [hv, hall.1]
  refine ⟨by decide, by decide, by decide,
          (haux orb6_ord6 schreierGens6 [48, -72, 48, 48, 24] (by decide) (by decide)).trans (by decide),
          (haux orb6_ord3 schreierGens6 [-96, 72, -96, -96, 24] (by decide) (by decide)).trans (by decide),
          (haux orb6_ord2 schreierGens6 [6, -18, 6, 24, -6] (by decide) (by decide)).trans (by decide),
          by decide, by decide⟩

/-- **THEOREM (`X_1(5)` Exact Eisenstein Descent on All 7 Schreier Generators of `Γ_0(10)`):**
Evaluates `Paper7.cocycleX1_5` directly on `orb10` AND evaluates the literal kernel functions
`drHom 2`, `drHom 5`, `drHom 10` across all `7` Schreier generators of `Γ_0(10)`, proving both
full coordinate decompositions (`3 c_0 = 15 DR_2 + 15 DR_5 + 5 DR_10`,
`3 c_1 = -5 DR_2 + 5 DR_5 - 15 DR_10`) and `-(c_0 + c_1) = 40 * phi_{5,[2]}^DD`! -/
theorem X1_5_schreier_eisenstein_descent :
    let exp10 : List V2 := [(40, -40), (0, 0), (-80, 40), (0, 0), (40, -40), (40, -40), (40, 0)]
    let dr2 : List ℤ := [1, 0, -5, 0, 1, 6, -1]
    let dr5 : List ℤ := [4, 0, -8, 0, 4, 0, 8]
    let dr10 : List ℤ := [9, 0, -9, 0, 9, 6, 3]
    let phi5 : List ℤ := [0, 0, 1, 0, 0, 0, -1]
    (schreierGens10.map (drHom 2) = dr2.map some) ∧
    (schreierGens10.map (drHom 5) = dr5.map some) ∧
    (schreierGens10.map (drHom 10) = dr10.map some) ∧
    (schreierGens10.map (cocycleX1_5.sumOrb orb10) = exp10) ∧
    (exp10.map (fun v => 3 * v.1) = List.zipWith3 (fun a b c => 15 * a + 15 * b + 5 * c) dr2 dr5 dr10) ∧
    (exp10.map (fun v => 3 * v.2) = List.zipWith3 (fun a b c => -5 * a + 5 * b - 15 * c) dr2 dr5 dr10) ∧
    (exp10.map (fun v => -(v.1 + v.2)) = phi5.map (fun x => 40 * x)) ∧
    (List.zipWith3 (fun a b c => c - 2 * b - a) dr2 dr5 dr10 = phi5.map (fun x => 12 * x)) := by
  have haux : ∀ (ls : List SL2Z) (vs : List V2),
      ls.length = vs.length →
      (ls.zip vs).all (fun p => evalX1_5Fast 16 orb10 p.1 == some p.2) = true →
      ls.map (cocycleX1_5.sumOrb orb10) = vs := by
    intro ls vs hl hall
    induction ls generalizing vs with
    | nil => cases vs with | nil => rfl | cons _ _ => simp at hl
    | cons a as ih =>
      cases vs with
      | nil => simp at hl
      | cons b bs =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨evalX1_5Fast_sound 16 orb10 a b hall.1, ih bs (by simpa using hl) hall.2⟩
  refine ⟨by decide, by decide, by decide,
          haux schreierGens10 [(40, -40), (0, 0), (-80, 40), (0, 0), (40, -40), (40, -40), (40, 0)]
            (by decide) (by decide), by decide, by decide, by decide, by decide⟩

/-- Fast kernel evaluator for `F_chi5` via `Paper7.factorSL2ZFuel`. -/
def evalF_chi5Fast (fuel : Nat) (M : SL2Z) : Option V2 :=
  (factorSL2ZFuel fuel M.a M.b M.c M.d).map (fun w =>
    let s (q2 : ℤ) := (orb5_q q2).foldl (fun acc x => acc + cocycleX1_5.evalWord w x) (0 : V2)
    s 1 + smulV2 (-1) (s 2) + smulV2 (-1) (s 3) + s 4)

private lemma evalF_chi5Fast_sound (fuel : Nat) (M : SL2Z) (v : V2)
    (h : evalF_chi5Fast fuel M = some v) : F_chi5 M = v := by
  unfold evalF_chi5Fast at h
  cases hw : factorSL2ZFuel fuel M.a M.b M.c M.d with
  | none => simp [hw] at h
  | some w =>
    simp only [hw, Option.map_some, Option.some.injEq] at h
    unfold F_chi5 SL2ZCocycleData.sumOrb SL2ZCocycleData.evalMat
    rw [factorSL2ZFuel_sound fuel M w hw, h]

/-- **THEOREM (`X_1(5)` `χ_5`-Nebentypus Splitting on All 5 Schreier Generators of `Γ_0(5)`):**
Evaluates `F_chi5` directly from `Paper7.cocycleX1_5` on all `5` Schreier generators of `Γ_0(5)`
and certifies exact cleared-denominator divisibility by `40` for both critical-slope
(`F_0 - F_1 = 40 * ψ_crt`) and ordinary (`F_0 - 3 F_1 = 40 * (ψ_ord + (χ_5(d) - 1))`) projections. -/
theorem X1_5_chi5_schreier_splitting :
    let exp5 : List V2 := [(40, 40), (-80, -40), (-120, -40), (80, 40), (40, 40)]
    let chi5_d : List ℤ := [1, -1, 1, -1, 1]
    let psiCrt : List ℤ := [0, -1, -2, 1, 0]
    let psiOrd : List ℤ := [-2, 3, 0, 1, -2]
    (schreierGens5.map F_chi5 = exp5) ∧
    (schreierGens5.map (fun g => chi5 g.d) = chi5_d) ∧
    (exp5.map (fun v => v.1 - v.2) = psiCrt.map (fun x => 40 * x)) ∧
    (exp5.map (fun v => v.1 - 3 * v.2) =
      List.zipWith (fun x c => 40 * (x + (c - 1))) psiOrd chi5_d) := by
  have haux : ∀ (ls : List SL2Z) (vs : List V2),
      ls.length = vs.length →
      (ls.zip vs).all (fun p => evalF_chi5Fast 16 p.1 == some p.2) = true →
      ls.map F_chi5 = vs := by
    intro ls vs hl hall
    induction ls generalizing vs with
    | nil => cases vs with | nil => rfl | cons _ _ => simp at hl
    | cons a as ih =>
      cases vs with
      | nil => simp at hl
      | cons b bs =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨evalF_chi5Fast_sound 16 a b hall.1, ih bs (by simpa using hl) hall.2⟩
  refine ⟨haux schreierGens5 [(40, 40), (-80, -40), (-120, -40), (80, 40), (40, 40)]
            (by decide) (by decide), by decide, by decide, by decide⟩

set_option maxRecDepth 16000 in
/-- **THEOREM (`X_1(7)` Simultaneous Cuspidal + Eisenstein Splitting on All 10 Schreier Generators of `Γ_0(14)`):**
Evaluates `Paper7.cocycleX1_7` directly on `Paper7.orb14` AND evaluates the literal kernel
Dedekind–Rademacher functions `drHom 2`, `drHom 7`, `drHom 14` across all `10` generators of
`Paper7.schreierGens14`, proving ALL four full coordinate decompositions (`18 c_0`, `c_1`,
`18 c_2`, `c_2 + c_3 = 0`) and simultaneous extraction of `PhiE14a1` and `phi_{7,[2]}^DD`! -/
theorem X1_7_schreier_simultaneous_splitting :
    let exp14 : List V4 := [
      (56, 0, 56, -56),
      (-84, -56, -56, 56),
      (-84, -56, -56, 56),
      (84, 56, 56, -56),
      (28, 112, 56, -56),
      (56, 0, 56, -56),
      (56, 0, 56, -56),
      (-84, -56, -56, 56),
      (56, -56, 0, 0),
      (28, 56, 0, 0)
    ]
    let dr2 : List ℤ := [1, -4, -4, 4, 1, 1, 8, -4, 3, -4]
    let dr7 : List ℤ := [6, -6, -6, 6, 0, 6, 0, -6, 6, 6]
    let dr14 : List ℤ := [13, -10, -10, 10, 7, 13, 8, -10, 3, 2]
    let phi7 : List ℤ := [0, 1, 1, -1, 1, 0, 0, 1, -2, -1]
    (schreierGens14.map (drHom 2) = dr2.map some) ∧
    (schreierGens14.map (drHom 7) = dr7.map some) ∧
    (schreierGens14.map (drHom 14) = dr14.map some) ∧
    (schreierGens14.map (cocycleX1_7.sumOrb orb14) = exp14) ∧
    (exp14.map (fun v => 18 * v.1) =
      List.zipWith (fun u r => 168 * u + r) expectedSchreierVals14
        (List.zipWith3 (fun a b c => 119 * a + 133 * b + 7 * c) dr2 dr7 dr14)) ∧
    (exp14.map (fun v => v.2.1) = expectedSchreierVals14.map (fun x => 56 * x)) ∧
    (exp14.map (fun v => 18 * v.2.2.1) =
      List.zipWith (fun u r => 168 * u + r) expectedSchreierVals14
        (List.zipWith3 (fun a b c => 35 * a - 35 * b + 91 * c) dr2 dr7 dr14)) ∧
    (exp14.map (fun v => v.2.2.1 - v.1) = phi7.map (fun x => 28 * x)) ∧
    (exp14.map (fun v => v.2.2.1 + v.2.2.2) = List.replicate 10 0) ∧
    (List.zipWith3 (fun a b c => c - 2 * b - a) dr2 dr7 dr14 = phi7.map (fun x => 6 * x)) := by
  have haux : ∀ (ls : List SL2Z) (vs : List V4),
      ls.length = vs.length →
      (ls.zip vs).all (fun p => evalX1_7Fast 16 orb14 p.1 == some p.2) = true →
      ls.map (cocycleX1_7.sumOrb orb14) = vs := by
    intro ls vs hl hall
    induction ls generalizing vs with
    | nil => cases vs with | nil => rfl | cons _ _ => simp at hl
    | cons a as ih =>
      cases vs with
      | nil => simp at hl
      | cons b bs =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨evalX1_7Fast_sound 16 orb14 a b hall.1, ih bs (by simpa using hl) hall.2⟩
  refine ⟨by decide, by decide, by decide,
          haux schreierGens14 [
      (56, 0, 56, -56), (-84, -56, -56, 56), (-84, -56, -56, 56),
      (84, 56, 56, -56), (28, 112, 56, -56), (56, 0, 56, -56),
      (56, 0, 56, -56), (-84, -56, -56, 56), (56, -56, 0, 0), (28, 56, 0, 0)
    ] (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Edge potentials for group actions

An edge of the Bruhat–Tits tree is represented here by its associated ball.
The group acts on the left on edges and on the right on functions of edges.
The following descent uses one orbit up to reversal and the stabilizer test.
-/

section EdgePotential

variable {G E A : Type*} [Group G] [MulAction G E] [AddCommGroup A]

/-- The cocycle evaluated at the base edge is independent of the chosen transporter. -/
theorem edge_value_well_defined (c : G → E → A)
    (hc : ∀ g h e, c (g * h) e = c g (h • e) + c h e)
    (e₀ : E) (hst : ∀ g : G, g • e₀ = e₀ → c g e₀ = 0)
    {g h : G} (he : g • e₀ = h • e₀) :
    c g e₀ = c h e₀ := by
  have hs : (h⁻¹ * g) • e₀ = e₀ := by rw [mul_smul, he, inv_smul_smul]
  have h' := hc h (h⁻¹ * g) e₀
  rwa [mul_inv_cancel_left, hs, hst _ hs, add_zero] at h'

/-- If flips occur, oddness forces their base values to vanish too.
Only the two base orientations have to be fixed by the symmetry. -/
theorem edge_flip_vanishes (c : G → E → A)
    (hc : ∀ g h e, c (g * h) e = c g (h • e) + c h e)
    (e₀ e₁ : E) (hst : ∀ g : G, g • e₀ = e₀ → c g e₀ = 0)
    (J : E → E) (Jg : G → G) (hJ₀ : J e₀ = e₀) (hJ₁ : J e₁ = e₁)
    (hJg : ∀ (g : G) e, J (g • e) = Jg g • J e)
    (hJc : ∀ g e, c (Jg g) (J e) = -c g e)
    (hA : ∀ x : A, -x = x → x = 0) :
    ∀ g : G, g • e₀ = e₁ → c g e₀ = 0 := by
  intro g hg
  have he : Jg g • J e₀ = g • e₀ := by rw [← hJg, hg, hJ₁]
  rw [hJ₀] at he
  apply hA
  rw [← hJc, hJ₀]
  exact edge_value_well_defined c hc e₀ hst he

/-- A transporter to the reversed edge contributes with opposite sign.
The hypothesis on flips is vacuous for an action preserving vertex types. -/
theorem reversed_edge_value (c : G → E → A)
    (hc : ∀ g h e, c (g * h) e = c g (h • e) + c h e)
    (rev : E → E) (heq : ∀ (g : G) e, rev (g • e) = g • rev e)
    (hrev : ∀ g e, c g (rev e) = -c g e)
    (e₀ : E) (hflip : ∀ g : G, g • e₀ = rev e₀ → c g e₀ = 0)
    {g h : G} (he : g • e₀ = rev (h • e₀)) :
    c g e₀ = -c h e₀ := by
  have hs : (h⁻¹ * g) • e₀ = rev e₀ := by rw [mul_smul, he, heq, inv_smul_smul]
  have h' := hc h (h⁻¹ * g) e₀
  rwa [mul_inv_cancel_left, hs, hflip _ hs, add_zero, hrev] at h'

/-- There is a unique normalized antisymmetric potential whose right
coboundary is the given cocycle. Both orientations of an edge are allowed. -/
theorem edge_potential_existsUnique (c : G → E → A)
    (hc : ∀ g h e, c (g * h) e = c g (h • e) + c h e)
    (rev : E → E) (hr : Function.Involutive rev)
    (heq : ∀ (g : G) e, rev (g • e) = g • rev e)
    (hrev : ∀ g e, c g (rev e) = -c g e)
    (e₀ : E) (hst : ∀ g : G, g • e₀ = e₀ → c g e₀ = 0)
    (hflip : ∀ g : G, g • e₀ = rev e₀ → c g e₀ = 0)
    (hcover : ∀ e : E, ∃ g : G, g • e₀ = e ∨ g • e₀ = rev e) :
    ∃! f : E → A, f e₀ = 0 ∧ (∀ e, f (rev e) = -f e) ∧
        ∀ g : G, ∀ e, c g e = f (g • e) - f e := by
  choose r h using (fun e => hcover e)
  classical
  let f (e : E) := if r e • e₀ = e then c (r e) e₀ else -c (r e) e₀
  have pos (g : G) : f (g • e₀) = c g e₀ := by
    unfold f
    split
    · exact edge_value_well_defined c hc e₀ hst ‹_›
    · have h' := reversed_edge_value c hc rev heq hrev e₀ hflip ((h (g • e₀)).resolve_left ‹_›)
      rw [h', neg_neg]
  have neg (g : G) : f (rev (g • e₀)) = -c g e₀ := by
    unfold f
    split
    · exact reversed_edge_value c hc rev heq hrev e₀ hflip ‹_›
    · have h' := (h (rev (g • e₀))).resolve_left ‹_›
      rw [hr] at h'
      rw [edge_value_well_defined c hc e₀ hst h']
  have zero : f e₀ = 0 := by
    simpa only [one_smul, hst 1 (one_smul G e₀)] using pos 1
  refine ⟨f, ⟨zero, ?_, ?_⟩, ?_⟩
  · intro e
    obtain ⟨g, hg | hg⟩ := hcover e
    · rw [← hg, neg, pos]
    · rw [← hg, pos, show e = rev (g • e₀) from (by rw [hg, hr]), neg, neg_neg]
  · intro g e
    obtain ⟨k, hk | hk⟩ := hcover e
    · rw [← hk, ← mul_smul, pos, pos, hc, add_sub_cancel_right]
    · rw [show e = rev (k • e₀) from (by rw [hk, hr]), hrev, ← heq, ← mul_smul, neg, neg, hc]
      abel
  · rintro u ⟨hu, hr', hd⟩
    have hu' (g : G) : u (g • e₀) = c g e₀ := by rw [hd, hu, sub_zero]
    funext e
    obtain ⟨g, hg | hg⟩ := hcover e
    · rw [← hg, hu', pos]
    · rw [show e = rev (g • e₀) from (by rw [hg, hr]), hr', hu', neg]

/-- Oddness at the base edge propagates to the normalized potential through
the conjugating symmetry, also on the opposite orientation. -/
theorem edge_potential_odd (c : G → E → A) (f : E → A)
    (hd : ∀ (g : G) e, c g e = f (g • e) - f e)
    (rev : E → E) (hr : Function.Involutive rev)
    (hf : ∀ e, f (rev e) = -f e) (e₀ : E) (hf₀ : f e₀ = 0)
    (hcover : ∀ e : E, ∃ g : G, g • e₀ = e ∨ g • e₀ = rev e)
    (J : E → E) (Jg : G → G) (hJ₀ : J e₀ = e₀)
    (hJr : ∀ e, J (rev e) = rev (J e))
    (hJg : ∀ (g : G) e, J (g • e) = Jg g • J e)
    (hJc : ∀ g e, c (Jg g) (J e) = -c g e) :
    ∀ e, f (J e) = -f e := by
  have pos (g : G) : f (J (g • e₀)) = -f (g • e₀) := by
    have h := hJc g e₀
    rw [hd, hd, ← hJg, hJ₀, hf₀, sub_zero, sub_zero] at h
    exact h
  intro e
  obtain ⟨g, hg | hg⟩ := hcover e
  · rw [← hg, pos]
  · rw [show e = rev (g • e₀) from (by rw [hg, hr]), hJr, hf, hf, pos]

/-- At each vertex the potential has zero outgoing sum. It suffices that
each vertex orbit contain one vertex whose outgoing edges are permuted
by the odd symmetry. In particular there may be two vertex orbits. -/
theorem edge_potential_harmonic {V I : Type*} [MulAction G V] [Fintype I]
    (c : G → E → A) (f : E → A)
    (hd : ∀ (g : G) e, c g e = f (g • e) - f e)
    (out : V → I → E)
    (hperm : ∀ (g : G) v, ∃ π : I ≃ I, ∀ i, g • out v i = out (g • v) (π i))
    (hc : ∀ (g : G) v, ∑ i, c g (out v i) = 0)
    (J : E → E) (hodd : ∀ e, f (J e) = -f e)
    (hbase : ∀ v : V, ∃ (g : G) (u : V) (π : I ≃ I), g • u = v ∧
        ∀ i, J (out u i) = out u (π i))
    (hA : ∀ x : A, -x = x → x = 0) :
    ∀ v, ∑ i, f (out v i) = 0 := by
  intro v
  obtain ⟨g, u, π, rfl, hJ⟩ := hbase v
  have hu : ∑ i, f (out u i) = 0 := by
    apply hA
    rw [← Finset.sum_neg_distrib]
    simp_rw [← hodd, hJ]
    exact Equiv.sum_comp π (fun i => f (out u i))
  obtain ⟨σ, hσ⟩ := hperm g u
  have h := hc g u
  simp_rw [hd, hσ] at h
  rw [Finset.sum_sub_distrib, hu, sub_zero] at h
  exact (Equiv.sum_comp σ (fun i => f (out (g • u) i))).symm.trans h

end EdgePotential

end Paper9
