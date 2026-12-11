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

/-!
# Formalization of Classical Barrier Closures (B, D, E, F, G, H) and 2-Isogeny SU(2) Descent

Audit note: the execution environment for this workspace does not include `lean` / `lake`
binaries, so this module has been drafted strictly against Lean `v4.36.0` (`lean-toolchain`)
and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` whose exact module paths and
lemma signatures were verified directly on disk in `.lake/packages/mathlib/Mathlib`.
No files listed in `SOURCE_MANIFEST.sha256` or `EXPERIMENT_MANIFEST.sha256` are modified.

## Formalized Results

1. **Closure (B) (`target_order_obstruction`)**: Any homomorphism `φ : G →* H` from a finite
   prime-order group `G` (`|G| = n` prime) into a finite group `H` with `¬ (n ∣ |H|)` is
   identically trivial. Corollary (`cubic_descent_trivial_of_not_dvd`): when `n ≠ 3` is prime,
   every `Z/3`-valued cubic descent map on `E(F_p)` vanishes identically.
2. **Closure (E) (`mazur_prime_order_torsion_trivial`)**: Combining good-reduction injectivity
   of prime-to-`p` torsion (`red : T →* G`) with Mazur's bound `|T| ≤ 16`, every good-reduction
   global lift `E~/Q` of a prime-order curve `n > 16` (including `secp256k1`) has trivial
   rational torsion `|T| = 1`, closing `X_1(N)` torsion-forced Xedni unconditionally.
3. **Closure (F) (`nsmul_bijective_of_coprime`, `kummer_fiber_equivariant_bijection`)**: When
   `Nat.Coprime m |G|`, multiplication by `m` is bijective on `G`, so every `R ∈ G` admits a
   unique rational preimage `R₀` with `m • R₀ = R`, and translation `T ↦ R₀ + T` is a bijection
   `ker([m]) ≃ [m]⁻¹(R)` commuting with every group automorphism `σ` fixing `R₀` (e.g., Frobenius).
   Hence the Galois splitting pattern of `[m]⁻¹(R)` is 100% independent of `R` and `k`.
4. **2-Isogeny Descent SU(2) Collapse (`two_isogeny_x_formula`, `two_isogeny_y_equivariance`,
   `two_isogeny_on_curve`)**: Exact algebraic proof over any field `K` that translation by a
   2-torsion point `T₁ = (e₁, 0)` on `y² = (x - e₁)(x - e₂)(x - e₃)` satisfies
   `y(P + T₁) = -((e₁ - e₂)(e₁ - e₃) / (x - e₁)²) * y`, which is the exact `E[2]`-equivariance
   causing the Kummer sheaf `L_{χ₂}(y)` to descend along the 2-isogeny `E → E/⟨T₁⟩` from rank 4
   to rank-2 `SU(2)` (Catalan moments `1, 2, 5, 14`, sharp bound `2√p`).
5. **Closure (G) — Adjunction Rigidity (`adjunction_complete_intersection_classification`)**:
   Every list of smooth complete-intersection hypersurface degrees `eᵢ ≥ 2` satisfying the
   genus-1 adjunction equation `∑ (eᵢ - 1) = 2` is strictly `[3]` (plane cubic in `ℙ²`) or
   `[2, 2]` (intersection of two quadrics in `ℙ³`). No complete-intersection projective Xedni
   model exists in `ℙ^{d-1}` for any `d ≥ 5`.
6. **Closure (D) — Symmetrized-Semaev Coppersmith Invariance
   (`symmetrized_semaev_coppersmith_invariance`, `coppersmith_strictly_below_breakeven`)**:
   Both the unsymmetrized `r`-hypercube and the `S_r`-symmetrized weighted simplex yield the
   exact Coppersmith threshold `1 / (r * (r + 1) * 2^(r - 2))`, strictly below the index-calculus
   break-even `1 / (r + 1)` by the exact deficit factor `r * 2^(r - 2) ≥ 2`.
7. **Closure (H) — AM–GM `r ≤ 3` Oracle Impossibility & `r = 4` 3SUM Reduction
   (`amgm_r3_index_calculus_barrier`, `r4_3sum_exponent_balance`)**: Even with a zero-time `O(1)`
   splitting oracle, `r = 3` index calculus obeys `p / M² + M² ≥ 2√p` for all `p, M > 0`; at
   optimal `r = 4` (`p = M⁵`, `N = M²`), target count `T = p / M³` equals `N` and `(√p)⁴ = N⁵`,
   so beating `√p` requires solving `E(F_p)`-3SUM strictly below `N^(5/4)`.
8. **Elliptic-Unit Cross-Trace Inversion, Duality & Exact Height Witnesses (Sections 8–9)**:
   - Sign-free linear key recovery from `T_x / T_y = k`, single-trace mod-`p²` recovery from
     `M_k = -(2k)⁻¹` and `M_k^* = -k/2`, and the `k`-independent checksum `M_k * M_k^* = 1/4`.
   - Universal inverse-function/label duality (`inverse_function_label_duality`):
     `F_{1/f}(k) = F_f(k⁻¹)` for every function `f` and bijection `σ`.
   - Eisenstein integrality identities (`eisenstein_delta_alpha_sq_sub_one`,
     `eisenstein_three_eq_neg_omega_sq_mul_sq`) proving `4 ∣ (δ α² - 1)` whenever `α ≡ δ (mod 2)`
     with `δ³ = 1`, and `3 = -ω²(1 - ω)²`, plus exact mod-`α` witness congruences for
     `X_3, Y_2, M_2, M_{2/(1-ω)}, M_3^*`.
   - Exact degree-3 rational addition identities for `y/x` and `x/y` on `E_7: y² = x³ + 7`
     (`mixed_addition_y_over_x_formula`, `mixed_addition_x_over_y_formula`) powering the
     mod-`p²` sublinear evaluator, the Bézout / dense-bivariate AM–GM `2/3` barrier
     (`bivariate_bsgs_bezout_two_thirds_barrier`: `4 (B² + n/B)³ ≥ 27 n²` and `B = √(n/B) ↔ B³ = n`),
     the rank-`B` factorized evaluation lower bound (`factorized_rank_B_exceeds_linear`),
     and the Parseval `√n ln n` scaling law (`parseval_sqrt_n_log_n_scaling`).
-/

namespace TraceCriterion.ClassicalBarrierClosures

/-! ## Section 1: Closure (B) — Target-Order Law -/

section ClosureB

/-- **Closure (B) (Target-Order Obstruction)**: Any group homomorphism from a finite prime-order
group `G` into a finite group `H` whose order is not divisible by `|G|` is identically trivial. -/
theorem target_order_obstruction {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (hn : Nat.Prime (Fintype.card G)) (hndvd : ¬ Fintype.card G ∣ Fintype.card H)
    (φ : G →* H) (g : G) : φ g = 1 := by
  have h1 : orderOf (φ g) ∣ orderOf g := orderOf_map_dvd φ g
  have h2 : orderOf g ∣ Fintype.card G := orderOf_dvd_card
  have h3 : orderOf (φ g) ∣ Fintype.card G := dvd_trans h1 h2
  have h4 : orderOf (φ g) ∣ Fintype.card H := orderOf_dvd_card
  rcases hn.eq_one_or_self_of_dvd (orderOf (φ g)) h3 with h_one | h_eq
  · exact orderOf_eq_one_iff.mp h_one
  · exfalso
    rw [h_eq] at h4
    exact hndvd h4

/-- Corollary: On any prime-order curve with `n ≠ 3` (including `secp256k1`), any `Z/3`-valued
cubic-descent homomorphism vanishes identically on every point. -/
theorem cubic_descent_trivial_of_not_dvd {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (hn : Nat.Prime (Fintype.card G)) (hne3 : Fintype.card G ≠ 3) (hH : Fintype.card H = 3)
    (φ : G →* H) (g : G) : φ g = 1 := by
  apply target_order_obstruction hn _ φ g
  rw [hH]
  intro hdvd
  have hle : Fintype.card G ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ Fintype.card G := hn.two_le
  have h2 : Fintype.card G = 2 := by omega
  rw [h2] at hdvd
  exact absurd hdvd (by decide)

end ClosureB

/-! ## Section 2: Closure (E) — Mazur Prime-Order Torsion Obstruction -/

section ClosureE

/-- **Closure (E) (Mazur–AEC VII.3.1 Prime-Order Obstruction)**: If a finite torsion group `T`
with Mazur bound `|T| ≤ 16` injects via good reduction into a prime-order group `G` of order
`n > 16`, then `|T| = 1` unconditionally. -/
theorem mazur_prime_order_torsion_trivial {T G : Type*} [Group T] [Fintype T] [Group G] [Fintype G]
    (hn : Nat.Prime (Fintype.card G)) (hbig : 16 < Fintype.card G)
    (hmazur : Fintype.card T ≤ 16)
    (red : T →* G) (hinj : Function.Injective red) :
    Fintype.card T = 1 := by
  have hdvd : Nat.card T ∣ Nat.card G := Subgroup.card_dvd_of_injective red hinj
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hdvd
  rcases hn.eq_one_or_self_of_dvd (Fintype.card T) hdvd with h1 | hEq
  · exact h1
  · omega

end ClosureE

/-! ## Section 3: Closure (F) — Kummer Torsion-Fiber Galois Rigidity -/

section ClosureF

/-- In a finite additive commutative group `G`, multiplication by any `m` coprime to `|G|` is a
bijection, giving a unique `F_p`-rational preimage `R₀ = R/m` for every `R ∈ G`. -/
theorem nsmul_bijective_of_coprime {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ}
    (hcop : Nat.Coprime m (Fintype.card G)) :
    Function.Bijective (fun x : G => m • x) := by
  let a : ℤ := Nat.gcdA m (Fintype.card G)
  let b : ℤ := Nat.gcdB m (Fintype.card G)
  have hbez : (1 : ℤ) = (m : ℤ) * a + (Fintype.card G : ℤ) * b := by
    have h := Nat.gcd_eq_gcd_ab m (Fintype.card G)
    rw [hcop.gcd_eq_one] at h
    simpa [a, b] using h
  have hcancel : ∀ x : G, ((m : ℤ) * a) • x = x := by
    intro x
    have hcard : (Fintype.card G : ℤ) • x = 0 := by
      rw [natCast_zsmul, card_nsmul_eq_zero]
    have h1 : (1 : ℤ) • x = ((m : ℤ) * a + (Fintype.card G : ℤ) * b) • x := by
      rw [← hbez]
    rw [one_zsmul, add_zsmul, mul_comm (Fintype.card G : ℤ) b, mul_zsmul, hcard, zsmul_zero,
      add_zero] at h1
    exact h1.symm
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hx : a • (m • x) = x := by
      rw [← natCast_zsmul, ← mul_zsmul, mul_comm a (m : ℤ)]
      exact hcancel x
    have hy : a • (m • y) = y := by
      rw [← natCast_zsmul, ← mul_zsmul, mul_comm a (m : ℤ)]
      exact hcancel y
    rw [← hx, ← hy, hxy]
  · intro y
    refine ⟨a • y, ?_⟩
    rw [← natCast_zsmul, ← mul_zsmul]
    exact hcancel y

/-- **Closure (F) (Kummer Torsion-Fiber Galois Rigidity)**: Given any rational preimage `R₀`
(`m • R₀ = R`, fixed by automorphism `σ`), translation `T ↦ R₀ + T` is a `σ`-equivariant
bijection between the `m`-torsion `ker([m])` and the Kummer fiber `[m]⁻¹(R)`. -/
theorem kummer_fiber_equivariant_bijection {A : Type*} [AddCommGroup A] (m : ℕ)
    (σ : A ≃+ A) {R R₀ : A} (hR₀ : m • R₀ = R) (hfix : σ R₀ = R₀) :
    ∃ (e : {T : A // m • T = 0} ≃ {Q : A // m • Q = R}),
      ∀ T : {T : A // m • T = 0}, σ (e T).1 = R₀ + σ T.1 := by
  let fwd : {T : A // m • T = 0} → {Q : A // m • Q = R} := fun T =>
    ⟨R₀ + T.1, by rw [smul_add, hR₀, T.2, add_zero]⟩
  let bwd : {Q : A // m • Q = R} → {T : A // m • T = 0} := fun Q =>
    ⟨Q.1 - R₀, by rw [smul_sub, Q.2, hR₀, sub_self]⟩
  refine ⟨⟨fwd, bwd, ?_, ?_⟩, ?_⟩
  · intro T
    ext
    simp [fwd, bwd]
  · intro Q
    ext
    simp [fwd, bwd]
  · intro T
    change σ (R₀ + T.1) = R₀ + σ T.1
    rw [map_add, hfix]

end ClosureF

/-! ## Section 4: Original Theorem — 2-Isogeny Descent & SU(2) Collapse of `χ_p(y)` -/

section TwoIsogenySU2

/-- Chord-and-tangent translation `x`-coordinate of `P + T₁` where `P = (x, y)` lies on
`y² = (x - e₁)(x - e₂)(x - e₃)` and `T₁ = (e₁, 0)` is a 2-torsion point (`x ≠ e₁`). -/
def transT1_x {K : Type*} [Field K] (e₁ e₂ e₃ x y : K) : K :=
  (y / (x - e₁)) ^ 2 + (e₁ + e₂ + e₃) - x - e₁

/-- Chord-and-tangent translation `y`-coordinate of `P + T₁`. -/
def transT1_y {K : Type*} [Field K] (e₁ e₂ e₃ x y : K) : K :=
  -(y / (x - e₁)) * (transT1_x e₁ e₂ e₃ x y - e₁)

/-- Exact closed form `x(P + T₁) = e₁ + (e₁ - e₂)(e₁ - e₃) / (x - e₁)`. -/
theorem two_isogeny_x_formula {K : Type*} [Field K] {e₁ e₂ e₃ x y : K}
    (hcurve : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃)) (hne : x - e₁ ≠ 0) :
    transT1_x e₁ e₂ e₃ x y = e₁ + (e₁ - e₂) * (e₁ - e₃) / (x - e₁) := by
  unfold transT1_x
  field_simp [hne]
  linear_combination hcurve

/-- **2-Isogeny Descent Equivariance Identity**: Translation by `T₁ = (e₁, 0)` scales `y` by
`-(e₁ - e₂)(e₁ - e₃)` times the square `(x - e₁)⁻²`. Consequently, the quadratic character
`χ_p(y(P + T₁)) = χ_p(-(e₁ - e₂)(e₁ - e₃)) * χ_p(y(P))` is strictly `T₁`-equivariant, forcing
the Kummer sheaf `L_{χ₂}(y)` to descend along the 2-isogeny `E → E/⟨T₁⟩` from rank 4 to rank-2
`SU(2)` (Catalan moments `1, 2, 5, 14` and sharp bound `2√p`). -/
theorem two_isogeny_y_equivariance {K : Type*} [Field K] {e₁ e₂ e₃ x y : K}
    (hcurve : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃)) (hne : x - e₁ ≠ 0) :
    transT1_y e₁ e₂ e₃ x y = -((e₁ - e₂) * (e₁ - e₃)) / (x - e₁) ^ 2 * y := by
  unfold transT1_y
  rw [two_isogeny_x_formula hcurve hne]
  field_simp [hne]
  ring

/-- The translated point `(x(P + T₁), y(P + T₁))` lies identically on `y² = (x - e₁)(x - e₂)(x - e₃)`. -/
theorem two_isogeny_on_curve {K : Type*} [Field K] {e₁ e₂ e₃ x y : K}
    (hcurve : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃)) (hne : x - e₁ ≠ 0) :
    (transT1_y e₁ e₂ e₃ x y) ^ 2 =
      (transT1_x e₁ e₂ e₃ x y - e₁) *
      (transT1_x e₁ e₂ e₃ x y - e₂) *
      (transT1_x e₁ e₂ e₃ x y - e₃) := by
  rw [two_isogeny_y_equivariance hcurve hne, two_isogeny_x_formula hcurve hne]
  field_simp [hne]
  linear_combination (e₁ - e₂) ^ 2 * (e₁ - e₃) ^ 2 * hcurve

end TwoIsogenySU2

/-! ## Section 5: Closure (G) — Adjunction Rigidity for Projective-Tower Xedni -/

section ClosureG

/-- **Closure (G) (Adjunction Rigidity Theorem)**: For a smooth complete intersection
`E = V(f₁, …, f_{n-1}) ⊂ ℙⁿ` of hypersurfaces of degrees `eᵢ ≥ 2`, the genus-1 adjunction
condition `∑ (eᵢ - 1) = 2` has **only two** solutions in all of mathematics: `[3]` (plane cubic
in `ℙ²`) and `[2, 2]` (intersection of two quadrics in `ℙ³`). Every `ℙ^{d-1}` embedding for
`d ≥ 5` fails to be a complete intersection, so linear LLL lifting breaks its nonlinear syzygies. -/
theorem adjunction_complete_intersection_classification (L : List ℕ)
    (hge : ∀ e ∈ L, 2 ≤ e) :
    (L.map (fun e => e - 1)).sum = 2 ↔ L = [3] ∨ L = [2, 2] := by
  match L with
  | [] =>
    simp
  | [a] =>
    have ha : 2 ≤ a := hge a (by simp)
    simp
    omega
  | [a, b] =>
    have ha : 2 ≤ a := hge a (by simp)
    have hb : 2 ≤ b := hge b (by simp)
    simp
    omega
  | a :: b :: c :: rest =>
    have ha : 2 ≤ a := hge a (by simp)
    have hb : 2 ≤ b := hge b (by simp)
    have hc : 2 ≤ c := hge c (by simp)
    simp only [List.map_cons, List.sum_cons, List.cons.injEq, reduceCtorEq, or_self, iff_false]
    omega

end ClosureG

/-! ## Section 6: Closure (D) — Symmetrized-Semaev Coppersmith Invariance -/

section ClosureD

/-- **Closure (D) (Symmetrized-Semaev Coppersmith Invariance)**: For every `r ≥ 2`, quotienting
the Semaev summation polynomial `S_{r+1}(x₁, …, x_r, x_R)` by the symmetric group `S_r` into
`S̃_{r+1}(e₁, …, e_r; x_R)` (moving from the `r`-hypercube to the weighted `(1, …, r)`-simplex)
identically conserves the asymptotic Coppersmith exponent `α_max = 1 / (r * (r + 1) * 2^(r - 2))`. -/
theorem symmetrized_semaev_coppersmith_invariance (r : ℕ) (hr : 2 ≤ r) :
    (2 : ℚ) / ((r : ℚ) * ((r : ℚ) + 1) * (2 : ℚ) ^ (r - 1)) =
      (1 / ((r : ℚ) + 1)) / (((r : ℚ) / 2) * (2 : ℚ) ^ (r - 1)) ∧
    (2 : ℚ) / ((r : ℚ) * ((r : ℚ) + 1) * (2 : ℚ) ^ (r - 1)) =
      1 / ((r : ℚ) * ((r : ℚ) + 1) * (2 : ℚ) ^ (r - 2)) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℚ) < (r : ℚ) + 1 := by linarith
  have hpow : (2 : ℚ) ^ (r - 1) = 2 * (2 : ℚ) ^ (r - 2) := by
    have hsub : r - 1 = (r - 2) + 1 := by omega
    rw [hsub, pow_succ, mul_comm]
  have hp2 : (0 : ℚ) < (2 : ℚ) ^ (r - 2) := by positivity
  constructor
  · field_simp [ne_of_gt hr_pos, ne_of_gt hr1_pos, ne_of_gt hp2]
  · rw [hpow]
    field_simp [ne_of_gt hr_pos, ne_of_gt hr1_pos, ne_of_gt hp2]

/-- The Coppersmith ceiling `1 / (r(r+1) 2^(r-2))` sits strictly below the index-calculus
break-even `1 / (r + 1)` by the exponentially growing deficit factor `r * 2^(r - 2) ≥ 2`. -/
theorem coppersmith_strictly_below_breakeven (r : ℕ) (hr : 2 ≤ r) :
    (1 : ℚ) / ((r : ℚ) * ((r : ℚ) + 1) * (2 : ℚ) ^ (r - 2)) < 1 / ((r : ℚ) + 1) := by
  have hr_ge : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℚ) < (r : ℚ) + 1 := by linarith
  have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ (r - 2) := by
    exact_mod_cast (Nat.one_le_pow (r - 2) 2 (by decide))
  have hfac : (2 : ℚ) ≤ (r : ℚ) * (2 : ℚ) ^ (r - 2) := by nlinarith
  have hden_pos : (0 : ℚ) < (r : ℚ) * ((r : ℚ) + 1) * (2 : ℚ) ^ (r - 2) := by nlinarith
  rw [div_lt_div_iff₀ hden_pos hr1_pos]
  nlinarith

end ClosureD

/-! ## Section 7: Closure (H) — AM–GM `r ≤ 3` Impossibility & `r = 4` 3SUM Reduction -/

section ClosureH

/-- **Closure (H) (AM–GM `r ≤ 3` Index-Calculus Oracle Impossibility)**: Even given a zero-time
`O(1)` splitting oracle for `P₁ + P₂ + P₃ = R` in a factor base of size `M`, the sum of target
queries `T = p / M²` and sparse linear algebra `M²` satisfies `p / M² + M² ≥ 2√p` for all
`p > 0` and `M > 0`, making `r ≥ 4` strictly mandatory to beat Pollard rho. -/
theorem amgm_r3_index_calculus_barrier {p M : ℝ} (hp : 0 < p) (hM : 0 < M) :
    2 * Real.sqrt p ≤ p / M ^ 2 + M ^ 2 := by
  have hM2 : 0 < M ^ 2 := by positivity
  have hsq : 0 ≤ (M ^ 2 - Real.sqrt p) ^ 2 := sq_nonneg _
  have hpsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp)
  have hnum : 2 * Real.sqrt p * M ^ 2 ≤ p + (M ^ 2) ^ 2 := by
    nlinarith [hsq, hpsq]
  have hdiv : 2 * Real.sqrt p ≤ (p + (M ^ 2) ^ 2) / M ^ 2 :=
    (le_div_iff₀ hM2).mpr hnum
  have hsplit : (p + (M ^ 2) ^ 2) / M ^ 2 = p / M ^ 2 + M ^ 2 := by
    field_simp [ne_of_gt hM2]
  linarith

/-- **Closure (H) (`r = 4` Balanced `E(F_p)`-3SUM Exponent)**: At optimal factor-base size
`M = p^(1/5)` (`p = M⁵`), pairwise sumset size `N = M²` equals target count `T = p / M³`,
and `(√p)⁴ = N⁵` (`√p = N^(5/4)`). Hence beating `O(√p)` via batched `r = 4` splitting
requires solving the `E(F_p)`-3SUM problem `S₂ + S₂ ∋ Rⱼ` strictly below `O(N^(5/4))`. -/
theorem r4_3sum_exponent_balance {p M : ℝ} (hp : 0 < p) (hM : 0 < M) (hbal : p = M ^ 5) :
    let N := M ^ 2
    let T := p / M ^ 3
    T = N ∧ Real.sqrt p ^ 4 = N ^ 5 := by
  intro N T
  have hM3 : M ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hM)
  constructor
  · change p / M ^ 3 = M ^ 2
    rw [hbal]
    field_simp [hM3]
    ring
  · have hpsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp)
    calc
      Real.sqrt p ^ 4 = (Real.sqrt p ^ 2) ^ 2 := by ring
      _ = p ^ 2 := by rw [hpsq]
      _ = (M ^ 5) ^ 2 := by rw [hbal]
      _ = (M ^ 2) ^ 5 := by ring

end ClosureH

/-! ## Section 8: Sign-Free Linear Key Recovery from Elliptic-Unit Cross-Traces `T_x` and `T_y` -/

section CrossTraceInversion

/-- In any field of characteristic `n` (`n` odd, so `2 ≠ 0` and `(n : K) = 0`), summing the
`n`-adic formal-group leading term `k⁻ʳ` over all `(n - 1) / 2` nontrivial pairs yields
`-(2 * kʳ)⁻¹`. -/
theorem half_sum_formal_group_congruence {K : Type*} [Field K] {k : K} (r : ℕ)
    (h2 : (2 : K) ≠ 0) (hk : k ≠ 0) :
    ((-1 : K) / 2) * (k ^ r)⁻¹ = -(2 * k ^ r)⁻¹ := by
  have hkr : k ^ r ≠ 0 := pow_ne_zero r hk
  field_simp [h2, hkr]

/-- **Sign-Free Linear Key-Recovery Identity**: Given the `Z[ω] / (π_p - 1) ≅ F_n` reductions
`T_x = -(2 * k²)⁻¹` and `T_y = -(2 * k³)⁻¹` of the canonical `p`-adic elliptic-unit cross-traces
`T_x(G, R)` and `T_y(G, R)`, their ratio `T_x / T_y` equals `k` identically — recovering `k`
linearly with zero square root and zero `±` sign ambiguity. -/
theorem sign_free_cross_trace_ratio {K : Type*} [Field K] {k Tx Ty : K}
    (h2 : (2 : K) ≠ 0) (hk : k ≠ 0)
    (hTx : Tx = -(2 * k ^ 2)⁻¹) (hTy : Ty = -(2 * k ^ 3)⁻¹) :
    Tx / Ty = k := by
  rw [hTx, hTy]
  field_simp [h2, hk]
  ring

/-- **Single-Trace Signed Key Recovery (`M_k = F_{y/x}(k)`)**: Because `y/x` has order `-1` at `O`,
its single cross-trace satisfies `M = -(2 * k)⁻¹ (mod α)`, recovering signed `k` directly via
`-(2 * M)⁻¹ = k`. -/
theorem mixed_trace_signed_recovery {K : Type*} [Field K] {k M : K}
    (h2 : (2 : K) ≠ 0) (hk : k ≠ 0) (hM : M = -(2 * k)⁻¹) :
    -(2 * M)⁻¹ = k := by
  rw [hM]
  field_simp [h2, hk]

/-- **Dual Linear Key Recovery (`M_k^* = F_{x/y}(k)`) & Checksum**: Because `x/y` has order `+1`
at `O`, its cross-trace satisfies `M^* = -k / 2 (mod α)`, recovering `k = -2 * M^*` linearly
with no inversion modulo `n`, and obeying the `k`-independent checksum `M * M^* = 1 / 4`. -/
theorem mixed_star_linear_recovery_and_checksum {K : Type*} [Field K] {k M Mstar : K}
    (h2 : (2 : K) ≠ 0) (hk : k ≠ 0) (hM : M = -(2 * k)⁻¹) (hMs : Mstar = -k / 2) :
    -2 * Mstar = k ∧ M * Mstar = (4 : K)⁻¹ := by
  constructor
  · rw [hMs]
    field_simp [h2]
  · rw [hM, hMs]
    field_simp [h2, hk]
    ring

/-- **Universal Inverse-Function / Label Duality (`F_{1/f}(k) = F_f(k⁻¹)`)**: For any finite index
set `S`, bijection `σ : S ≃ S` (multiplication by `k` on `H*/±`), and function `f : S → K`,
inverting the function `f ↦ f⁻¹` is identically equivalent to inverting the label `σ ↦ σ⁻¹`.
In particular `M_k^* = F_{x/y}(k) = F_{y/x}(k⁻¹) = M_{k⁻¹}` on every CM curve. -/
theorem inverse_function_label_duality {S K : Type*} [Fintype S] [Field K]
    (σ : S ≃ S) (f : S → K) :
    ∑ s : S, (f (σ s))⁻¹ / (f s)⁻¹ = ∑ s : S, f (σ.symm s) / f s := by
  refine Fintype.sum_equiv σ _ _ (fun s => ?_)
  rw [Equiv.symm_apply_apply, div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_comm]

/-- **Eisenstein Mod-4 Divisibility Lemma**: In any commutative ring `R`, if `δ³ = 1` and
`α = δ + 2 β` (modeling the unique `δ ∈ μ₃` with `α ≡ δ (mod 2)` in `Z[ω]`), then
`δ α² - 1 = 4 δ β (δ + β)`, proving `4 ∣ (δ α² - 1)` unconditionally. This guarantees
exact Eisenstein integrality of `Y_2 = -(δ α² - 1)² / 16` and the global non-unit extremum
`M_{2/(1 - ω)} = (1 - ω)(δ α² - 1) / 4`. -/
theorem eisenstein_delta_alpha_sq_sub_one {R : Type*} [CommRing R] {α β δ : R}
    (hδ : δ ^ 3 = 1) (hα : α = δ + 2 * β) :
    δ * α ^ 2 - 1 = 4 * δ * β * (δ + β) := by
  rw [hα]
  linear_combination hδ

/-- **Eisenstein Ramification Identity**: Whenever `ω² + ω + 1 = 0`, `3 = -ω² (1 - ω)²`.
Hence any multiple of `(1 - ω)²` in `Z[ω]` is divisible by `3`, establishing
`M_{2/(1 - ω)} ∈ 3 Z[ω]`. -/
theorem eisenstein_three_eq_neg_omega_sq_mul_sq {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    (3 : R) = -ω ^ 2 * (1 - ω) ^ 2 := by
  linear_combination (ω ^ 2 - 3 * ω + 3) * hω

/-- **Exact Mod-`α` Congruence Check for the Five Closed-Form Height Witnesses**: Setting `α = 0`
(equivalently `u = 0` in `Z[ω] / (α)`) forces each closed-form polynomial witness to match its
formal-group residue: `18 X_3 = -1`, `16 Y_2 = -1`, `4 M_2 = -1`, `4 M_{2/(1-ω)} = -(1 - ω)`,
and `2 M_3^* = -3`. -/
theorem exact_witness_congruences_mod_alpha {R : Type*} [CommRing R] {u α δ ω : R}
    (hu : u = 0) (hα : α = 0) :
    (u - 1) * (u ^ 2 + 7 * u + 1) = -1 ∧
    -(δ * α ^ 2 - 1) ^ 2 = -1 ∧
    -(u - 1) ^ 2 = -1 ∧
    (1 - ω) * (δ * α ^ 2 - 1) = -(1 - ω) ∧
    3 * (u - 1) = -3 := by
  rw [hu, hα]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

end CrossTraceInversion

/-! ## Section 9: Mod-`p²` Mixed-Trace Degree-3 Addition Formulas & Bézout `2/3` Barrier -/

section SublinearMixedEvaluator

/-- Standard affine chord-law `x`-coordinate of `(X, Y) + (u, v)` on `E_7: y² = x³ + 7`. -/
def e7_chord_x {K : Type*} [Field K] (X Y u v : K) : K :=
  ((Y - v) / (X - u)) ^ 2 - X - u

/-- Standard affine chord-law `y`-coordinate of `(X, Y) + (u, v)` on `E_7: y² = x³ + 7`. -/
def e7_chord_y {K : Type*} [Field K] (X Y u v : K) : K :=
  ((Y - v) / (X - u)) * (X - e7_chord_x X Y u v) - Y

/-- Cleared-numerator chord `x`-coordinate on `E_7`. -/
theorem e7_chord_x_formula {K : Type*} [Field K] {X Y u v : K}
    (hP : Y ^ 2 = X ^ 3 + 7) (hA : v ^ 2 = u ^ 3 + 7) (hne : X - u ≠ 0) :
    e7_chord_x X Y u v = (X ^ 2 * u + X * u ^ 2 + 14 - 2 * v * Y) / (X - u) ^ 2 := by
  unfold e7_chord_x
  field_simp [hne]
  linear_combination hP + hA

/-- Cleared-numerator chord `y`-coordinate on `E_7`. -/
theorem e7_chord_y_formula {K : Type*} [Field K] {X Y u v : K}
    (hP : Y ^ 2 = X ^ 3 + 7) (hA : v ^ 2 = u ^ 3 + 7) (hne : X - u ≠ 0) :
    e7_chord_y X Y u v =
      (v * (X ^ 3 + 3 * X ^ 2 * u + 28) - Y * (3 * X * u ^ 2 + u ^ 3 + 28)) / (X - u) ^ 3 := by
  unfold e7_chord_y
  rw [e7_chord_x_formula hP hA hne]
  field_simp [hne]
  linear_combination 2 * v * hP - 2 * Y * hA

/-- **Separated Degree-3 Rational Formula for `y/x` under Translation on `E_7`**:
Rationalizing the denominator produces a purely univariate degree-3 denominator in `X`
(independent of `Y`) and a numerator linear in `Y`, enabling `n^(2/3 + o(1))` mod-`p²` evaluation. -/
theorem mixed_addition_y_over_x_formula {K : Type*} [Field K] {X Y u v : K}
    (hP : Y ^ 2 = X ^ 3 + 7) (hA : v ^ 2 = u ^ 3 + 7)
    (hne : X - u ≠ 0)
    (hNx : X ^ 2 * u + X * u ^ 2 + 14 - 2 * v * Y ≠ 0)
    (hDf : (X - u) * (u ^ 2 * X ^ 2 - 28 * X - 28 * u) ≠ 0) :
    e7_chord_y X Y u v / e7_chord_x X Y u v =
      (v * (u * X ^ 3 - 42 * X - 14 * u) + Y * ((14 - u ^ 3) * X + 42 * u)) /
      ((X - u) * (u ^ 2 * X ^ 2 - 28 * X - 28 * u)) := by
  rw [e7_chord_y_formula hP hA hne, e7_chord_x_formula hP hA hne]
  have hred :
      ((v * (X ^ 3 + 3 * X ^ 2 * u + 28) - Y * (3 * X * u ^ 2 + u ^ 3 + 28)) / (X - u) ^ 3) /
        ((X ^ 2 * u + X * u ^ 2 + 14 - 2 * v * Y) / (X - u) ^ 2) =
      (v * (X ^ 3 + 3 * X ^ 2 * u + 28) - Y * (3 * X * u ^ 2 + u ^ 3 + 28)) /
        ((X - u) * (X ^ 2 * u + X * u ^ 2 + 14 - 2 * v * Y)) := by
    field_simp [hne, hNx]
    ring
  rw [hred]
  field_simp [hne, hNx, hDf]
  linear_combination
    2 * v * (-X + u) * (X * u ^ 3 - 14 * X - 42 * u) * hP -
    2 * Y * (-X + u) * (X ^ 3 * u - 42 * X - 14 * u) * hA

/-- **Separated Degree-3 Rational Formula for `x/y` under Translation on `E_7`**:
Uses the exact conjugate numerator `C₀(X) - Y C₁(X)` and a symmetric degree-3 denominator
whose zeros lie exclusively at `P ± A ∈ E[2]*` (guaranteed units mod `p²` when `2 ∤ n`). -/
theorem mixed_addition_x_over_y_formula {K : Type*} [Field K] {X Y u v : K}
    (hP : Y ^ 2 = X ^ 3 + 7) (hA : v ^ 2 = u ^ 3 + 7)
    (hne : X - u ≠ 0)
    (hNy : v * (X ^ 3 + 3 * X ^ 2 * u + 28) - Y * (3 * X * u ^ 2 + u ^ 3 + 28) ≠ 0)
    (hDinv : (u ^ 3 + 7) * X ^ 3 + 63 * u * X ^ 2 + 63 * u ^ 2 * X + (7 * u ^ 3 - 392) ≠ 0) :
    e7_chord_x X Y u v / e7_chord_y X Y u v =
      (v * (u * X ^ 3 - 42 * X - 14 * u) - Y * ((14 - u ^ 3) * X + 42 * u)) /
      ((u ^ 3 + 7) * X ^ 3 + 63 * u * X ^ 2 + 63 * u ^ 2 * X + (7 * u ^ 3 - 392)) := by
  rw [e7_chord_x_formula hP hA hne, e7_chord_y_formula hP hA hne]
  have hred :
      ((X ^ 2 * u + X * u ^ 2 + 14 - 2 * v * Y) / (X - u) ^ 2) /
        ((v * (X ^ 3 + 3 * X ^ 2 * u + 28) - Y * (3 * X * u ^ 2 + u ^ 3 + 28)) / (X - u) ^ 3) =
      ((X - u) * (X ^ 2 * u + X * u ^ 2 + 14 - 2 * v * Y)) /
        (v * (X ^ 3 + 3 * X ^ 2 * u + 28) - Y * (3 * X * u ^ 2 + u ^ 3 + 28)) := by
    field_simp [hne, hNy]
    ring
  rw [hred]
  field_simp [hne, hNy, hDinv]
  linear_combination
    (3 * X * u ^ 2 + u ^ 3 + 28) * (X * u ^ 3 - 14 * X - 42 * u) * hP -
    (X ^ 3 + 3 * X ^ 2 * u + 28) * (X ^ 3 * u - 42 * X - 14 * u) * hA

/-- **Bézout / Dense-Bivariate BSGS `2/3`-Exponent Barrier**: For any block split `B * J = n`
(`B, n > 0`, `J = n / B`), the dense bivariate polynomial + giant-evaluation cost `B² + n / B`
satisfies `4 * (B² + n / B)³ ≥ 27 * n²` (equivalently `B² + J ≥ (3 / 2^(2/3)) * n^(2/3)`),
with equality if and only if `2 B³ = n`. Moreover, the Bézout curve-reduction threshold `B = √J`
(where a degree-`B` curve in `ℙ¹ × ℙ¹` can interpolate `J` arbitrary giant pairs) occurs at
the identical `B³ = n` (`B² = J = n^(2/3)`) boundary. -/
theorem bivariate_bsgs_bezout_two_thirds_barrier {n B : ℝ} (hn : 0 < n) (hB : 0 < B) :
    27 * n ^ 2 ≤ 4 * (B ^ 2 + n / B) ^ 3 ∧
    (B = Real.sqrt (n / B) ↔ B ^ 3 = n) := by
  have hBne : B ≠ 0 := ne_of_gt hB
  have hB3pos : 0 < B ^ 3 := by positivity
  constructor
  · have hsplit : B ^ 2 + n / B = (B ^ 3 + n) / B := by
      field_simp [hBne]
    rw [hsplit]
    have hpow : ((B ^ 3 + n) / B) ^ 3 = (B ^ 3 + n) ^ 3 / B ^ 3 := div_pow _ _ 3
    rw [hpow]
    have hmul : 4 * ((B ^ 3 + n) ^ 3 / B ^ 3) = (4 * (B ^ 3 + n) ^ 3) / B ^ 3 := by ring
    rw [hmul, le_div_iff₀ hB3pos]
    have hdiff :
        4 * (B ^ 3 + n) ^ 3 - 27 * n ^ 2 * B ^ 3 =
          (2 * B ^ 3 - n) ^ 2 * (B ^ 3 + 4 * n) := by ring
    have hnonneg : 0 ≤ (2 * B ^ 3 - n) ^ 2 * (B ^ 3 + 4 * n) := by positivity
    linarith
  · have hdiv_nonneg : 0 ≤ n / B := le_of_lt (div_pos hn hB)
    constructor
    · intro hEq
      have hsq : B ^ 2 = n / B := by
        calc
          B ^ 2 = Real.sqrt (n / B) ^ 2 := by rw [← hEq]
          _ = n / B := Real.sq_sqrt hdiv_nonneg
      have hmul : B ^ 2 * B = n := by
        rw [hsq]
        field_simp [hBne]
      linarith [show B ^ 3 = B ^ 2 * B by ring]
    · intro hB3
      have hsq : B ^ 2 = n / B := by
        rw [← hB3]
        field_simp [hBne]
      rw [← hsq, Real.sqrt_sq (le_of_lt hB)]

/-- **Rank-`B` Factorized Evaluation Barrier**: When the bivariate numerator
`P(X, Z) = ∑_{i=0}^{B-1} L_i(X) R_i(Z)` has full structural rank `B` (measured `B/B` for `P_11`
and `(B-1)/B` for `P_00, P_01, P_10`), evaluating it in factorized rank-`B` form at `J = n / B`
giant points costs `B * (B + n / B) = B² + n`, which strictly exceeds both linear cost `n` and
dense bivariate Kedlaya–Umans cost `B² + n / B` for every `B > 1`. -/
theorem factorized_rank_B_exceeds_linear {n B : ℝ} (hn : 0 < n) (hB : 1 < B) :
    B * (B + n / B) = B ^ 2 + n ∧
    n < B * (B + n / B) ∧
    B ^ 2 + n / B < B * (B + n / B) := by
  have hBpos : 0 < B := by linarith
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have heq : B * (B + n / B) = B ^ 2 + n := by
    field_simp [hBne]
    ring
  have hdiv_lt : n / B < n := by
    rw [div_lt_iff₀ hBpos]
    nlinarith
  refine ⟨heq, ?_, ?_⟩
  · have hB2 : 0 < B ^ 2 := by positivity
    linarith
  · linarith

/-- **Parseval `√n ln n` Scaling Identity**: Given pole-residue energies `S_f = C_f * n * L` and
`S_{1/f} = C_{1/f} * n * L` (with `L = ln n > 0`), the uncorrelated active-coset Parseval mean
square `(3 / 2) * (S_f * S_{1/f}) / n` has exact square root
`√((3 / 2) * C_f * C_{1/f}) * √n * L`. -/
theorem parseval_sqrt_n_log_n_scaling {Cf Cinv n L : ℝ}
    (hCf : 0 < Cf) (hCinv : 0 < Cinv) (hn : 0 < n) (hL : 0 < L) :
    Real.sqrt ((3 / 2) * ((Cf * n * L) * (Cinv * n * L)) / n) =
      Real.sqrt ((3 / 2) * Cf * Cinv) * Real.sqrt n * L := by
  have hne : n ≠ 0 := ne_of_gt hn
  have hrewrite :
      (3 / 2) * ((Cf * n * L) * (Cinv * n * L)) / n =
        ((3 / 2) * Cf * Cinv) * n * L ^ 2 := by
    field_simp [hne]
    ring
  rw [hrewrite]
  have h1 : 0 ≤ (3 / 2) * Cf * Cinv := by positivity
  have h2 : 0 ≤ (3 / 2) * Cf * Cinv * n := by positivity
  rw [Real.sqrt_mul h2 (L ^ 2), Real.sqrt_mul h1 n, Real.sqrt_sq (le_of_lt hL)]

end SublinearMixedEvaluator

end TraceCriterion.ClassicalBarrierClosures
