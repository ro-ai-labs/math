import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Paper 15: Exceptional-Unit Family Identities & Odd Class Number Core

Formalizes the exact algebraic identities of the exceptional-unit family `W^2 - A W + A = 0`:
1. `Z = W - 1` satisfies `Z * (c(W) - 1) = 1`, `Z + Z⁻¹ = A - 2`, `Z^2 - (A - 2) Z + 1 = 0`.
2. Exact square-root / abelian-extension identity `Z = W^2 / A` (so `H_j(√(Z_j^h)) = H_j(√ε)`
   whenever `j` and `h` are odd).
3. Exact discriminant formulas `(2W - A)^2 = A(A - 4)`, `(B - B̄)^2 = B B̄ (z_0 + z_0⁻¹ - 2)`,
   and `(B + B̄)^2 / (B B̄) = z_0 + z_0⁻¹ + 2`.
4. Odd-power trace divisibility `(x + y) ∣ (x^(2k+1) + y^(2k+1))`.
5. Automatic congruence `N_{K/ℚ}(4 - u) ≡ -N_{K/ℚ}(u) (mod 4)` for every monic cubic order
   (so `N(u) = 1 ⟹ q ≡ 3 (mod 4)` unconditionally!).
6. Involution fixed-point parity lemma: if an involution `σ` on a finite abelian group `C`
   has only the trivial fixed point `1`, then `C` has odd order (`2 ∤ |C|`)!
-/

namespace Paper15

section ExceptionalIdentities

variable {R : Type*} [CommRing R]

/-- If `W^2 - A W + A = 0`, then `Z = W - 1` and `Z' = A - W - 1` satisfy `Z * Z' = 1`. -/
theorem exceptional_z_mul_conj {A W : R} (hW : W ^ 2 - A * W + A = 0) :
    (W - 1) * (A - W - 1) = 1 := by
  linear_combination -hW

/-- Trace of `Z = W - 1` and `Z' = A - W - 1` is `A - 2`. -/
theorem exceptional_z_add_conj (A W : R) :
    (W - 1) + (A - W - 1) = A - 2 := by
  ring

/-- `Z = W - 1` satisfies the palindromic Pell quadratic `Z^2 - (A - 2) Z + 1 = 0`. -/
theorem exceptional_z_quadratic {A W : R} (hW : W ^ 2 - A * W + A = 0) :
    (W - 1) ^ 2 - (A - 2) * (W - 1) + 1 = 0 := by
  linear_combination hW

/-- Discriminant identity `(2W - A)^2 = A(A - 4)` and `(2Z - (A - 2))^2 = A(A - 4)`. -/
theorem exceptional_discriminant {A W : R} (hW : W ^ 2 - A * W + A = 0) :
    (2 * W - A) ^ 2 = A * (A - 4) ∧ (2 * (W - 1) - (A - 2)) ^ 2 = A * (A - 4) := by
  constructor
  · linear_combination 4 * hW
  · linear_combination 4 * hW

/-- Product of `W` and its conjugate `A - W` equals `A`. -/
theorem exceptional_w_mul_conj {A W : R} (hW : W ^ 2 - A * W + A = 0) :
    W * (A - W) = A := by
  linear_combination -hW

/-- **Abelian Square-Root Identity:** `A * (W - 1) = W^2` (so in any field with `A ≠ 0`, `Z = W^2 / A`). -/
theorem exceptional_a_mul_z_eq_w_sq {A W : R} (hW : W ^ 2 - A * W + A = 0) :
    A * (W - 1) = W ^ 2 := by
  linear_combination -hW

/-- Odd-power trace divisibility: `(x + y) ∣ (x^(2k+1) + y^(2k+1))` in every commutative ring. -/
theorem odd_power_trace_divides (x y : R) :
    ∀ k : ℕ, (x + y) ∣ (x ^ (2 * k + 1) + y ^ (2 * k + 1)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, ?_⟩
    ring
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨x ^ 2 * q - x * y ^ (2 * k + 1) + y ^ (2 * k + 2), ?_⟩
    calc x ^ (2 * (k + 1) + 1) + y ^ (2 * (k + 1) + 1)
        = x ^ 2 * (x ^ (2 * k + 1) + y ^ (2 * k + 1)) - x ^ 2 * y ^ (2 * k + 1) + y ^ (2 * k + 3) := by ring
      _ = x ^ 2 * ((x + y) * q) - x ^ 2 * y ^ (2 * k + 1) + y ^ (2 * k + 3) := by rw [hq]
      _ = (x + y) * (x ^ 2 * q - x * y ^ (2 * k + 1) + y ^ (2 * k + 2)) := by ring

end ExceptionalIdentities

section FieldIdentities

variable {K : Type*} [Field K]

/-- In a field, `Z = W - 1` equals both `W / (A - W)` and `W^2 / A`. -/
theorem exceptional_z_eq_ratio_and_sq {A W : K} (hW : W ^ 2 - A * W + A = 0)
    (hA : A ≠ 0) (hcW : A - W ≠ 0) :
    W - 1 = W / (A - W) ∧ W - 1 = W ^ 2 / A := by
  constructor
  · rw [eq_div_iff hcW]
    linear_combination -hW
  · rw [eq_div_iff hA]
    linear_combination -hW

/-- Discriminant formula for any quadratic unit `B` with conjugate `B̄ ≠ 0` and ratio `z₀ = B / B̄`:
    `(B - B̄)^2 = (B * B̄) * (z₀ + z₀⁻¹ - 2)`. -/
theorem unit_disc_eq_norm_mul_trace_sub_two {B Bc : K} (hB : B ≠ 0) (hBc : Bc ≠ 0) :
    (B - Bc) ^ 2 = (B * Bc) * ((B / Bc) + (B / Bc)⁻¹ - 2) := by
  field_simp [hB, hBc]
  ring

/-- Trace-squared-over-norm formula: `(B + B̄)^2 / (B * B̄) = z₀ + z₀⁻¹ + 2`. -/
theorem trace_sq_div_norm_eq {B Bc : K} (hB : B ≠ 0) (hBc : Bc ≠ 0) :
    (B + Bc) ^ 2 / (B * Bc) = (B / Bc) + (B / Bc)⁻¹ + 2 := by
  field_simp [hB, hBc]
  ring

end FieldIdentities

section CubicNormMod4

/-- Explicit norm of `a₀ + a₁ θ + a₂ θ²` in `ℤ[θ] / (θ³ + f₂ θ² + f₁ θ + f₀)`. -/
def cubicNorm (a0 a1 a2 f0 f1 f2 : ℤ) : ℤ :=
  let b0 := -a2 * f0
  let b1 := a0 - a2 * f1
  let b2 := a1 - a2 * f2
  let c0 := -b2 * f0
  let c1 := b0 - b2 * f1
  let c2 := b1 - b2 * f2
  a0 * (b1 * c2 - b2 * c1) - b0 * (a1 * c2 - a2 * c1) + c0 * (a1 * b2 - a2 * b1)

/-- **Automatic `q ≡ 3 (mod 4)` Theorem:** For ANY monic cubic polynomial `θ³ + f₂ θ² + f₁ θ + f₀`
    and ANY element `u = a₀ + a₁ θ + a₂ θ² ∈ ℤ[θ]`,
    `N(4 - u) ≡ -N(u) (mod 4)`.
    In particular, whenever `N(u) = 1` (e.g. `u = ε^j` for any unit `ε` of norm `1`),
    `q = N(4 - u) ≡ 3 (mod 4)` unconditionally! -/
theorem cubicNorm_four_sub_mod4 (a0 a1 a2 f0 f1 f2 : ℤ) :
    4 ∣ (cubicNorm (4 - a0) (-a1) (-a2) f0 f1 f2 + cubicNorm a0 a1 a2 f0 f1 f2) := by
  change ((4 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold cubicNorm
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4]
  ring

end CubicNormMod4

section OddClassNumberCore

/-- Any finite `σ`-invariant set on which an involution `σ` has no fixed points has even cardinality. -/
theorem even_card_of_free_involution {α : Type*} [DecidableEq α]
    (σ : α → α) (hinv : ∀ x, σ (σ x) = x) :
    ∀ (n : ℕ) (S : Finset α), S.card = n →
      (∀ x ∈ S, σ x ∈ S) → (∀ x ∈ S, σ x ≠ x) → Even S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hclosed hfree
    by_cases hne : S.Nonempty
    · rcases hne with ⟨x, hx⟩
      have hσx : σ x ∈ S := hclosed x hx
      have hneq : σ x ≠ x := hfree x hx
      let S' : Finset α := (S.erase x).erase (σ x)
      have hσx_in_erase : σ x ∈ S.erase x := Finset.mem_erase.mpr ⟨hneq, hσx⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hσx_in_erase
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hlt : S'.card < n := by omega
      have hclosed' : ∀ y ∈ S', σ y ∈ S' := by
        intro y hy
        have hy1 : y ≠ σ x := (Finset.mem_erase.mp hy).1
        have hy2 : y ∈ S.erase x := (Finset.mem_erase.mp hy).2
        have hy3 : y ≠ x := (Finset.mem_erase.mp hy2).1
        have hyS : y ∈ S := (Finset.mem_erase.mp hy2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed y hyS⟩⟩
        · intro heq; exact hy3 (by rw [← hinv y, heq, hinv x])
        · intro heq; exact hy1 (by rw [← hinv y, heq])
      have hfree' : ∀ y ∈ S', σ y ≠ y := by
        intro y hy
        exact hfree y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have heven' : Even S'.card := ih S'.card hlt S' rfl hclosed' hfree'
      rcases heven' with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨0, rfl⟩

/-- **Odd Class Number Core (Involution Parity Theorem):**
    If an involution `σ` on a finite set `C` (e.g. `Cl(H_j)` under `Gal(H_j/K)`)
    has a unique fixed point `e` (the trivial ideal class), then `|C|` is odd (`¬ 2 ∣ |C|`). -/
theorem odd_card_of_unique_involution_fixed_point {C : Type*} [Fintype C] [DecidableEq C]
    (σ : C → C) (hinv : ∀ x, σ (σ x) = x) (e : C)
    (hfix : ∀ x, σ x = x ↔ x = e) :
    Odd (Fintype.card C) := by
  let S : Finset C := Finset.univ.erase e
  have hclosed : ∀ x ∈ S, σ x ∈ S := by
    intro x hx
    have hne : x ≠ e := (Finset.mem_erase.mp hx).1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hσe : σ e = e := (hfix e).mpr rfl
    have hxe : x = e := by rw [← hinv x, heq, hσe]
    exact hne hxe
  have hfree : ∀ x ∈ S, σ x ≠ x := by
    intro x hx heq
    exact (Finset.mem_erase.mp hx).1 ((hfix x).mp heq)
  have heven : Even S.card := even_card_of_free_involution σ hinv S.card S rfl hclosed hfree
  have hcard : S.card + 1 = Fintype.card C := by
    simpa [S] using Finset.card_erase_add_one (Finset.mem_univ e)
  rcases heven with ⟨k, hk⟩
  exact ⟨k, by omega⟩

end OddClassNumberCore

end Paper15
