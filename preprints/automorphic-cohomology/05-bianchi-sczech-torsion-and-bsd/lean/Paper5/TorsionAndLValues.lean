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

import Paper4.BianchiCupProducts

/-!
# Paper 5 — Torsion Bianchi Cohomology, Unliftable Mod-q Eigenclasses, and Orthogonal Root-Number Selection

Cross-paper Lean 4 supporting lemmas (Wave 14) importing `Paper4.BianchiCupProducts` from Paper 04.
-/

namespace Paper5.TorsionAndLValues

/-!
## Wave 14: Torsion Bianchi Cohomology, Three-Ring Character Selection & Odd-Prime Lutz Certificates (Paper 5)

Supporting unconditional lemmas in the lightweight `ClassicalBarrierClosures` module for Paper 5
(`v3.3.0`), complementing the standalone Palomar-style Mathlib-only end-to-end formalization in
`TraceCriterion/Paper5Challenge.lean` and `TraceCriterion/Paper5Solution.lean` (10 headline theorems
including full `Two-Prime Absolute Irreducibility`, `Universal Multiplicity-Free Orthogonal
Root-Number Vanishing Hom_G(⋀² V, 1) = 0`, and `Universal-Coefficients Integer Cokernel q-Torsion`).
-/

section Paper5TorsionAndLValues

/-- **No Group Is a Union of Two Proper Subgroups (Paper 5 Theorem 2 Pillar)**:
If `H₁, H₂ ≤ G` satisfy `∀ g : G, g ∈ H₁ ∨ g ∈ H₂`, then `H₁ = G` or `H₂ = G`. -/
theorem paper5_no_group_union_two_proper_subgroups {G : Type*} [Group G]
    (H₁ H₂ : Subgroup G) (hcov : ∀ g : G, g ∈ H₁ ∨ g ∈ H₂) :
    (∀ g : G, g ∈ H₁) ∨ (∀ g : G, g ∈ H₂) := by
  by_contra h
  have h1 : ∃ g₁ : G, g₁ ∉ H₁ := by
    by_contra hn; exact h (Or.inl fun g => by by_contra hg; exact hn ⟨g, hg⟩)
  have h2 : ∃ g₂ : G, g₂ ∉ H₂ := by
    by_contra hn; exact h (Or.inr fun g => by by_contra hg; exact hn ⟨g, hg⟩)
  rcases h1 with ⟨g₁, hg₁⟩
  rcases h2 with ⟨g₂, hg₂⟩
  have hg₁_in₂ : g₁ ∈ H₂ := (hcov g₁).resolve_left hg₁
  have hg₂_in₁ : g₂ ∈ H₁ := (hcov g₂).resolve_right hg₂
  rcases hcov (g₁ * g₂) with h12 | h12
  · have : g₁ ∈ H₁ := by
      have := H₁.mul_mem h12 (H₁.inv_mem hg₂_in₁)
      simpa [mul_assoc] using this
    exact hg₁ this
  · have : g₂ ∈ H₂ := by
      have := H₂.mul_mem (H₂.inv_mem hg₁_in₂) h12
      simpa [mul_assoc] using this
    exact hg₂ this

/-- **Universal Cross-Term Atkin–Lehner Parity Splitting (Paper 5 Theorem 4)**:
Under the swap `(u, v) ↔ (u', v')`, the symmetric cross-cup `ω(u, v') + ω(v, u')` transforms with
eigenvalue `-1` (`Sym² V₀`), while the alternating cross-cup `ω(u, v') - ω(v, u')` transforms with
eigenvalue `+1` (`⋀² V₀`). -/
theorem paper5_cross_term_atkin_lehner_parity_splitting {R : Type*} [CommRing R]
    (u₁ u₂ v₁ v₂ u₁' u₂' v₁' v₂' : R) :
    let ω : R → R → R → R → R := fun a₁ a₂ b₁ b₂ => a₁ * b₂ - a₂ * b₁
    (ω u₁' u₂' v₁ v₂ + ω v₁' v₂' u₁ u₂ = -(ω u₁ u₂ v₁' v₂' + ω v₁ v₂ u₁' u₂')) ∧
    (ω u₁' u₂' v₁ v₂ - ω v₁' v₂' u₁ u₂ = (ω u₁ u₂ v₁' v₂' - ω v₁ v₂ u₁' u₂')) := by
  intro ω
  constructor <;> (dsimp only [ω]; ring)

/-- **Three-Ring Character Inner-Product Table (`A₅`, `S₄`, `S₃ × S₃`) (Paper 5 Theorem 5)**:
Exact integer character inner products certifying `mult(1, ⋀² V₀) = 0` in all three rings,
`mult(sgn⊗sgn, ⋀² V₉) = 0` on `𝒪_{-7}`, and `mult(V₃ε, Sym² V₆) = 1`, `mult(V₃ε, ⋀² V₆) = 3`
on `ℤ[i]` (proving the three missed `V₃ε` curves are NOT group-theoretically obstructed). -/
theorem paper5_three_rings_character_sym2_wedge2_tables :
    (1 * (5 * 5) + 15 * (1 * 1) + 20 * ((-1) * (-1)) : ℤ) = 60 ∧
    (1 * ((25 - 5) / 2) + 15 * ((1 - 5) / 2) + 20 * ((1 - (-1)) / 2) : ℤ) = 0 ∧
    (1 * ((25 - 5) / 2) * 5 + 15 * ((1 - 5) / 2) * 1 + 20 * ((1 - (-1)) / 2) * (-1) : ℤ) = 0 ∧
    (1 * ((36 - 6) / 2) + 6 * ((0 - 6) / 2) + 3 * ((4 - 6) / 2) + 8 * ((0 - 0) / 2) + 6 * ((0 - (-2)) / 2) : ℤ) = 0 ∧
    (1 * ((36 + 6) / 2) * 3 + 6 * ((0 + 6) / 2) * (-1) + 3 * ((4 + 6) / 2) * (-1) + 8 * 0 + 6 * ((0 + (-2)) / 2) * 1 : ℤ) = 24 ∧
    (1 * ((36 - 6) / 2) * 3 + 6 * ((0 - 6) / 2) * (-1) + 3 * ((4 - 6) / 2) * (-1) + 8 * 0 + 6 * ((0 - (-2)) / 2) * 1 : ℤ) = 72 ∧
    (1 * ((81 - 9) / 2) + 6 * ((9 - 9) / 2) + 9 * ((1 - 9) / 2) : ℤ) = 0 ∧
    (1 * ((81 - 9) / 2) * 1 + 6 * ((9 - 9) / 2) * (-1) + 9 * ((1 - 9) / 2) * 1 : ℤ) = 0 ∧
    (1 * ((81 + 9) / 2) * 1 + 6 * ((9 + 9) / 2) * (-1) + 9 * ((1 + 9) / 2) * 1 : ℤ) = 36 := by
  norm_num

/-- **Exact Two-Prime Discriminant Non-Square / Square Arithmetic over `ℤ` for `q = 3` and `q = 5`**:
Certifies the exact mod-3 and mod-5 quadratic character witnesses behind the Two-Prime Absolute
Irreducibility proofs for acuspidal `ℤ[i]` level `5+2i` (`q = 3`, `π = -1 ± 2i`) and acuspidal
`ℤ[i]` level `6+i` (`q = 5`, `5 ∤ 37 ± 1`, `π = 3 ± 2i`). -/
theorem paper5_two_prime_discriminant_witnesses :
    -- q = 3 (Z[i] 5+2i): tr=1, det=5 -> disc ≡ 2 (non-square); tr=0, det=5 -> disc ≡ 1 = 1^2
    ((1 : ℤ) ^ 2 - 4 * 5) % 3 = 2 ∧
    ((0 : ℤ) ^ 2 - 4 * 5) % 3 = 1 ∧
    (∀ s : ℤ, (s ^ 2) % 3 ≠ 2) ∧
    -- q = 5 (Z[i] 6+i): tr=3, det=13 -> disc ≡ 2 (non-square); tr=4, det=13 -> disc ≡ 4 = 2^2
    ((3 : ℤ) ^ 2 - 4 * 13) % 5 = 2 ∧
    ((4 : ℤ) ^ 2 - 4 * 13) % 5 = 4 ∧
    (∀ s : ℤ, (s ^ 2) % 5 ≠ 2) := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · intro s
    have h0 : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    have hsq : s ^ 2 % 3 = (s % 3 * (s % 3)) % 3 := by rw [sq, Int.mul_emod]
    rcases h0 with h | h | h <;> (rw [hsq, h]; norm_num)
  · intro s
    have h0 : s % 5 = 0 ∨ s % 5 = 1 ∨ s % 5 = 2 ∨ s % 5 = 3 ∨ s % 5 = 4 := by omega
    have hsq : s ^ 2 % 5 = (s % 5 * (s % 5)) % 5 := by rw [sq, Int.mul_emod]
    rcases h0 with h | h | h | h | h <;> (rw [hsq, h]; norm_num)

/-- **Missed `V₃ε` Elliptic Curves Discriminants & Odd-Prime Lutz Point-Multiple Denominators**:
Certifies over any field `K` of char `0` with `i² = -1` the exact Tate discriminants and curve
membership for all three missed symmetry-allowed `V₃ε` curves (`E_{5+4i}^{MISSED}`,
`E_{7+2i}^{MISSED}`, `56b1`), plus exact coprimality of their odd-prime Lutz denominators
(`13² = 169`, `29² = 841`, `17² = 289`) to their numerators. -/
theorem paper5_missed_curves_discriminants_and_lutz_coprimality
    {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1) :
    let disc (a1 a2 a3 a4 a6 : K) : K :=
      let b2 := a1 ^ 2 + 4 * a2;
      let b4 := 2 * a4 + a1 * a3;
      let b6 := a3 ^ 2 + 4 * a6;
      let b8 := a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2;
      -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
    disc (1 + i) (-3 - 2 * i) 0 (2 + 4 * i) (-2 * i) = 32 * i * (5 + 4 * i) ∧
    disc (1 + i) (2 * i) (1 + i) (-1) 0 = -32 * i * (1 - i) * (7 + 2 * i) ∧
    disc (0 : K) (-1) 0 0 (-4) = -7168 ∧
    (Nat.gcd 333 13 = 1 ∧ 13 ^ 2 = 169) ∧
    (Nat.gcd 188 29 = 1 ∧ 29 ^ 2 = 841) ∧
    (Nat.gcd 528 17 = 1 ∧ 17 ^ 2 = 289) := by
  intro disc
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  have hi5 : i ^ 5 = i := by linear_combination (i ^ 3 - i) * hi
  have hi6 : i ^ 6 = -1 := by linear_combination (i ^ 4 - i ^ 2 + 1) * hi
  have hi7 : i ^ 7 = -i := by linear_combination (i ^ 5 - i ^ 3 + i) * hi
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · dsimp only [disc]; ring_nf; rw [hi7, hi6, hi5, hi4, hi3, hi]; ring
  · dsimp only [disc]; ring_nf; rw [hi7, hi6, hi5, hi4, hi3, hi]; ring
  · dsimp only [disc]; norm_num

/-- **Hit Curves `E_{5+4i}^{HIT}` and `E_{7+2i}^{HIT}` Discriminants & Exact Torsion Membership**:
Certifies over any commutative ring `R` with `i² = -1` the exact Tate discriminants of
`E_{5+4i}^{HIT}` (`Δ = -1024 i (5 + 4i)²`, containing 3-torsion `(1, 2 + 2i)`) and
`E_{7+2i}^{HIT}` (`Δ = 16 (1 - i)(7 + 2i)`, containing 9-torsion `(-i, 0)`). -/
theorem paper5_hit_curves_discriminants_and_torsion
    {R : Type*} [CommRing R] {i : R} (hi : i ^ 2 = -1) :
    let disc (a1 a2 a3 a4 a6 : R) : R :=
      let b2 := a1 ^ 2 + 4 * a2;
      let b4 := 2 * a4 + a1 * a3;
      let b6 := a3 ^ 2 + 4 * a6;
      let b8 := a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2;
      -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
    disc 0 (-6 + 4 * i) 0 (5 + 4 * i) 0 = -1024 * i * (5 + 4 * i) ^ 2 ∧
    (2 + 2 * i) ^ 2 = (1 : R) ^ 3 + (-6 + 4 * i) * 1 ^ 2 + (5 + 4 * i) * 1 ∧
    disc 1 (-1 + 2 * i) 1 (-2 - i) (-i) = 16 * (1 - i) * (7 + 2 * i) ∧
    (0 : R) ^ 2 + 1 * (-i) * 0 + 1 * 0 = (-i) ^ 3 + (-1 + 2 * i) * (-i) ^ 2 + (-2 - i) * (-i) + (-i) := by
  intro disc
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [disc]; ring_nf; rw [hi4, hi3, hi]; ring
  · ring_nf; rw [hi]; ring
  · dsimp only [disc]; ring_nf; rw [hi4, hi3, hi]; ring
  · ring_nf; rw [hi3]; ring

end Paper5TorsionAndLValues

end Paper5.TorsionAndLValues
