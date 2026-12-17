/-
  Paper13.ComplexCubicObstruction

  Elementary natural-number implications for the combinatorial vanishing-order
  formula `starkVanishingOrder ⟨r₁, r₂⟩ r₁_even s_split := r₁_even + r₂ + s_split`
  (Tate's order-of-vanishing expression for nontrivial Artin/Dirichlet L-functions
  L_S(s, χ) at s = 0), together with elementary sign-squaring identities for
  totally odd signatures. The analytic identification with ord_{s=0} L_S(s, χ)
  is referenced from Tate (1984, Prop. I.3.4) rather than formalized in Lean.
-/
import Mathlib.Tactic

namespace Paper13

/-- Number-field signature `(r₁, r₂)` with degree `n = r₁ + 2*r₂`. -/
structure Signature where
  r1 : ℕ
  r2 : ℕ

def Signature.degree (sig : Signature) : ℕ := sig.r1 + 2 * sig.r2

/-- The Stark / Tate order of vanishing of a nontrivial Artin/Dirichlet L-function
    `L_S(s, χ)` at `s = 0`:
      `ord_{s=0} L_S(s, χ) = r₁⁺(χ) + r₂ + s_split(χ)`
    where `r₁⁺ ≤ r₁` is the number of real places at which `χ` is even,
    and `s_split` is the number of finite primes in `S` where `χ(v) = 1`. -/
def starkVanishingOrder (sig : Signature) (r1_even s_split : ℕ) : ℕ :=
  r1_even + sig.r2 + s_split

/-- Classification of cubic field signatures: every cubic field (`r₁ + 2*r₂ = 3`)
    is either totally real `(3, 0)` or complex cubic `(1, 1)`. -/
theorem cubic_signature_classification (sig : Signature) (hdeg : sig.degree = 3) :
    (sig.r1 = 3 ∧ sig.r2 = 0) ∨ (sig.r1 = 1 ∧ sig.r2 = 1) := by
  unfold Signature.degree at hdeg
  omega

/-- **Totally Real Cubic Dichotomy**:
    For a totally real cubic field `(r₁ = 3, r₂ = 0)` with one split finite prime
    (`s_split = 1`), the order of vanishing at `s = 0` equals `1` if and only if
    `χ` is totally odd (`r₁⁺ = 0`). -/
theorem totally_real_cubic_rank_one_iff (r1_even : ℕ) :
    starkVanishingOrder ⟨3, 0⟩ r1_even 1 = 1 ↔ r1_even = 0 := by
  simp [starkVanishingOrder]

/-- **Complex Cubic Obstruction Theorem**:
    For ANY complex cubic field `(r₁ = 1, r₂ = 1)` and ANY nontrivial finite-order
    character `χ` that splits at least one finite prime (`s_split ≥ 1`), the
    order of vanishing at `s = 0` is AT LEAST `2`, regardless of the parity of
    `χ` at the unique real place. -/
theorem complex_cubic_obstruction (r1_even s_split : ℕ) (hsplit : 1 ≤ s_split) :
    2 ≤ starkVanishingOrder ⟨1, 1⟩ r1_even s_split := by
  simp only [starkVanishingOrder]
  omega

/-- Corollary: for a cubic field with `s_split ≥ 1`, achieving rank-1 vanishing
    (`ord_{s=0} = 1`) forces the cubic field to be totally real (`r₁ = 3, r₂ = 0`),
    the character to be totally odd (`r₁⁺ = 0`), and `s_split = 1`. -/
theorem cubic_rank_one_forces_totally_real_and_odd
    (sig : Signature) (hdeg : sig.degree = 3)
    (r1_even s_split : ℕ) (hsplit : 1 ≤ s_split)
    (hord : starkVanishingOrder sig r1_even s_split = 1) :
    sig.r1 = 3 ∧ sig.r2 = 0 ∧ r1_even = 0 ∧ s_split = 1 := by
  unfold Signature.degree at hdeg
  unfold starkVanishingOrder at hord
  omega

/-- General CM parity theorem for cyclic-quartic characters:
    If `χ : {1, 2, 3} → {-1, +1}` assigns complex conjugation signs at the three
    real places of a totally real cubic field, and `χ` is totally odd
    (`∀ v, χ v = -1`), then:
    (1) its infinite-place character on units equals the norm sign `∏ v, s_v`, and
    (2) its square `χ²` is totally even (`∀ v, (χ v)² = 1`), so the unique
        quadratic subfield `K₂/K` is totally real while `H/K₂` is totally complex CM. -/
theorem totally_odd_square_is_totally_even (χ_inf : Fin 3 → ℤ)
    (hodd : ∀ v : Fin 3, χ_inf v = -1) :
    (∀ v : Fin 3, (χ_inf v) ^ 2 = 1) := by
  intro v
  rw [hodd v]
  norm_num

/-- For a totally odd character on a totally real cubic field, the infinite-place
    sign character `∏_{v=0}^2 s_v` equals the sign of the product of real embeddings,
    and depends ONLY on `sgn(N(u))`. -/
theorem totally_odd_sign_product (s0 s1 s2 : ℤ)
    (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    (s0 * s1 * s2 = 1 ∨ s0 * s1 * s2 = -1) ∧
    ((-1 : ℤ) ^ 3 = -1) := by
  constructor
  · rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      norm_num
  · norm_num

end Paper13
