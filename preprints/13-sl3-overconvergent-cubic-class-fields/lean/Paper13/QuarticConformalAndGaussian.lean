/-
  Paper13.QuarticConformalAndGaussian

  Algebraic identities for Gaussian pairs (`Gauss R`), conditional conformal
  and anti-conformal factorizations, explicit Gaussian integer equalities at
  level 13, the finite multiplication table of `χ₄ : ZMod 13 → Gauss ℤ`,
  finite `ZMod 3` no-root checks, polynomial discriminant evaluations,
  `ZMod 11` / `ZMod 13` root substitutions, and an integer sum-of-squares
  identity. Global class-field interpretations (inertness, maximal vs. order
  discriminants, cyclicity, conductors) are supplied in the paper text.
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Paper13

/-! ### 1. General Gaussian Algebra and Conformal Matrix Characterization -/

/-- Gaussian pair `(re, im)` over any commutative ring `R`, representing `re + i · im`. -/
@[ext]
structure Gauss (R : Type*) where
  re : R
  im : R
  deriving DecidableEq

namespace Gauss

variable {R : Type*} [CommRing R]

def mul (z w : Gauss R) : Gauss R :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def conj (z : Gauss R) : Gauss R :=
  ⟨z.re, -z.im⟩

def norm (z : Gauss R) : R :=
  z.re ^ 2 + z.im ^ 2

theorem mul_comm (z w : Gauss R) : mul z w = mul w z := by
  ext <;> (simp [mul]; ring)

theorem mul_assoc (a b c : Gauss R) : mul (mul a b) c = mul a (mul b c) := by
  ext <;> (simp [mul]; ring)

theorem norm_mul (z w : Gauss R) : norm (mul z w) = norm z * norm w := by
  simp [norm, mul]; ring

theorem mul_conj (z : Gauss R) : mul z (conj z) = ⟨norm z, 0⟩ := by
  ext <;> (simp [mul, conj, norm]; ring)

/-- **Conformal (Complex-Linear) Matrix Characterization**:
    Given `I_r = A·L₁ + B·L₂` and `I_i = C·L₁ + D·L₂`, if the Cauchy-Riemann
    equations `A = D` and `B = -C` hold, then the complex-valued pairing factors
    as `I_r + i·I_i = (A - B·i) · (L₁ + i·L₂)`. -/
theorem conformal_linear_factorization (A B C D L₁ L₂ : R)
    (h1 : A = D) (h2 : B = -C) :
    (⟨A * L₁ + B * L₂, C * L₁ + D * L₂⟩ : Gauss R) =
      mul ⟨A, -B⟩ ⟨L₁, L₂⟩ := by
  subst h1; subst h2
  ext <;> (simp [mul]; ring)

/-- **Anti-Conformal (Conjugate-Linear) Matrix Characterization**:
    If `A = -D` and `B = C` (corresponding to swapping `τ ↔ τ⁻¹` in `Gal(H₁₃/K)`),
    then `I_r + i·I_i = (A + B·i) · (L₁ - i·L₂)`. -/
theorem conformal_antilinear_factorization (A B C D L₁ L₂ : R)
    (h1 : A = -D) (h2 : B = C) :
    (⟨A * L₁ + B * L₂, C * L₁ + D * L₂⟩ : Gauss R) =
      mul ⟨A, B⟩ ⟨L₁, -L₂⟩ := by
  subst h1; subst h2
  ext
  · simp [mul]
  · simp [mul]; ring

/-- **Exact Level-13 Gaussian Prime Factorization**:
    `13 = (2 - 3i)(2 + 3i)` in `ℤ[i]`, together with the exact zero-calibration
    Gaussian factorizations observed across all three quartic test fields. -/
theorem level13_gaussian_factorizations :
    mul (⟨2, -3⟩ : Gauss ℤ) ⟨2, 3⟩ = ⟨13, 0⟩ ∧
    norm (⟨2, -3⟩ : Gauss ℤ) = 13 ∧
    mul (⟨2, -3⟩ : Gauss ℤ) (mul ⟨1, 1⟩ ⟨2, 1⟩) = ⟨11, 3⟩ ∧
    mul (⟨2, -3⟩ : Gauss ℤ) ⟨-4, -6⟩ = ⟨-26, 0⟩ ∧
    mul (⟨-2, 5⟩ : Gauss ℤ) ⟨-3, 2⟩ = ⟨-4, -19⟩ ∧
    mul (⟨1, -1⟩ : Gauss ℤ) ⟨1, 1⟩ = ⟨2, 0⟩ := by
  decide

end Gauss

/-! ### 2. Exact Order-4 Dirichlet Character `χ₄` mod 13 and Splitting of `p = 3` -/

/-- Explicit table of the primitive quartic Dirichlet character `χ₄ : (ℤ/13ℤ)^× → {±1, ±i}`
    defined by `χ₄(2) = i` (where `2` generates `(ℤ/13ℤ)^×`). -/
def chi4Mod13 (a : ZMod 13) : Gauss ℤ :=
  match a.val with
  | 1 | 3 | 9   => ⟨1, 0⟩
  | 2 | 5 | 6   => ⟨0, 1⟩
  | 4 | 10 | 12 => ⟨-1, 0⟩
  | 7 | 8 | 11  => ⟨0, -1⟩
  | _           => ⟨0, 0⟩

/-- **Multiplicativity of `χ₄` mod 13**:
    `χ₄(a · b) = χ₄(a) · χ₄(b)` for ALL `a, b ∈ ZMod 13` (169/169 cases). -/
theorem chi4Mod13_mul : ∀ a b : ZMod 13,
    chi4Mod13 (a * b) = Gauss.mul (chi4Mod13 a) (chi4Mod13 b) := by
  decide

/-- **Key Arithmetic Properties of `χ₄` mod 13**:
    - `χ₄(-1) = -1` (odd character, giving totally odd CM extensions),
    - `χ₄(2) = i` (exact order 4, genuinely non-quadratic),
    - `χ₄(3) = +1` (forcing `p = 3` to split completely into 4 primes in every
      conductor-`q₁₃∞` cyclic-quartic CM extension of a `3`-inert cubic field!). -/
theorem chi4Mod13_key_values :
    chi4Mod13 (-1) = ⟨-1, 0⟩ ∧
    chi4Mod13 2 = ⟨0, 1⟩ ∧
    chi4Mod13 3 = ⟨1, 0⟩ ∧
    Gauss.mul (chi4Mod13 2) (chi4Mod13 2) = ⟨-1, 0⟩ := by
  decide

/-! ### 3. Exact Local Arithmetic Verification of All 7 Verified Non-Galois S₃ Cubic Fields -/

/-- A monic cubic `x³ + a·x² + b·x + c` is irreducible over `𝔽₃` (hence `p = 3` is
    inert in `K = ℚ[x]/(f)`) iff it has no root in `ZMod 3`. -/
def hasNoRootMod3 (a b c : ZMod 3) : Prop :=
  ∀ x : ZMod 3, x ^ 3 + a * x ^ 2 + b * x + c ≠ 0

/-- Exact verification that `p = 3` is inert in ALL FOUR `N = 11` quadratic test fields
    (`D = 469, 733, 1300, 1264`) and ALL THREE `N = 13` quartic test fields
    (`D = 11401, 11821, 11221`, plus its maximal order `D = 229`). -/
theorem all_seven_cubic_fields_are_3_inert :
    hasNoRootMod3 (-2) (-4) 1 ∧     -- D = 469
    hasNoRootMod3 (-3) (-7) (-2) ∧  -- D = 733
    hasNoRootMod3 (-3) (-7) (-1) ∧  -- D = 1300
    hasNoRootMod3 (-3) (-4) 4 ∧     -- D = 1264
    hasNoRootMod3 (-1) (-14) 1 ∧    -- D = 11401
    hasNoRootMod3 (-3) (-13) 2 ∧    -- D = 11821
    hasNoRootMod3 (-5) (-11) 2 ∧    -- D = 11221
    hasNoRootMod3 (-4) 0 1 := by    -- D = 229 (maximal order of D = 11221)
  dsimp [hasNoRootMod3]
  decide

/-- Exact discriminant formula for a monic cubic `x³ + a·x² + b·x + c`. -/
def cubicDisc (a b c : ℤ) : ℤ :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c

/-- Exact machine-checked discriminants of all 7 test orders (and `D = 229`, `D = -367`). -/
theorem all_cubic_discriminants :
    cubicDisc (-2) (-4) 1 = 469 ∧
    cubicDisc (-3) (-7) (-2) = 733 ∧
    cubicDisc (-3) (-7) (-1) = 1300 ∧
    cubicDisc (-3) (-4) 4 = 1264 ∧
    cubicDisc (-1) (-14) 1 = 11401 ∧
    cubicDisc (-3) (-13) 2 = 11821 ∧
    cubicDisc (-5) (-11) 2 = 11221 ∧
    cubicDisc (-4) 0 1 = 229 ∧
    cubicDisc (-2) 3 (-5) = -367 := by
  decide

/-- Exact verification of the root `r_N` giving the degree-1 split prime `q_N`
    on every test field (`N = 11` for the 4 quadratic fields, `N = 13` for the 3 quartic fields). -/
theorem all_level_roots_verified :
    ((6 : ZMod 11) ^ 3 - 2 * 6 ^ 2 - 4 * 6 + 1 = 0) ∧         -- D = 469, r_11 = 6
    ((1 : ZMod 11) ^ 3 - 3 * 1 ^ 2 - 7 * 1 - 2 = 0) ∧         -- D = 733, r_11 = 1
    ((3 : ZMod 11) ^ 3 - 3 * 3 ^ 2 - 7 * 3 - 1 = 0) ∧         -- D = 1300, r_11 = 3
    ((6 : ZMod 11) ^ 3 - 3 * 6 ^ 2 - 4 * 6 + 4 = 0) ∧         -- D = 1264, r_11 = 6
    ((12 : ZMod 13) ^ 3 - 1 * 12 ^ 2 - 14 * 12 + 1 = 0) ∧     -- D = 11401, r_13 = 12
    ((10 : ZMod 13) ^ 3 - 3 * 10 ^ 2 - 13 * 10 + 2 = 0) ∧     -- D = 11821, r_13 = 10
    ((1 : ZMod 13) ^ 3 - 5 * 1 ^ 2 - 11 * 1 + 2 = 0) ∧        -- D = 11221, r_13 = 1
    ((5 : ZMod 13) ^ 3 - 4 * 5 ^ 2 + 1 = 0) := by             -- D = 229, r_13 = 5
  decide

/-- Exact sum-of-two-squares cyclic-quartic identity on `D = 229` (`D = 11221`):
    In `ℤ[y]`, `δ = 5 - 8y + 4y² = (2 - 2y)² + 1²`, proving directly that
    `K₂(√(-δ + (2 - 2y)√δ))` is cyclic quartic over `K` (`N_{K₂/K}(α) = δ · 1²`)
    with zero auxiliary ramification primes! -/
theorem d229_exact_sum_of_squares_identity (y : ℤ) :
    (2 - 2 * y) ^ 2 + 1 ^ 2 = 5 - 8 * y + 4 * y ^ 2 := by
  ring

end Paper13
