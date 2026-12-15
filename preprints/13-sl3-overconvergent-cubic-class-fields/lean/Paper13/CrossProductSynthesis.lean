/-
  Paper13.CrossProductSynthesis

  Polynomial and commutative-ring identities used by the cross-product and
  palindromic synthesis algorithms:
    1. Frobenius trace-zero identity (`frobenius_trace_zero_inversion`):
       for σ³ = id and X = L - σ(L), Tr(X) = 0 and 2·X + σ(X) = 3·L - Tr(L).
    2. 3D cross-product orthogonality (`cross3_dot_linear_combo`) and integer
       collinearity divisibility (`cross3_collinear_mod`, `int_cross3_collinear_dvd`).
    3. Quadratic norm-check identity (`quadratic_norm_check`): (d·λ)(d·λ⁻¹) = d².
    4. Palindromic quadratic and quartic elimination/symmetry identities
       (`palindromic_quadratic_root`, `palindromic_quartic_elimination`,
       `palindromic_quartic_symmetry`).
  Does NOT formalize 3-adic valuations, exponentials, lattice determinants, or LLL.
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic

namespace Paper13

section CrossProductElimination

variable {R : Type*} [CommRing R]

/-- Standard 3D cross product over an arbitrary commutative ring `R`. -/
def cross3 (u v : R × R × R) : R × R × R :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Standard 3D dot product over an arbitrary commutative ring `R`. -/
def dot3 (u v : R × R × R) : R :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Scalar multiplication and addition on `R³`. -/
def smul3 (c : R) (u : R × R × R) : R × R × R :=
  (c * u.1, c * u.2.1, c * u.2.2)

def add3 (u v : R × R × R) : R × R × R :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

/-- **Cross-Product Norm-Elimination Theorem (General Commutative Ring)**:
    For ANY vectors `w, w_inv ∈ R³` and ANY scalars `a, b ∈ R`, the vector
    `n = w × w_inv` is strictly orthogonal to every linear combination `a·w + b·w_inv`.
    In blind synthesis over non-Galois cubic fields, this eliminates the unknown
    field-dependent norm factor `λ ∈ ℚ_p^×` from `T = λ·w + λ⁻¹·w_inv`. -/
theorem cross3_dot_linear_combo (w w_inv : R × R × R) (a b : R) :
    dot3 (cross3 w w_inv) (add3 (smul3 a w) (smul3 b w_inv)) = 0 := by
  rcases w with ⟨w0, w1, w2⟩
  rcases w_inv with ⟨v0, v1, v2⟩
  unfold dot3 cross3 add3 smul3
  ring

/-- **Cross-Product Self-Annihilation**: `w × w = 0` over any commutative ring. -/
theorem cross3_self (w : R × R × R) : cross3 w w = (0, 0, 0) := by
  rcases w with ⟨w0, w1, w2⟩
  unfold cross3
  ext <;> ring

/-- **Valuation-Enhanced Collinearity Identity**:
    If `T_scaled = c₁ · w + c₂ · w_inv`, then `T_scaled × w_inv = c₁ · (w × w_inv)`.
    Hence whenever `M ∣ c₁` (for instance `M = p^{e_max + e}` for a pure `p`-unit
    of valuation `e > 0`), every coordinate of `T_scaled × w_inv` is divisible by `M`! -/
theorem cross3_collinear_mod (w w_inv : R × R × R) (c₁ c₂ : R) :
    cross3 (add3 (smul3 c₁ w) (smul3 c₂ w_inv)) w_inv =
      smul3 c₁ (cross3 w w_inv) := by
  rcases w with ⟨w0, w1, w2⟩
  rcases w_inv with ⟨v0, v1, v2⟩
  unfold cross3 add3 smul3
  ext <;> ring

/-- Exact divisibility corollary over `ℤ` (used to add `p^{e_max + e}` collinearity
    constraints to the 6D synthesis lattice for degree-12 cyclic-quartic CM units). -/
theorem int_cross3_collinear_dvd (w w_inv : ℤ × ℤ × ℤ) (M k c₂ : ℤ) :
    let T := add3 (smul3 (M * k) w) (smul3 c₂ w_inv)
    let C := cross3 T w_inv
    M ∣ C.1 ∧ M ∣ C.2.1 ∧ M ∣ C.2.2 := by
  intro T C
  have h : C = smul3 (M * k) (cross3 w w_inv) := cross3_collinear_mod w w_inv (M * k) c₂
  rw [h]
  rcases cross3 w w_inv with ⟨n0, n1, n2⟩
  unfold smul3
  refine ⟨⟨k * n0, by ring⟩, ⟨k * n1, by ring⟩, ⟨k * n2, by ring⟩⟩

/-- **Independent Quadratic Norm-Check Identity**:
    For any unit `λ` (`λ * λ_inv = 1`), if `a = d * λ` and `b = d * λ_inv`,
    then `a * b = d²`, independent of `λ` (and likewise if `a = d * p^e * λ`
    and `b = d * p^{-e} * λ_inv` with `p^e * p^{-e} = 1`). -/
theorem quadratic_norm_check (d lam lam_inv : R) (hlam : lam * lam_inv = 1) :
    (d * lam) * (d * lam_inv) = d ^ 2 := by
  calc
    (d * lam) * (d * lam_inv) = d ^ 2 * (lam * lam_inv) := by ring
    _ = d ^ 2 * 1 := by rw [hlam]
    _ = d ^ 2 := by ring

/-- **Frobenius Trace-Zero Inversion Identity**:
    For any ring endomorphism `σ : R →+* R` of order 3 (`σ³ = id`), given `L ∈ R`
    and its non-cyclotomic Frobenius difference `X = L - σ(L)`:
    (1) `Tr(X) = X + σ(X) + σ²(X) = 0`, and
    (2) `2·X + σ(X) = 3·L - (L + σ(L) + σ²(L))`, so `2·X + σ(X)` differs from `3·L`
        solely by the `σ`-invariant trace `Tr(L)`. -/
theorem frobenius_trace_zero_inversion (σ : R →+* R) (hσ3 : ∀ x, σ (σ (σ x)) = x) (L : R) :
    let X := L - σ L
    let TrL := L + σ L + σ (σ L)
    (X + σ X + σ (σ X) = 0) ∧
    (2 * X + σ X = 3 * L - TrL) ∧
    (σ TrL = TrL) := by
  intro X TrL
  have h1 : σ X = σ L - σ (σ L) := by simp [X]
  have h2 : σ (σ X) = σ (σ L) - L := by simp [X, hσ3]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, h1]; dsimp [X]; ring
  · rw [h1]; dsimp [X, TrL]; ring
  · dsimp [TrL]
    rw [map_add, map_add, hσ3]
    ring

/-- **Palindromic Quadratic Reciprocal Polynomial Identity (Degree-6 CM Case)**:
    If `u · u_inv = 1` and `d · (u + u_inv) = T_d`, then `u` satisfies the palindromic
    quadratic `d · u² - T_d · u + d = 0`. -/
theorem palindromic_quadratic_root (d u u_inv T_d : R)
    (hu : u * u_inv = 1) (hT : d * (u + u_inv) = T_d) :
    d * u ^ 2 - T_d * u + d = 0 := by
  rw [← hT]
  calc
    d * u ^ 2 - d * (u + u_inv) * u + d = d - d * (u * u_inv) := by ring
    _ = d - d * 1 := by rw [hu]
    _ = 0 := by ring

/-- **Palindromic Quartic Reciprocal Polynomial Identity (Degree-12 Cyclic-Quartic CM Case)**:
    Given `T₁ = u₁ + u₁⁻¹` with `d · T₁ = A + B · s` where `s² = δ`, multiplying out
    `(d · Y² - (A + B·s) · Y + d) · (d · Y² - (A - B·s) · Y + d)` eliminates `s`
    and yields the exact palindromic quartic over `K`:
      `d²(Y⁴ + 1) - 2dA(Y³ + Y) + (A² - B²δ + 2d²) Y²`. -/
theorem palindromic_quartic_elimination (d A B s δ Y : R) (hs : s ^ 2 = δ) :
    (d * Y ^ 2 - (A + B * s) * Y + d) * (d * Y ^ 2 - (A - B * s) * Y + d) =
      d ^ 2 * (Y ^ 4 + 1) - 2 * d * A * (Y ^ 3 + Y) + (A ^ 2 - B ^ 2 * δ + 2 * d ^ 2) * Y ^ 2 := by
  calc
    (d * Y ^ 2 - (A + B * s) * Y + d) * (d * Y ^ 2 - (A - B * s) * Y + d)
        = d ^ 2 * (Y ^ 4 + 1) - 2 * d * A * (Y ^ 3 + Y) +
          (A ^ 2 - B ^ 2 * s ^ 2 + 2 * d ^ 2) * Y ^ 2 := by ring
    _ = d ^ 2 * (Y ^ 4 + 1) - 2 * d * A * (Y ^ 3 + Y) +
          (A ^ 2 - B ^ 2 * δ + 2 * d ^ 2) * Y ^ 2 := by rw [hs]

/-- Exact symmetry (palindromicity) of the quartic reciprocal polynomial over `K`:
    reversing `Y` to `Y⁻¹` (multiplied by `Y⁴`) leaves `Q₄` identically invariant. -/
theorem palindromic_quartic_symmetry (d A B δ Y Y_inv : R) (hY : Y * Y_inv = 1) :
    let Q4 (Z : R) :=
      d ^ 2 * (Z ^ 4 + 1) - 2 * d * A * (Z ^ 3 + Z) + (A ^ 2 - B ^ 2 * δ + 2 * d ^ 2) * Z ^ 2
    Y ^ 4 * Q4 Y_inv = Q4 Y := by
  intro Q4
  dsimp [Q4]
  have h2 : Y ^ 2 * Y_inv ^ 2 = 1 := by
    calc Y ^ 2 * Y_inv ^ 2 = (Y * Y_inv) ^ 2 := by ring
    _ = 1 := by rw [hY]; ring
  have h3 : Y ^ 3 * Y_inv ^ 3 = 1 := by
    calc Y ^ 3 * Y_inv ^ 3 = (Y * Y_inv) ^ 3 := by ring
    _ = 1 := by rw [hY]; ring
  have h4 : Y ^ 4 * Y_inv ^ 4 = 1 := by
    calc Y ^ 4 * Y_inv ^ 4 = (Y * Y_inv) ^ 4 := by ring
    _ = 1 := by rw [hY]; ring
  calc
    Y ^ 4 * (d ^ 2 * (Y_inv ^ 4 + 1) - 2 * d * A * (Y_inv ^ 3 + Y_inv) +
             (A ^ 2 - B ^ 2 * δ + 2 * d ^ 2) * Y_inv ^ 2)
        = d ^ 2 * (Y ^ 4 * Y_inv ^ 4 + Y ^ 4)
          - 2 * d * A * (Y * (Y ^ 3 * Y_inv ^ 3) + Y ^ 3 * (Y * Y_inv))
          + (A ^ 2 - B ^ 2 * δ + 2 * d ^ 2) * (Y ^ 2 * (Y ^ 2 * Y_inv ^ 2)) := by ring
    _ = d ^ 2 * (1 + Y ^ 4)
          - 2 * d * A * (Y * 1 + Y ^ 3 * 1)
          + (A ^ 2 - B ^ 2 * δ + 2 * d ^ 2) * (Y ^ 2 * 1) := by rw [h4, h3, hY, h2]
    _ = d ^ 2 * (Y ^ 4 + 1) - 2 * d * A * (Y ^ 3 + Y) +
          (A ^ 2 - B ^ 2 * δ + 2 * d ^ 2) * Y ^ 2 := by ring

end CrossProductElimination

end Paper13
