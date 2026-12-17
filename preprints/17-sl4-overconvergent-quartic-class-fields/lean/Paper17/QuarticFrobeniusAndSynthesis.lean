/-
  Paper17.QuarticFrobeniusAndSynthesis

  Exact algebraic identities for cyclic degree-4 unramified Frobenius inversion
  (in ℚ₈₁ / ℚ₃ where 4 is a 3-adic unit!), trace-free algebraic recognition
  eliminating the unknown Frobenius-trace scalar λ ∈ ℤ₃ˣ, and palindromic
  degree-8 CM minimal polynomial synthesis for all four non-Galois S₄
  totally real quartic benchmark fields (D = 16448, 99584, 80672, 50432):

  1. Exact degree-4 Frobenius inversion identity over any commutative ring R
     with additive endomorphism σ satisfying σ⁴ = id:
       (1 - σ)(3w + 2σw + σ²w) = 4w - (w + σw + σ²w + σ³w).
     On ker(Tr), when 4 is invertible (true at p = 3 with ZERO precision loss),
     (1 - σ)⁻¹(w) = 4⁻¹ · (3w + 2σw + σ²w).
  2. Exact trace-kernel characterization:
     (1 - σ) z₁ = (1 - σ) z₂ ↔ σ(z₁ - z₂) = z₁ - z₂
     (showing log₃(u_GS) is recovered up to a single unknown ℚ₃-scalar!).
  3. Exact trace-free quadratic certification identity:
     for t = s² λ a + λ⁻¹ b with a · b = 1, setting X = s² λ and Y = λ⁻¹ gives
     X · Y = s² and u = s λ a satisfies u² - s⁻¹ t u + 1 = 0!
  4. Exact palindromic degree-8 polynomial expansion:
     for any P₄(T) = T⁴ + c₃ T³ + c₂ T² + c₁ T + c₀ and scale s,
     P₈(Y) = Y⁴ · P₄(s(Y + Y⁻¹)) is palindromic (a_k = a_{8-k}) and
     vanishes at any invertible root u with P₄(s(u + u⁻¹)) = 0.
  5. Exact matrix-algebraic certifications for ALL FOUR non-Galois S₄
     benchmark fields (D = 16448, 99584, 80672, 50432):
       - Exact Cayley-Hamilton annihilation P₄(T_K) = 0 in M₄(ℤ),
       - Exact pure 3-unit relation (A² + B²) · T_K = 6 (A² - B²) in M₄(ℤ),
       - Exact identity Y⁴ · P₄(3(Y + Y⁻¹)) = P₈(Y) over ℤ[Y]!
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import Paper17.MiracleLevelAndTaylorBasis

namespace Paper17

section CyclicFrobenius4

variable {R : Type*} [CommRing R]

/-- Trace of an element `w` under an order-4 additive endomorphism `σ`. -/
def frob4Trace (σ : R →+ R) (w : R) : R :=
  w + σ w + σ (σ w) + σ (σ (σ w))

/-- Numerator of the canonical inverse of `1 - σ` on `ker(Tr)`:
    `invNum(w) = 3w + 2σ(w) + σ²(w)`. -/
def frob4InvNum (σ : R →+ R) (w : R) : R :=
  3 * w + 2 * σ w + σ (σ w)

/-- **Exact Degree-4 Frobenius Inversion Identity:**
    For any additive endomorphism `σ : R →+ R` and any `w ∈ R`:
      `(1 - σ)(3w + 2σw + σ²w) = 4w - (w + σw + σ²w + σ³w)`.
    On `ker(Tr)`, when `4` is invertible (true in `ℤ₃` since `4 ≡ 1 (mod 3)`),
    `4⁻¹ (3w + 2σw + σ²w)` is a right inverse of `1 - σ` with zero 3-adic precision loss. -/
theorem frob4_inversion_identity (σ : R →+ R) (w : R) :
    frob4InvNum σ w - σ (frob4InvNum σ w) = 4 * w - frob4Trace σ w := by
  unfold frob4InvNum frob4Trace
  have h1 : σ (3 * w + 2 * σ w + σ (σ w)) =
      3 * σ w + 2 * σ (σ w) + σ (σ (σ w)) := by
    have h3 : ∀ x : R, σ (3 * x) = 3 * σ x := by
      intro x
      have : (3 : R) * x = x + x + x := by ring
      rw [this, map_add, map_add]; ring
    have h2 : ∀ x : R, σ (2 * x) = 2 * σ x := by
      intro x
      have : (2 : R) * x = x + x := by ring
      rw [this, map_add]; ring
    rw [map_add, map_add, h3, h2]
  rw [h1]
  ring

/-- Right-inverse identity when `Tr(w) = 0` and `4` has inverse `inv4`. -/
theorem frob4_inv_right_on_ker_trace (σ : R →+ R)
    (inv4 : R) (h4 : inv4 * 4 = 1) (w : R)
    (htr : frob4Trace σ w = 0)
    (hσ_smul : ∀ x, σ (inv4 * x) = inv4 * σ x) :
    let z := inv4 * frob4InvNum σ w
    z - σ z = w := by
  dsimp only
  rw [hσ_smul, ← mul_sub, frob4_inversion_identity σ w, htr, sub_zero, ← mul_assoc, h4, one_mul]

/-- Exact kernel characterization of `1 - σ`:
    `(1 - σ) z₁ = (1 - σ) z₂` iff `z₁ - z₂` is `σ`-fixed (hence lies in `ℚ₃`). -/
theorem frob4_one_sub_ker (σ : R →+ R) (z₁ z₂ : R) :
    z₁ - σ z₁ = z₂ - σ z₂ ↔ σ (z₁ - z₂) = z₁ - z₂ := by
  rw [map_sub]
  constructor <;> intro h <;> linear_combination -h

/-- Exact trace-zero property of `(1 - σ) z` whenever `σ⁴ = id`. -/
theorem frob4_trace_one_sub_zero (σ : R →+ R)
    (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) (z : R) :
    frob4Trace σ (z - σ z) = 0 := by
  unfold frob4Trace
  simp only [map_sub, hσ4]
  ring

end CyclicFrobenius4

section TraceFreeSynthesis

variable {R : Type*} [CommRing R]

/-- **Trace-Free Quadratic Recognition Identity:**
    Given `a, b ∈ R` with `a · b = 1` (modeling `ζ u₀` and `(ζ u₀)⁻¹`),
    any scalar `λ, λ_inv ∈ R` with `λ · λ_inv = 1` (the unknown `ℤ₃ˣ` Frobenius-
    trace scalar), and `s ∈ R` (modeling `3^e`):
    putting `X = s² · λ`, `Y = λ_inv`, `t = X · a + Y · b`, and `u = s · λ · a`,
    we have:
      1. Exact quadratic certification `X · Y = s²`,
      2. Exact product relation `u · (λ_inv · b) = s`,
      3. Exact quadratic equation `s · u² - t · u + s = 0`. -/
theorem trace_free_quadratic_cert
    (a b lam lam_inv s : R)
    (hab : a * b = 1) (hlam : lam * lam_inv = 1) :
    let X := s ^ 2 * lam
    let Y := lam_inv
    let t := X * a + Y * b
    let u := s * lam * a
    X * Y = s ^ 2 ∧
    u * (lam_inv * b) = s ∧
    s * u ^ 2 - t * u + s = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · calc s ^ 2 * lam * lam_inv = s ^ 2 * (lam * lam_inv) := by ring
      _ = s ^ 2 * 1 := by rw [hlam]
      _ = s ^ 2 := by ring
  · calc s * lam * a * (lam_inv * b) = s * (lam * lam_inv) * (a * b) := by ring
      _ = s * 1 * 1 := by rw [hlam, hab]
      _ = s := by ring
  · calc s * (s * lam * a) ^ 2 - (s ^ 2 * lam * a + lam_inv * b) * (s * lam * a) + s
        = s - s * (lam * lam_inv) * (a * b) := by ring
      _ = s - s * 1 * 1 := by rw [hlam, hab]
      _ = 0 := by ring

/-- Coefficients `(a₀, a₁, a₂, a₃, a₄)` of the palindromic degree-8 polynomial
    `P₈(Y) = Y⁴ · P₄(s · (Y + Y⁻¹))` obtained from `P₄(T) = T⁴ + c₃ T³ + c₂ T² + c₁ T + c₀`.
    The full polynomial is
      `a₀ Y⁸ + a₁ Y⁷ + a₂ Y⁶ + a₃ Y⁵ + a₄ Y⁴ + a₃ Y³ + a₂ Y² + a₁ Y + a₀`. -/
def palin8Eval (c₀ c₁ c₂ c₃ s Y : R) : R :=
  let a₀ := s ^ 4
  let a₁ := c₃ * s ^ 3
  let a₂ := 4 * s ^ 4 + c₂ * s ^ 2
  let a₃ := 3 * c₃ * s ^ 3 + c₁ * s
  let a₄ := 6 * s ^ 4 + 2 * c₂ * s ^ 2 + c₀
  a₀ * Y ^ 8 + a₁ * Y ^ 7 + a₂ * Y ^ 6 + a₃ * Y ^ 5 + a₄ * Y ^ 4 +
  a₃ * Y ^ 3 + a₂ * Y ^ 2 + a₁ * Y + a₀

/-- **Palindromic Degree-8 Expansion Identity:**
    For any `c₀, c₁, c₂, c₃, s, Y ∈ R`:
      `palin8Eval c₀ c₁ c₂ c₃ s Y`
      `= (s * (Y^2 + 1))^4 + c₃ * Y * (s * (Y^2 + 1))^3 + c₂ * Y^2 * (s * (Y^2 + 1))^2`
        `+ c₁ * Y^3 * (s * (Y^2 + 1)) + c₀ * Y^4`.
    In particular, if `s * (Y^2 + 1) = t * Y` and `P₄(t) = 0`, then `palin8Eval ... Y = 0`. -/
theorem palin8_expansion_identity (c₀ c₁ c₂ c₃ s Y : R) :
    palin8Eval c₀ c₁ c₂ c₃ s Y =
      (s * (Y ^ 2 + 1)) ^ 4 +
      c₃ * Y * (s * (Y ^ 2 + 1)) ^ 3 +
      c₂ * Y ^ 2 * (s * (Y ^ 2 + 1)) ^ 2 +
      c₁ * Y ^ 3 * (s * (Y ^ 2 + 1)) +
      c₀ * Y ^ 4 := by
  unfold palin8Eval
  ring

theorem palin8_root_of_quartic (c₀ c₁ c₂ c₃ s t Y : R)
    (hquad : s * (Y ^ 2 + 1) = t * Y)
    (hp4 : t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀ = 0) :
    palin8Eval c₀ c₁ c₂ c₃ s Y = 0 := by
  rw [palin8_expansion_identity, hquad]
  calc (t * Y) ^ 4 + c₃ * Y * (t * Y) ^ 3 + c₂ * Y ^ 2 * (t * Y) ^ 2 +
        c₁ * Y ^ 3 * (t * Y) + c₀ * Y ^ 4
      = Y ^ 4 * (t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) := by ring
    _ = Y ^ 4 * 0 := by rw [hp4]
    _ = 0 := by ring

end TraceFreeSynthesis

section FourBenchmarkCertifications

/-- Exact verification of the pure 3-unit real-trace matrix identity
      `(A² + B²) · T_K = 6 · (A² - B²)`
    and Cayley-Hamilton minimal polynomial annihilation
      `T_K⁴ + c₃ T_K³ + c₂ T_K² + c₁ T_K + c₀ I₄ = 0`
    in `M₄(ℤ)`, PLUS the exact palindromic degree-8 expansion
      `palin8Eval c₀ c₁ c₂ c₃ 3 Y = P₈(Y)`
    for ALL FOUR non-Galois `S₄` benchmark fields (`D = 16448, 99584, 80672, 50432`)! -/
private def checkFieldUnitCert
    (b₁ b₂ b₃ b₄ : ℤ)
    (a₀ a₁ a₂ a₃ : ℤ) (e₀ e₁ e₂ e₃ : ℤ)
    (t₀ t₁ t₂ t₃ : ℤ)
    (c₀ c₁ c₂ c₃ : ℤ) : Prop :=
  let A := mulMat4 b₁ b₂ b₃ b₄ a₀ a₁ a₂ a₃
  let B := mulMat4 b₁ b₂ b₃ b₄ e₀ e₁ e₂ e₃
  let T := mulMat4 b₁ b₂ b₃ b₄ t₀ t₁ t₂ t₃
  let I4 : Matrix (Fin 4) (Fin 4) ℤ := 1
  (A * A + B * B) * T = (6 : ℤ) • (A * A - B * B) ∧
  T * T * T * T + c₃ • (T * T * T) + c₂ • (T * T) + c₁ • T + c₀ • I4 = 0

/-- **D = 16448** (`x⁴ - 2x³ - 6x² + 2`):
    `A = 1 + α - α²`, `B = 1 - α`, `t = -2 + 10α + 5α² - 2α³`,
    `P₄(T) = T⁴ - 4T³ - 32T² + 144T - 44`,
    `P₈(Y) = 81 Y⁸ - 108 Y⁷ + 36 Y⁶ + 108 Y⁵ - 134 Y⁴ + 108 Y³ + 36 Y² - 108 Y + 81`. -/
theorem cert_D16448_unit_and_poly (Y : ℤ) :
    checkFieldUnitCert (-2) (-6) 0 2  1 1 (-1) 0  1 (-1) 0 0  (-2) 10 5 (-2)  (-44) 144 (-32) (-4) ∧
    palin8Eval (-44) 144 (-32) (-4) 3 Y =
      81 * Y ^ 8 - 108 * Y ^ 7 + 36 * Y ^ 6 + 108 * Y ^ 5 - 134 * Y ^ 4 +
      108 * Y ^ 3 + 36 * Y ^ 2 - 108 * Y + 81 := by
  constructor
  · unfold checkFieldUnitCert mulMat4 companion4; decide
  · unfold palin8Eval; ring

/-- **D = 99584** (`x⁴ - 2x³ - 8x² + 4`):
    `A = -6 - 9α - α² + α³`, `B = α`, `t = 8α + 2α² - α³`,
    `P₄(T) = T⁴ - 32T² - 32T + 64`,
    `P₈(Y) = 81 Y⁸ + 36 Y⁶ - 96 Y⁵ - 26 Y⁴ - 96 Y³ + 36 Y² + 81`. -/
theorem cert_D99584_unit_and_poly (Y : ℤ) :
    checkFieldUnitCert (-2) (-8) 0 4  (-6) (-9) (-1) 1  0 1 0 0  0 8 2 (-1)  64 (-32) (-32) 0 ∧
    palin8Eval 64 (-32) (-32) 0 3 Y =
      81 * Y ^ 8 + 36 * Y ^ 6 - 96 * Y ^ 5 - 26 * Y ^ 4 -
      96 * Y ^ 3 + 36 * Y ^ 2 + 81 := by
  constructor
  · unfold checkFieldUnitCert mulMat4 companion4; decide
  · unfold palin8Eval; ring

/-- **D = 80672** (`x⁴ - 9x² - 8x + 2`):
    `A = -6 + 7α + 2α² - α³`, `B = -4`, `t = 2 - 6α - 2α² + α³`,
    `P₄(T) = T⁴ + 4T³ - 23T² - 60T + 52`,
    `P₈(Y) = 81 Y⁸ + 108 Y⁷ + 117 Y⁶ + 144 Y⁵ + 124 Y⁴ + 144 Y³ + 117 Y² + 108 Y + 81`. -/
theorem cert_D80672_unit_and_poly (Y : ℤ) :
    checkFieldUnitCert 0 (-9) (-8) 2  (-6) 7 2 (-1)  (-4) 0 0 0  2 (-6) (-2) 1  52 (-60) (-23) 4 ∧
    palin8Eval 52 (-60) (-23) 4 3 Y =
      81 * Y ^ 8 + 108 * Y ^ 7 + 117 * Y ^ 6 + 144 * Y ^ 5 + 124 * Y ^ 4 +
      144 * Y ^ 3 + 117 * Y ^ 2 + 108 * Y + 81 := by
  constructor
  · unfold checkFieldUnitCert mulMat4 companion4; decide
  · unfold palin8Eval; ring

/-- **D = 50432** (`x⁴ - 10x² - 12x - 1`):
    `A = -3 - 7α - 2α² + α³`, `B = -8 - 9α - α² + α³`, `t = -5 - 2α + α²`,
    `P₄(T) = T⁴ - 20T² + 16T + 4`,
    `P₈(Y) = 81 Y⁸ + 144 Y⁶ + 48 Y⁵ + 130 Y⁴ + 48 Y³ + 144 Y² + 81`. -/
theorem cert_D50432_unit_and_poly (Y : ℤ) :
    checkFieldUnitCert 0 (-10) (-12) (-1)  (-3) (-7) (-2) 1  (-8) (-9) (-1) 1  (-5) (-2) 1 0  4 16 (-20) 0 ∧
    palin8Eval 4 16 (-20) 0 3 Y =
      81 * Y ^ 8 + 144 * Y ^ 6 + 48 * Y ^ 5 + 130 * Y ^ 4 +
      48 * Y ^ 3 + 144 * Y ^ 2 + 81 := by
  constructor
  · unfold checkFieldUnitCert mulMat4 companion4; decide
  · unfold palin8Eval; ring

/-- Exact verification of the companion `i · u_GS` real-trace matrix identity
      `(A² + B²) · T_{iu} = -12 · (A · B)`
    (since `i · u = (-2AB + (A² - B²) i) / (A² + B²)`, so `3(i u + (i u)⁻¹) = -12 AB / (A² + B²)`!)
    and Cayley-Hamilton minimal polynomial annihilation in `M₄(ℤ)`. -/
private def checkFieldIUUnitCert
    (b₁ b₂ b₃ b₄ : ℤ)
    (a₀ a₁ a₂ a₃ : ℤ) (e₀ e₁ e₂ e₃ : ℤ)
    (t₀ t₁ t₂ t₃ : ℤ)
    (c₀ c₁ c₂ c₃ : ℤ) : Prop :=
  let A := mulMat4 b₁ b₂ b₃ b₄ a₀ a₁ a₂ a₃
  let B := mulMat4 b₁ b₂ b₃ b₄ e₀ e₁ e₂ e₃
  let T := mulMat4 b₁ b₂ b₃ b₄ t₀ t₁ t₂ t₃
  let I4 : Matrix (Fin 4) (Fin 4) ℤ := 1
  (A * A + B * B) * T = (-12 : ℤ) • (A * B) ∧
  T * T * T * T + c₃ • (T * T * T) + c₂ • (T * T) + c₁ • T + c₀ • I4 = 0

/-- Companion `i · u_GS` exact certificate for **D = 16448**: `c_{iu} = (-2, -4, 1, 0)`. -/
theorem cert_D16448_iu_and_poly (Y : ℤ) :
    checkFieldIUUnitCert (-2) (-6) 0 2  1 1 (-1) 0  1 (-1) 0 0  (-2) (-4) 1 0  100 (-40) (-32) 0 ∧
    palin8Eval 100 (-40) (-32) 0 3 Y =
      81 * Y ^ 8 + 36 * Y ^ 6 - 120 * Y ^ 5 + 10 * Y ^ 4 -
      120 * Y ^ 3 + 36 * Y ^ 2 + 81 := by
  constructor
  · unfold checkFieldIUUnitCert mulMat4 companion4; decide
  · unfold palin8Eval; ring

/-- Companion `i · u_GS` exact certificate for **D = 99584**: `c_{iu} = (2, -2, 0, 0)`. -/
theorem cert_D99584_iu_and_poly (Y : ℤ) :
    checkFieldIUUnitCert (-2) (-8) 0 4  (-6) (-9) (-1) 1  0 1 0 0  2 (-2) 0 0  (-80) 144 (-32) (-4) ∧
    palin8Eval (-80) 144 (-32) (-4) 3 Y =
      81 * Y ^ 8 - 108 * Y ^ 7 + 36 * Y ^ 6 + 108 * Y ^ 5 - 170 * Y ^ 4 +
      108 * Y ^ 3 + 36 * Y ^ 2 - 108 * Y + 81 := by
  constructor
  · unfold checkFieldIUUnitCert mulMat4 companion4; decide
  · unfold palin8Eval; ring

/-- Companion `i · u_GS` exact certificate for **D = 80672**: `c_{iu} = (-6, 0, 1, 0)`. -/
theorem cert_D80672_iu_and_poly (Y : ℤ) :
    checkFieldIUUnitCert 0 (-9) (-8) 2  (-6) 7 2 (-1)  (-4) 0 0 0  (-6) 0 1 0  (-128) (-160) (-23) 6 ∧
    palin8Eval (-128) (-160) (-23) 6 3 Y =
      81 * Y ^ 8 + 162 * Y ^ 7 + 117 * Y ^ 6 + 6 * Y ^ 5 - 56 * Y ^ 4 +
      6 * Y ^ 3 + 117 * Y ^ 2 + 162 * Y + 81 := by
  constructor
  · unfold checkFieldIUUnitCert mulMat4 companion4; decide
  · unfold palin8Eval; ring

/-- Companion `i · u_GS` exact certificate for **D = 50432**: `c_{iu} = (-5, -16, -3, 2)`. -/
theorem cert_D50432_iu_and_poly (Y : ℤ) :
    checkFieldIUUnitCert 0 (-10) (-12) (-1)  (-3) (-7) (-2) 1  (-8) (-9) (-1) 1  (-5) (-16) (-3) 2  (-572) (-288) (-20) 8 ∧
    palin8Eval (-572) (-288) (-20) 8 3 Y =
      81 * Y ^ 8 + 216 * Y ^ 7 + 144 * Y ^ 6 - 216 * Y ^ 5 - 446 * Y ^ 4 -
      216 * Y ^ 3 + 144 * Y ^ 2 + 216 * Y + 81 := by
  constructor
  · unfold checkFieldIUUnitCert mulMat4 companion4; decide
  · unfold palin8Eval; ring

end FourBenchmarkCertifications

end Paper17
