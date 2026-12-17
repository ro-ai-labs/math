import Mathlib.Tactic

/-!
# Exact Algebraic Certificates for Noncyclotomic Complex Cubic Fields

This module certifies the exact integer cubic-ring arithmetic, norms, Pell-type anti-unit
equations, and selective-ramification discriminants for three independent complex cubic fields:
1. `D = -31`, `K = ℚ[θ]/(θ³ + θ - 1)` (`3` splits as `(1, 2)`), `𝔮 = (11, θ - 9)` and its
   four unconditionally provable quadratic real twists `D' ∈ {5, 8, 12, 13}`;
2. `D = -23`, `K = ℚ[θ]/(θ³ - θ - 1)` (`3` inert!), `𝔮 = (19, θ - 6)` and `𝔮 = (43, θ - 10)`;
3. `D = -44`, `K = ℚ[θ]/(θ³ - θ² - θ - 1)` (`3` inert!), `𝔮 = (43, θ - 4)`.
-/

namespace Paper14

/-- Cubic ring `ℤ[θ] / (θ³ + f₂ θ² + f₁ θ + f₀)` represented by triples `(a₀, a₁, a₂)`. -/
structure CubicInt where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
deriving DecidableEq, Repr

/-- Exact multiplication in `ℤ[θ] / (θ³ + f₂ θ² + f₁ θ + f₀)` (`θ³ = -f₀ - f₁ θ - f₂ θ²`). -/
def cubicMul (f0 f1 f2 : ℤ) (x y : CubicInt) : CubicInt :=
  let p0 := x.a0 * y.a0
  let p1 := x.a0 * y.a1 + x.a1 * y.a0
  let p2 := x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0
  let p3 := x.a1 * y.a2 + x.a2 * y.a1
  let p4 := x.a2 * y.a2
  -- Reduce p4 * θ⁴ = p4 * (-f₀ θ - f₁ θ² - f₂ θ³)
  let q0 := p0
  let q1 := p1 - p4 * f0
  let q2 := p2 - p4 * f1
  let q3 := p3 - p4 * f2
  -- Reduce q3 * θ³ = q3 * (-f₀ - f₁ θ - f₂ θ²)
  ⟨q0 - q3 * f0, q1 - q3 * f1, q2 - q3 * f2⟩

def cubicSub (x y : CubicInt) : CubicInt := ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2⟩

/-- Exact norm `N_{K/ℚ}(x)` computed as the determinant of the multiplication matrix. -/
def cubicNorm (f0 f1 f2 : ℤ) (x : CubicInt) : ℤ :=
  let e0 := x
  let e1 := cubicMul f0 f1 f2 x ⟨0, 1, 0⟩
  let e2 := cubicMul f0 f1 f2 x ⟨0, 0, 1⟩
  e0.a0 * (e1.a1 * e2.a2 - e1.a2 * e2.a1)
    - e1.a0 * (e0.a1 * e2.a2 - e0.a2 * e2.a1)
    + e2.a0 * (e0.a1 * e1.a2 - e0.a2 * e1.a1)

/-- Cubic discriminant `Δ(x³ + f₂ x² + f₁ x + f₀)`. -/
def cubicDisc (f0 f1 f2 : ℤ) : ℤ :=
  f1 ^ 2 * f2 ^ 2 - 4 * f1 ^ 3 - 4 * f2 ^ 3 * f0 - 27 * f0 ^ 2 + 18 * f2 * f1 * f0

/-- Exact discriminants of the three complex cubic fields: `-31`, `-23`, `-44`. -/
theorem three_complex_cubic_discriminants :
    cubicDisc (-1) 1 0 = -31 ∧
    cubicDisc (-1) (-1) 0 = -23 ∧
    cubicDisc (-1) (-1) (-1) = -44 := by
  decide

/-- Exact root characterization mod `3` for `D = -31`: `x = 2` is the unique root of
    `x³ + x - 1 ≡ 0 (mod 3)` in `Fin 3`. -/
theorem d31_exact_roots_mod3 :
    ∀ x : Fin 3, (((x.val : ℤ) ^ 3 + x.val - 1) % 3 = 0 ↔ x.val = 2) := by
  decide

/-- Mod-3 splitting certificates: `D = -31` has root `θ ≡ 2 (mod 3)` (type `(1,2)`),
    whereas `D = -23` and `D = -44` have NO roots mod `3` (hence `3` is inert!). -/
theorem mod3_splitting_certificates :
    ((2 : ℤ) ^ 3 + 2 - 1) % 3 = 0 ∧
    (∀ r : Fin 3, ((r.val : ℤ) ^ 3 - r.val - 1) % 3 ≠ 0) ∧
    (∀ r : Fin 3, ((r.val : ℤ) ^ 3 - (r.val : ℤ) ^ 2 - r.val - 1) % 3 ≠ 0) := by
  decide

/-- Exact base anti-unit certificates on `D = -31` (`θ³ + θ - 1 = 0`, `𝔮 = (11, θ - 9)`):
    `T = θ + θ²`, `d² = T² - 4 = -2 - θ`, `N(d²) = -11`. -/
theorem d31_q11_base_unit :
    let T : CubicInt := ⟨0, 1, 1⟩
    let d2 : CubicInt := ⟨-2, -1, 0⟩
    cubicSub (cubicMul (-1) 1 0 T T) d2 = ⟨4, 0, 0⟩ ∧
    cubicNorm (-1) 1 0 d2 = -11 := by
  decide

/-- Exact Pell anti-unit certificates for the four unconditionally provable degree-6
    quadratic real twists `H^{(D')} = K(√(D'(-2-θ)))` over `D = -31` (`D' ∈ {5, 8, 12, 13}`). -/
theorem d31_four_quadratic_twists :
    let m := cubicMul (-1) 1 0
    let pell (Dp : ℤ) (T b : CubicInt) : Bool :=
      cubicSub (m T T) (m ⟨-2 * Dp, -Dp, 0⟩ (m b b)) == ⟨4, 0, 0⟩
    pell 5  ⟨-7, 30, -25⟩       ⟨-8, 10, 3⟩ = true ∧
    pell 8  ⟨-1694, 2576, -136⟩ ⟨-272, 54, 506⟩ = true ∧
    pell 12 ⟨-1154, 3264, -2304⟩ ⟨520, -576, -272⟩ = true ∧
    pell 13 ⟨14159, -19799, -1391⟩ ⟨1380, 247, -3326⟩ = true := by
  decide

/-- Exact base anti-unit certificates on the INERT-AT-3 complex cubic field `D = -23`
    (`θ³ - θ - 1 = 0`):
    - `𝔮₁₉ = (19, θ - 6)`: `T = θ²`, `d² = -4 + θ + θ²`, `N(d²) = -19`;
    - `𝔮₄₃ = (43, θ - 10)`: `T = 2 + θ - θ²`, `d² = -2 + 3θ - 2θ²`, `N(d²) = -43`. -/
theorem d23_inert3_base_units :
    let m := cubicMul (-1) (-1) 0
    cubicSub (m ⟨0, 0, 1⟩ ⟨0, 0, 1⟩) ⟨-4, 1, 1⟩ = ⟨4, 0, 0⟩ ∧
    cubicNorm (-1) (-1) 0 ⟨-4, 1, 1⟩ = -19 ∧
    cubicSub (m ⟨2, 1, -1⟩ ⟨2, 1, -1⟩) ⟨-2, 3, -2⟩ = ⟨4, 0, 0⟩ ∧
    cubicNorm (-1) (-1) 0 ⟨-2, 3, -2⟩ = -43 := by
  decide

/-- Exact base anti-unit certificate on the second INERT-AT-3 complex cubic field `D = -44`
    (`θ³ - θ² - θ - 1 = 0`, `𝔮₄₃ = (43, θ - 4)`):
    `T = 2 - θ`, `d² = -4θ + θ²`, `N(d²) = -43`. -/
theorem d44_inert3_q43_base_unit :
    let m := cubicMul (-1) (-1) (-1)
    cubicSub (m ⟨2, -1, 0⟩ ⟨2, -1, 0⟩) ⟨0, -4, 1⟩ = ⟨4, 0, 0⟩ ∧
    cubicNorm (-1) (-1) (-1) ⟨0, -4, 1⟩ = -43 := by
  decide

/-- Exact degree-6 palindromic annihilating identities for `D = -31, q = 11` and
    `D = -23, q = 19`: verifies that `u² - T u + 1 = 0` and the cubic relation force
    vanishing of the displayed palindromic sextic polynomial. -/
theorem base_sextic_palindromic_identities {R : Type*} [CommRing R] (u θ : R) :
    (u ^ 2 - (θ + θ ^ 2) * u + 1 = 0 → θ ^ 3 + θ - 1 = 0 →
      u ^ 6 + 2 * u ^ 5 + 2 * u ^ 4 + u ^ 3 + 2 * u ^ 2 + 2 * u + 1 = 0) ∧
    (u ^ 2 - θ ^ 2 * u + 1 = 0 → θ ^ 3 - θ - 1 = 0 →
      u ^ 6 - 2 * u ^ 5 + 4 * u ^ 4 - 5 * u ^ 3 + 4 * u ^ 2 - 2 * u + 1 = 0) := by
  constructor
  · intro hu hth
    have h1 : (u ^ 2 + 1) = (θ + θ ^ 2) * u := by linear_combination hu
    calc
      u ^ 6 + 2 * u ^ 5 + 2 * u ^ 4 + u ^ 3 + 2 * u ^ 2 + 2 * u + 1
          = (u ^ 2 + 1) ^ 3 + 2 * u * (u ^ 2 + 1) ^ 2 - u ^ 2 * (u ^ 2 + 1) - 3 * u ^ 3 := by ring
      _ = ((θ + θ ^ 2) * u) ^ 3 + 2 * u * ((θ + θ ^ 2) * u) ^ 2
            - u ^ 2 * ((θ + θ ^ 2) * u) - 3 * u ^ 3 := by rw [h1]
      _ = u ^ 3 * ((θ ^ 3 + θ - 1) * (θ ^ 3 + 3 * θ ^ 2 + 4 * θ + 3)) := by ring
      _ = 0 := by rw [hth]; ring
  · intro hu hth
    have h1 : (u ^ 2 + 1) = θ ^ 2 * u := by linear_combination hu
    calc
      u ^ 6 - 2 * u ^ 5 + 4 * u ^ 4 - 5 * u ^ 3 + 4 * u ^ 2 - 2 * u + 1
          = (u ^ 2 + 1) ^ 3 - 2 * u * (u ^ 2 + 1) ^ 2 + u ^ 2 * (u ^ 2 + 1) - u ^ 3 := by ring
      _ = (θ ^ 2 * u) ^ 3 - 2 * u * (θ ^ 2 * u) ^ 2 + u ^ 2 * (θ ^ 2 * u) - u ^ 3 := by rw [h1]
      _ = u ^ 3 * ((θ ^ 3 - θ - 1) * (θ ^ 3 - θ + 1)) := by ring
      _ = 0 := by rw [hth]; ring

end Paper14
