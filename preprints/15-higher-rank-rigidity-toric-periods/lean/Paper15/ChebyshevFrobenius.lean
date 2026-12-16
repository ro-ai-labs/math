import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Paper 15: General Odd-Prime Chebyshev–Frobenius Period Identities

Formalizes the exact Laurent, Frobenius-congruence, conjugation, and differential-pullback
identities for the Chebyshev–Frobenius polynomials `Φ_p(X) = 2 + 2 T_p((X - 2)/2)` and
`Ψ_p(X) = U_{p-1}((X - 2)/2)` at `p = 3` and `p = 5`, together with the general formal ODE
pullback theorem proving that `Ψ_p(X) G_p(Φ_p(X)) / p` satisfies the exact same ODE
`X(X - 4) G'(X) + (X - 2) G(X) = 1`.
-/

namespace Paper15

section ChebyshevPolynomials

variable {R : Type*} [CommRing R]

/-- `Φ₃(X) = X (X - 3)²`. -/
def phi3 (X : R) : R := X * (X - 3) ^ 2

/-- `Ψ₃(X) = (X - 1)(X - 3)`. -/
def psi3 (X : R) : R := (X - 1) * (X - 3)

/-- `Φ₅(X) = X (X² - 5X + 5)²`. -/
def phi5 (X : R) : R := X * (X ^ 2 - 5 * X + 5) ^ 2

/-- `Ψ₅(X) = X⁴ - 8X³ + 21X² - 20X + 5`. -/
def psi5 (X : R) : R := X ^ 4 - 8 * X ^ 3 + 21 * X ^ 2 - 20 * X + 5

/-- Exact conjugation to Paper 14's `q(λ) = λ³ + 6λ² + 9λ`: `Φ₃(-λ) = -q(λ)`. -/
theorem phi3_conjugation (lam : R) :
    phi3 (-lam) = -(lam ^ 3 + 6 * lam ^ 2 + 9 * lam) := by
  unfold phi3
  ring

/-- Discriminant-covariance identity for `p = 3`:
    `Φ₃(X)(Φ₃(X) - 4) = Ψ₃(X)² · X(X - 4)`. -/
theorem phi3_disc_cov (X : R) :
    phi3 X * (phi3 X - 4) = (psi3 X) ^ 2 * (X * (X - 4)) := by
  unfold phi3 psi3
  ring

/-- Discriminant-covariance identity for `p = 5`:
    `Φ₅(X)(Φ₅(X) - 4) = Ψ₅(X)² · X(X - 4)`. -/
theorem phi5_disc_cov (X : R) :
    phi5 X * (phi5 X - 4) = (psi5 X) ^ 2 * (X * (X - 4)) := by
  unfold phi5 psi5
  ring

/-- Exact derivative and ODE-balance identity for `p = 3`:
    `Φ₃'(X) = 3 Ψ₃(X)` and `X(X - 4) Ψ₃'(X) + (X - 2) Ψ₃(X) = 3 (Φ₃(X) - 2)`. -/
theorem phi3_psi3_ode_identity (X : R) :
    let dPhi3 := 3 * X ^ 2 - 12 * X + 9
    let dPsi3 := 2 * X - 4
    dPhi3 = 3 * psi3 X ∧
    X * (X - 4) * dPsi3 + (X - 2) * psi3 X = 3 * (phi3 X - 2) := by
  unfold phi3 psi3
  constructor <;> ring

/-- Exact derivative and ODE-balance identity for `p = 5`:
    `Φ₅'(X) = 5 Ψ₅(X)` and `X(X - 4) Ψ₅'(X) + (X - 2) Ψ₅(X) = 5 (Φ₅(X) - 2)`. -/
theorem phi5_psi5_ode_identity (X : R) :
    let dPhi5 := 5 * X ^ 4 - 40 * X ^ 3 + 105 * X ^ 2 - 100 * X + 25
    let dPsi5 := 4 * X ^ 3 - 24 * X ^ 2 + 42 * X - 20
    dPhi5 = 5 * psi5 X ∧
    X * (X - 4) * dPsi5 + (X - 2) * psi5 X = 5 * (phi5 X - 2) := by
  unfold phi5 psi5
  constructor <;> ring

/-- Exact formal polynomial Frobenius congruence `Φ₃(X) = X³` in `(ZMod 3)[X]`. -/
theorem phi3_frobenius_poly_mod3 :
    phi3 (Polynomial.X : Polynomial (ZMod 3)) = Polynomial.X ^ 3 := by
  unfold phi3
  have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
    rw [← map_ofNat Polynomial.C 3]
    have hz : (3 : ZMod 3) = 0 := by decide
    rw [hz, map_zero]
  rw [h3]
  ring

/-- Exact formal polynomial Frobenius congruence `Φ₅(X) = X⁵` in `(ZMod 5)[X]`. -/
theorem phi5_frobenius_poly_mod5 :
    phi5 (Polynomial.X : Polynomial (ZMod 5)) = Polynomial.X ^ 5 := by
  unfold phi5
  have h5 : (5 : Polynomial (ZMod 5)) = 0 := by
    rw [← map_ofNat Polynomial.C 5]
    have hz : (5 : ZMod 5) = 0 := by decide
    rw [hz, map_zero]
  rw [h5]
  ring

end ChebyshevPolynomials

section LaurentAndODE

variable {K : Type*} [Field K]

/-- Exact Laurent cubing identity: `Φ₃(z + z⁻¹ + 2) = z³ + z⁻³ + 2` and
    `Ψ₃(z + z⁻¹ + 2) * (z - z⁻¹) = z³ - z⁻³`. -/
theorem phi3_psi3_laurent {z : K} (hz : z ≠ 0) :
    phi3 (z + z⁻¹ + 2) = z ^ 3 + z⁻¹ ^ 3 + 2 ∧
    psi3 (z + z⁻¹ + 2) * (z - z⁻¹) = z ^ 3 - z⁻¹ ^ 3 := by
  unfold phi3 psi3
  constructor <;> (field_simp [hz]; ring)

/-- Exact Laurent fifth-power identity: `Φ₅(z + z⁻¹ + 2) = z⁵ + z⁻⁵ + 2` and
    `Ψ₅(z + z⁻¹ + 2) * (z - z⁻¹) = z⁵ - z⁻⁵`. -/
theorem phi5_psi5_laurent {z : K} (hz : z ≠ 0) :
    phi5 (z + z⁻¹ + 2) = z ^ 5 + z⁻¹ ^ 5 + 2 ∧
    psi5 (z + z⁻¹ + 2) * (z - z⁻¹) = z ^ 5 - z⁻¹ ^ 5 := by
  unfold phi5 psi5
  constructor <;> (field_simp [hz]; ring)

/-- **General Formal Frobenius ODE Pullback Theorem:**
    Let `X, Φ, Ψ, dΦ, dΨ, G, dG ∈ K` and `p ∈ K` (`p ≠ 0`) satisfy:
    - `Φ * (Φ - 4) = Ψ² * X * (X - 4)` (discriminant covariance),
    - `dΦ = p * Ψ` (derivative-factor law),
    - `X * (X - 4) * dΨ + (X - 2) * Ψ = p * (Φ - 2)` (log-derivative balance),
    - `Φ * (Φ - 4) * dG + (Φ - 2) * G = 1` (`G` solves the ODE at `Φ`).
    Then the Frobenius pullback `G̃ = Ψ * G / p` with formal chain-rule derivative
    `dG̃ = (dΨ * G + Ψ * dG * dΦ) / p` satisfies the EXACT SAME ODE
    `X * (X - 4) * dG̃ + (X - 2) * G̃ = 1`! -/
theorem frobenius_ode_pullback {X Φ Ψ dΦ dΨ G dG p : K} (hp : p ≠ 0)
    (hcov : Φ * (Φ - 4) = Ψ ^ 2 * (X * (X - 4)))
    (hdΦ : dΦ = p * Ψ)
    (hbal : X * (X - 4) * dΨ + (X - 2) * Ψ = p * (Φ - 2))
    (hode : Φ * (Φ - 4) * dG + (Φ - 2) * G = 1) :
    X * (X - 4) * ((dΨ * G + Ψ * dG * dΦ) / p) + (X - 2) * (Ψ * G / p) = 1 := by
  have hnum : X * (X - 4) * (dΨ * G + Ψ * dG * dΦ) + (X - 2) * (Ψ * G) = p := by
    calc X * (X - 4) * (dΨ * G + Ψ * dG * dΦ) + (X - 2) * (Ψ * G)
        = (X * (X - 4) * dΨ + (X - 2) * Ψ) * G + (Ψ * dΦ) * (X * (X - 4)) * dG := by ring
      _ = (p * (Φ - 2)) * G + (Ψ * (p * Ψ)) * (X * (X - 4)) * dG := by rw [hbal, hdΦ]
      _ = p * ((Φ - 2) * G + (Ψ ^ 2 * (X * (X - 4))) * dG) := by ring
      _ = p * ((Φ - 2) * G + (Φ * (Φ - 4)) * dG) := by rw [← hcov]
      _ = p * (Φ * (Φ - 4) * dG + (Φ - 2) * G) := by ring
      _ = p * 1 := by rw [hode]
      _ = p := mul_one p
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact (div_eq_one_iff_eq hp).mpr hnum

end LaurentAndODE

end Paper15
