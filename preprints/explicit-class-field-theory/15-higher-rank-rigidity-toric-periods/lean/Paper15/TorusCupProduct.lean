import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Paper 15: Universal `SL₃(𝒪_K)` Left-Action Logarithmic Cocycle & Toric Cup-Product Period

Formalizes the group-cohomological and matrix core of Theorem 4:
1. For any group `G` acting on the left on `X`, the left-action 1-cocycle equation
   `J (g * h) x = J g x + J h (g⁻¹ • x)` for the standard left coefficient action
   `(g • F)(x) = F(g⁻¹ • x)`.
2. Exact derivation of the corrected projective logarithmic 1-cocycle
   `J_s(g)(x) = μ_s(g, g⁻¹ • x)` from the projective multiplier law
   `μ_s(g * h, y) = μ_s(g, h • y) + μ_s(h, y)` (written additively after `log_p`),
   and exact proof that rescaling the section `s ↦ u · s` shifts `J_s` by the left
   coboundary `g ↦ (g • F - F)` (`F(g⁻¹ • x) - F(x)`).
3. Standard left-module bar-resolution cup product on `[g | h] - [h | g]`:
   `C(g, h)(x_+, x_-) = J_+(g, x_+) * J_-(h, g⁻¹ • x_-)`, proving fixed-point determinant
   reduction, coboundary/section invariance, sheet-exchange antisymmetry, and evaluation
   to `(log W - log W̄) * log ε` on the commuting rank-2 torus matrices `g_A, h_ε ∈ SL₃(R)`.
-/

namespace Paper15

section LeftActionCocycleAndCupProduct

variable {G X L : Type*} [Group G] [MulAction G X] [CommRing L]

/-- Left-action 1-cocycle equation on `X → L` under the standard left coefficient action
    `(g • F)(x) = F(g⁻¹ • x)`: `J (g * h) x = J g x + J h (g⁻¹ • x)`. -/
def IsLeftActionCocycle (J : G → X → L) : Prop :=
  ∀ g h x, J (g * h) x = J g x + J h (g⁻¹ • x)

/-- Additive (logarithmic) projective multiplier law `μ(g * h, y) = μ(g, h • y) + μ(h, y)`
    arising from the `p`-adic logarithm `m(g, y) = log_p μ_s(g, y)` of a multiplicative
    projective multiplier `g · s(y) = μ_s(g, y) · s(g • y)`. -/
def IsAdditiveProjMultiplier (μ : G → X → L) : Prop :=
  ∀ g h y, μ (g * h) y = μ g (h • y) + μ h y

/-- The corrected left-action projective logarithmic 1-cocycle `J_s(g)(x) = μ_s(g, g⁻¹ • x)`. -/
def leftCocycleOfMultiplier (μ : G → X → L) : G → X → L :=
  fun g x => μ g (g⁻¹ • x)

/-- **Left-Action Cocycle Theorem:** `J_s(g)(x) = μ_s(g, g⁻¹ • x)` satisfies the exact
    left-action 1-cocycle equation `J_s(gh)(x) = J_s(g)(x) + J_s(h)(g⁻¹ • x)`. -/
theorem leftCocycleOfMultiplier_isCocycle {μ : G → X → L} (hμ : IsAdditiveProjMultiplier μ) :
    IsLeftActionCocycle (leftCocycleOfMultiplier μ) := by
  intro g h x
  unfold leftCocycleOfMultiplier
  have hact : (g * h)⁻¹ • x = h⁻¹ • (g⁻¹ • x) := by
    rw [mul_inv_rev, mul_smul]
  rw [hact, hμ g h (h⁻¹ • (g⁻¹ • x)), smul_inv_smul]

/-- **Section-Rescaling Coboundary Theorem:** Rescaling a section `s ↦ u · s` (with
    `F = log_p u`, so `μ̃(g, y) = μ(g, y) + F(y) - F(g • y)`) shifts `J_s` by the exact
    left coboundary `g ↦ (g • F - F)(x) = F(g⁻¹ • x) - F(x)`. -/
theorem leftCocycleOfMultiplier_section_change (μ : G → X → L) (F : X → L) (g : G) (x : X) :
    leftCocycleOfMultiplier (fun γ y => μ γ y + F y - F (γ • y)) g x =
      leftCocycleOfMultiplier μ g x + (F (g⁻¹ • x) - F x) := by
  unfold leftCocycleOfMultiplier
  dsimp only
  rw [smul_inv_smul]
  ring

/-- Left-module bar-resolution cup product `(J_+ ⌣ J_-)` evaluated on the 2-cycle
    `[g | h] - [h | g]` at `(x_+, x_-)`:
    `J_+(g, x_+) * J_-(h, g⁻¹ • x_-) - J_+(h, x_+) * J_-(g, h⁻¹ • x_-)`. -/
def torusCupPairing (Jplus Jminus : G → X → L) (g h : G) (xp xm : X) : L :=
  Jplus g xp * Jminus h (g⁻¹ • xm) - Jplus h xp * Jminus g (h⁻¹ • xm)

/-- When `g` and `h` fix `x_-`, the bar-cycle cup product reduces to the 2×2 determinant
    `J_+(g, x_+) J_-(h, x_-) - J_+(h, x_+) J_-(g, x_-)`. -/
theorem torusCupPairing_eq_det (Jplus Jminus : G → X → L)
    {g h : G} {xp xm : X} (hg : g • xm = xm) (hh : h • xm = xm) :
    torusCupPairing Jplus Jminus g h xp xm =
      Jplus g xp * Jminus h xm - Jplus h xp * Jminus g xm := by
  have hg' : g⁻¹ • xm = xm := by
    calc g⁻¹ • xm = g⁻¹ • (g • xm) := by rw [hg]
      _ = xm := inv_smul_smul g xm
  have hh' : h⁻¹ • xm = xm := by
    calc h⁻¹ • xm = h⁻¹ • (h • xm) := by rw [hh]
      _ = xm := inv_smul_smul h xm
  simp [torusCupPairing, hg', hh']

/-- **Section / Coboundary Invariance:** Shifting `J_+` and `J_-` by left coboundaries
    `g ↦ φ_±(g⁻¹ • x) - φ_±(x)` leaves the pairing at common fixed points `(x_+, x_-)`
    identically unchanged. -/
theorem torusCupPairing_coboundary_invariant
    (Jplus Jminus : G → X → L) (φp φm : X → L)
    {g h : G} {xp xm : X}
    (hgp : g • xp = xp) (hhp : h • xp = xp)
    (hgm : g • xm = xm) (hhm : h • xm = xm) :
    torusCupPairing
      (fun γ x => Jplus γ x + (φp (γ⁻¹ • x) - φp x))
      (fun γ x => Jminus γ x + (φm (γ⁻¹ • x) - φm x)) g h xp xm =
    torusCupPairing Jplus Jminus g h xp xm := by
  have hgp' : g⁻¹ • xp = xp := by rw [← hgp, inv_smul_smul, hgp]
  have hhp' : h⁻¹ • xp = xp := by rw [← hhp, inv_smul_smul, hhp]
  have hgm' : g⁻¹ • xm = xm := by rw [← hgm, inv_smul_smul, hgm]
  have hhm' : h⁻¹ • xm = xm := by rw [← hhm, inv_smul_smul, hhm]
  simp [torusCupPairing, hgp', hhp', hgm', hhm']

/-- **Sheet-Exchange Antisymmetry:** Swapping `x_+` and `x_-` for a common 1-cocycle `J`
    negates the cup-product pairing. -/
theorem torusCupPairing_antisymmetric (J : G → X → L)
    {g h : G} {xp xm : X}
    (hgp : g • xp = xp) (hhp : h • xp = xp)
    (hgm : g • xm = xm) (hhm : h • xm = xm) :
    torusCupPairing J J g h xm xp = -torusCupPairing J J g h xp xm := by
  rw [torusCupPairing_eq_det J J hgp hhp, torusCupPairing_eq_det J J hgm hhm]
  ring

/-- **Exceptional-Unit Toric Period Formula:** When `J(g, x_+) = lW`, `J(g, x_-) = lWc`, and
    `J(h, x_+) = J(h, x_-) = lEps`, the pairing evaluates to `(lW - lWc) * lEps`. -/
theorem torusCupPairing_exceptional_unit (J : G → X → L)
    {g h : G} {xp xm : X} {lW lWc lEps : L}
    (hgm : g • xm = xm) (hhm : h • xm = xm)
    (h1 : J g xp = lW) (h2 : J g xm = lWc)
    (h3 : J h xp = lEps) (h4 : J h xm = lEps) :
    torusCupPairing J J g h xp xm = (lW - lWc) * lEps := by
  rw [torusCupPairing_eq_det J J hgm hhm, h1, h2, h3, h4]
  ring

end LeftActionCocycleAndCupProduct

section SL3TorusMatrices

open scoped Matrix

variable {R : Type*} [CommRing R]

/-- The companion-block torus matrix `g_A = diag([[0, -A], [1, A]], A⁻¹)` in `SL₃(R)`. -/
def sl3GenG (A Ainv : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, -A, 0;
     1,  A, 0;
     0,  0, Ainv]

/-- The base-unit torus matrix `h_ε = diag(ε, ε, ε⁻²)` in `SL₃(R)`. -/
def sl3GenH (ε εinv : R) : Matrix (Fin 3) (Fin 3) R :=
  !![ε, 0, 0;
     0, ε, 0;
     0, 0, εinv ^ 2]

/-- `g_A` and `h_ε` commute identically for any `A, Ainv, ε, εinv ∈ R`. -/
theorem sl3GenG_mul_sl3GenH_comm (A Ainv ε εinv : R) :
    sl3GenG A Ainv * sl3GenH ε εinv = sl3GenH ε εinv * sl3GenG A Ainv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3GenG, sl3GenH, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Both `g_A` and `h_ε` have determinant `1` whenever `A * Ainv = 1` and `ε * εinv = 1`. -/
theorem sl3_torus_generators_det_one {A Ainv ε εinv : R}
    (hA : A * Ainv = 1) (hε : ε * εinv = 1) :
    (sl3GenG A Ainv).det = 1 ∧ (sl3GenH ε εinv).det = 1 := by
  constructor
  · simp [sl3GenG, Matrix.det_fin_three]
    exact hA
  · simp [sl3GenH, Matrix.det_fin_three]
    calc ε * ε * εinv ^ 2 = (ε * εinv) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hε]
      _ = 1 := one_pow 2

/-- Eigenvector verification: for any root `W` of `W^2 - A W + A = 0`, the vector
    `v(W) = (W - A, 1, 0)` is a simultaneous eigenvector of `g_A` (eigenvalue `W`) and
    `h_ε` (eigenvalue `ε`). -/
theorem sl3_torus_simultaneous_eigenvector {A Ainv ε εinv W : R}
    (hW : W ^ 2 - A * W + A = 0) :
    sl3GenG A Ainv *ᵥ ![W - A, 1, 0] = W • ![W - A, 1, 0] ∧
    sl3GenH ε εinv *ᵥ ![W - A, 1, 0] = ε • ![W - A, 1, 0] := by
  constructor
  · ext i
    fin_cases i <;> simp [sl3GenG, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linear_combination -hW
  · ext i
    fin_cases i <;> simp [sl3GenH, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end SL3TorusMatrices

end Paper15
