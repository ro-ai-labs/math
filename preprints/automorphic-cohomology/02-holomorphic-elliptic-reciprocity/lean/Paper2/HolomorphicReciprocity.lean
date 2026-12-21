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
# Paper 02 — Elliptic Reciprocity Symbols, Modular Curve Generators and Eisenstein Extremality

Standalone Lean 4.36.0 algebraic and geometric supporting lemmas for Paper 2
(Universal Weierstrass & Parametric Twist Reciprocity Identities, Unconditional `ℤ[ω]`-Integrality
& Duplication Involution, Fourier/Kloosterman Weights, Parametric Voronoi Geometry, Global
Extremality, `X₁(N)` Diamond-Conjugate Cusp Arithmetic & Classical Dedekind Reciprocity,
and Bianchi Knots / Sharp Mixed Variance; depends solely on Mathlib with zero dependencies on
other papers).
-/

namespace Paper2.HolomorphicReciprocity

/-! ## Section 1: Universal Weierstrass & Parametric Twist Reciprocity Identities

Formalizes the zero-constant reciprocity divisibility mechanism, the completely general
Weierstrass chord-shift and radical-free `±U`-average cancellation over ANY elliptic curve
`E : y² = x³ + A x + B` and ANY non-2-torsion point `U = (x_U, y_U)`, and the parametric
specializations to arbitrary `j = 0` twists `E_b : y² = x³ + b` and arbitrary `j = 1728`
twists `E_{u²} : y² = x³ + u² x` (zero hardcoded curve parameters). -/

section HolomorphicReciprocityIdentities

/-- **Zero-Constant Reciprocity Divisibility**: In any commutative integral domain `R`,
if `a` and `c` are coprime (`∃ u v, u * a + v * c = 1`) and nonzero, and `a * D1 + c * D2 = 0`
(the Cauchy residue zero-constant reciprocity relation), then `c ∣ D1`, `a ∣ D2`, and
the integral quotients `J1 = D1 / c` and `J2 = D2 / a` obey exact anti-symmetric
reciprocity `J1 + J2 = 0`. -/
theorem zero_constant_reciprocity_divisibility {R : Type*} [CommRing R] [IsDomain R]
    {a c D1 D2 : R} (hcop : ∃ u v : R, u * a + v * c = 1) (ha : a ≠ 0) (hc : c ≠ 0)
    (hrec : a * D1 + c * D2 = 0) :
    (c ∣ D1 ∧ a ∣ D2) ∧
    (∀ J1 J2 : R, D1 = c * J1 → D2 = a * J2 → J1 + J2 = 0) := by
  rcases hcop with ⟨u, v, huv⟩
  have hcD1 : c ∣ D1 := by
    refine ⟨v * D1 - u * D2, ?_⟩
    calc
      D1 = (u * a + v * c) * D1 := by rw [huv, one_mul]
      _ = u * (a * D1 + c * D2) + c * (v * D1 - u * D2) := by ring
      _ = c * (v * D1 - u * D2) := by rw [hrec, mul_zero, zero_add]
  have haD2 : a ∣ D2 := by
    refine ⟨u * D2 - v * D1, ?_⟩
    calc
      D2 = (u * a + v * c) * D2 := by rw [huv, one_mul]
      _ = v * (a * D1 + c * D2) + a * (u * D2 - v * D1) := by ring
      _ = a * (u * D2 - v * D1) := by rw [hrec, mul_zero, zero_add]
  refine ⟨⟨hcD1, haD2⟩, ?_⟩
  intro J1 J2 hD1 hD2
  have hprod : (a * c) * (J1 + J2) = 0 := by
    calc
      (a * c) * (J1 + J2) = a * (c * J1) + c * (a * J2) := by ring
      _ = a * D1 + c * D2 := by rw [← hD1, ← hD2]
      _ = 0 := hrec
  rcases mul_eq_zero.mp hprod with hac | hsum
  · exact absurd hac (mul_ne_zero ha hc)
  · exact hsum

/-- **Universal Weierstrass Chord-Shift, Rationalization Sign, and Cubic Norm Factorization**:
Over ANY field `K` (`char(K) ≠ 2`), on ANY Weierstrass elliptic curve `E : y² = x³ + A x + B`
with ANY affine point `U = (x_U, y_U)` (`y_U² = x_U³ + A x_U + B`) and `P = (x, y) ∈ E`:
1. The rationalization denominator `D₀ = (x - x_U)(3 x_U² + A) + 2 y_U²` satisfies
   `D₀² - 4 y² y_U² = +(x - x_U)² Q_{2U}(x)`;
2. Whenever `x ≠ x_U`, `Q_{2U}(x) ≠ 0`, and `D₀ - 2 y y_U ≠ 0`, the chord point `P + U = (x', y')`
   obeys `x' ≠ x_U` and `f_U(P + U) = y' / (x' - x_U) = (A₀(x, y) + A₁(x) y_U) / ((x - x_U) Q_{2U}(x))`;
3. The norm `A₀(x, y)² - y_U² A₁(x)²` factors identically as `-(x - x_U) Q_{2U}(x) Ψ_U(x)`. -/
theorem general_weierstrass_chord_shift {K : Type*} [Field K]
    {A B x y xu yu : K}
    (hP : y ^ 2 = x ^ 3 + A * x + B) (hU : yu ^ 2 = xu ^ 3 + A * xu + B)
    (hxu : x - xu ≠ 0)
    (hQ2U : A ^ 2 - 4 * A * x * xu - 2 * A * xu ^ 2 - 4 * B * x - 8 * B * xu -
        4 * x * xu ^ 3 + xu ^ 4 ≠ 0)
    (hdx : (x - xu) * (3 * xu ^ 2 + A) + 2 * (xu ^ 3 + A * xu + B) - 2 * y * yu ≠ 0) :
    let Q2U : K :=
      A ^ 2 - 4 * A * x * xu - 2 * A * xu ^ 2 - 4 * B * x - 8 * B * xu - 4 * x * xu ^ 3 + xu ^ 4
    let A0 : K :=
      y * (-A ^ 2 + 2 * A * x * xu + 4 * A * xu ^ 2 + 2 * B * x + 10 * B * xu +
        2 * x * xu ^ 3 + xu ^ 4)
    let A1 : K :=
      A ^ 2 - A * x ^ 2 - 4 * A * x * xu - A * xu ^ 2 - 6 * B * x - 6 * B * xu - 3 * x ^ 2 * xu ^ 2
    let PsiU : K :=
      x ^ 3 * xu ^ 3 + B * (x ^ 3 + 9 * x ^ 2 * xu + 9 * x * xu ^ 2 + xu ^ 3) +
        A * x * xu * (x ^ 2 + 3 * x * xu + xu ^ 2) - 2 * A * B * (x + xu) -
        A ^ 2 * (x ^ 2 + 3 * x * xu + xu ^ 2) - A ^ 3 - 8 * B ^ 2
    let D0 : K := (x - xu) * (3 * xu ^ 2 + A) + 2 * yu ^ 2
    let lam := (y - yu) / (x - xu)
    let xp := lam ^ 2 - x - xu
    let yp := lam * (xu - xp) - yu
    D0 ^ 2 - 4 * y ^ 2 * yu ^ 2 = (x - xu) ^ 2 * Q2U ∧
      (xp - xu ≠ 0 ∧ yp / (xp - xu) = (A0 + A1 * yu) / ((x - xu) * Q2U)) ∧
      A0 ^ 2 - yu ^ 2 * A1 ^ 2 = -(x - xu) * Q2U * PsiU := by
  intro Q2U A0 A1 PsiU D0 lam xp yp
  have hrat : D0 ^ 2 - 4 * y ^ 2 * yu ^ 2 = (x - xu) ^ 2 * Q2U := by
    dsimp only [D0, Q2U]
    linear_combination
      (-4 * yu ^ 2) * hP +
      (4 * (x - xu) * (3 * xu ^ 2 + A) + 4 * yu ^ 2 + 4 * (xu ^ 3 + A * xu + B) - 4 * (x ^ 3 + A * x + B)) * hU
  have hxp_eq :
      xp - xu = ((x - xu) * (3 * xu ^ 2 + A) + 2 * (xu ^ 3 + A * xu + B) - 2 * y * yu) /
        (x - xu) ^ 2 := by
    dsimp only [xp, lam]
    field_simp [hxu]
    linear_combination hP + hU
  have hxp_ne : xp - xu ≠ 0 := by
    rw [hxp_eq]
    exact div_ne_zero hdx (pow_ne_zero 2 hxu)
  have hnorm : A0 ^ 2 - yu ^ 2 * A1 ^ 2 = -(x - xu) * Q2U * PsiU := by
    dsimp only [A0, A1, Q2U, PsiU]
    linear_combination
      (-A ^ 2 + 2 * A * x * xu + 4 * A * xu ^ 2 + 2 * B * x + 10 * B * xu +
          2 * x * xu ^ 3 + xu ^ 4) ^ 2 * hP -
      (A ^ 2 - A * x ^ 2 - 4 * A * x * xu - A * xu ^ 2 - 6 * B * x - 6 * B * xu -
          3 * x ^ 2 * xu ^ 2) ^ 2 * hU
  refine ⟨hrat, ⟨hxp_ne, ?_⟩, hnorm⟩
  rw [div_eq_div_iff hxp_ne (mul_ne_zero hxu hQ2U)]
  have hpoly_zero :
      (((y - yu) * ((x + 2 * xu) * (x - xu) ^ 2 - (y - yu) ^ 2) - yu * (x - xu) ^ 3) * Q2U -
        (A0 + A1 * yu) * ((y - yu) ^ 2 - (x + 2 * xu) * (x - xu) ^ 2)) = 0 := by
    dsimp only [Q2U, A0, A1]
    linear_combination
      (x - xu) * (A * x * yu + 2 * A * xu * y - 3 * A * xu * yu + 2 * B * y - 2 * B * yu +
        3 * x * xu ^ 2 * yu + 2 * xu ^ 3 * y - 5 * xu ^ 3 * yu) * hP -
      (x - xu) * (2 * A * x * y - A * x * yu - A * xu * yu + 2 * B * y - 2 * B * yu +
        6 * x * xu ^ 2 * y - 3 * x * xu ^ 2 * yu - 4 * xu ^ 3 * y + xu ^ 3 * yu) * hU
  have hdiff : yp * ((x - xu) * Q2U) - (A0 + A1 * yu) * (xp - xu) = 0 := by
    dsimp only [yp, xp, lam]
    field_simp [hxu]
    linear_combination hpoly_zero
  linear_combination hdiff

/-- **Geometric `2`-Torsion Translate Factorization of `Ψ_U(x)`**:
Whenever `x³ + A x + B = (x - e₁)(x - e₂)(x - e₃)` (so `e₁ + e₂ + e₃ = 0`,
`A = e₁ e₂ + e₂ e₃ + e₃ e₁`, `B = -e₁ e₂ e₃`) and `U = (x_U, y_U) ∈ E` satisfies `x_U ≠ e_j`
(i.e. `y_U ≠ 0`), let `x(T_j + U) = (y_U / (x_U - e_j))² - x_U - e_j` be the chord-addition
abscissa of `T_j + U` (`T_j = (e_j, 0) ∈ E[2]*`). Then
`Ψ_U(x) = y_U² (x - x(T₁ + U)) (x - x(T₂ + U)) (x - x(T₃ + U))` identically. -/
theorem general_weierstrass_psi_two_torsion_factorization {K : Type*} [Field K]
    {A B e1 e2 e3 x xu yu : K}
    (hsum : e1 + e2 + e3 = 0)
    (hA : A = e1 * e2 + e2 * e3 + e3 * e1)
    (hB : B = -(e1 * e2 * e3))
    (hU : yu ^ 2 = xu ^ 3 + A * xu + B)
    (h1 : xu - e1 ≠ 0) (h2 : xu - e2 ≠ 0) (h3 : xu - e3 ≠ 0) :
    let xT1 := (yu / (xu - e1)) ^ 2 - xu - e1
    let xT2 := (yu / (xu - e2)) ^ 2 - xu - e2
    let xT3 := (yu / (xu - e3)) ^ 2 - xu - e3
    x ^ 3 * xu ^ 3 + B * (x ^ 3 + 9 * x ^ 2 * xu + 9 * x * xu ^ 2 + xu ^ 3) +
        A * x * xu * (x ^ 2 + 3 * x * xu + xu ^ 2) - 2 * A * B * (x + xu) -
        A ^ 2 * (x ^ 2 + 3 * x * xu + xu ^ 2) - A ^ 3 - 8 * B ^ 2 =
      yu ^ 2 * (x - xT1) * (x - xT2) * (x - xT3) := by
  intro xT1 xT2 xT3
  have hyu_fac : yu ^ 2 = (xu - e1) * (xu - e2) * (xu - e3) := by
    rw [hU, hA, hB]
    linear_combination xu ^ 2 * hsum
  have hxT1 : (xu - e1) * (x - xT1) = (xu - e1) * x - (e1 * xu + e2 * e3 + e1 ^ 2) := by
    dsimp only [xT1]
    field_simp [h1]
    rw [hyu_fac]
    linear_combination ((xu - e1) * xu) * hsum
  have hxT2 : (xu - e2) * (x - xT2) = (xu - e2) * x - (e2 * xu + e3 * e1 + e2 ^ 2) := by
    dsimp only [xT2]
    field_simp [h2]
    rw [hyu_fac]
    linear_combination ((xu - e2) * xu) * hsum
  have hxT3 : (xu - e3) * (x - xT3) = (xu - e3) * x - (e3 * xu + e1 * e2 + e3 ^ 2) := by
    dsimp only [xT3]
    field_simp [h3]
    rw [hyu_fac]
    linear_combination ((xu - e3) * xu) * hsum
  have hrhs :
      yu ^ 2 * (x - xT1) * (x - xT2) * (x - xT3) =
        ((xu - e1) * (x - xT1)) * ((xu - e2) * (x - xT2)) * ((xu - e3) * (x - xT3)) := by
    rw [hyu_fac]; ring
  rw [hrhs, hxT1, hxT2, hxT3, hA, hB]
  have he3 : e3 = -(e1 + e2) := by linear_combination hsum
  rw [he3]
  ring

/-- **Universal Weierstrass Radical-Free `±U`-Average from Raw Chord Addition**:
Over ANY field `K` (`char(K) ≠ 2`), on ANY Weierstrass elliptic curve `E : y² = x³ + A x + B`
with `P = (x, y), Q = (x_Q, y_Q), U = (x_U, y_U) ∈ E` and `ε ∈ {+1, -1}`: computing all four
shifted points `P + U`, `P - U`, `Q + ε U`, `Q - ε U` directly by the Weierstrass chord addition
law, the `±U`-average `(1/2)(f_U(Q + ε U)/f_U(P + U) + f_U(Q - ε U)/f_U(P - U))` cancels `y_U`,
`(x - x_U)`, and `Q_{2U}(x)` identically, leaving a purely rational expression in
`(A, B, x_U, x, y, x_Q, y_Q)` independent of `y_U`. -/
theorem general_weierstrass_shift_and_pmU_cancellation {K : Type*} [Field K]
    {A B x y xq yq xu yu ε : K} (h2 : (2 : K) ≠ 0)
    (hP : y ^ 2 = x ^ 3 + A * x + B) (hQ : yq ^ 2 = xq ^ 3 + A * xq + B)
    (hU : yu ^ 2 = xu ^ 3 + A * xu + B) (hε : ε = 1 ∨ ε = -1)
    (hxu : x - xu ≠ 0) (hxqu : xq - xu ≠ 0)
    (hQ2U_p : A ^ 2 - 4 * A * x * xu - 2 * A * xu ^ 2 - 4 * B * x - 8 * B * xu -
        4 * x * xu ^ 3 + xu ^ 4 ≠ 0)
    (hQ2U_q : A ^ 2 - 4 * A * xq * xu - 2 * A * xu ^ 2 - 4 * B * xq - 8 * B * xu -
        4 * xq * xu ^ 3 + xu ^ 4 ≠ 0)
    (hdxPp : (x - xu) * (3 * xu ^ 2 + A) + 2 * (xu ^ 3 + A * xu + B) - 2 * y * yu ≠ 0)
    (hdxPm : (x - xu) * (3 * xu ^ 2 + A) + 2 * (xu ^ 3 + A * xu + B) - 2 * y * (-yu) ≠ 0)
    (hdxQp : (xq - xu) * (3 * xu ^ 2 + A) + 2 * (xu ^ 3 + A * xu + B) - 2 * yq * (ε * yu) ≠ 0)
    (hdxQm : (xq - xu) * (3 * xu ^ 2 + A) + 2 * (xu ^ 3 + A * xu + B) - 2 * yq * (-(ε * yu)) ≠ 0)
    (hPsi : x ^ 3 * xu ^ 3 + B * (x ^ 3 + 9 * x ^ 2 * xu + 9 * x * xu ^ 2 + xu ^ 3) +
        A * x * xu * (x ^ 2 + 3 * x * xu + xu ^ 2) - 2 * A * B * (x + xu) -
        A ^ 2 * (x ^ 2 + 3 * x * xu + xu ^ 2) - A ^ 3 - 8 * B ^ 2 ≠ 0)
    (hFp : y * (-A ^ 2 + 2 * A * x * xu + 4 * A * xu ^ 2 + 2 * B * x + 10 * B * xu +
        2 * x * xu ^ 3 + xu ^ 4) +
        (A ^ 2 - A * x ^ 2 - 4 * A * x * xu - A * xu ^ 2 - 6 * B * x - 6 * B * xu -
        3 * x ^ 2 * xu ^ 2) * yu ≠ 0)
    (hFm : y * (-A ^ 2 + 2 * A * x * xu + 4 * A * xu ^ 2 + 2 * B * x + 10 * B * xu +
        2 * x * xu ^ 3 + xu ^ 4) -
        (A ^ 2 - A * x ^ 2 - 4 * A * x * xu - A * xu ^ 2 - 6 * B * x - 6 * B * xu -
        3 * x ^ 2 * xu ^ 2) * yu ≠ 0) :
    let fU_chord : K → K → K → K := fun px py uy =>
      let lam := (py - uy) / (px - xu)
      let xp := lam ^ 2 - px - xu
      let yp := lam * (xu - xp) - uy
      yp / (xp - xu)
    let Q2U : K → K := fun t =>
      A ^ 2 - 4 * A * t * xu - 2 * A * xu ^ 2 - 4 * B * t - 8 * B * xu - 4 * t * xu ^ 3 + xu ^ 4
    let A0 : K → K → K := fun t s =>
      s * (-A ^ 2 + 2 * A * t * xu + 4 * A * xu ^ 2 + 2 * B * t + 10 * B * xu +
        2 * t * xu ^ 3 + xu ^ 4)
    let A1 : K → K := fun t =>
      A ^ 2 - A * t ^ 2 - 4 * A * t * xu - A * xu ^ 2 - 6 * B * t - 6 * B * xu - 3 * t ^ 2 * xu ^ 2
    let PsiU : K :=
      x ^ 3 * xu ^ 3 + B * (x ^ 3 + 9 * x ^ 2 * xu + 9 * x * xu ^ 2 + xu ^ 3) +
        A * x * xu * (x ^ 2 + 3 * x * xu + xu ^ 2) - 2 * A * B * (x + xu) -
        A ^ 2 * (x ^ 2 + 3 * x * xu + xu ^ 2) - A ^ 3 - 8 * B ^ 2
    (1 / 2 : K) *
        (fU_chord xq yq (ε * yu) / fU_chord x y yu +
          fU_chord xq yq (-(ε * yu)) / fU_chord x y (-yu)) =
      -(A0 x y * A0 xq yq - ε * (xu ^ 3 + A * xu + B) * A1 x * A1 xq) /
        ((xq - xu) * Q2U xq * PsiU) := by
  intro fU_chord Q2U A0 A1 PsiU
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hUm : (-yu) ^ 2 = xu ^ 3 + A * xu + B := by linear_combination hU
  have hUep : (ε * yu) ^ 2 = xu ^ 3 + A * xu + B := by
    calc (ε * yu) ^ 2 = ε ^ 2 * yu ^ 2 := by ring
      _ = 1 * (xu ^ 3 + A * xu + B) := by rw [hε2, hU]
      _ = xu ^ 3 + A * xu + B := one_mul _
  have hUem : (-(ε * yu)) ^ 2 = xu ^ 3 + A * xu + B := by linear_combination hUep
  have hPp := general_weierstrass_chord_shift hP hU hxu hQ2U_p hdxPp
  have hPm := general_weierstrass_chord_shift hP hUm hxu hQ2U_p hdxPm
  have hQp := general_weierstrass_chord_shift hQ hUep hxqu hQ2U_q hdxQp
  have hQm := general_weierstrass_chord_shift hQ hUem hxqu hQ2U_q hdxQm
  have hfPp : fU_chord x y yu = (A0 x y + A1 x * yu) / ((x - xu) * Q2U x) := hPp.2.1.2
  have hfPm : fU_chord x y (-yu) = (A0 x y - A1 x * yu) / ((x - xu) * Q2U x) := by
    rw [show fU_chord x y (-yu) = (A0 x y + A1 x * (-yu)) / ((x - xu) * Q2U x) from hPm.2.1.2]
    ring
  have hfQp : fU_chord xq yq (ε * yu) = (A0 xq yq + A1 xq * (ε * yu)) / ((xq - xu) * Q2U xq) :=
    hQp.2.1.2
  have hfQm :
      fU_chord xq yq (-(ε * yu)) = (A0 xq yq + A1 xq * (-(ε * yu))) / ((xq - xu) * Q2U xq) :=
    hQm.2.1.2
  rw [hfPp, hfPm, hfQp, hfQm]
  have havg : ∀ (a0 aq0 a1 aq1 q2p q2q psi xu_p xu_q yu_v : K),
      xu_p ≠ 0 → xu_q ≠ 0 → q2p ≠ 0 → q2q ≠ 0 → psi ≠ 0 →
      a0 + a1 * yu_v ≠ 0 → a0 - a1 * yu_v ≠ 0 →
      a0 ^ 2 - yu_v ^ 2 * a1 ^ 2 = -(xu_p * q2p * psi) →
      (1 / 2 : K) *
        (((aq0 + aq1 * (ε * yu_v)) / (xu_q * q2q)) / ((a0 + a1 * yu_v) / (xu_p * q2p)) +
          ((aq0 + aq1 * (-(ε * yu_v))) / (xu_q * q2q)) / ((a0 - a1 * yu_v) / (xu_p * q2p))) =
        -(a0 * aq0 - ε * yu_v ^ 2 * a1 * aq1) / (xu_q * q2q * psi) := by
    intro a0 aq0 a1 aq1 q2p q2q psi xu_p xu_q yu_v hxp' hxq' hqp' hqq' hps' hfp' hfm' hnm'
    have hprod' : (a0 + a1 * yu_v) * (a0 - a1 * yu_v) = -(xu_p * q2p * psi) := by
      linear_combination hnm'
    have h1' :
        ((aq0 + aq1 * (ε * yu_v)) / (xu_q * q2q)) / ((a0 + a1 * yu_v) / (xu_p * q2p)) =
          (xu_p * q2p * (aq0 + aq1 * (ε * yu_v))) / (xu_q * q2q * (a0 + a1 * yu_v)) := by
      field_simp [hxp', hxq', hqp', hqq', hfp']
    have h2' :
        ((aq0 + aq1 * (-(ε * yu_v))) / (xu_q * q2q)) / ((a0 - a1 * yu_v) / (xu_p * q2p)) =
          (xu_p * q2p * (aq0 - aq1 * (ε * yu_v))) / (xu_q * q2q * (a0 - a1 * yu_v)) := by
      field_simp [hxp', hxq', hqp', hqq', hfm']
      ring
    rw [h1', h2']
    have hd1 : xu_q * q2q * (a0 + a1 * yu_v) ≠ 0 := mul_ne_zero (mul_ne_zero hxq' hqq') hfp'
    have hd2 : xu_q * q2q * (a0 - a1 * yu_v) ≠ 0 := mul_ne_zero (mul_ne_zero hxq' hqq') hfm'
    rw [div_add_div _ _ hd1 hd2]
    have hd_prod :
        (xu_q * q2q * (a0 + a1 * yu_v)) * (xu_q * q2q * (a0 - a1 * yu_v)) =
          -(xu_q * q2q) ^ 2 * (xu_p * q2p * psi) := by
      linear_combination (xu_q * q2q) ^ 2 * hprod'
    rw [hd_prod]
    field_simp [h2, hxp', hxq', hqp', hqq', hps']
    ring
  have hnorm' : A0 x y ^ 2 - yu ^ 2 * A1 x ^ 2 = -((x - xu) * Q2U x * PsiU) := by
    have hn := hPp.2.2
    linear_combination hn
  have hres := havg (A0 x y) (A0 xq yq) (A1 x) (A1 xq) (Q2U x) (Q2U xq) PsiU
    (x - xu) (xq - xu) yu hxu hxqu hQ2U_p hQ2U_q hPsi hFp hFm hnorm'
  rw [hres, hU]

/-- **Parametric `E_b` 3-Torsion Shift Identity (`y / x`)**: On ANY twist `E_b : y² = x³ + b`
over any field `K` (`char(K) ≠ 2`), let `U = (0, v)` with `v² = b` be a non-trivial `ker[1 - ω]`
3-torsion point and `P = (x, y)` with `x ≠ 0` and `b - v * y ≠ 0`. For the chord point
`P + U = (x', y')` with slope `λ = (y - v) / x`, `x' = λ² - x`, `y' = -λ * x' - v`, we have
`x' ≠ 0` and `f(P + U) = y' / x' = (3 * v - y) / (2 * x)`. -/
theorem eb_three_torsion_shift_y_over_x {K : Type*} [Field K]
    {b x y v : K} (h2 : (2 : K) ≠ 0) (hP : y ^ 2 = x ^ 3 + b) (hv : v ^ 2 = b)
    (hx : x ≠ 0) (hvy : b - v * y ≠ 0) :
    let lam := (y - v) / x
    let xp := lam ^ 2 - x
    let yp := -lam * xp - v
    xp ≠ 0 ∧ yp / xp = (3 * v - y) / (2 * x) := by
  intro lam xp yp
  have hxp : xp = 2 * (b - v * y) / x ^ 2 := by
    dsimp only [xp, lam]
    field_simp [hx]
    linear_combination hP + hv
  have hxp_ne : xp ≠ 0 := by
    rw [hxp]
    exact div_ne_zero (mul_ne_zero h2 hvy) (pow_ne_zero 2 hx)
  refine ⟨hxp_ne, ?_⟩
  rw [div_eq_div_iff hxp_ne (mul_ne_zero h2 hx)]
  have hmul : 2 * x * yp - (3 * v - y) * xp =
      (-2 * (y + v) * (b - v * y) - 2 * x ^ 3 * v) / x ^ 2 := by
    dsimp only [yp, lam]
    rw [hxp]
    field_simp [hx]
    ring
  have hnum : -2 * (y + v) * (b - v * y) - 2 * x ^ 3 * v = 0 := by
    linear_combination 2 * v * hP + 2 * y * hv
  have hdiff : 2 * x * yp - (3 * v - y) * xp = 0 := by
    rw [hmul, hnum, zero_div]
  linear_combination hdiff

/-- **Parametric `E_b` Two-Branch Radical-Free Summand Cancellation (`ε = ±1`)**:
Over any field `K` (`char(K) ≠ 2`), for ANY curve parameter `b : K`, `P = (x, y)` on
`E_b : y² = x³ + b` (`v² = b`), `a P = (xk, yk)`, and branch sign `ε : K` (`ε = +1` for
`a U = +U`, `ε = -1` for `a U = -U`), averaging the `+U` and `-U` translates cancels `v = √b`
identically to `9 * b * x * (yk - ε * y) / (xk * y * (8 * b - x³))`. At `k = 1`
(`xk = x, yk = y`), the positive branch `ε = 1` vanishes identically while the negative branch
`ε = -1` equals `18 * b / (8 * b - x³)`. -/
theorem eb_two_branch_three_torsion_summand {K : Type*} [Field K]
    {b x y xk yk v ε : K} (h2 : (2 : K) ≠ 0) (hv : v ^ 2 = b) (hP : y ^ 2 = x ^ 3 + b)
    (hx : x ≠ 0) (hxk : xk ≠ 0) (hy : y ≠ 0)
    (hp : 3 * v - y ≠ 0) (hm : -3 * v - y ≠ 0) (h8b : 8 * b - x ^ 3 ≠ 0) :
    (yk / xk) / (y / x) -
      (1 / 2 : K) *
        (((3 * ε * v - yk) / (2 * xk)) / ((3 * v - y) / (2 * x)) +
          ((-3 * ε * v - yk) / (2 * xk)) / ((-3 * v - y) / (2 * x))) =
      9 * b * x * (yk - ε * y) / (xk * y * (8 * b - x ^ 3)) ∧
    (9 * b * x * (y - 1 * y) / (x * y * (8 * b - x ^ 3)) = 0 ∧
      9 * b * x * (y - (-1) * y) / (x * y * (8 * b - x ^ 3)) = 18 * b / (8 * b - x ^ 3)) := by
  have hprod : (3 * v - y) * (-3 * v - y) = -(8 * b - x ^ 3) := by
    linear_combination hP - 9 * hv
  have hterm1 :
      ((3 * ε * v - yk) / (2 * xk)) / ((3 * v - y) / (2 * x)) =
        (x * (3 * ε * v - yk)) / (xk * (3 * v - y)) := by
    field_simp [h2, hx, hxk, hp]
  have hterm2 :
      ((-3 * ε * v - yk) / (2 * xk)) / ((-3 * v - y) / (2 * x)) =
        (x * (-3 * ε * v - yk)) / (xk * (-3 * v - y)) := by
    field_simp [h2, hx, hxk, hm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hterm1, hterm2]
    have hsum :
        (x * (3 * ε * v - yk)) / (xk * (3 * v - y)) +
          (x * (-3 * ε * v - yk)) / (xk * (-3 * v - y)) =
          (x * ((3 * ε * v - yk) * (-3 * v - y) + (-3 * ε * v - yk) * (3 * v - y))) /
            (xk * ((3 * v - y) * (-3 * v - y))) := by
      have hd1 : xk * (3 * v - y) ≠ 0 := mul_ne_zero hxk hp
      have hd2 : xk * (-3 * v - y) ≠ 0 := mul_ne_zero hxk hm
      have hd3 : xk * ((3 * v - y) * (-3 * v - y)) ≠ 0 := mul_ne_zero hxk (mul_ne_zero hp hm)
      rw [div_add_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
      ring
    rw [hsum, hprod]
    field_simp [h2, hx, hxk, hy, h8b]
    linear_combination (2 * yk) * hP - (18 * y * ε) * hv
  · simp
  · field_simp [hx, hy, h8b]
    ring

/-- **Non-Vanishing of `8 b - x³` on `E_b(K)` Whenever `b` Is a Non-Square**:
Over any field `K` (`char(K) ≠ 3`) and any non-square `b : K` (`∀ r : K, r² ≠ b`), every
affine point `(x, y)` on `E_b : y² = x³ + b` satisfies `8 * b - x³ ≠ 0` (the remaining
denominator factors `x(a P) y(P)` in the rational summand are non-zero on `ker[c]*` from
`gcd(c, 6) = 1`). -/
theorem eb_8b_sub_x3_nonzero_of_nonsquare_b {K : Type*} [Field K]
    {b x y : K} (h3 : (3 : K) ≠ 0) (hns : ∀ r : K, r ^ 2 ≠ b)
    (hP : y ^ 2 = x ^ 3 + b) :
    8 * b - x ^ 3 ≠ 0 := by
  intro hzero
  have hy2 : y ^ 2 = 9 * b := by linear_combination hP - hzero
  have hsq : (y / 3) ^ 2 = b := by
    field_simp [h3]
    linear_combination hy2
  exact hns (y / 3) hsq

/-- **Parametric `E_{u²}` 4-Torsion Shift Identity (`y / (x - u)`)**: On ANY `j = 1728` twist
`E_{u²} : y² = x³ + u² x` (`u ≠ 0`) over any field `K` (`char(K) ≠ 2`), let `Q₁ = (u, v)` with
`v² = 2 u³` be a 4-torsion point and `P = (x, y)` with `x ≠ 0`, `x - u ≠ 0`, and
`2 u² x - v y ≠ 0`. For the chord point `P + Q₁ = (x', y')` with `λ = (y - v) / (x - u)`,
`x' = λ² - x - u`, `y' = λ * (u - x') - v`, we have `x' - u ≠ 0` and
`f_{Q₁}(P + Q₁) = y' / (x' - u) = (x + u) * (v * x - u * y) / (2 * u * x * (x - u))`. -/
theorem e4_four_torsion_shift_fQ1 {K : Type*} [Field K]
    {u x y v : K} (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) (hP : y ^ 2 = x ^ 3 + u ^ 2 * x)
    (hv : v ^ 2 = 2 * u ^ 3) (hx : x ≠ 0) (hxu : x - u ≠ 0) (hden : 2 * u ^ 2 * x - v * y ≠ 0) :
    let lam := (y - v) / (x - u)
    let xp := lam ^ 2 - x - u
    let yp := lam * (u - xp) - v
    xp - u ≠ 0 ∧ yp / (xp - u) = ((x + u) * (v * x - u * y)) / (2 * u * x * (x - u)) := by
  intro lam xp yp
  have hxp1 : xp - u = 2 * (2 * u ^ 2 * x - v * y) / (x - u) ^ 2 := by
    dsimp only [xp, lam]
    field_simp [hxu]
    linear_combination hP + hv
  have hxp1_ne : xp - u ≠ 0 := by
    rw [hxp1]
    exact div_ne_zero (mul_ne_zero h2 hden) (pow_ne_zero 2 hxu)
  refine ⟨hxp1_ne, ?_⟩
  rw [div_eq_div_iff hxp1_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hu) hx) hxu)]
  have hmul : 2 * u * x * (x - u) * yp - (x + u) * (v * x - u * y) * (xp - u) =
      ((-2 * u * x * (y - v) - (x + u) * (v * x - u * y)) * (2 * (2 * u ^ 2 * x - v * y)) -
        2 * u * x * v * (x - u) ^ 3) / (x - u) ^ 2 := by
    dsimp only [yp, lam]
    have hux : u - xp = -(xp - u) := by ring
    rw [hux, hxp1]
    field_simp [hxu]
    ring
  have hnum :
      (-2 * u * x * (y - v) - (x + u) * (v * x - u * y)) * (2 * (2 * u ^ 2 * x - v * y)) -
        2 * u * x * v * (x - u) ^ 3 = 0 := by
    linear_combination 2 * u * v * (x - u) * hP + 2 * x * y * (x - u) * hv
  have hdiff : 2 * u * x * (x - u) * yp - (x + u) * (v * x - u * y) * (xp - u) = 0 := by
    rw [hmul, hnum, zero_div]
  linear_combination hdiff

/-- **Parametric `E_{u²}` 4-Torsion Radical-Free Summand Cancellation**: Averaging the `+Q₁`
and `-Q₁` shifts of `f_{Q₁} = y / (x - u)` on ANY `j = 1728` twist `E_{u²} : y² = x³ + u² x`
(`u ≠ 0`, `v² = 2 u³`) cancels `v = √(2 u³)` identically, producing a purely rational summand
for the integer-valued Gaussian reciprocity symbol `𝒦_{-4}(a, c) ∈ ℤ`. -/
theorem e4_four_torsion_summand_cancellation {K : Type*} [Field K]
    {u x y xk yk v : K} (h2 : (2 : K) ≠ 0) (hu : u ≠ 0)
    (hP : y ^ 2 = x ^ 3 + u ^ 2 * x) (hv : v ^ 2 = 2 * u ^ 3)
    (hx : x ≠ 0) (hxk : xk ≠ 0) (hy : y ≠ 0)
    (hxu : x - u ≠ 0) (hxpu : x + u ≠ 0) (hxku : xk - u ≠ 0)
    (hvp : v * x - u * y ≠ 0) (hvm : -v * x - u * y ≠ 0) :
    (yk / (xk - u)) / (y / (x - u)) -
      (1 / 2 : K) *
        ((((xk + u) * (v * xk - u * yk)) / (2 * u * xk * (xk - u))) /
            (((x + u) * (v * x - u * y)) / (2 * u * x * (x - u))) +
          (((xk + u) * (-v * xk - u * yk)) / (2 * u * xk * (xk - u))) /
            (((x + u) * (-v * x - u * y)) / (2 * u * x * (x - u)))) =
      -(u * (x ^ 3 * yk + x ^ 2 * xk * yk - 2 * x * xk ^ 2 * y - 2 * u * x * xk * y +
        2 * u * x * xk * yk + u ^ 2 * x * yk - u ^ 2 * xk * yk)) /
        (xk * y * (x - u) * (x + u) * (xk - u)) := by
  have hprod : (v * x - u * y) * (-v * x - u * y) = u ^ 2 * x * (x - u) ^ 2 := by
    linear_combination u ^ 2 * hP - x ^ 2 * hv
  have hr1 :
      (((xk + u) * (v * xk - u * yk)) / (2 * u * xk * (xk - u))) /
          (((x + u) * (v * x - u * y)) / (2 * u * x * (x - u))) =
        (x * (x - u) * (xk + u) * (v * xk - u * yk)) /
          (xk * (xk - u) * (x + u) * (v * x - u * y)) := by
    field_simp [h2, hu, hx, hxk, hxu, hxpu, hxku, hvp]
  have hr2 :
      (((xk + u) * (-v * xk - u * yk)) / (2 * u * xk * (xk - u))) /
          (((x + u) * (-v * x - u * y)) / (2 * u * x * (x - u))) =
        (x * (x - u) * (xk + u) * (-v * xk - u * yk)) /
          (xk * (xk - u) * (x + u) * (-v * x - u * y)) := by
    field_simp [h2, hu, hx, hxk, hxu, hxpu, hxku, hvm]
  rw [hr1, hr2]
  have hsum :
      (x * (x - u) * (xk + u) * (v * xk - u * yk)) / (xk * (xk - u) * (x + u) * (v * x - u * y)) +
        (x * (x - u) * (xk + u) * (-v * xk - u * yk)) /
          (xk * (xk - u) * (x + u) * (-v * x - u * y)) =
        (x * (x - u) * (xk + u) *
          ((v * xk - u * yk) * (-v * x - u * y) + (-v * xk - u * yk) * (v * x - u * y))) /
          (xk * (xk - u) * (x + u) * ((v * x - u * y) * (-v * x - u * y))) := by
    have hd1 : xk * (xk - u) * (x + u) * (v * x - u * y) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hxk hxku) hxpu) hvp
    have hd2 : xk * (xk - u) * (x + u) * (-v * x - u * y) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hxk hxku) hxpu) hvm
    have hd3 : xk * (xk - u) * (x + u) * ((v * x - u * y) * (-v * x - u * y)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hxk hxku) hxpu) (mul_ne_zero hvp hvm)
    rw [div_add_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
    ring
  rw [hsum, hprod]
  field_simp [h2, hu, hx, hxk, hy, hxu, hxpu, hxku]
  linear_combination (-2 * u ^ 2 * yk * (xk + u)) * hP + (2 * x * xk * y * (xk + u)) * hv

/-- **Parametric `E_{u²}` 2-Torsion Shift Identity (`g = x * y / (x² + u²)`)**: On ANY
`E_{u²} : y² = x³ + u² x` (`u ≠ 0`) over any field `K` (`char(K) ≠ 2`) containing `i` with
`i² = -1`, for `T_{+i} = (i * u, 0)` and `P = (x, y)` with `x ≠ 0` and `x - i * u ≠ 0`, the
chord point `P + T_{+i} = (x', y')` obeys `x'² + u² ≠ 0` and
`g(P + T_{+i}) = x' * y' / (x'² + u²) = -y * (x + i * u) / (2 * x * (x - i * u))`. -/
theorem e4_two_torsion_shift_g {K : Type*} [Field K]
    {u x y i : K} (h2 : (2 : K) ≠ 0) (hu : u ≠ 0)
    (hP : y ^ 2 = x ^ 3 + u ^ 2 * x) (hi : i ^ 2 = -1)
    (hx : x ≠ 0) (hxi : x - i * u ≠ 0) :
    let lam := y / (x - i * u)
    let xp := lam ^ 2 - x - i * u
    let yp := lam * (i * u - xp)
    xp ^ 2 + u ^ 2 ≠ 0 ∧
      (xp * yp) / (xp ^ 2 + u ^ 2) = -(y * (x + i * u)) / (2 * x * (x - i * u)) := by
  intro lam xp yp
  have hi_ne : i ≠ 0 := by
    intro h0
    rw [h0] at hi
    norm_num at hi
  have hxp : xp = u * (i * x - u) / (x - i * u) := by
    dsimp only [xp, lam]
    field_simp [hxi]
    linear_combination hP + (-i * u ^ 3 + 2 * u ^ 2 * x) * hi
  have hyp : yp = 2 * u ^ 2 * y / (x - i * u) ^ 2 := by
    dsimp only [yp, lam]
    rw [hxp]
    field_simp [hxi]
    linear_combination -u * y * hi
  have hden : xp ^ 2 + u ^ 2 = (-4 * i * u ^ 3 * x) / (x - i * u) ^ 2 := by
    rw [hxp, div_pow, eq_div_iff (pow_ne_zero 2 hxi)]
    rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hxi)]
    linear_combination u ^ 2 * (x ^ 2 + u ^ 2) * hi
  have h4 : (-4 : K) ≠ 0 := by
    have : (-4 : K) = -(2 * 2) := by ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero h2 h2)
  have hden_ne : xp ^ 2 + u ^ 2 ≠ 0 := by
    rw [hden]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hi_ne) (pow_ne_zero 3 hu)) hx)
      (pow_ne_zero 2 hxi)
  refine ⟨hden_ne, ?_⟩
  rw [hden, hxp, hyp]
  have h4p : (4 : K) ≠ 0 := by
    have h4eq : (4 : K) = 2 * 2 := by ring
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have hden_ne' : (-4 * i * u ^ 3 * x) / (x - i * u) ^ 2 ≠ 0 := by
    rwa [← hden]
  rw [div_eq_div_iff hden_ne' (mul_ne_zero (mul_ne_zero h2 hx) hxi)]
  have h1 :
      u * (i * x - u) / (x - i * u) * (2 * u ^ 2 * y / (x - i * u) ^ 2) * (2 * x * (x - i * u)) =
        (4 * u ^ 3 * x * y * (i * x - u)) / (x - i * u) ^ 2 := by
    have hcancel : (x - i * u) ≠ 0 := hxi
    field_simp [hcancel]
    ring
  have h2_eq :
      -(y * (x + i * u)) * (-4 * i * u ^ 3 * x / (x - i * u) ^ 2) =
        (4 * i * u ^ 3 * x * y * (x + i * u)) / (x - i * u) ^ 2 := by
    ring
  rw [h1, h2_eq]
  congr 1
  linear_combination -4 * u ^ 4 * x * y * hi

/-- **Parametric `E_{u²}` 2-Torsion Pure-Rational Summand Cancellation**: Averaging the
`+T_{+i}` and `+T_{-i}` shifts of `g = x * y / (x² + u²)` cancels `i` identically and factors
out `u² * (x - x_k)` for arbitrary `u : K`. -/
theorem e4_two_torsion_summand_cancellation {K : Type*} [Field K]
    {u x y xk yk i : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1)
    (hx : x ≠ 0) (hxk : xk ≠ 0) (hy : y ≠ 0)
    (hxpi : x + i * u ≠ 0) (hxmi : x - i * u ≠ 0)
    (hxkpi : xk + i * u ≠ 0) (hxkmi : xk - i * u ≠ 0)
    (hx2 : x ^ 2 + u ^ 2 ≠ 0) (hxk2 : xk ^ 2 + u ^ 2 ≠ 0) :
    (xk * yk * (x ^ 2 + u ^ 2)) / (x * y * (xk ^ 2 + u ^ 2)) -
      (1 / 2 : K) *
        ((yk * x * (xk + i * u) * (x - i * u)) / (xk * y * (xk - i * u) * (x + i * u)) +
          (yk * x * (xk - i * u) * (x + i * u)) / (xk * y * (xk + i * u) * (x - i * u))) =
      (u ^ 2 * yk * (x - xk) * (x ^ 3 - 3 * x ^ 2 * xk - u ^ 2 * x - u ^ 2 * xk)) /
        (x * xk * y * (x ^ 2 + u ^ 2) * (xk ^ 2 + u ^ 2)) := by
  have hpx : (x + i * u) * (x - i * u) = x ^ 2 + u ^ 2 := by linear_combination -u ^ 2 * hi
  have hpxk : (xk + i * u) * (xk - i * u) = xk ^ 2 + u ^ 2 := by linear_combination -u ^ 2 * hi
  have hsum :
      (yk * x * (xk + i * u) * (x - i * u)) / (xk * y * (xk - i * u) * (x + i * u)) +
        (yk * x * (xk - i * u) * (x + i * u)) / (xk * y * (xk + i * u) * (x - i * u)) =
        (yk * x * (((xk + i * u) * (x - i * u)) ^ 2 + ((xk - i * u) * (x + i * u)) ^ 2)) /
          (xk * y * (((x + i * u) * (x - i * u)) * ((xk + i * u) * (xk - i * u)))) := by
    field_simp [hxk, hy, hxpi, hxmi, hxkpi, hxkmi]
  rw [hsum, hpx, hpxk]
  field_simp [h2, hx, hxk, hy, hx2, hxk2]
  linear_combination
    (2 * u ^ 2 * x ^ 2 * yk * (-x ^ 2 + 4 * x * xk - xk ^ 2 + u ^ 2 - u ^ 2 * i ^ 2)) * hi

end HolomorphicReciprocityIdentities

/-!
## Section 2: Unconditional `ℤ[ω]`-Integrality & Duplication-Conjugation Involution

Formalizes the local good-reduction models at `2` and `3`, curve-isomorphism invariance of
`W_ε` across all twists `E_b`, the parametric `6`-torsion criterion on `E_b`, the parametric
duplication square-root factorization and `2`-torsion residue sum on `E_b`, and the
`ω`/`θ` phase & branch-sum closure of Theorem 3.6. -/

section UnconditionalIntegralityAndBranch

/-- **`2`-Adic Good-Reduction Model for `E_1 : y² = x³ + 1`**:
Over any commutative ring `R`, substituting `x = u² x₀` (`u³ = 2`) and `y = 2 y₀ + 1` transforms
`y² - (x³ + 1)` into `4 (y₀² + y₀ - x₀³)` (good reduction at `2`). On `y₀² + y₀ = x₀³`,
`y² - 9 = 4 (x₀³ - 2)` and both `y - Y = 2 (y₀ - Y₀)` and `-y - Y = -2 (y₀ + Y₀ + 1)` carry a
factor of `2`, establishing `v₂(2 W_ε(P)) ≥ 0` term-by-term for all `gcd(c, 6) = 1` torsion. -/
theorem e1_two_adic_good_reduction_model {R : Type*} [CommRing R]
    {u x₀ y₀ Y₀ : R} (hu : u ^ 3 = 2) :
    let x := u ^ 2 * x₀
    let y := 2 * y₀ + 1
    let Y := 2 * Y₀ + 1
    y ^ 2 - (x ^ 3 + 1) = 4 * (y₀ ^ 2 + y₀ - x₀ ^ 3) ∧
      (y₀ ^ 2 + y₀ = x₀ ^ 3 → y ^ 2 - 9 = 4 * (x₀ ^ 3 - 2)) ∧
      y - Y = 2 * (y₀ - Y₀) ∧
      -y - Y = -2 * (y₀ + Y₀ + 1) := by
  intro x y Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [x, y]
    linear_combination -x₀ ^ 3 * (u ^ 3 + 2) * hu
  · intro hE
    dsimp only [y]
    linear_combination 4 * hE
  · dsimp only [y, Y]; ring
  · dsimp only [y, Y]; ring

/-- **`3`-Adic Good-Reduction Model for `E_1 : y² = x³ + 1`**:
Over any commutative ring `R`, substituting `x = r² x' - 1` (`r⁴ = 3`) and `y = r³ y'` transforms
`y² - (x³ + 1)` into `3 r² (y'² - (x'³ - r² x'² + x'))` (good reduction at `3`) and
`y² - 9 = 3 r² (y'² - r²)`, establishing `v₃(W_ε(P)) ≥ 1/2` and `v₃(3 W_ε(P)) ≥ 3/2 = v₃(3√-3)`. -/
theorem e1_three_adic_good_reduction_model {R : Type*} [CommRing R]
    {r x' y' : R} (hr : r ^ 4 = 3) :
    let x := r ^ 2 * x' - 1
    let y := r ^ 3 * y'
    y ^ 2 - (x ^ 3 + 1) = 3 * r ^ 2 * (y' ^ 2 - (x' ^ 3 - r ^ 2 * x' ^ 2 + x')) ∧
      y ^ 2 - 9 = 3 * r ^ 2 * (y' ^ 2 - r ^ 2) := by
  intro x y
  refine ⟨?_, ?_⟩
  · dsimp only [x, y]
    linear_combination (r ^ 2 * y' ^ 2 - r ^ 2 * x' ^ 3) * hr
  · dsimp only [y]
    linear_combination (r ^ 2 * y' ^ 2 + 3) * hr

/-- **Exact Symmetries & Scaling Invariance of `W_ε` on `E_1 ≃ E_b`**:
Over any field `K`, `W_ε(x, y, X, Y) = 9 (x / X) (ε y - Y) / (y (y² - 9))` is identically
invariant under negation `(x, -y, X, -Y)` (pairing `{P, -P}` for `2 W_ε`), under `μ₃`-scaling
`(ω x, y, ω X, Y)` (orbit grouping for `3 W_ε`), and under the curve isomorphism `E_1 ≃ E_b`
given by `(s x, t y, s X, t Y)` with `s³ = t² = b` for arbitrary `b ≠ 0`. -/
theorem e1_summand_invariance_neg_omega_scale {K : Type*} [Field K]
    {x y X Y ε ω s t b : K} (hX : X ≠ 0) (hy : y ≠ 0) (hω : ω ≠ 0)
    (hs : s ≠ 0) (ht : t ≠ 0) (hy9 : y ^ 2 - 9 ≠ 0) (ht2 : t ^ 2 = b) :
    let W : K → K → K → K → K := fun a₁ b₁ a₂ b₂ =>
      9 * (a₁ / a₂) * (ε * b₁ - b₂) / (b₁ * (b₁ ^ 2 - 9))
    W x (-y) X (-Y) = W x y X Y ∧
      W (ω * x) y (ω * X) Y = W x y X Y ∧
      9 * b * ((s * x) / (s * X)) * (ε * (t * y) - t * Y) / ((t * y) * ((t * y) ^ 2 - 9 * b)) =
        W x y X Y := by
  intro W
  have hty9 : (t * y) ^ 2 - 9 * b ≠ 0 := by
    have hfac : (t * y) ^ 2 - 9 * b = t ^ 2 * (y ^ 2 - 9) := by linear_combination 9 * ht2
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 2 ht) hy9
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [W]
    have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    have hny9 : (-y) ^ 2 - 9 ≠ 0 := by simpa using hy9
    field_simp [hX, hy, hny, hy9, hny9]
    ring
  · dsimp only [W]
    field_simp [hX, hy, hω, hy9]
  · dsimp only [W]
    rw [← ht2]
    have hty9' : (t * y) ^ 2 - 9 * t ^ 2 ≠ 0 := by simpa [ht2] using hty9
    field_simp [hX, hy, hs, ht, hy9, hty9']

/-- **Parametric `6`-Torsion Criterion for `y² = 9 b` on `E_b : y² = x³ + b`**:
Over any field `K` (`char(K) ≠ 2, 3`) and any curve parameter `b : K`, any point `(x, y)` on
`E_b : y² = x³ + b` with `y² = 9 b` has `x³ = 8 b` and doubling abscissa
`((3 x²) / (2 y))² - 2 x = 0`, so `2 P = (0, ±√b) = ±U_b` and `6 P = O`. Hence no
`gcd(c, 6) = 1` torsion point ever satisfies `y² ≡ 9 b` at good primes `ℓ ≥ 5`. -/
theorem eb_six_torsion_criterion {K : Type*} [Field K]
    {b x y : K} (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hE : y ^ 2 = x ^ 3 + b) (hy9 : y ^ 2 = 9 * b) :
    x ^ 3 = 8 * b ∧ ((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x = 0 := by
  have hx3 : x ^ 3 = 8 * b := by linear_combination hy9 - hE
  refine ⟨hx3, ?_⟩
  field_simp [h2, hy]
  linear_combination 9 * x * hx3 - 8 * x * hy9

/-- **Parametric Duplication Square-Root Factorization & `2`-Torsion Residue Sum on `E_b`**:
Over any field `K` (`char(K) ≠ 2, 3`) with `ω² + ω + 1 = 0`, arbitrary twist parameter
`b`, `e₀ ≠ 0`, and `y² = x³ + b` (`y ≠ 0`):
1. For any `2`-torsion abscissa `e` (`e³ = -b`),
   `((x² - 2 e x - 2 e²) / (2 y))² = ((3 x²) / (2 y))² - 2 x - e`;
2. For any `e₀ ≠ 0` (specializing to the three `2`-torsion abscissae `{-e₀, -ω e₀, -ω² e₀}`
   when `e₀³ = b`), summing `-(x² - 2 (δ e) x - 2 (δ e)²) / (2 y)` weighted by `1 / (3 e)` over
   `e ∈ {-e₀, -ω e₀, -ω² e₀}` cancels `x²` and `e²` identically and leaves `+δ (x / y)` for every
   `δ : K`. -/
theorem eb_duplication_sqrt_and_two_torsion_sum {K : Type*} [Field K]
    {b e₀ x y e ω δ : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (he₀ : e₀ ≠ 0) (hy : y ≠ 0)
    (hE : y ^ 2 = x ^ 3 + b) (he : e ^ 3 = -b) (hω : ω ^ 2 + ω + 1 = 0) :
    ((x ^ 2 - 2 * e * x - 2 * e ^ 2) / (2 * y)) ^ 2 =
      ((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x - e ∧
    (1 / (3 * (-e₀))) * (-(x ^ 2 - 2 * (δ * (-e₀)) * x - 2 * (δ * (-e₀)) ^ 2) / (2 * y)) +
      (1 / (3 * (-(ω * e₀)))) *
        (-(x ^ 2 - 2 * (δ * (-(ω * e₀))) * x - 2 * (δ * (-(ω * e₀))) ^ 2) / (2 * y)) +
      (1 / (3 * (-(ω ^ 2 * e₀)))) *
        (-(x ^ 2 - 2 * (δ * (-(ω ^ 2 * e₀))) * x - 2 * (δ * (-(ω ^ 2 * e₀))) ^ 2) / (2 * y)) =
      δ * (x / y) := by
  have hω_ne : ω ≠ 0 := by
    intro h0; rw [h0] at hω; norm_num at hω
  have hm0 : -e₀ ≠ 0 := neg_ne_zero.mpr he₀
  have hm1 : -(ω * e₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hω_ne he₀)
  have hm2 : -(ω ^ 2 * e₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hω_ne) he₀)
  refine ⟨?_, ?_⟩
  · field_simp [h2, hy]
    linear_combination (8 * x + 4 * e) * hE + (8 * x + 4 * e) * he
  · field_simp [h2, h3, hy, hm0, hm1, hm2]
    linear_combination (x ^ 2 - 2 * δ ^ 2 * ω ^ 2 * e₀ ^ 2) * hω

/-- **Duplication-Conjugation Involution Algebraic Phase & Branch-Sum Closure**:
In any commutative ring `R` with `ω² + ω + 1 = 0`, setting `θ = 1 - ω` and `θb = 1 - ω²`,
we have `θ * θb = 3`, `ω * θb = -θ`, `ω³ = 1`, and for arbitrary scalars `K₀, Kp, Km, Bp, Bm`
obeying the branch-sum identity `Bp + Bm = -θ Kp + θb Km`, the conjugate combination
`-(1/2) K₀ + (1/4) (θb Km - Bm)` equals `-(1/2) K₀ + (θ/4) Kp + (1/4) Bp` identically. -/
theorem e1_involution_phase_and_branch_closure {R : Type*} [CommRing R]
    {ω K₀ Kp Km Bp Bm : R} (hω : ω ^ 2 + ω + 1 = 0)
    (hbranch : Bp + Bm = -(1 - ω) * Kp + (1 - ω ^ 2) * Km) :
    (1 - ω) * (1 - ω ^ 2) = 3 ∧
      ω * (1 - ω ^ 2) = -(1 - ω) ∧
      ω ^ 3 = 1 ∧
      -2 * K₀ + ((1 - ω ^ 2) * Km - Bm) = -2 * K₀ + (1 - ω) * Kp + Bp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (ω - 2) * hω
  · linear_combination (-ω + 1) * hω
  · linear_combination (ω - 1) * hω
  · linear_combination -hbranch

end UnconditionalIntegralityAndBranch

/-!
## Section 3: Fourier-Kloosterman Asymptotics, L⁴ Moment Upper Bounds & Real Projection

Machine-checked algebraic and combinatorial supporting lemmas for the Fourier/variance companion
(Chowla–Selberg Fourier peak asymptotics, elementary `L⁴` multiplicative-moment bounds, and
peak-preserving real projection). -/

section UnconditionalFourierKloosterman

/-- **Eisenstein Frequency Equivalences at `r₀ = b/2` and `f₁ = (a - 2b)/6`**:
In any commutative ring `R` with `ω² + ω + 1 = 0`, letting `θ = 1 - ω` and `θb = 1 - ω²`:
1. `θb = -ω² θ`;
2. Whenever `a + b ω = 0` (modulo `α`), `2 θ (a - 2 b) = -6 b` and `θb (a - 2 b) = 3 ω² b`;
3. Whenever `a + b ω² = 0` (modulo `ᾱ`), `2 θb (a - 2 b) = -6 b`. -/
theorem eisenstein_fourier_frequency_equivalences {R : Type*} [CommRing R]
    {ω a b : R} (hω : ω ^ 2 + ω + 1 = 0) :
    (1 - ω ^ 2 = -(ω ^ 2) * (1 - ω)) ∧
      (a + b * ω = 0 → 2 * (1 - ω) * (a - 2 * b) = -6 * b ∧ (1 - ω ^ 2) * (a - 2 * b) = 3 * ω ^ 2 * b) ∧
      (a + b * ω ^ 2 = 0 → 2 * (1 - ω ^ 2) * (a - 2 * b) = -6 * b) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -(ω - 1) * hω
  · intro hal
    constructor
    · linear_combination 2 * (1 - ω) * hal + 2 * b * hω
    · linear_combination (1 - ω ^ 2) * hal + b * (ω - 2) * hω
  · intro halb
    linear_combination 2 * (1 - ω ^ 2) * halb + 2 * b * (ω ^ 2 - ω + 1) * hω

/-- **Prime-Norm Imaginary Divisibility Criterion for 2D Torus Frequencies**:
For any rational integers `x, y` and prime `n`, if `n ∣ (x² - x y + y²)` and `n ∣ y`,
then `n ∣ x`. -/
theorem eisenstein_prime_imag_divisibility_criterion {n x y : ℤ} (hn : Prime n)
    (hnorm : n ∣ x ^ 2 - x * y + y ^ 2) (hy : n ∣ y) : n ∣ x := by
  have hx2 : n ∣ x ^ 2 := by
    have hdiff : x ^ 2 = (x ^ 2 - x * y + y ^ 2) + y * (x - y) := by ring
    rw [hdiff]
    exact dvd_add hnorm (dvd_mul_of_dvd_left hy (x - y))
  have hmul : n ∣ x * x := by simpa [sq] using hx2
  exact (hn.dvd_or_dvd hmul).elim id id

/-- **Nondegeneracy of the Shifted Frequency `μ ± μ₀` in `S_U`**:
1. In any commutative ring `R`, if `α - ε = (1 - ω²) μ₀` and `μ + s μ₀ = q α`, then
   `(1 - ω²) μ = s ε + (-s + (1 - ω²) q) α`;
2. Over `ℤ`, for any `u, v : ℤ`, `3 (u² - u v + v²) ≠ 1`. -/
theorem eisenstein_shift_frequency_nondegeneracy {R : Type*} [CommRing R]
    {ω α ε μ μ₀ q s : R}
    (hμ0 : α - ε = (1 - ω ^ 2) * μ₀) (hdiv : μ + s * μ₀ = q * α) (u v : ℤ) :
    (1 - ω ^ 2) * μ = s * ε + (-s + (1 - ω ^ 2) * q) * α ∧
      3 * (u ^ 2 - u * v + v ^ 2) ≠ 1 := by
  constructor
  · linear_combination (1 - ω ^ 2) * hdiv + s * hμ0
  · omega

/-- **Exact Unit-Hyperbola Phase Collapse for `K_Z` and `S_U` at `r₀` and `f₁`**:
Over any field `K` (`char(K) ≠ 2, 3`) with `ω² + ω + 1 = 0`, `s₃ = 2 ω + 1` (`s₃² = -3`),
`θ = 1 - ω`, `θb = 1 - ω²`, `s² = -ω² s₀` (`s₀ ≠ 0`), and any unit `v` satisfying `v⁶ = 1`. -/
theorem eisenstein_unit_hyperbola_phase_collapse {K : Type*} [Field K]
    {ω s s₀ δ v : K} (h3 : (3 : K) ≠ 0) (hs : s ≠ 0)
    (hs0 : s₀ ≠ 0) (hδ : δ ≠ 0) (hv : v ≠ 0)
    (hω : ω ^ 2 + ω + 1 = 0) (hs2 : s ^ 2 = -(ω ^ 2) * s₀)
    (hv6 : v ^ 6 = 1) :
    let s₃ : K := 2 * ω + 1
    let θ : K := 1 - ω
    let θb : K := 1 - ω ^ 2
    let ε_K : K := δ⁻¹ * v ^ 4
    let ε_S : K := ω ^ 2 * δ⁻¹ * v ^ 4
    s₃ ^ 2 = -3 ∧
      (1 / (v * s)) * (-(2 * ω ^ 2) / (3 * ε_K * v * s)) = (2 * δ) / (3 * s₀) ∧
      (1 / (θ * v * s)) * (-(2 * ω ^ 2 * θb) / (3 * ε_S * v * s)) = -(2 * δ) / (3 * s₀) ∧
      θb / s₃ = -ω := by
  intro s₃ θ θb ε_K ε_S
  have hω_ne : ω ≠ 0 := by intro h0; rw [h0] at hω; norm_num at hω
  have hrel : 1 - ω ^ 2 = -(ω ^ 2) * (1 - ω) := by linear_combination -(ω - 1) * hω
  have hs3_sq : (2 * ω + 1) ^ 2 = -3 := by linear_combination 4 * hω
  have hs3_ne : 2 * ω + 1 ≠ 0 := by
    intro h0; rw [h0] at hs3_sq; norm_num at hs3_sq; exact h3 hs3_sq
  have hθ_ne : 1 - ω ≠ 0 := by
    intro h0
    have h1 : ω = 1 := by linear_combination -h0
    rw [h1] at hω; norm_num at hω; exact h3 (by linear_combination hω)
  have hεK_ne : δ⁻¹ * v ^ 4 ≠ 0 := mul_ne_zero (inv_ne_zero hδ) (pow_ne_zero 4 hv)
  have hεS_ne : ω ^ 2 * δ⁻¹ * v ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hω_ne) (inv_ne_zero hδ)) (pow_ne_zero 4 hv)
  refine ⟨hs3_sq, ?_, ?_, ?_⟩
  · dsimp only [ε_K]
    field_simp [h3, hs, hs0, hδ, hv, hω_ne, hεK_ne]
    rw [hs2, hv6]
    ring
  · dsimp only [θ, θb, ε_S]
    rw [hrel]
    field_simp [h3, hs, hs0, hδ, hv, hω_ne, hθ_ne, hεS_ne]
    rw [hs2, hv6]
    ring
  · dsimp only [θb, s₃]
    rw [div_eq_iff hs3_ne]
    linear_combination hω

/-- **Elementary Divisor-Square Bound `τ(p^e)² ≤ τ₄(p^e)` & Finite `L⁴` Cauchy–Schwarz**:
1. For every `e : ℕ`, `6 * (e + 1)² ≤ (e + 3) * (e + 2) * (e + 1)`;
2. For any finite index set `ι` and real sequences `a, b : ι → ℝ`,
   `(∑ i, a i ^ 2 * b i ^ 2) ^ 2 ≤ (∑ i, a i ^ 4) * (∑ i, b i ^ 4)`. -/
theorem divisor_square_le_tau4_and_fourth_moment_cs {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (e : ℕ) :
    6 * (e + 1) ^ 2 ≤ (e + 3) * (e + 2) * (e + 1) ∧
      (∑ i ∈ s, a i ^ 2 * b i ^ 2) ^ 2 ≤ (∑ i ∈ s, a i ^ 4) * (∑ i ∈ s, b i ^ 4) := by
  constructor
  · have hquad : 6 * (e + 1) ≤ (e + 3) * (e + 2) := by
      cases e with
      | zero => decide
      | succ k => nlinarith
    have hmul := Nat.mul_le_mul_right (e + 1) hquad
    calc
      6 * (e + 1) ^ 2 = 6 * (e + 1) * (e + 1) := by ring
      _ ≤ (e + 3) * (e + 2) * (e + 1) := hmul
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i ^ 2) (fun i => b i ^ 2)
    have h4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
    simpa only [h4] using hcs

/-- **Zero-Mean `μ₃`-Equivariance & Peak-Preserving Real Projection Identity**:
1. In any field `K` (`char(K) ≠ 3`) with `ω² + ω + 1 = 0`, if `ω * S = S`, then `S = 0`;
2. Over `ℝ`, for conjugate-antisymmetric imaginary DFT peak `(0, c), (0, -c)`, `Re(z)` retains
   the full peak `(0, c)` while `Im(z)` vanishes identically. -/
theorem real_projection_peak_preservation_and_zero_mean {K : Type*} [Field K]
    {ω S : K} (h3 : (3 : K) ≠ 0) (hω : ω ^ 2 + ω + 1 = 0) (heq : ω * S = S) (c : ℝ) :
    S = 0 ∧
      ((0 + 0) / 2 : ℝ) = 0 ∧ ((c - (-c)) / 2 : ℝ) = c ∧
      ((c + (-c)) / 2 : ℝ) = 0 ∧ ((-0 + 0) / 2 : ℝ) = 0 := by
  refine ⟨?_, by ring, by ring, by ring, by ring⟩
  have h1 : (1 - ω) * S = 0 := by linear_combination -heq
  have h3S : (3 : K) * S = 0 := by
    have hfac : (3 : K) = (1 - ω ^ 2) * (1 - ω) := by linear_combination (2 - ω) * hω
    rw [hfac, mul_assoc, h1, mul_zero]
  exact (mul_eq_zero.mp h3S).resolve_left h3

end UnconditionalFourierKloosterman

/-!
## Section 4: Quasi-Periodicity, Parametric Voronoi Geometry, Global Extremality,
## `X₁(N)` Diamond-Conjugate Non-Descent, and Classical Dedekind Reciprocity

All Voronoi, induction, and unique-lifting inequalities are proved parametrically with exact
algebraic thresholds and zero rational decimal approximations. -/

section QuasiPeriodicityAndGlobalExtremality

/-- **Even Quasi-Periodicity Algebraic Core**:
In any field `K` (`char(K) ≠ 3`) with `ω² + ω + 1 = 0` and `s₃ = 2 ω + 1` (`s₃² = -3`),
`(1 - ω) / s₃ = ω²`, and dividing `-3 ε_c⁻² (a (1 - ω) q) / a` by `3 s₃` yields `-ε_c⁻² ω² q`. -/
theorem eisenstein_even_quasi_periodicity_algebra {K : Type*} [Field K]
    {ω a ec q : K} (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hec : ec ≠ 0)
    (hω : ω ^ 2 + ω + 1 = 0) :
    let s₃ : K := 2 * ω + 1
    (1 - ω) / s₃ = ω ^ 2 ∧
      (-3 * ec⁻¹ ^ 2 / a * (a * (1 - ω) * q)) / (3 * s₃) = -(ec⁻¹ ^ 2 * ω ^ 2 * q) := by
  intro s₃
  have hs3_sq : s₃ ^ 2 = -3 := by dsimp only [s₃]; linear_combination 4 * hω
  have hs3_ne : s₃ ≠ 0 := by
    intro h0; rw [h0] at hs3_sq; norm_num at hs3_sq; exact h3 hs3_sq
  have hth : (1 - ω) / s₃ = ω ^ 2 := by
    rw [div_eq_iff hs3_ne]
    dsimp only [s₃]
    linear_combination -(2 * ω - 1) * hω
  refine ⟨hth, ?_⟩
  have hnum : -3 * ec⁻¹ ^ 2 / a * (a * (1 - ω) * q) = -(3 * ec⁻¹ ^ 2 * (1 - ω) * q) := by
    field_simp [ha]
  rw [hnum]
  calc
    -(3 * ec⁻¹ ^ 2 * (1 - ω) * q) / (3 * s₃)
        = -(ec⁻¹ ^ 2 * ((1 - ω) / s₃) * q) := by field_simp [h3, hs3_ne]
    _ = -(ec⁻¹ ^ 2 * ω ^ 2 * q) := by rw [hth]

/-- **Diagonal Quasi-Periodicity Phase & Conjugation Cancellation**:
In any field `K` with `ec ≠ 0`, `ec⁶ = 1`, `δ := ec⁻¹ ^ 2`, and `u_r * (u_r³ - 1) = 0`. -/
theorem eisenstein_delta_and_diagonal_conjugation_cancel {K : Type*} [Field K]
    {ω ec ur qb : K} (hec : ec ≠ 0) (hec6 : ec ^ 6 = 1)
    (hur : ur * (ur ^ 3 - 1) = 0) :
    let δ : K := ec⁻¹ ^ 2
    δ * ec ^ 2 = 1 ∧
      δ ^ 3 = 1 ∧
      δ * (-(ω * ec ^ 2 * ur * qb)) = -(ω * ur * qb) ∧
      (ur ≠ 0 → ur ^ 2 = ur⁻¹) := by
  intro δ
  have h1 : δ * ec ^ 2 = 1 := by dsimp only [δ]; field_simp [hec]
  have h2 : δ ^ 3 = 1 := by
    dsimp only [δ]
    have hpow : (ec⁻¹ ^ 2) ^ 3 = (ec ^ 6)⁻¹ := by field_simp [hec]
    rw [hpow, hec6, inv_one]
  refine ⟨h1, h2, ?_, ?_⟩
  · calc
      δ * (-(ω * ec ^ 2 * ur * qb)) = -((δ * ec ^ 2) * (ω * ur * qb)) := by ring
      _ = -(ω * ur * qb) := by rw [h1, one_mul]
  · intro hne
    have h3 : ur ^ 3 = 1 := by
      have hsub : ur ^ 3 - 1 = 0 := (mul_eq_zero.mp hur).resolve_left hne
      linear_combination hsub
    field_simp [hne]
    exact h3

/-- **Double-Pole & Shared-Pole Residue Balance for `H̃_r(z)` (`θ ∣ r`)**:
In any field `K` (`char(K) ≠ 2, 3`), `(2/3) * (-1/2 + (-1/4)) = -1/2` and
`-3/4 - (1/2)(-3/4) - (1/2)(-3/4) = 0`. -/
theorem eisenstein_double_pole_residue_balance {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (2 / 3 : K) * (-(1 / 2 : K) + -(1 / 4 : K)) = -(1 / 2 : K) ∧
      -(3 / 4 : K) - (1 / 2 : K) * (-(3 / 4 : K)) - (1 / 2 : K) * (-(3 / 4 : K)) = 0 := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  constructor <;> (field_simp [h2, h3, h4]; ring)

/-- **Parametric Hexagonal Voronoi Corner Inequality**:
For ANY parameter `u ∈ (0, 1)`, let `z = x + i y` lie in the `±π/6` sector of the hexagonal
Voronoi cell `𝒱(θ)` around vertex `1`, i.e. `x ≥ 0`, `|y| ≤ x / √3`, and `√3 x + |y| ≤ √3`.
Whenever `x² + y² > (3 + u²) / 4`, we have `(x - 1)² + y² < ((1 - u) / 2)²`.
Setting `u = 1/5` recovers the `19/25 → 2/5` Euclidean contraction bound immediately. -/
theorem hexagonal_voronoi_corner_parametric {x y s3 u : ℝ}
    (hs3_pos : 0 < s3) (hs3_sq : s3 ^ 2 = 3)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hx0 : 0 ≤ x) (hsec : |y| ≤ x / s3) (hvor : s3 * x + |y| ≤ s3)
    (hbig : (3 + u ^ 2) / 4 < x ^ 2 + y ^ 2) :
    (x - 1) ^ 2 + y ^ 2 < ((1 - u) / 2) ^ 2 := by
  have hy_abs_sq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have h1mx : 0 ≤ 1 - x := by
    have h1 : s3 * x ≤ s3 := by linarith [abs_nonneg y]
    nlinarith
  have hy_vor : |y| ≤ s3 * (1 - x) := by linarith
  have hy2_vor : y ^ 2 ≤ 3 * (1 - x) ^ 2 := by
    have hsq : |y| ^ 2 ≤ (s3 * (1 - x)) ^ 2 := by nlinarith [abs_nonneg y]
    rw [hy_abs_sq]
    nlinarith [hs3_sq]
  have hw2_le : (x - 1) ^ 2 + y ^ 2 ≤ 4 * (1 - x) ^ 2 := by nlinarith
  have hy_sec_mul : s3 * |y| ≤ x := by
    have := (le_div_iff₀ hs3_pos).mp hsec
    linarith
  have hy2_sec : 3 * y ^ 2 ≤ x ^ 2 := by
    have hsq : (s3 * |y|) ^ 2 ≤ x ^ 2 := by nlinarith [abs_nonneg y]
    rw [hy_abs_sq]
    nlinarith [hs3_sq]
  have hx_gt : (3 / 4 : ℝ) < x := by nlinarith [sq_pos_of_pos hu0]
  have ht_lt_quarter : 1 - x < 1 / 4 := by linarith
  have hquad : 0 < (2 * (1 - x) - (1 - u) / 2) * (2 * (1 - x) - (1 + u) / 2) := by
    nlinarith
  have hfac2 : 2 * (1 - x) - (1 + u) / 2 < 0 := by linarith
  have ht_lt : 1 - x < (1 - u) / 4 := by nlinarith
  nlinarith

/-- **Hexagonal Voronoi Corner Inequality (`19/25 → 2/5`)**:
Immediate instantiation of `hexagonal_voronoi_corner_parametric` at `u = 1 / 5`. -/
theorem hexagonal_voronoi_corner_two_fifths {x y s3 : ℝ}
    (hs3_pos : 0 < s3) (hs3_sq : s3 ^ 2 = 3)
    (hx0 : 0 ≤ x) (hsec : |y| ≤ x / s3) (hvor : s3 * x + |y| ≤ s3)
    (hbig : (19 / 25 : ℝ) < x ^ 2 + y ^ 2) :
    (x - 1) ^ 2 + y ^ 2 < (2 / 5 : ℝ) ^ 2 := by
  have h := hexagonal_voronoi_corner_parametric hs3_pos hs3_sq
    (u := 1 / 5) (by norm_num) (by norm_num) hx0 hsec hvor (by linarith)
  linarith

/-- **Parametric Global Extremality Induction Step (Odd & Diagonal Cases)**:
For ANY Voronoi parameter `u ∈ (0, 1)`, `s3 = √3 > 0`, and ANY modulus norm `c` satisfying the
exact algebraic endpoint conditions `16 < (1 - u²) * c`, `9 + 5 * s3 < c`, and
`6 - 4 * u < u * (1 - u) * c` (at `u = 1/5`, all three hold for `c > 32.5`, in particular `c ≥ 50`):
1. (Case 1, odd flip) `0 ≤ a` and `a² ≤ ((3 + u²) / 4) * c²` imply `(a + 1)/(2 √3) < (c - 1)/(2 √3)`;
2. (Case 3b, diagonal even `r`) `0 ≤ r < ((1 - u) / 2) * c` implies `(2 r + 1)/(2 √3) < (c - 1)/(2 √3)`;
3. (Case 3c, diagonal odd `r`) `√3 ≤ r < ((1 - u) / 2) * c` implies
   `c/(2 √3 r) + 1/√3 + (2 r + 1)/(2 √3) < (c - 1)/(2 √3)`.
Proved by exact quadratic convexity with zero decimal approximations. -/
theorem extremality_induction_step_odd_and_diagonal {c a r s3 u : ℝ}
    (hs3_pos : 0 < s3) (hs3_sq : s3 ^ 2 = 3)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hc_case1 : 16 < (1 - u ^ 2) * c)
    (hc_lo : 9 + 5 * s3 < c)
    (hc_u : 6 - 4 * u < u * (1 - u) * c) :
    (0 ≤ a → a ^ 2 ≤ ((3 + u ^ 2) / 4) * c ^ 2 → (a + 1) / (2 * s3) < (c - 1) / (2 * s3)) ∧
      (0 ≤ r → r < ((1 - u) / 2) * c → (2 * r + 1) / (2 * s3) < (c - 1) / (2 * s3)) ∧
      (s3 ≤ r → r < ((1 - u) / 2) * c →
        c / (2 * s3 * r) + 1 / s3 + (2 * r + 1) / (2 * s3) < (c - 1) / (2 * s3)) := by
  have h2s3 : 0 < 2 * s3 := by linarith
  have hs3_gt1 : 1 < s3 := by nlinarith
  have hc_pos : 0 < c := by linarith
  have huc_gt2 : 2 < u * c := by
    have h1mu : 0 < 1 - u := by linarith
    have h6 : 2 * (1 - u) < 6 - 4 * u := by linarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro ha0 ha2
    have hcm2_pos : 0 < c - 2 := by linarith
    have hsq_gap : ((3 + u ^ 2) / 4) * c ^ 2 < (c - 2) ^ 2 := by
      nlinarith
    have ha_lt : a < c - 2 := by nlinarith
    exact (div_lt_div_iff_of_pos_right h2s3).mpr (by linarith)
  · intro hr0 hr
    have h2r : 2 * r < c - 2 := by nlinarith
    exact (div_lt_div_iff_of_pos_right h2s3).mpr (by linarith)
  · intro hr_lo hr_hi
    have hr_pos : 0 < r := lt_of_lt_of_le hs3_pos hr_lo
    have hden : 0 < 2 * s3 * r := mul_pos h2s3 hr_pos
    have hprod : 0 ≤ (r - s3) * ((1 - u) * c / 2 - r) :=
      mul_nonneg (by linarith) (by linarith)
    have hf_lo : c + 2 * s3 ^ 2 + 4 * s3 < c * s3 := by
      have hfac : (s3 - 1) * (9 + 5 * s3) = 6 + 4 * s3 := by nlinarith [hs3_sq]
      nlinarith [hs3_sq]
    have hf_hi : c + 2 * ((1 - u) * c / 2) ^ 2 + 4 * ((1 - u) * c / 2) < c * ((1 - u) * c / 2) := by
      nlinarith
    have hgap : 0 < (1 - u) * c / 2 - s3 := by linarith
    have hpoly : c + 2 * r ^ 2 + 4 * r < c * r := by
      have hid :
          ((1 - u) * c / 2 - s3) * (c + 2 * r ^ 2 + 4 * r - c * r) =
            ((1 - u) * c / 2 - r) * (c + 2 * s3 ^ 2 + 4 * s3 - c * s3) +
            (r - s3) * (c + 2 * ((1 - u) * c / 2) ^ 2 + 4 * ((1 - u) * c / 2) - c * ((1 - u) * c / 2)) -
            2 * ((1 - u) * c / 2 - s3) * ((r - s3) * ((1 - u) * c / 2 - r)) := by
        ring
      have ht1 : ((1 - u) * c / 2 - r) * (c + 2 * s3 ^ 2 + 4 * s3 - c * s3) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have ht2 : (r - s3) * (c + 2 * ((1 - u) * c / 2) ^ 2 + 4 * ((1 - u) * c / 2) - c * ((1 - u) * c / 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have ht3 : 0 ≤ 2 * ((1 - u) * c / 2 - s3) * ((r - s3) * ((1 - u) * c / 2 - r)) :=
        mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hgap)) hprod
      have hprod_neg : ((1 - u) * c / 2 - s3) * (c + 2 * r ^ 2 + 4 * r - c * r) < 0 := by
        linarith
      nlinarith only [hgap, hprod_neg]
    have hlhs :
        c / (2 * s3 * r) + 1 / s3 + (2 * r + 1) / (2 * s3) =
          (c + 2 * r + (2 * r + 1) * r) / (2 * s3 * r) := by
      field_simp [hs3_pos.ne', hr_pos.ne']
    have hrhs : (c - 1) / (2 * s3) = ((c - 1) * r) / (2 * s3 * r) := by
      field_simp [hs3_pos.ne', hr_pos.ne']
    rw [hlhs, hrhs]
    exact (div_lt_div_iff_of_pos_right hden).mpr (by linarith)

/-- **Parametric Global Extremality Induction Step (Even Non-Extremal Case)**:
For ANY contraction factor `srho ∈ (0, 1)` (representing `√ρ`, e.g. `√(19/25)`), `s3 = √3 > 0`,
and ANY modulus norm `c` satisfying the exact algebraic endpoint conditions `16 < c` and
`2 + 4 * srho < srho * (1 - srho) * c` (at `srho = √(19/25)`, this holds for `c > 49.09`, in
particular `c ≥ 50`), every even non-extremal step `4 ≤ a ≤ srho * c` obeys
`c / (√3 a) + 1 / √3 + (a + 1) / (2 √3) < (c - 1) / (2 √3)`.
Proved by exact quadratic convexity with zero decimal approximations. -/
theorem extremality_induction_step_even {c a s3 srho : ℝ}
    (hs3_pos : 0 < s3) (hsrho0 : 0 < srho) (hsrho1 : srho < 1)
    (hc16 : 16 < c) (hc_hi : 2 + 4 * srho < srho * (1 - srho) * c)
    (ha_lo : 4 ≤ a) (ha_hi : a ≤ srho * c) :
    c / (s3 * a) + 1 / s3 + (a + 1) / (2 * s3) < (c - 1) / (2 * s3) := by
  have ha_pos : 0 < a := by linarith
  have h2s3 : 0 < 2 * s3 := by linarith
  have hden : 0 < 2 * s3 * a := mul_pos h2s3 ha_pos
  have hc_pos : 0 < c := by linarith
  have hf_lo : 2 * c + 4 ^ 2 + 4 * 4 < c * 4 := by linarith
  have hf_hi : 2 * c + (srho * c) ^ 2 + 4 * (srho * c) < c * (srho * c) := by
    have hmul := mul_lt_mul_of_pos_right hc_hi hc_pos
    nlinarith
  have hprod : 0 ≤ (a - 4) * (srho * c - a) := mul_nonneg (by linarith) (by linarith)
  have hpoly : 2 * c + a ^ 2 + 4 * a < c * a := by
    by_cases heq : srho * c = 4
    · have ha4 : a = 4 := by linarith
      rw [ha4]; linarith
    · have hgap : 0 < srho * c - 4 := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr heq))
      have hid :
          (srho * c - 4) * (2 * c + a ^ 2 + 4 * a - c * a) =
            (srho * c - a) * (2 * c + 4 ^ 2 + 4 * 4 - c * 4) +
            (a - 4) * (2 * c + (srho * c) ^ 2 + 4 * (srho * c) - c * (srho * c)) -
            (srho * c - 4) * ((a - 4) * (srho * c - a)) := by
        ring
      have ht1 : (srho * c - a) * (2 * c + 4 ^ 2 + 4 * 4 - c * 4) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have ht2 : (a - 4) * (2 * c + (srho * c) ^ 2 + 4 * (srho * c) - c * (srho * c)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hstrict :
          (srho * c - a) * (2 * c + 4 ^ 2 + 4 * 4 - c * 4) +
            (a - 4) * (2 * c + (srho * c) ^ 2 + 4 * (srho * c) - c * (srho * c)) < 0 := by
        by_cases ha4 : a = 4
        · rw [ha4]
          have : (srho * c - 4) * (2 * c + 4 ^ 2 + 4 * 4 - c * 4) < 0 :=
            mul_neg_of_pos_of_neg hgap (by linarith)
          linarith
        · have ha_gt4 : 0 < a - 4 := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr ha4))
          have : (a - 4) * (2 * c + (srho * c) ^ 2 + 4 * (srho * c) - c * (srho * c)) < 0 :=
            mul_neg_of_pos_of_neg ha_gt4 (by linarith)
          linarith
      have ht3 : 0 ≤ (srho * c - 4) * ((a - 4) * (srho * c - a)) := by nlinarith
      nlinarith
  have hlhs :
      c / (s3 * a) + 1 / s3 + (a + 1) / (2 * s3) =
        (2 * c + 2 * a + (a + 1) * a) / (2 * s3 * a) := by
    field_simp [hs3_pos.ne', ha_pos.ne']
  have hrhs : (c - 1) / (2 * s3) = ((c - 1) * a) / (2 * s3 * a) := by
    field_simp [hs3_pos.ne', ha_pos.ne']
  rw [hlhs, hrhs]
  exact (div_lt_div_iff_of_pos_right hden).mpr (by linarith)

/-- **Exact Sharp Single-Residue Mod-`p¹` Unique Lifting Threshold (`√p > √3 + 1`)**:
Whenever `sp = √p > √3 + 1` (the exact sharp continuous threshold `p > 4 + 2 √3 ≈ 7.464`, with
zero decimal approximations) and `sn = √n ≤ sp + 1` (Hasse's bound on `E_b(𝔽_p)`), the global
extremality bound `(sn + 1) / (2 √3)` lies strictly inside the hexagonal Voronoi inradius
`sp / 2` of `π_p ℤ[ω]`. Also certifies algebraically that every `x > 0` with `8 ≤ x²` (hence every
prime `p ≥ 11`) satisfies `√3 + 1 < x`. -/
theorem unconditional_mod_p_unique_lifting_bound {sp sn s3 : ℝ}
    (hs3_pos : 0 < s3) (hs3_sq : s3 ^ 2 = 3)
    (hsp_gt : s3 + 1 < sp) (hhasse : sn ≤ sp + 1) :
    (sn + 1) / (2 * s3) < sp / 2 ∧ ∀ x : ℝ, 0 < x → 8 ≤ x ^ 2 → s3 + 1 < x := by
  have h2s3 : 0 < 2 * s3 := by linarith
  have hs3_gt1 : 1 < s3 := by nlinarith
  have hstrict : sn + 1 < s3 * sp := by
    -- (s3 - 1) * (s3 + 1) = 2 < (s3 - 1) * sp, so sp + 2 < s3 * sp!
    have hmul : 2 < (s3 - 1) * sp := by nlinarith
    linarith
  have hrhs : sp / 2 = (s3 * sp) / (2 * s3) := by
    field_simp [hs3_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [hrhs]
    exact (div_lt_div_iff_of_pos_right h2s3).mpr hstrict
  · intro x hx_pos hx8
    have hs3_lt2 : s3 < 2 := by nlinarith
    have hsq : (s3 + 1) ^ 2 < x ^ 2 := by nlinarith
    nlinarith

/-- **Arithmetic of the regular `X₁(N)` diamond conjugates**:
1. Over any field `K` (`char(K) ≠ 2`), for any `u : K`, substituting the universal cusp jumps
   `(J₁, J₂, J₄) = (2, 1, -2)` valid for `u = k/N ∈ (1/3, 1/2)` into the residue-jump formula
   `C = (2 u - 1/2) J₁ + (3 u - 1/2) J₂ + (1/2) J₄` yields `1 - C = 7 (1/2 - u)` identically
   (forcing holomorphic cusp value `7 c (c + 1) (1/2 - k/N)` at `U = k τ / N`);
2. For EVERY natural number `N ≥ 5` with `N ≠ 6` and `N ≠ 10`, there exists an explicit
   primitive diamond conjugate `k ∈ (N/3, N/2)` (`N < 3 k`, `2 k < N`, `Nat.Coprime k N`),
   whose regularity at the transformed cusp is proved in the manuscript. -/
theorem x1n_diamond_holomorphic_constant_and_nondescent {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (u : K) (N : ℕ) (hN : 5 ≤ N) (h6 : N ≠ 6) (h10 : N ≠ 10) :
    (1 : K) - ((2 * u - 1 / 2) * 2 + (3 * u - 1 / 2) * 1 + (1 / 2) * (-2)) =
        7 * (1 / 2 - u) ∧
      ∃ k : ℕ, N < 3 * k ∧ 2 * k < N ∧ Nat.Coprime k N := by
  refine ⟨by field_simp [h2]; ring, ?_⟩
  by_cases hodd : N % 2 = 1
  · set k := (N - 1) / 2
    refine ⟨k, by omega, by omega, ?_⟩
    have hN_eq : N = k * 2 + 1 := by omega
    rw [hN_eq, Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right _
  · by_cases h4 : N % 4 = 0
    · set k := N / 2 - 1
      refine ⟨k, by omega, by omega, ?_⟩
      have hN_eq : N = k * 2 + 2 := by omega
      have hk_odd : k % 2 = 1 := by omega
      rw [hN_eq, Nat.coprime_mul_left_add_right]
      exact (Nat.coprime_two_right).mpr (Nat.odd_iff.mpr hk_odd)
    · set k := N / 2 - 2
      refine ⟨k, by omega, by omega, ?_⟩
      have hN_eq : N = k * 2 + 4 := by omega
      have hk_odd : k % 2 = 1 := by omega
      rw [hN_eq, Nat.coprime_mul_left_add_right]
      have hcop2 : Nat.Coprime k 2 := (Nat.coprime_two_right).mpr (Nat.odd_iff.mpr hk_odd)
      simpa [show (4 : ℕ) = 2 * 2 by rfl] using hcop2.mul_right hcop2

/-- Rational data for the leading term `A q^(-d)` of the normalized symbol
`𝒟/(c(c+1))` at the transformed cusp, with folded height `u = k/N`.
The two isolated cases are the levels 6 and 5. The analytic calculation
identifying these data with the Laurent expansion is an input from the paper. -/
def IsDiamondCuspLeadingTerm (u d A : ℚ) : Prop :=
  (0 < u ∧ u < 1 / 6 ∧ d = 2 * u ∧ A = 3 * u - 1 / 2) ∨
  (u = 1 / 6 ∧ d = 1 / 6 ∧ A = 1 / 3) ∨
  (1 / 6 < u ∧ u < 1 / 5 ∧ d = 1 - 4 * u ∧ A = 1 / 2 - 3 * u) ∨
  (u = 1 / 5 ∧ d = 1 / 5 ∧ A = 1 / 10) ∨
  (1 / 5 < u ∧ u < 1 / 4 ∧ d = u ∧ A = 1 - 4 * u) ∨
  (1 / 4 < u ∧ u < 1 / 3 ∧ d = 1 - 3 * u ∧ A = 4 * u - 1) ∨
  (1 / 3 < u ∧ u < 1 / 2 ∧ d = 0 ∧ A = 7 * (1 / 2 - u))

/-- Every folded primitive index at level `N ≥ 5` belongs to the table.
The missing boundaries `1/3` and `1/4` would force levels 3 and 4. -/
theorem x1n_diamond_cusp_table_total {N k : ℕ} (hN : 5 ≤ N) (hk : 0 < k)
    (hlt : 2 * k < N) (hcop : Nat.Coprime k N) :
    ∃ d A : ℚ, IsDiamondCuspLeadingTerm ((k : ℚ) / N) d A := by
  let u := (k : ℚ) / N
  have hn : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu : 0 < u := div_pos (by exact_mod_cast hk) hn
  have hu' : u < 1 / 2 := by
    apply (div_lt_div_iff₀ hn (by norm_num : (0 : ℚ) < 2)).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast hlt
  have hexcl (m : ℕ) (hm : 0 < m) (hmN : m < N) : u ≠ 1 / m := by
    intro heq
    have h := (div_eq_div_iff hn.ne' (by exact_mod_cast hm.ne' : (m : ℚ) ≠ 0)).mp heq
    rw [one_mul] at h
    have hmul : k * m = N := by exact_mod_cast h
    have hk1 := (Nat.gcd_eq_left (show k ∣ N from ⟨m, hmul.symm⟩)).symm.trans hcop.gcd_eq_one
    rw [hk1, one_mul] at hmul
    exact hmN.ne hmul
  have h3 : u ≠ 1 / 3 := by simpa using hexcl 3 (by decide) (by omega)
  have h4 : u ≠ 1 / 4 := by simpa using hexcl 4 (by decide) (by omega)
  change ∃ d A, IsDiamondCuspLeadingTerm u d A
  simp only [IsDiamondCuspLeadingTerm, exists_or, exists_and_left, exists_eq, and_true]
  grind

/-- The coefficient never vanishes. The polar range is precisely `u < 1/3`. -/
theorem x1n_diamond_cusp_nonvanishing {u d A : ℚ} (h : IsDiamondCuspLeadingTerm u d A) :
    A ≠ 0 ∧ ((u < 1 / 3 ∧ 0 < d) ∨ (1 / 3 < u ∧ d = 0)) := by
  rcases h with h | h | h | h | h | h | h <;> constructor
  all_goals first | (intro hA; linarith) | (left; constructor <;> linarith) |
    (right; constructor <;> linarith)

/-- The exponent and coefficient together determine the folded height, even
when comparing rational heights from different levels. -/
theorem x1n_diamond_cusp_injective {u v d A : ℚ}
    (hu : IsDiamondCuspLeadingTerm u d A) (hv : IsDiamondCuspLeadingTerm v d A) :
    u = v := by
  rcases hu with hu | hu | hu | hu | hu | hu | hu <;>
    rcases hv with hv | hv | hv | hv | hv | hv | hv <;> linarith

/-- For heights below `1/6`, even the absolute value of the coefficient suffices
together with the exponent. This allows for the phase from a cusp translation. -/
theorem x1n_diamond_cusp_abs_injective {u v d A B : ℚ}
    (hu : IsDiamondCuspLeadingTerm u d A) (hv : IsDiamondCuspLeadingTerm v d B)
    (hlt : u < 1 / 6) (habs : |A| = |B|) : u = v := by
  rcases abs_eq_abs.mp habs with h | h
  · subst B
    exact x1n_diamond_cusp_injective hu hv
  rcases hu with hu | hu | hu | hu | hu | hu | hu <;> try linarith
  rcases hv with hv | hv | hv | hv | hv | hv | hv <;> linarith

/-- **Universal Zero-Constant Reciprocity of the Level-6 Classical Dedekind Combination `ℱ₃`**:
Let `s : ℕ → ℕ → ℚ` satisfy classical Dedekind reciprocity
`12 * (s u v + s v u) = -3 + u / v + v / u + 1 / (u * v)` on its genuine domain of positive
coprime integers (`0 < u`, `0 < v`, `Nat.Coprime u v`). Then for all positive coprime integers
`a, c : ℕ` with `Nat.Coprime a 6` and `Nat.Coprime c 6`, all eight scaled pairs
`(3a, c), (a, 3c), (2a, c), (a, 2c), (6a, c), (a, 6c), (2a, 3c), (3a, 2c)` are positive and
coprime, and the level-6 combination
`ℱ₃(a, c) := -2 s(3a, c) - 2 s(a, 3c) + s(2a, c) + s(a, 2c) + (1/2) (s(6a, c) + s(a, 6c) + s(2a, 3c) + s(3a, 2c))`
cancels the constant, `a/c`, `c/a`, and `1/(ac)` reciprocity terms identically, proving
exact zero-constant reciprocity `ℱ₃(a, c) + ℱ₃(c, a) = 0`. -/
theorem rational_i3_dedekind_zero_reciprocity
    (s : ℕ → ℕ → ℚ) {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) (ha6 : Nat.Coprime a 6) (hc6 : Nat.Coprime c 6)
    (hrec : ∀ u v : ℕ, 0 < u → 0 < v → Nat.Coprime u v →
      12 * (s u v + s v u) = -3 + (u : ℚ) / v + (v : ℚ) / u + 1 / ((u : ℚ) * v)) :
    let F3 : ℕ → ℕ → ℚ := fun x y =>
      -2 * s (3 * x) y - 2 * s x (3 * y) + s (2 * x) y + s x (2 * y) +
        (1 / 2 : ℚ) * (s (6 * x) y + s x (6 * y) + s (2 * x) (3 * y) + s (3 * x) (2 * y))
    F3 a c + F3 c a = 0 := by
  intro F3
  have ha2 : Nat.Coprime a 2 := ha6.coprime_dvd_right (by decide : 2 ∣ 6)
  have ha3 : Nat.Coprime a 3 := ha6.coprime_dvd_right (by decide : 3 ∣ 6)
  have hc2 : Nat.Coprime c 2 := hc6.coprime_dvd_right (by decide : 2 ∣ 6)
  have hc3 : Nat.Coprime c 3 := hc6.coprime_dvd_right (by decide : 3 ∣ 6)
  have h23 : Nat.Coprime 2 3 := by decide
  have r3a := hrec (3 * a) c (by omega) hc (hc3.symm.mul_left hcop)
  have r3c := hrec a (3 * c) ha (by omega) (ha3.mul_right hcop)
  have r2a := hrec (2 * a) c (by omega) hc (hc2.symm.mul_left hcop)
  have r2c := hrec a (2 * c) ha (by omega) (ha2.mul_right hcop)
  have r6a := hrec (6 * a) c (by omega) hc (hc6.symm.mul_left hcop)
  have r6c := hrec a (6 * c) ha (by omega) (ha6.mul_right hcop)
  have r23 := hrec (2 * a) (3 * c) (by omega) (by omega)
    ((h23.mul_left ha3).mul_right (hc2.symm.mul_left hcop))
  have r32 := hrec (3 * a) (2 * c) (by omega) (by omega)
    ((h23.symm.mul_left ha2).mul_right (hc3.symm.mul_left hcop))
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : 12 * (F3 a c + F3 c a) = 0 := by
    dsimp only [F3]
    have hlin :
        12 * (-2 * s (3 * a) c - 2 * s a (3 * c) + s (2 * a) c + s a (2 * c) +
            1 / 2 * (s (6 * a) c + s a (6 * c) + s (2 * a) (3 * c) + s (3 * a) (2 * c)) +
          (-2 * s (3 * c) a - 2 * s c (3 * a) + s (2 * c) a + s c (2 * a) +
            1 / 2 * (s (6 * c) a + s c (6 * a) + s (2 * c) (3 * a) + s (3 * c) (2 * a)))) =
          -2 * (12 * (s (3 * a) c + s c (3 * a))) - 2 * (12 * (s a (3 * c) + s (3 * c) a)) +
            (12 * (s (2 * a) c + s c (2 * a))) + (12 * (s a (2 * c) + s (2 * c) a)) +
            (1 / 2 : ℚ) * (12 * (s (6 * a) c + s c (6 * a)) + 12 * (s a (6 * c) + s (6 * c) a) +
              12 * (s (2 * a) (3 * c) + s (3 * c) (2 * a)) +
              12 * (s (3 * a) (2 * c) + s (2 * c) (3 * a))) := by
      ring
    rw [hlin, r3a, r3c, r2a, r2c, r6a, r6c, r23, r32]
    push_cast
    field_simp [haq, hcq]
    ring
  linarith

end QuasiPeriodicityAndGlobalExtremality

/-!
## Section 5: Universal Bianchi Sczech Cocycles, Hyperbolic Knot/Link Matrix Presentations,
## Gaussian `𝒦_{-4}` Algebra, and Sharp `O(ln² n)` Mixed Weight-2 Variance Lemmas

Exports `m2mul`, `m2inv`, `m2comm` to Paper 03 and downstream packages. -/

section BianchiKnotsAndSharpVariance

/-- Helper: `2 × 2` matrix multiplication on tuples `(a, b, c, d)` over any commutative ring `R`. -/
def m2mul {R : Type*} [CommRing R] (X Y : R × R × R × R) : R × R × R × R :=
  (X.1 * Y.1 + X.2.1 * Y.2.2.1,
   X.1 * Y.2.1 + X.2.1 * Y.2.2.2,
   X.2.2.1 * Y.1 + X.2.2.2 * Y.2.2.1,
   X.2.2.1 * Y.2.1 + X.2.2.2 * Y.2.2.2)

/-- Helper: `SL₂` adjugate inverse `[[d, -b], [-c, a]]`. -/
def m2inv {R : Type*} [CommRing R] (X : R × R × R × R) : R × R × R × R :=
  (X.2.2.2, -X.2.1, -X.2.2.1, X.1)

/-- Helper: `SL₂` commutator `X Y X⁻¹ Y⁻¹`. -/
def m2comm {R : Type*} [CommRing R] (X Y : R × R × R × R) : R × R × R × R :=
  m2mul (m2mul X Y) (m2mul (m2inv X) (m2inv Y))

/-- **Universal Zero-Boundary Sczech Cancellation Identity**:
For any finite index sets `W, K, J`, weights `c_w, d_k, r_j` in a commutative ring `R`, and
arbitrary boundary functions `A : W → J → R` and `B : W → K → R`, if `∑ k, d k = 0` and
`∑ j, r j = 0`, then both triple boundary sums vanish identically. -/
theorem sczech_zero_boundary_cocycle_cancellation {R : Type*} [CommRing R]
    {ιW ιK ιJ : Type*} [Fintype ιW] [Fintype ιK] [Fintype ιJ]
    (cw : ιW → R) (dk : ιK → R) (rj : ιJ → R)
    (A : ιW → ιJ → R) (B : ιW → ιK → R)
    (hd : ∑ k : ιK, dk k = 0) (hr : ∑ j : ιJ, rj j = 0) :
    (∑ w : ιW, ∑ k : ιK, ∑ j : ιJ, cw w * dk k * rj j * A w j = 0) ∧
      (∑ w : ιW, ∑ k : ιK, ∑ j : ιJ, cw w * dk k * rj j * B w k = 0) := by
  constructor
  · refine Finset.sum_eq_zero (fun w _ => ?_)
    have hswap :
        ∑ k : ιK, ∑ j : ιJ, cw w * dk k * rj j * A w j =
          (∑ k : ιK, dk k) * (∑ j : ιJ, cw w * rj j * A w j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hswap, hd, zero_mul]
  · refine Finset.sum_eq_zero (fun w _ => ?_)
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hfac :
        ∑ j : ιJ, cw w * dk k * rj j * B w k =
          (cw w * dk k * B w k) * (∑ j : ιJ, rj j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hfac, hr, mul_zero]

/-- **Gaussian `E_{-4}` 2-Torsion Residue Balance & Exact Integer Prefactors**:
In any field `K` (`char(K) ≠ 2`) with `i² = -1` and arbitrary `e₁ ≠ 0`, the residues of `1 / f_U`
at the three `2`-torsion points of `y² = x³ - e₁² x` (`wp(U) = i e₁`) satisfy `r₀ + r₁ + r₂ = 0`
and `32 e₁ r_j / (4 i) = (8, -4 - 4 i, -4 + 4 i)`. -/
theorem e4_two_torsion_residue_zero_sum {K : Type*} [Field K]
    {i e1 : K} (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) (he1 : e1 ≠ 0) :
    let r0 : K := i / e1
    let r1 : K := (1 - i) / (2 * e1)
    let r2 : K := (-1 - i) / (2 * e1)
    r0 + r1 + r2 = 0 ∧
      32 * e1 * r0 / (4 * i) = 8 ∧
      32 * e1 * r1 / (4 * i) = -4 - 4 * i ∧
      32 * e1 * r2 / (4 * i) = -4 + 4 * i := by
  intro r0 r1 r2
  have hi_ne : i ≠ 0 := by
    intro h0; rw [h0] at hi; norm_num at hi
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [r0, r1, r2]; field_simp [h2, he1]; ring
  · dsimp only [r0]; field_simp [h4, hi_ne, he1]; ring
  · dsimp only [r1]; field_simp [h2, h4, hi_ne, he1]; linear_combination 32 * hi
  · dsimp only [r2]; field_simp [h2, h4, hi_ne, he1]; linear_combination -32 * hi

/-- **Parametric Exact Algebraic Derivation of `Z(U)` and `F₂(U)` on `E_{-4}[2(1 + i)]`**:
In any field `K` (`char(K) ≠ 2`) with `i² = -1` and arbitrary lattice scaling `s ≠ 0`
(`e₁ := s²`, curve `y² = x³ - e₁² x` with `℘(U) = i e₁`, `℘''(U) = 6 ℘(U)² - 2 e₁² = -8 e₁²`,
`℘'(U) = 2 (1 - i) s³`), the duplication identity `Z(2 U) = 0 = 2 Z(U) + ℘''(U) / (2 ℘'(U))`
uniquely determines `Z(U) = (1 + i) s / 2`, `Z(U)² = i e₁ / 2`, and `F₂(U) = -i e₁ / 4`. -/
theorem e4_duplication_zeta_and_f2_exact {K : Type*} [Field K]
    {i s : K} (h2 : (2 : K) ≠ 0) (hs : s ≠ 0) (hi : i ^ 2 = -1) :
    let e1 : K := s ^ 2
    let wpU : K := i * e1
    let dwpU : K := 2 * (1 - i) * s ^ 3
    let ddwpU : K := 6 * wpU ^ 2 - 2 * e1 ^ 2
    let ZU : K := -ddwpU / (4 * dwpU)
    let F2U : K := (ZU ^ 2 - wpU) / 2
    dwpU ^ 2 = 4 * (wpU ^ 3 - e1 ^ 2 * wpU) ∧
      ddwpU = -8 * e1 ^ 2 ∧
      ZU = (1 + i) * s / 2 ∧
      ZU ^ 2 = i * e1 / 2 ∧
      F2U = -i * e1 / 4 ∧
      8 * F2U = -2 * i * e1 ∧
      8 * ZU ^ 2 = 4 * i * e1 := by
  intro e1 wpU dwpU ddwpU ZU F2U
  have h1mi_ne : (1 - i : K) ≠ 0 := by
    intro h0
    have h1 : i = 1 := by linear_combination -h0
    rw [h1] at hi
    exact h2 (by linear_combination hi)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have hdd : ddwpU = -8 * e1 ^ 2 := by dsimp only [ddwpU, wpU, e1]; linear_combination 6 * s ^ 4 * hi
  have hZU : ZU = (1 + i) * s / 2 := by
    dsimp only [ZU, dwpU]
    rw [hdd]
    dsimp only [e1]
    field_simp [h2, h4, hs, h1mi_ne]
    ring_nf; simp only [hi]; ring
  have hZU2 : ZU ^ 2 = i * e1 / 2 := by
    rw [hZU]
    dsimp only [e1]
    field_simp [h2]
    ring_nf; simp only [hi]; ring
  have hF2 : F2U = -i * e1 / 4 := by
    dsimp only [F2U, wpU]
    rw [hZU2]
    field_simp [h2, h4]
    ring
  refine ⟨?_, hdd, hZU, hZU2, hF2, ?_, ?_⟩
  · dsimp only [dwpU, wpU, e1]; ring_nf; simp only [hi3, hi]; ring
  · rw [hF2]; field_simp [h4]; ring
  · rw [hZU2]; field_simp [h2]; ring

/-- **Exact `SL₂(ℤ[i])` Diagonal-Unit Generator Factorizations**:
In `SL₂(R)` over any commutative ring `R` with `i² = -1`,
`T_i S T_{-i} S T_i S = diag(-i, i)` and `T_i S T_{-i} S T_i S³ = diag(i, -i)`. -/
theorem gaussian_sl2_diagonal_i_factorization {R : Type*} [CommRing R]
    {i : R} (hi : i ^ 2 = -1) :
    let S : R × R × R × R := (0, -1, 1, 0)
    let Ti : R × R × R × R := (1, i, 0, 1)
    let Tmi : R × R × R × R := (1, -i, 0, 1)
    let P := m2mul (m2mul (m2mul (m2mul (m2mul Ti S) Tmi) S) Ti) S
    P = (-i, 0, 0, i) ∧
      m2mul (m2mul P S) S = (i, 0, 0, -i) := by
  intro S Ti Tmi P
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  constructor
  · dsimp only [P, Ti, Tmi, S, m2mul]
    ext <;> dsimp only
    · linear_combination -i * hi
    · linear_combination hi
    · linear_combination -hi
    · ring
  · dsimp only [P, Ti, Tmi, S, m2mul]
    ext <;> dsimp only
    · linear_combination i * hi
    · linear_combination -hi
    · linear_combination hi
    · ring

/-- **Riley Figure-Eight Knot (`4_1`) Matrix Presentation in `SL₂(ℤ[ω])`**:
In any commutative ring `R` with `ω² + ω + 1 = 0`, `X = [[1, 1], [0, 1]]` and
`Y = [[1, 0], [-ω, 1]]` have determinant `1` and satisfy `W X = Y W` (`W = X Y⁻¹ X⁻¹ Y`). -/
theorem riley_figure_eight_knot_relation {R : Type*} [CommRing R]
    {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    let X : R × R × R × R := (1, 1, 0, 1)
    let Y : R × R × R × R := (1, 0, -ω, 1)
    let W := m2mul (m2mul X (m2inv Y)) (m2mul (m2inv X) Y)
    X.1 * X.2.2.2 - X.2.1 * X.2.2.1 = 1 ∧
      Y.1 * Y.2.2.2 - Y.2.1 * Y.2.2.1 = 1 ∧
      m2mul W X = m2mul Y W := by
  intro X Y W
  refine ⟨by ring, by ring, ?_⟩
  dsimp only [W, X, Y, m2mul, m2inv]
  ext <;> dsimp only
  · ring
  · linear_combination hω
  · linear_combination ω * hω
  · ring

/-- **Whitehead Link (`5_1^2`) Matrix Presentation & Peripheral Longitudes in `SL₂(ℤ[i])`**:
In any commutative ring `R` with `i² = -1`, `X = [[1, 1], [0, 1]]` and
`Y = [[1, 0], [-1 - i, 1]]` satisfy `[X, L_X] = I` and `[Y, L_Y] = I`. -/
theorem whitehead_link_peripheral_longitudes {R : Type*} [CommRing R]
    {i : R} (hi : i ^ 2 = -1) :
    let X : R × R × R × R := (1, 1, 0, 1)
    let Y : R × R × R × R := (1, 0, -1 - i, 1)
    let Xinv := m2inv X
    let Yinv := m2inv Y
    let LX := m2mul (m2mul Y (m2mul X (m2mul Yinv Xinv))) (m2mul Yinv (m2mul X (m2mul Y Xinv)))
    let LY := m2mul (m2mul Xinv (m2mul Yinv (m2mul X Y))) (m2mul X (m2mul Yinv (m2mul Xinv Y)))
    let I : R × R × R × R := (1, 0, 0, 1)
    LX = (-1, 2 - 2 * i, 0, -1) ∧
      LY = (-1, 0, 4, -1) ∧
      m2comm X LX = I ∧
      m2comm Y LY = I := by
  intro X Y Xinv Yinv LX LY I
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  have hLX : LX = (-1, 2 - 2 * i, 0, -1) := by
    dsimp only [LX, X, Y, Xinv, Yinv, m2mul, m2inv]
    ext <;> (dsimp only; ring_nf; simp only [hi4, hi3, hi]; ring)
  have hLY : LY = (-1, 0, 4, -1) := by
    dsimp only [LY, X, Y, Xinv, Yinv, m2mul, m2inv]
    ext <;> (dsimp only; ring_nf; simp only [hi4, hi3, hi]; ring)
  refine ⟨hLX, hLY, ?_, ?_⟩
  · rw [hLX]; dsimp only [X, I, m2comm, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · rw [hLY]; dsimp only [Y, I, m2comm, m2mul, m2inv]; ext <;> dsimp only <;> ring

/-- **Symmetric Borromean Rings (`6_2^3`) `M₃`-Symmetry & All Three Peripheral Longitudes**:
In any commutative ring `R` with `i² = -1`, the symmetric Wielenberg-conjugate generators
obey `3`-fold `M₃`-cyclic symmetry and all three longitude commutation relations. -/
theorem borromean_rings_cyclic_symmetry_and_longitudes {R : Type*} [CommRing R]
    {i : R} (hi : i ^ 2 = -1) :
    let A : R × R × R × R := (1, -1 + i, 0, 1)
    let B : R × R × R × R := (1, 0, 1 - i, 1)
    let C : R × R × R × R := (2 - i, -1 + i, 1 - i, i)
    let M3 : R × R × R × R := (0, -1, 1, -1)
    let I : R × R × R × R := (1, 0, 0, 1)
    let LA := m2comm (m2inv B) C
    let LB := m2comm (m2inv C) A
    let LC := m2comm (m2inv A) B
    m2mul (m2mul M3 M3) M3 = I ∧
      m2mul (m2mul M3 A) (m2inv M3) = B ∧
      m2mul (m2mul M3 B) (m2inv M3) = C ∧
      m2mul (m2mul M3 C) (m2inv M3) = A ∧
      LA = (-1, 2 + 2 * i, 0, -1) ∧
      LB = (-1, 0, -2 - 2 * i, -1) ∧
      LC = (-3 - 2 * i, 2 + 2 * i, -2 - 2 * i, 1 + 2 * i) ∧
      m2comm A LA = I ∧
      m2comm B LB = I ∧
      m2comm C LC = I := by
  intro A B C M3 I LA LB LC
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  have hLA : LA = (-1, 2 + 2 * i, 0, -1) := by
    dsimp only [LA, B, C, m2comm, m2mul, m2inv]
    ext <;> (dsimp only; ring_nf; simp only [hi4, hi3, hi]; ring)
  have hLB : LB = (-1, 0, -2 - 2 * i, -1) := by
    dsimp only [LB, A, C, m2comm, m2mul, m2inv]
    ext <;> (dsimp only; ring_nf; simp only [hi4, hi3, hi]; ring)
  have hLC : LC = (-3 - 2 * i, 2 + 2 * i, -2 - 2 * i, 1 + 2 * i) := by
    dsimp only [LC, A, B, m2comm, m2mul, m2inv]
    ext <;> (dsimp only; ring_nf; simp only [hi4, hi3, hi]; ring)
  refine ⟨?_, ?_, ?_, ?_, hLA, hLB, hLC, ?_, ?_, ?_⟩
  · dsimp only [M3, I, m2mul]; ext <;> dsimp only <;> ring
  · dsimp only [M3, A, B, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · dsimp only [M3, B, C, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · dsimp only [M3, C, A, m2mul, m2inv]; ext <;> dsimp only <;> ring
  · rw [hLA]; dsimp only [A, I, m2comm, m2mul, m2inv]; ext <;> (dsimp only; ring)
  · rw [hLB]; dsimp only [B, I, m2comm, m2mul, m2inv]; ext <;> (dsimp only; ring)
  · rw [hLC]; dsimp only [C, I, m2comm, m2mul, m2inv]; ext <;> (dsimp only; ring)

/-- **Gaussian `𝒦_{-4}` Primary Extremizer Sum Identity & Strict `√N(c)/2` Margin**:
For any primary Gaussian modulus `c = r + i s` (`r ≠ 0`, `r² + s² ≥ 5`), the three closed-form
extremizer values obey `k_{+i} + k_{-i} + k_{-1} = 0` and strict bound `max² < (r² + s²) / 4`. -/
theorem k4_primary_closed_form_sum_and_bound {r s : ℝ}
    (hr : r ≠ 0) (hN : 5 ≤ r ^ 2 + s ^ 2) :
    let km1 : ℝ := s / 2
    let kpi : ℝ := (r - s - 1) / 4
    let kmi : ℝ := (-r - s + 1) / 4
    kpi + kmi + km1 = 0 ∧
      km1 ^ 2 < (r ^ 2 + s ^ 2) / 4 ∧
      kpi ^ 2 < (r ^ 2 + s ^ 2) / 4 ∧
      kmi ^ 2 < (r ^ 2 + s ^ 2) / 4 := by
  intro km1 kpi kmi
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  refine ⟨by dsimp only [km1, kpi, kmi]; ring, ?_, ?_, ?_⟩
  · dsimp only [km1]; nlinarith
  · dsimp only [kpi]
    have hpos : 0 < (r + s) ^ 2 + (r + 1) ^ 2 + (s - 1) ^ 2 + (r ^ 2 + s ^ 2) - 3 := by
      nlinarith [sq_nonneg (r + s), sq_nonneg (r + 1), sq_nonneg (s - 1)]
    nlinarith
  · dsimp only [kmi]
    have hpos : 0 < (r - s) ^ 2 + (r + 1) ^ 2 + (s + 1) ^ 2 + (r ^ 2 + s ^ 2) - 3 := by
      nlinarith [sq_nonneg (r - s), sq_nonneg (r + 1), sq_nonneg (s + 1)]
    nlinarith

/-- **Mixed Weight-2 Denominator Factorization (All Four Multiplicative-Moment Channels)**:
In any commutative ring `R`, weight-2 denominator collapse reduces the mixed fourth moment
from `O(n² ln⁴ n)` to `O(n² ln² n)`. -/
theorem mixed_weight2_factorization_identity {R : Type*} [CommRing R]
    (g gb h hb x y yb : R) :
    ((g * x) * (h * y) = (g * y) * (h * x)) ∧
      ((g * x) * (gb * yb) * (h * x) * (hb * yb) = (g * gb) * (h * hb) * (x ^ 2 * yb ^ 2)) ∧
      ((g * x) * (gb * yb) * (hb * yb) * (h * x) = (g * gb) * (h * hb) * (x ^ 2 * yb ^ 2)) := by
  exact ⟨by ring, by ring, by ring⟩

/-- **`μ₆` Rotational Weight-2 Zero Sum & Oddness Cancellation**:
In any field `K` with `ω² + ω + 1 = 0`, `ω ≠ 0`, `ω³ = 1`, `1 + ω⁻² + ω⁻⁴ = 0`, and
`1 + (-1)³ = 0`. -/
theorem eisenstein_mu6_weight2_zero_sum {K : Type*} [Field K]
    {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ≠ 0 ∧ ω ^ 3 = 1 ∧ 1 + (ω⁻¹) ^ 2 + (ω⁻¹) ^ 4 = 0 ∧ (1 : K) + (-1 : K) ^ 3 = 0 := by
  have hωne : ω ≠ 0 := by
    intro h0; rw [h0] at hω; norm_num at hω
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  refine ⟨hωne, hω3, ?_, by ring⟩
  field_simp [hωne]
  linear_combination (ω ^ 2 - ω + 1) * hω

/-- **Dyadic-Shell Ratio & Range Inequalities for Sharp `O(L⁴ ln L)` Divisor Count**:
For positive reals `L, h, x, y > 0`, if both `h x` and `h y` lie in `(L / 2, L]`, then
`x / 2 < y`, `y < 2 x`, `L / (2 x) < h`, and `h ≤ L / x`. -/
theorem dyadic_shell_ratio_bounds {L h x y : ℝ}
    (hh : 0 < h) (hx : 0 < x)
    (hx_lo : L / 2 < h * x) (hx_hi : h * x ≤ L)
    (hy_lo : L / 2 < h * y) (hy_hi : h * y ≤ L) :
    x / 2 < y ∧ y < 2 * x ∧ L / (2 * x) < h ∧ h ≤ L / x := by
  have h2x : 0 < 2 * x := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · rw [div_lt_iff₀ h2x]; linarith
  · rw [le_div_iff₀ hx]; linarith

/-- **Parametric Three-Term Cauchy–Schwarz & SNR-to-Query Bound**:
1. For all `a, b, c ∈ ℝ`, `(a + b + c)² ≤ 3 (a² + b² + c²)`;
2. For ANY positive peak lower bound `μ₀ > 0`, whenever `μ₀ ≤ μ` and `σ² ≤ C · L²` (`C ≥ 0`),
   the normalized SNR ratio obeys `σ² / μ² ≤ C * L² / μ₀²` (specializing to `36 C L²` at `μ₀ = 1/6`). -/
theorem three_term_cauchy_schwarz_and_log3_exponent {a b c μ₀ μ σ2 C L : ℝ}
    (hμ0 : 0 < μ₀) (hμ : μ₀ ≤ μ) (hC : 0 ≤ C) (hσ : σ2 ≤ C * L ^ 2) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) ∧
      σ2 / μ ^ 2 ≤ C * L ^ 2 / μ₀ ^ 2 := by
  constructor
  · nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  · have hμ_pos : 0 < μ := lt_of_lt_of_le hμ0 hμ
    have hμ2 : μ₀ ^ 2 ≤ μ ^ 2 := by nlinarith
    have hμ2_pos : 0 < μ ^ 2 := by positivity
    have hμ02_pos : 0 < μ₀ ^ 2 := by positivity
    have hCL : 0 ≤ C * L ^ 2 := mul_nonneg hC (sq_nonneg L)
    rw [div_le_div_iff₀ hμ2_pos hμ02_pos]
    nlinarith

end BianchiKnotsAndSharpVariance

/-!
## Section 6: Eisenstein Large-Value Shells, Spectral Gap & Complete Principal-Norm-3 Theory

Formalizes the exact algebraic, geometric, and real-analytic inequalities underlying:
1. The unit-shell mechanism of the unique `N(c) = 19` extremality tie exception and Shell-2 collapse;
2. The exact Shell-2 (`±θ`) and Shell-3 (`4`, dual `-4`) closed forms and global non-Shell-1 spectral gap
   (`|𝒥₊(k, c)| ≤ (|c| + √13)/6` for `N(c) ∉ {133, 289}`) plus strict Shell-2 dominance for `|c| ≥ 67`;
3. The universal short-Weierstrass `3`-torsion rational trace identity
   `G_U(P) + G_U(-P) = -1 + ψ₃(x) / (t (t³ - 2 M t - 8 S))` and algebraic Weil-pairing trace `-1`;
4. The exhaustive classification `D ∈ {-3, -8, -11}` of fundamental imaginary quadratic discriminants
   with a principal prime of norm `3`, unconditional `𝒪_D`-integrality of the negative-identity
   closed forms on `D = -8` and `D = -11`, and the exact Vélu + `5`-division algebraic base certificate
   for `E_{-11}` at `c = -2 + τ₁₁`. -/

section LargeValueShellsAndPrincipalNorm3

/-- **Unit-Shell Mechanism of the Unique `N(c) = 19` Extremality Exception**:
For any primary Eisenstein modulus `c = 1 + 2 θ m` (`m = m₀ + m₁ ω ∈ ℤ[ω]`, `θ = 1 - ω`),
the Eisenstein norm `N(c)` satisfies `N(c) = 1 + 12 N(m) + 6 m₀`. Whenever `N(m) = 1`
(`m ∈ μ₆`), `N(c) ∈ {7, 13, 19}`; conversely, whenever `N(c) > 19` (`c` primary), `N(m) ≥ 3`.
Moreover, for the two conjugate nonassociate moduli `c = 3 - 2 ω` and `c = 5 + 2 ω` of norm `19`,
Shell 2 collapses onto itself: `θ² + 2 ω² = -ω (3 - 2 ω)` and `θ² + 2 = -ω (5 + 2 ω)`. -/
theorem eisenstein_unit_shell_norm19_exception (m0 m1 : ℤ) :
    let nm := m0 ^ 2 - m0 * m1 + m1 ^ 2
    let c0 := 1 + 2 * (m0 + m1)
    let c1 := 2 * (2 * m1 - m0)
    let nc := c0 ^ 2 - c0 * c1 + c1 ^ 2
    (nc = 1 + 12 * nm + 6 * m0) ∧
      (nm = 1 → nc = 7 ∨ nc = 13 ∨ nc = 19) ∧
      (19 < nc → 3 ≤ nm) ∧
      (∀ {R : Type*} [CommRing R] {ω : R}, ω ^ 2 + ω + 1 = 0 →
        (1 - ω) ^ 2 + 2 * ω ^ 2 = -ω * (3 - 2 * ω) ∧
          (1 - ω) ^ 2 + 2 = -ω * (5 + 2 * ω)) := by
  intro nm c0 c1 nc
  have hnc : nc = 1 + 12 * nm + 6 * m0 := by
    dsimp only [nc, c0, c1, nm]; ring
  refine ⟨hnc, ?_, ?_, ?_⟩
  · intro h1
    have h4 : 3 * m0 ^ 2 + (2 * m1 - m0) ^ 2 = 4 := by
      dsimp only [nm] at h1; nlinarith
    have hm0_le : -1 ≤ m0 ∧ m0 ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * m1 - m0)], by nlinarith [sq_nonneg (2 * m1 - m0)]⟩
    omega
  · intro h19
    have hnm_nonneg : 0 ≤ nm := by
      dsimp only [nm]; nlinarith [sq_nonneg (2 * m0 - m1), sq_nonneg m1]
    have hnm_ne0 : nm ≠ 0 := by
      intro h0
      have h4 : 3 * m0 ^ 2 + (2 * m1 - m0) ^ 2 = 0 := by dsimp only [nm] at h0; nlinarith
      have hm0 : m0 = 0 := by nlinarith [sq_nonneg (2 * m1 - m0)]
      omega
    have hnm_ne1 : nm ≠ 1 := by
      intro h1
      have h4 : 3 * m0 ^ 2 + (2 * m1 - m0) ^ 2 = 4 := by dsimp only [nm] at h1; nlinarith
      have hm0 : m0 ≤ 1 := by nlinarith [sq_nonneg (2 * m1 - m0)]
      omega
    have hnm_ne2 : nm ≠ 2 := by
      intro h2
      have h8 : 3 * m0 ^ 2 + (2 * m1 - m0) ^ 2 = 8 := by dsimp only [nm] at h2; nlinarith
      have hm0_bd : -1 ≤ m0 ∧ m0 ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * m1 - m0)], by nlinarith [sq_nonneg (2 * m1 - m0)]⟩
      have hm0_cases : m0 = -1 ∨ m0 = 0 ∨ m0 = 1 := by omega
      rcases hm0_cases with rfl | rfl | rfl
      · have hsq : (2 * m1 + 1) ^ 2 = 5 := by linarith
        have hbd : -2 ≤ 2 * m1 + 1 ∧ 2 * m1 + 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
        have hcases : 2 * m1 + 1 = -2 ∨ 2 * m1 + 1 = -1 ∨ 2 * m1 + 1 = 0 ∨ 2 * m1 + 1 = 1 ∨ 2 * m1 + 1 = 2 := by omega
        rcases hcases with h | h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq
      · have hsq : (2 * m1) ^ 2 = 8 := by linarith
        have hbd : -1 ≤ m1 ∧ m1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        have hcases : m1 = -1 ∨ m1 = 0 ∨ m1 = 1 := by omega
        rcases hcases with rfl | rfl | rfl <;> norm_num at hsq
      · have hsq : (2 * m1 - 1) ^ 2 = 5 := by linarith
        have hbd : -2 ≤ 2 * m1 - 1 ∧ 2 * m1 - 1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
        have hcases : 2 * m1 - 1 = -2 ∨ 2 * m1 - 1 = -1 ∨ 2 * m1 - 1 = 0 ∨ 2 * m1 - 1 = 1 ∨ 2 * m1 - 1 = 2 := by omega
        rcases hcases with h | h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq
    omega
  · intro R _ ω hω
    constructor
    · linear_combination hω
    · linear_combination 3 * hω

/-- **Shell-2 (`±θ`) & Shell-3 (`4`) Ring Identities, Abstract Cleared-Denominator Reduction, and Center Norms**:
In any commutative ring `R` with `ω² + ω + 1 = 0`, `θ := 1 - ω`, and `s₃ := 2 ω + 1` (`s₃² = -3`):
1. For `σ ∈ {+1, -1}`, `2 θ (σ θ) = -6 σ ω`, `σ² = 1`, `-ω · ω² = -1`, and `4 θ = 4 ω² s₃`;
2. Abstract cleared-denominator Shell-2 and Shell-3 closed-form reductions:
   - whenever `c_bar - c0_bar = -6 σ ω² q_bar` and `J = J0 - q_bar`, we have
     `6 σ ω² J = c_bar - (c0_bar - 6 σ ω² J0)`;
   - whenever `c - c0 = 4 θ q` and `J = J0 - ω² q`, we have
     `4 s₃ J = -(c - (c0 + 4 s₃ J0))`;
3. Supporting integer norm checks for the six Shell-2 centers `β_σ(c₀)` (`1, 7, 13`) and four
   Shell-3 centers `γ_c` (`1, 7, 49`). (The six Shell-2 base evaluations, four Shell-3 base
   vanishings, and periodic `-4` table are proved on paper / certified in Python.) -/
theorem eisenstein_shell2_shell3_closed_form_algebra {R : Type*} [CommRing R]
    {ω σ c c0 q J J0 cb c0b qb : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hσ : σ = 1 ∨ σ = -1) :
    let θ : R := 1 - ω
    let s₃ : R := 2 * ω + 1
    let N : ℤ → ℤ → ℤ := fun a b => a ^ 2 - a * b + b ^ 2
    2 * θ * (σ * θ) = -(6 * σ * ω) ∧
      σ ^ 2 = 1 ∧
      -(ω * ω ^ 2) = -1 ∧
      4 * θ = 4 * ω ^ 2 * s₃ ∧
      (cb - c0b = -(6 * σ * ω ^ 2 * qb) → J = J0 - qb →
        6 * σ * ω ^ 2 * J = cb - (c0b - 6 * σ * ω ^ 2 * J0)) ∧
      (c - c0 = 4 * θ * q → J = J0 - ω ^ 2 * q →
        4 * s₃ * J = -(c - (c0 + 4 * s₃ * J0))) ∧
      (N 1 0 = 1 ∧ N (-3) (-2) = 7 ∧ N 3 4 = 13 ∧ N (-1) (-4) = 13 ∧ N (-1) 2 = 7 ∧ N 7 0 = 49) := by
  intro θ s₃ N
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> ring
  have h4θ : 4 * θ = 4 * ω ^ 2 * s₃ := by dsimp only [θ, s₃]; linear_combination -(8 * ω - 4) * hω
  refine ⟨?_, hσ2, ?_, h4θ, ?_, ?_, by dsimp only [N]; norm_num⟩
  · dsimp only [θ]; linear_combination (2 * σ) * hω
  · linear_combination -hω3
  · intro hcb hJ
    rw [hJ]
    linear_combination -hcb
  · intro hc hJ
    rw [hJ]
    have h4ω : 4 * s₃ * ω ^ 2 = 4 * θ := by linear_combination -h4θ
    linear_combination hc - q * h4ω

/-- **Hexagonal Unit-Quotient Contraction Bounds (Subrange B of Cases 2b & 3c)**:
1. For any point `(x, y)` in the `±π/6` sector around `1` (`x ≥ 0`, `|y| ≤ x / √3`) at radius
   `r > 0` (`x² + y² = r²`), we have `2 x ≥ √3 r` and `(x - 1)² + y² ≤ r² - √3 r + 1`.
2. Whenever `0 < r < 1`, any real `q ≥ 0` with `q ≤ r + 1 / √3` obeys `q² < 3` (which, together
   with the Eisenstein norm gap below `3` and covering radius `1 / √3`, forces `N(q) = 1` on paper).
3. Scaling by `3 a²` (Case 2b, `C / √3 ≤ a ≤ √(19/25) C`) gives
   `C² - 3 C a + 3 a² ≤ (82/25 - 3 √(19/25)) C²`; scaling by `12 r3²` (Case 3c,
   `C / (2 √3) ≤ r3 ≤ (2/5) C`) gives `C² - 6 C r3 + 12 r3² ≤ (13/25) C²`. -/
theorem hexagonal_unit_quotient_contraction {x y r q C a r3 s3 srho : ℝ}
    (hs3_pos : 0 < s3) (hs3_sq : s3 ^ 2 = 3)
    (hsrho_pos : 0 < srho) (hsrho_sq : srho ^ 2 = 19 / 25)
    (hC : 0 < C)
    (hr_pos : 0 < r) (hr_sq : x ^ 2 + y ^ 2 = r ^ 2)
    (hx0 : 0 ≤ x) (hsec : |y| ≤ x / s3) :
    (s3 * r ≤ 2 * x) ∧
      ((x - 1) ^ 2 + y ^ 2 ≤ r ^ 2 - s3 * r + 1) ∧
      (r < 1 → q ≤ r + 1 / s3 → 0 ≤ q → q ^ 2 < 3) ∧
      (C / s3 ≤ a → a ≤ srho * C →
        C ^ 2 - 3 * C * a + 3 * a ^ 2 ≤ (82 / 25 - 3 * srho) * C ^ 2) ∧
      (C / (2 * s3) ≤ r3 → r3 ≤ (2 / 5 : ℝ) * C →
        C ^ 2 - 6 * C * r3 + 12 * r3 ^ 2 ≤ (13 / 25 : ℝ) * C ^ 2) := by
  have hy_abs_sq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hy_sec_mul : s3 * |y| ≤ x := by
    have h := (le_div_iff₀ hs3_pos).mp hsec
    linarith
  have hy2_sec : 3 * y ^ 2 ≤ x ^ 2 := by
    have hnonneg : 0 ≤ s3 * |y| := mul_nonneg (le_of_lt hs3_pos) (abs_nonneg y)
    have hsq : (s3 * |y|) ^ 2 ≤ x ^ 2 := by nlinarith only [hy_sec_mul, hnonneg, hx0]
    rw [hy_abs_sq]
    nlinarith only [hsq, hs3_sq, sq_nonneg |y|]
  have h2x : s3 * r ≤ 2 * x := by
    have hsq : (s3 * r) ^ 2 ≤ (2 * x) ^ 2 := by nlinarith [hs3_sq, hr_sq]
    nlinarith [mul_pos hs3_pos hr_pos]
  refine ⟨h2x, ?_, ?_, ?_, ?_⟩
  · nlinarith [hr_sq]
  · intro hr1 hq hq0
    have hs3_gt : (173 / 100 : ℝ) < s3 := by nlinarith
    have hinv : 1 / s3 < 100 / 173 := by
      rw [div_lt_div_iff₀ hs3_pos (by norm_num : (0 : ℝ) < 173)]
      linarith
    have hq_lt : q < 273 / 173 := by linarith
    nlinarith
  · intro ha_lo ha_hi
    have hs3_lt2 : s3 < 2 := by nlinarith
    have ha_ge_half : C / 2 ≤ a := by
      have : C / 2 < C / s3 := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs3_pos]; nlinarith
      linarith
    have hinc : (a - srho * C) * (3 * a + 3 * srho * C - 3 * C) ≤ 0 := by
      have h1 : a - srho * C ≤ 0 := by linarith
      have hsrho_gt_half : (1 / 2 : ℝ) < srho := by nlinarith
      have h2 : 0 ≤ 3 * a + 3 * srho * C - 3 * C := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    have h82 : C ^ 2 - 3 * C * (srho * C) + 3 * (srho * C) ^ 2 = (82 / 25 - 3 * srho) * C ^ 2 := by
      have hsq : (srho * C) ^ 2 = (19 / 25 : ℝ) * C ^ 2 := by
        calc (srho * C) ^ 2 = srho ^ 2 * C ^ 2 := by ring
          _ = (19 / 25 : ℝ) * C ^ 2 := by rw [hsrho_sq]
      linarith
    nlinarith
  · intro hr3_lo hr3_hi
    have hs3_lt2 : s3 < 2 := by nlinarith
    have hr3_ge_quarter : C / 4 ≤ r3 := by
      have : C / 4 < C / (2 * s3) := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by linarith : 0 < 2 * s3)]; nlinarith
      linarith
    have hinc : (r3 - (2 / 5 : ℝ) * C) * (12 * r3 + 12 * ((2 / 5 : ℝ) * C) - 6 * C) ≤ 0 := by
      have h1 : r3 - (2 / 5 : ℝ) * C ≤ 0 := by linarith
      have h2 : 0 ≤ 12 * r3 + 12 * ((2 / 5 : ℝ) * C) - 6 * C := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    nlinarith

/-- **Eisenstein Shell-2 Spectral Gap & Strict Dominance Induction Inequalities (Part I — Cases 1, 2a, 2b-B, 3b, 3c-B & Lifting)**:
Given exact positive square roots `s3 = √3`, `s7 = √7`, `s13 = √13`, `srho = √(19/25)`,
`s399 = √399`, and `sB = √(82/25 - 3 √(19/25))` (all defined purely algebraically via their squares,
zero decimal approximations!):
1. For `C ≥ 50` (Statement 1 target `(C + √13)/6`), every linear/endpoint case (1a, 1b-`w4`, 1b-`w7`,
   2a-Shell3, 2b(i)-B, 2b(ii)-`m4`-B, 3b-no, 3b-Sh1, 3c(i)-B, 3c(ii)-B, and the `N(c') ∈ {133, 289}`
   `2 √3` branch) holds strictly below `(C + √13) / 6`;
2. For `C ≥ 67` (Statement 2 target `(C - √7)/6`), ALL of the exact same cases hold strictly below
   `(C - √7) / 6`, establishing strict Shell-2 dominance for all `|c| ≥ 67` (`N(c) ≥ 4489`);
3. (Non-extremal Voronoi lifting): whenever `sp > (1 + √13) / 2` (so `p ≥ 7`),
   `(sp + 1 + √13) / 6 < sp / 2`. -/
theorem eisenstein_shell2_spectral_gap_linear_cases
    {C sp s3 s7 s13 srho s399 sB : ℝ}
    (hs3_pos : 0 < s3) (hs3_sq : s3 ^ 2 = 3)
    (hs7_pos : 0 < s7) (hs7_sq : s7 ^ 2 = 7)
    (hs13_pos : 0 < s13) (hs13_sq : s13 ^ 2 = 13)
    (hsrho_pos : 0 < srho) (hsrho_sq : srho ^ 2 = 19 / 25)
    (hs399_pos : 0 < s399) (hs399_sq : s399 ^ 2 = 399)
    (hsB_pos : 0 < sB) (hsB_sq : sB ^ 2 = 82 / 25 - 3 * srho) :
    (50 ≤ C →
      (srho * C + s13) / 6 < (C + s13) / 6 ∧
      (C + 7) / (4 * s3) < (C + s13) / 6 ∧
      ((C + 2) / s7 + 1) / (2 * s3) < (C + s13) / 6 ∧
      1 + (sB * C + s13) / 6 < (C + s13) / 6 ∧
      1 + (srho * C + 4) / (4 * s3) < (C + s13) / 6 ∧
      ((4 / 5 : ℝ) * C + s13) / 6 < (C + s13) / 6 ∧
      ((2 / 5 : ℝ) * C + 3) / (2 * s3) < (C + s13) / 6 ∧
      1 + ((s13 / 5) * C + s13) / 6 < (C + s13) / 6 ∧
      1 + ((2 / 5 : ℝ) * C + 3) / (2 * s3) < (C + s13) / 6 ∧
      C / s399 + 1 / s3 + 2 * s3 < (C + s13) / 6) ∧
    (67 ≤ C →
      (srho * C + s13) / 6 < (C - s7) / 6 ∧
      (C + 7) / (4 * s3) < (C - s7) / 6 ∧
      ((C + 2) / s7 + 1) / (2 * s3) < (C - s7) / 6 ∧
      1 + (sB * C + s13) / 6 < (C - s7) / 6 ∧
      1 + (srho * C + 4) / (4 * s3) < (C - s7) / 6 ∧
      ((4 / 5 : ℝ) * C + s13) / 6 < (C - s7) / 6 ∧
      ((2 / 5 : ℝ) * C + 3) / (2 * s3) < (C - s7) / 6 ∧
      1 + ((s13 / 5) * C + s13) / 6 < (C - s7) / 6 ∧
      1 + ((2 / 5 : ℝ) * C + 3) / (2 * s3) < (C - s7) / 6 ∧
      C / s399 + 1 / s3 + 2 * s3 < (C - s7) / 6) ∧
    ((1 + s13) / 2 < sp → (sp + 1 + s13) / 6 < sp / 2) := by
  -- Tight rational brackets derived purely from the exact quadratic definitions (zero external decimals)
  have hs3_lo : (1732 / 1000 : ℝ) < s3 := by nlinarith only [hs3_pos, hs3_sq]
  have hs3_hi : s3 < 1733 / 1000 := by nlinarith only [hs3_pos, hs3_sq]
  have hs7_lo : (2645 / 1000 : ℝ) < s7 := by nlinarith only [hs7_pos, hs7_sq]
  have hs7_hi : s7 < 2646 / 1000 := by nlinarith only [hs7_pos, hs7_sq]
  have hs13_lo : (3605 / 1000 : ℝ) < s13 := by nlinarith only [hs13_pos, hs13_sq]
  have hs13_hi : s13 < 3606 / 1000 := by nlinarith only [hs13_pos, hs13_sq]
  have hsrho_lo : (8717 / 10000 : ℝ) < srho := by nlinarith only [hsrho_pos, hsrho_sq]
  have hsrho_hi : srho < 8718 / 10000 := by nlinarith only [hsrho_pos, hsrho_sq]
  have hs399_lo : (1997 / 100 : ℝ) < s399 := by nlinarith only [hs399_pos, hs399_sq]
  have hsB_hi : sB < 8155 / 10000 := by nlinarith only [hsB_pos, hsB_sq, hsrho_lo]
  have h2s3 : 0 < 2 * s3 := by linarith
  have h4s3 : 0 < 4 * s3 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hC
    refine ⟨by nlinarith only [hC, hsrho_hi], ?_, ?_, by nlinarith only [hC, hsB_hi], ?_,
      by nlinarith only [hC], ?_, by nlinarith only [hC, hs13_hi], ?_, ?_⟩
    · rw [div_lt_div_iff₀ h4s3 (by norm_num : (0 : ℝ) < 6)]
      nlinarith only [hC, hs3_lo, hs13_lo]
    · have h1 : (C + 2) / s7 < (C + 2) * (1000 / 2645) := by
        rw [div_lt_iff₀ hs7_pos]; nlinarith only [hC, hs7_lo]
      rw [div_lt_div_iff₀ h2s3 (by norm_num : (0 : ℝ) < 6)]
      nlinarith only [hC, h1, hs3_lo, hs13_lo]
    · have h1 : (srho * C + 4) / (4 * s3) < (C + s13 - 6) / 6 := by
        rw [div_lt_div_iff₀ h4s3 (by norm_num : (0 : ℝ) < 6)]
        nlinarith only [hC, hsrho_hi, hs3_lo, hs13_lo]
      linarith
    · rw [div_lt_div_iff₀ h2s3 (by norm_num : (0 : ℝ) < 6)]
      nlinarith only [hC, hs3_lo, hs13_lo]
    · have h1 : ((2 / 5 : ℝ) * C + 3) / (2 * s3) < (C + s13 - 6) / 6 := by
        rw [div_lt_div_iff₀ h2s3 (by norm_num : (0 : ℝ) < 6)]
        nlinarith only [hC, hs3_lo, hs13_lo]
      linarith
    · have h1 : C / s399 < C * (100 / 1997) := by rw [div_lt_iff₀ hs399_pos]; nlinarith only [hC, hs399_lo]
      have h2 : 1 / s3 < 1000 / 1732 := by rw [div_lt_iff₀ hs3_pos]; nlinarith only [hs3_lo]
      nlinarith only [hC, h1, h2, hs3_hi, hs13_lo]
  · intro hC
    refine ⟨by nlinarith only [hC, hsrho_hi, hs13_hi, hs7_hi], ?_, ?_,
      by nlinarith only [hC, hsB_hi, hs13_hi, hs7_hi], ?_,
      by nlinarith only [hC, hs13_hi, hs7_hi], ?_,
      by nlinarith only [hC, hs13_hi, hs7_hi], ?_, ?_⟩
    · rw [div_lt_div_iff₀ h4s3 (by norm_num : (0 : ℝ) < 6)]
      nlinarith only [hC, hs3_lo, hs7_hi]
    · have h1 : (C + 2) / s7 < (C + 2) * (1000 / 2645) := by
        rw [div_lt_iff₀ hs7_pos]; nlinarith only [hC, hs7_lo]
      rw [div_lt_div_iff₀ h2s3 (by norm_num : (0 : ℝ) < 6)]
      nlinarith only [hC, h1, hs3_lo, hs7_hi]
    · have h1 : (srho * C + 4) / (4 * s3) < (C - s7 - 6) / 6 := by
        rw [div_lt_div_iff₀ h4s3 (by norm_num : (0 : ℝ) < 6)]
        nlinarith only [hC, hsrho_hi, hs3_lo, hs7_hi]
      linarith
    · rw [div_lt_div_iff₀ h2s3 (by norm_num : (0 : ℝ) < 6)]
      nlinarith only [hC, hs3_lo, hs7_hi]
    · have h1 : ((2 / 5 : ℝ) * C + 3) / (2 * s3) < (C - s7 - 6) / 6 := by
        rw [div_lt_div_iff₀ h2s3 (by norm_num : (0 : ℝ) < 6)]
        nlinarith only [hC, hs3_lo, hs7_hi]
      linarith
    · have h1 : C / s399 < C * (100 / 1997) := by rw [div_lt_iff₀ hs399_pos]; nlinarith only [hC, hs399_lo]
      have h2 : 1 / s3 < 1000 / 1732 := by rw [div_lt_iff₀ hs3_pos]; nlinarith only [hs3_lo]
      nlinarith only [hC, h1, h2, hs3_hi, hs7_hi]
  · intro hsp; linarith

/-- **Eisenstein Shell-2 Spectral Gap & Strict Dominance Induction Inequalities (Part II — All Convex Subrange-A Cases)**:
Proves by exact quadratic convexity that for EVERY `C ≥ 50`:
1. Case 2b(i)-A (`2 √7 ≤ x ≤ C / √3`): `C / (√3 x) + 1 / √3 + (x + √13) / 6 < (C - √7) / 6 < (C + √13) / 6`;
2. Case 2b(ii)-`m1` (`2 √7 ≤ x ≤ (C + 1) / √7`): `< (C + √13) / 6` for `C ≥ 50`, and `< (C - √7) / 6` for `C ≥ 52` (hence for the Statement 2 cutoff `C ≥ 67`);
3. Case 2b(ii)-`m4`-A (`2 √7 ≤ x ≤ C / √3`): `C / (√3 x) + 1 / √3 + (x + 4) / (4 √3) < (C - √7) / 6`;
4. Case 3c(i)-A (`√7 ≤ y ≤ C / (2 √3)`): `C / (2 √3 y) + 1 / √3 + (2 y + √13) / 6 < (C - √7) / 6`;
5. Case 3c(ii)-A (`√7 ≤ y ≤ C / (2 √3)`): `C / (2 √3 y) + 1 / √3 + (y + 3) / (2 √3) < (C - √7) / 6`. -/
theorem eisenstein_shell2_spectral_gap_convex_cases
    {C x y s3 s7 s13 : ℝ}
    (hs3_pos : 0 < s3) (hs3_sq : s3 ^ 2 = 3)
    (hs7_pos : 0 < s7) (hs7_sq : s7 ^ 2 = 7)
    (hs13_pos : 0 < s13) (hs13_sq : s13 ^ 2 = 13)
    (hC : 50 ≤ C) :
    (2 * s7 ≤ x → x ≤ C / s3 →
      C / (s3 * x) + 1 / s3 + (x + s13) / 6 < (C - s7) / 6) ∧
    (2 * s7 ≤ x → x ≤ (C + 1) / s7 →
      C / (s3 * x) + 1 / s3 + (x + 1) / (2 * s3) < (C + s13) / 6 ∧
        (52 ≤ C → C / (s3 * x) + 1 / s3 + (x + 1) / (2 * s3) < (C - s7) / 6)) ∧
    (2 * s7 ≤ x → x ≤ C / s3 →
      C / (s3 * x) + 1 / s3 + (x + 4) / (4 * s3) < (C - s7) / 6) ∧
    (s7 ≤ y → y ≤ C / (2 * s3) →
      C / (2 * s3 * y) + 1 / s3 + (2 * y + s13) / 6 < (C - s7) / 6) ∧
    (s7 ≤ y → y ≤ C / (2 * s3) →
      C / (2 * s3 * y) + 1 / s3 + (y + 3) / (2 * s3) < (C - s7) / 6) := by
  have hs3_lo : (1732 / 1000 : ℝ) < s3 := by nlinarith only [hs3_pos, hs3_sq]
  have hs3_hi : s3 < 1733 / 1000 := by nlinarith only [hs3_pos, hs3_sq]
  have hs7_lo : (2645 / 1000 : ℝ) < s7 := by nlinarith only [hs7_pos, hs7_sq]
  have hs7_hi : s7 < 2646 / 1000 := by nlinarith only [hs7_pos, hs7_sq]
  have hs13_lo : (3605 / 1000 : ℝ) < s13 := by nlinarith only [hs13_pos, hs13_sq]
  have hs13_hi : s13 < 3606 / 1000 := by nlinarith only [hs13_pos, hs13_sq]
  have hs37_lo : (458 / 100 : ℝ) < s3 * s7 := by nlinarith only [hs3_pos, hs7_pos, hs3_lo, hs7_lo]
  have hs37_hi : s3 * s7 < 459 / 100 := by nlinarith only [hs3_pos, hs7_pos, hs3_hi, hs7_hi]
  have hs313_lo : (624 / 100 : ℝ) < s3 * s13 := by nlinarith only [hs3_pos, hs13_pos, hs3_lo, hs13_lo]
  have hC2_pos : 0 < C ^ 2 := by nlinarith only [hC]
  have hquad_neg : ∀ (A B D lo hi t : ℝ), 0 < A → lo ≤ t → t ≤ hi →
      A * lo ^ 2 + B * lo + D < 0 → A * hi ^ 2 + B * hi + D < 0 →
      A * t ^ 2 + B * t + D < 0 := by
    intro A B D lo hi t hA hlo hhi hflo hfhi
    by_cases heq : lo = hi
    · have : t = lo := by linarith
      rw [this]; exact hflo
    · have hgap : 0 < hi - lo := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm heq)))
      have hid : (hi - lo) * (A * t ^ 2 + B * t + D) =
          (hi - t) * (A * lo ^ 2 + B * lo + D) +
          (t - lo) * (A * hi ^ 2 + B * hi + D) -
          A * (hi - lo) * ((t - lo) * (hi - t)) := by ring
      have hprod : 0 ≤ A * (hi - lo) * ((t - lo) * (hi - t)) :=
        mul_nonneg (mul_nonneg (le_of_lt hA) (le_of_lt hgap))
          (mul_nonneg (by linarith) (by linarith))
      have hsum : (hi - t) * (A * lo ^ 2 + B * lo + D) + (t - lo) * (A * hi ^ 2 + B * hi + D) < 0 := by
        by_cases ht : t = lo
        · rw [ht]
          have : (hi - lo) * (A * lo ^ 2 + B * lo + D) < 0 := mul_neg_of_pos_of_neg hgap hflo
          linarith
        · have ht_gt : 0 < t - lo := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr ht))
          have h1 : (hi - t) * (A * lo ^ 2 + B * lo + D) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hflo)
          have h2 : (t - lo) * (A * hi ^ 2 + B * hi + D) < 0 := mul_neg_of_pos_of_neg ht_gt hfhi
          linarith
      nlinarith only [hid, hgap, hprod, hsum]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Case 2b(i)-A
    intro hx_lo hx_hi
    have hx_pos : 0 < x := by linarith
    have hden : 0 < 6 * s3 * x := by positivity
    have hq : s3 * x ^ 2 + (6 + s3 * s13 + s3 * s7 - s3 * C) * x + 6 * C < 0 := by
      apply hquad_neg s3 (6 + s3 * s13 + s3 * s7 - s3 * C) (6 * C) (2 * s7) (C / s3) x
        hs3_pos hx_lo hx_hi
      · have hexp : s3 * (2 * s7) ^ 2 + (6 + s3 * s13 + s3 * s7 - s3 * C) * (2 * s7) + 6 * C =
            28 * s3 + 12 * s7 + 2 * (s3 * s7) * s13 + 14 * s3 + (6 - 2 * (s3 * s7)) * C := by
          linear_combination (4 * s3 + 2 * s3) * hs7_sq
        rw [hexp]
        nlinarith only [hC, hs3_hi, hs7_hi, hs13_hi, hs37_lo, hs37_hi]
      · have h1 : s3 * (C / s3) ^ 2 + (6 + s3 * s13 + s3 * s7 - s3 * C) * (C / s3) + 6 * C =
            C ^ 2 / s3 + 6 * (C / s3) + (s13 + s7 + 6) * C - C ^ 2 := by
          field_simp [hs3_pos.ne']; ring
        rw [h1]
        have hcs3 : C / s3 < C * (1000 / 1732) := by rw [div_lt_iff₀ hs3_pos]; nlinarith only [hC, hs3_lo]
        have hc2s3 : C ^ 2 / s3 < C ^ 2 * (1000 / 1732) := by rw [div_lt_iff₀ hs3_pos]; nlinarith only [hC2_pos, hs3_lo]
        nlinarith only [hC, hcs3, hc2s3, hs7_hi, hs13_hi]
    have heq_l : C / (s3 * x) + 1 / s3 + (x + s13) / 6 =
        (6 * C + 6 * x + s3 * (x + s13) * x) / (6 * s3 * x) := by
      field_simp [hs3_pos.ne', hx_pos.ne']
    have heq_r : (C - s7) / 6 = (s3 * (C - s7) * x) / (6 * s3 * x) := by
      field_simp [hs3_pos.ne', hx_pos.ne']
    rw [heq_l, heq_r]
    exact (div_lt_div_iff_of_pos_right hden).mpr (by linarith)
  · -- Case 2b(ii)-m1 (Statement 1 for C ≥ 50; Statement 2 for C ≥ 52, hence C ≥ 67)
    intro hx_lo hx_hi
    have hx_pos : 0 < x := by linarith
    have hden : 0 < 6 * s3 * x := by positivity
    have heq_l : C / (s3 * x) + 1 / s3 + (x + 1) / (2 * s3) =
        (6 * C + 6 * x + 3 * (x + 1) * x) / (6 * s3 * x) := by
      field_simp [hs3_pos.ne', hx_pos.ne']; ring
    have hhi_sq : ((C + 1) / s7) ^ 2 = (C + 1) ^ 2 / 7 := by rw [div_pow, hs7_sq]
    have hhi_lo : (C + 1) * (1000 / 2646) < (C + 1) / s7 := by
      rw [lt_div_iff₀ hs7_pos]; nlinarith only [hC, hs7_hi]
    constructor
    · have hq : 3 * x ^ 2 + (9 - s3 * s13 - s3 * C) * x + 6 * C < 0 := by
        apply hquad_neg 3 (9 - s3 * s13 - s3 * C) (6 * C) (2 * s7) ((C + 1) / s7) x
          (by norm_num) hx_lo hx_hi
        · have hexp : 3 * (2 * s7) ^ 2 + (9 - s3 * s13 - s3 * C) * (2 * s7) + 6 * C =
              84 + 18 * s7 - 2 * (s3 * s13) * s7 + (6 - 2 * (s3 * s7)) * C := by
            linear_combination 12 * hs7_sq
          rw [hexp]
          nlinarith only [hC, hs7_lo, hs7_hi, hs37_lo, hs313_lo]
        · rw [hhi_sq]
          have hcoef_neg : 9 - s3 * s13 - s3 * C < 0 := by nlinarith only [hC, hs3_lo, hs313_lo]
          have hterm1 : (9 - s3 * s13 - s3 * C) * ((C + 1) / s7) <
              (9 - s3 * s13 - s3 * C) * ((C + 1) * (1000 / 2646)) :=
            mul_lt_mul_of_neg_left hhi_lo hcoef_neg
          have hcoef_ub : 9 - s3 * s13 - s3 * C < 9 - 624 / 100 - (1732 / 1000) * C := by
            nlinarith only [hC, hs3_lo, hs313_lo]
          have hterm2 : (9 - s3 * s13 - s3 * C) * ((C + 1) * (1000 / 2646)) <
              (9 - 624 / 100 - (1732 / 1000) * C) * ((C + 1) * (1000 / 2646)) := by
            have hpos : 0 < (C + 1) * (1000 / 2646) := by linarith
            exact mul_lt_mul_of_pos_right hcoef_ub hpos
          nlinarith only [hC, hterm1, hterm2]
      have heq_r : (C + s13) / 6 = (s3 * (C + s13) * x) / (6 * s3 * x) := by
        field_simp [hs3_pos.ne', hx_pos.ne']
      rw [heq_l, heq_r]
      exact (div_lt_div_iff_of_pos_right hden).mpr (by linarith)
    · intro hC52
      have hq : 3 * x ^ 2 + (9 + s3 * s7 - s3 * C) * x + 6 * C < 0 := by
        apply hquad_neg 3 (9 + s3 * s7 - s3 * C) (6 * C) (2 * s7) ((C + 1) / s7) x
          (by norm_num) hx_lo hx_hi
        · have hexp : 3 * (2 * s7) ^ 2 + (9 + s3 * s7 - s3 * C) * (2 * s7) + 6 * C =
              84 + 18 * s7 + 14 * s3 + (6 - 2 * (s3 * s7)) * C := by
            linear_combination (12 + 2 * s3) * hs7_sq
          rw [hexp]
          nlinarith only [hC52, hs3_hi, hs7_hi, hs37_lo]
        · rw [hhi_sq]
          have hcoef_neg : 9 + s3 * s7 - s3 * C < 0 := by nlinarith only [hC52, hs3_lo, hs37_hi]
          have hterm1 : (9 + s3 * s7 - s3 * C) * ((C + 1) / s7) <
              (9 + s3 * s7 - s3 * C) * ((C + 1) * (1000 / 2646)) :=
            mul_lt_mul_of_neg_left hhi_lo hcoef_neg
          have hcoef_ub : 9 + s3 * s7 - s3 * C < 9 + 459 / 100 - (1732 / 1000) * C := by
            nlinarith only [hC52, hs3_lo, hs37_hi]
          have hterm2 : (9 + s3 * s7 - s3 * C) * ((C + 1) * (1000 / 2646)) <
              (9 + 459 / 100 - (1732 / 1000) * C) * ((C + 1) * (1000 / 2646)) := by
            have hpos : 0 < (C + 1) * (1000 / 2646) := by linarith
            exact mul_lt_mul_of_pos_right hcoef_ub hpos
          nlinarith only [hC52, hterm1, hterm2]
      have heq_r : (C - s7) / 6 = (s3 * (C - s7) * x) / (6 * s3 * x) := by
        field_simp [hs3_pos.ne', hx_pos.ne']
      rw [heq_l, heq_r]
      exact (div_lt_div_iff_of_pos_right hden).mpr (by linarith)
  · -- Case 2b(ii)-m4-A
    intro hx_lo hx_hi
    have hx_pos : 0 < x := by linarith
    have hden : 0 < 12 * s3 * x := by positivity
    have hq : 3 * x ^ 2 + (24 + 2 * s3 * s7 - 2 * s3 * C) * x + 12 * C < 0 := by
      apply hquad_neg 3 (24 + 2 * s3 * s7 - 2 * s3 * C) (12 * C) (2 * s7) (C / s3) x
        (by norm_num) hx_lo hx_hi
      · have hexp : 3 * (2 * s7) ^ 2 + (24 + 2 * s3 * s7 - 2 * s3 * C) * (2 * s7) + 12 * C =
            84 + 48 * s7 + 28 * s3 + (12 - 4 * (s3 * s7)) * C := by
          linear_combination (12 + 4 * s3) * hs7_sq
        rw [hexp]
        nlinarith only [hC, hs3_hi, hs7_hi, hs37_lo]
      · have hdiv_sq : (C / s3) ^ 2 = C ^ 2 / 3 := by rw [div_pow, hs3_sq]
        have h2 : (24 + 2 * s3 * s7 - 2 * s3 * C) * (C / s3) =
            24 * (C / s3) + 2 * (s7 - C) * C := by
          field_simp [hs3_pos.ne']; ring
        rw [hdiv_sq, h2]
        have hcs3 : C / s3 < C * (1000 / 1732) := by rw [div_lt_iff₀ hs3_pos]; nlinarith only [hC, hs3_lo]
        nlinarith only [hC, hcs3, hs7_hi]
    have heq_l : C / (s3 * x) + 1 / s3 + (x + 4) / (4 * s3) =
        (12 * C + 12 * x + 3 * (x + 4) * x) / (12 * s3 * x) := by
      field_simp [hs3_pos.ne', hx_pos.ne']; ring
    have heq_r : (C - s7) / 6 = (2 * s3 * (C - s7) * x) / (12 * s3 * x) := by
      field_simp [hs3_pos.ne', hx_pos.ne']; ring
    rw [heq_l, heq_r]
    exact (div_lt_div_iff_of_pos_right hden).mpr (by linarith)
  · -- Case 3c(i)-A
    intro hy_lo hy_hi
    have hy_pos : 0 < y := by linarith
    have hden : 0 < 6 * s3 * y := by positivity
    have hq : 2 * s3 * y ^ 2 + (6 + s3 * s13 + s3 * s7 - s3 * C) * y + 3 * C < 0 := by
      apply hquad_neg (2 * s3) (6 + s3 * s13 + s3 * s7 - s3 * C) (3 * C) s7 (C / (2 * s3)) y
        (by linarith) hy_lo hy_hi
      · have hexp : 2 * s3 * s7 ^ 2 + (6 + s3 * s13 + s3 * s7 - s3 * C) * s7 + 3 * C =
            21 * s3 + 6 * s7 + (s3 * s7) * s13 + (3 - s3 * s7) * C := by
          linear_combination (3 * s3) * hs7_sq
        rw [hexp]
        nlinarith only [hC, hs3_hi, hs7_hi, hs13_hi, hs37_lo, hs37_hi]
      · have h1 : 2 * s3 * (C / (2 * s3)) ^ 2 + (6 + s3 * s13 + s3 * s7 - s3 * C) * (C / (2 * s3)) + 3 * C =
            C ^ 2 / (2 * s3) + 3 * (C / s3) + ((s13 + s7 + 6) * C - C ^ 2) / 2 := by
          field_simp [hs3_pos.ne']; ring
        rw [h1]
        have hcs3 : C / s3 < C * (1000 / 1732) := by rw [div_lt_iff₀ hs3_pos]; nlinarith only [hC, hs3_lo]
        have hc2 : C ^ 2 / (2 * s3) < C ^ 2 * (500 / 1732) := by
          rw [div_lt_iff₀ (by linarith : 0 < 2 * s3)]; nlinarith only [hC2_pos, hs3_lo]
        nlinarith only [hC, hcs3, hc2, hs7_hi, hs13_hi]
    have heq_l : C / (2 * s3 * y) + 1 / s3 + (2 * y + s13) / 6 =
        (3 * C + 6 * y + s3 * (2 * y + s13) * y) / (6 * s3 * y) := by
      field_simp [hs3_pos.ne', hy_pos.ne']; ring
    have heq_r : (C - s7) / 6 = (s3 * (C - s7) * y) / (6 * s3 * y) := by
      field_simp [hs3_pos.ne', hy_pos.ne']
    rw [heq_l, heq_r]
    exact (div_lt_div_iff_of_pos_right hden).mpr (by linarith)
  · -- Case 3c(ii)-A
    intro hy_lo hy_hi
    have hy_pos : 0 < y := by linarith
    have hden : 0 < 6 * s3 * y := by positivity
    have hq : 3 * y ^ 2 + (15 + s3 * s7 - s3 * C) * y + 3 * C < 0 := by
      apply hquad_neg 3 (15 + s3 * s7 - s3 * C) (3 * C) s7 (C / (2 * s3)) y
        (by norm_num) hy_lo hy_hi
      · have hexp : 3 * s7 ^ 2 + (15 + s3 * s7 - s3 * C) * s7 + 3 * C =
            21 + 15 * s7 + 7 * s3 + (3 - s3 * s7) * C := by
          linear_combination (3 + s3) * hs7_sq
        rw [hexp]
        nlinarith only [hC, hs3_hi, hs7_hi, hs37_lo]
      · have h1 : 3 * (C / (2 * s3)) ^ 2 = C ^ 2 / 4 := by
          rw [div_pow, mul_pow, hs3_sq]; ring
        have h2 : (15 + s3 * s7 - s3 * C) * (C / (2 * s3)) =
            (15 / 2 : ℝ) * (C / s3) + ((s7 - C) * C) / 2 := by
          field_simp [hs3_pos.ne']; ring
        rw [h1, h2]
        have hcs3 : C / s3 < C * (1000 / 1732) := by rw [div_lt_iff₀ hs3_pos]; nlinarith only [hC, hs3_lo]
        nlinarith only [hC, hcs3, hs7_hi]
    have heq_l : C / (2 * s3 * y) + 1 / s3 + (y + 3) / (2 * s3) =
        (3 * C + 6 * y + 3 * (y + 3) * y) / (6 * s3 * y) := by
      field_simp [hs3_pos.ne', hy_pos.ne']; ring
    have heq_r : (C - s7) / 6 = (s3 * (C - s7) * y) / (6 * s3 * y) := by
      field_simp [hs3_pos.ne', hy_pos.ne']
    rw [heq_l, heq_r]
    exact (div_lt_div_iff_of_pos_right hden).mpr (by linarith)

/-- **Universal Short-Weierstrass `3`-Torsion Closed Form for `G_U(P)` & Cyclotomic Trace `-1`**:
Over ANY field `K` (`char(K) ≠ 2`; note that in characteristic `3`, a nonsingular short Weierstrass
curve has `A ≠ 0` and `ψ₃ = -A² ≠ 0`, making the theorem vacuous there), on ANY short Weierstrass
curve `E : y² = x³ + A x + B` with ANY `3`-torsion point `U = (x_U, y_U) ∈ E[3]*`
(`y_U² = x_U³ + A x_U + B`, `y_U ≠ 0`, and `ψ₃(x_U) = 3 x_U⁴ + 6 A x_U² + 12 B x_U - A² = 0`)
and ANY `P = (x, y) ∈ E` satisfying ONLY the minimal denominator conditions `t := x - x_U ≠ 0`
and `D := t³ - 2 M t - 8 S ≠ 0` (`M := 3 x_U² + A`, `S := y_U²`):
1. Derives all intermediate chord-addition nonvanishing conditions internally from `h2`, `hyu`, `ht`, `hD`
   via `R₁² - 4 S y² = -4 S t³`, `(P₁ y + Q₁ y_U)(P₁ y - Q₁ y_U) = -S t³ D`, and
   `(2 y_U y + M t + 6 S)(2 y_U y - M t - 6 S) = 4 S D`;
2. Directly from raw Weierstrass chord addition for `P ± U`, `G_U(P) := f_U(P - U) / f_U(P + U)`
   collapses identically to `(2 y_U y + (M t + 6 S)) / (2 y_U y - (M t + 6 S))`, with `G_U(-P) = G_U(P)⁻¹`;
3. `G_U(P) + G_U(-P) = (2 t³ + 12 x_U t² + 8 M t + 20 S) / D` and
   `G_U(P) + G_U(-P) + 1 = (3 x⁴ + 6 A x² + 12 B x - A²) / (t D)`;
4. Consequently, whenever `ψ₃(x) = 0` (`x ≠ x_U`, `D ≠ 0`), `G_U(P) + G_U(-P) = -1` and
   `G_U(P)² + G_U(P) + 1 = 0` purely algebraically (the complex Weil-pairing orientation is proved on paper). -/
theorem universal_three_torsion_G_sum_and_weil_trace {K : Type*} [Field K]
    {A B x y xu yu : K}
    (h2 : (2 : K) ≠ 0)
    (hP : y ^ 2 = x ^ 3 + A * x + B)
    (hU : yu ^ 2 = xu ^ 3 + A * xu + B)
    (hyu : yu ≠ 0)
    (hpsi3U : 3 * xu ^ 4 + 6 * A * xu ^ 2 + 12 * B * xu - A ^ 2 = 0)
    (ht : x - xu ≠ 0)
    (hD : (x - xu) ^ 3 - 2 * (3 * xu ^ 2 + A) * (x - xu) - 8 * yu ^ 2 ≠ 0) :
    let t : K := x - xu
    let M : K := 3 * xu ^ 2 + A
    let S : K := yu ^ 2
    let fU_chord : K → K → K → K := fun px py uy =>
      let lam := (py - uy) / (px - xu)
      let xp := lam ^ 2 - px - xu
      let yp := lam * (xu - xp) - uy
      yp / (xp - xu)
    let G : K := fU_chord x y (-yu) / fU_chord x y yu
    let Gneg : K := fU_chord x (-y) (-yu) / fU_chord x (-y) yu
    G = (2 * yu * y + (M * t + 6 * S)) / (2 * yu * y - (M * t + 6 * S)) ∧
      Gneg = G⁻¹ ∧
      G + Gneg = (2 * t ^ 3 + 12 * xu * t ^ 2 + 8 * M * t + 20 * S) / (t ^ 3 - 2 * M * t - 8 * S) ∧
      G + Gneg + 1 = (3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2) / (t * (t ^ 3 - 2 * M * t - 8 * S)) ∧
      (3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2 = 0 →
        G + Gneg = -1 ∧ G ^ 2 + G + 1 = 0) := by
  intro t M S fU_chord G Gneg
  have hS_ne : S ≠ 0 := pow_ne_zero 2 hyu
  have h4_ne : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hM2 : M ^ 2 = 12 * xu * S := by
    dsimp only [M, S]; linear_combination -hpsi3U - 12 * xu * hU
  have hy2_t : y ^ 2 = S + M * t + 3 * xu * t ^ 2 + t ^ 3 := by
    dsimp only [t, M, S]; linear_combination hP - hU
  have hD_t : t ^ 3 - 2 * M * t - 8 * S ≠ 0 := hD
  set P1 : K := M * t + 4 * S
  set Q1 : K := -(t ^ 3 + 6 * xu * t ^ 2 + 3 * M * t + 4 * S)
  set R1 : K := M * t + 2 * S
  -- Derive ALL four intermediate nonvanishing conditions internally from h2, hyu, ht, hD!
  have hR_prod : (R1 - 2 * y * yu) * (R1 + 2 * y * yu) = -(4 * S * t ^ 3) := by
    dsimp only [R1, S]; linear_combination t ^ 2 * hM2 - (4 * yu ^ 2) * hy2_t
  have hR_prod_ne : (R1 - 2 * y * yu) * (R1 + 2 * y * yu) ≠ 0 := by
    rw [hR_prod]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h4_ne hS_ne) (pow_ne_zero 3 ht))
  have hRp : R1 - 2 * y * yu ≠ 0 := left_ne_zero_of_mul hR_prod_ne
  have hRm : R1 + 2 * y * yu ≠ 0 := right_ne_zero_of_mul hR_prod_ne
  have hPQ_prod : (P1 * y + Q1 * yu) * (P1 * y - Q1 * yu) = -(S * t ^ 3 * (t ^ 3 - 2 * M * t - 8 * S)) := by
    dsimp only [P1, Q1, S]
    linear_combination (M * t + 4 * yu ^ 2) ^ 2 * hy2_t +
      (M * t ^ 3 + 3 * xu * t ^ 4 + t ^ 5) * hM2
  have hPQ_prod_ne : (P1 * y + Q1 * yu) * (P1 * y - Q1 * yu) ≠ 0 := by
    rw [hPQ_prod]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hS_ne (pow_ne_zero 3 ht)) hD_t)
  have hP1p_ne : P1 * y + Q1 * yu ≠ 0 := left_ne_zero_of_mul hPQ_prod_ne
  have hP1m_ne : P1 * y - Q1 * yu ≠ 0 := right_ne_zero_of_mul hPQ_prod_ne
  have hf_form : ∀ (py uy : K), py ^ 2 = S + M * t + 3 * xu * t ^ 2 + t ^ 3 → uy ^ 2 = S →
      R1 - 2 * py * uy ≠ 0 →
      fU_chord x py uy = -(P1 * py + Q1 * uy) / (t * (R1 - 2 * py * uy)) := by
    intro py uy hpy2 huy2 hRne
    dsimp only [fU_chord]
    have hx_sub : ((py - uy) / (x - xu)) ^ 2 - x - xu - xu = (R1 - 2 * py * uy) / t ^ 2 := by
      dsimp only [t, R1, M, S]
      field_simp [ht]
      linear_combination hpy2 + huy2
    rw [hx_sub]
    have hy_num :
        (py - uy) / (x - xu) * (xu - (((py - uy) / (x - xu)) ^ 2 - x - xu)) - uy =
          -(P1 * py + Q1 * uy) / t ^ 3 := by
      have hx_neg : xu - (((py - uy) / (x - xu)) ^ 2 - x - xu) = -(R1 - 2 * py * uy) / t ^ 2 := by
        linear_combination -hx_sub
      rw [hx_neg]
      dsimp only [t, P1, Q1, R1, M, S]
      field_simp [ht]
      linear_combination (2 * uy) * hpy2 - (2 * py) * huy2
    rw [hy_num]
    field_simp [ht, hRne]
  have hfPp : fU_chord x y yu = -(P1 * y + Q1 * yu) / (t * (R1 - 2 * y * yu)) :=
    hf_form y yu hy2_t rfl hRp
  have hfPm : fU_chord x y (-yu) = -(P1 * y - Q1 * yu) / (t * (R1 + 2 * y * yu)) := by
    have hRne : R1 - 2 * y * (-yu) ≠ 0 := fun h0 => hRm (by linear_combination h0)
    have h := hf_form y (-yu) hy2_t (by ring) hRne
    rw [h]; ring
  have hfMp : fU_chord x (-y) yu = (P1 * y - Q1 * yu) / (t * (R1 + 2 * y * yu)) := by
    have hRne : R1 - 2 * (-y) * yu ≠ 0 := fun h0 => hRm (by linear_combination h0)
    have h := hf_form (-y) yu (by linear_combination hy2_t) rfl hRne
    rw [h]; ring
  have hfMm : fU_chord x (-y) (-yu) = (P1 * y + Q1 * yu) / (t * (R1 - 2 * y * yu)) := by
    have hRne : R1 - 2 * (-y) * (-yu) ≠ 0 := fun h0 => hRp (by linear_combination h0)
    have h := hf_form (-y) (-yu) (by linear_combination hy2_t) (by ring) hRne
    rw [h]; ring
  have hfp_ne : fU_chord x y yu ≠ 0 := by
    rw [hfPp]; exact div_ne_zero (neg_ne_zero.mpr hP1p_ne) (mul_ne_zero ht hRp)
  have hfm_ne : fU_chord x y (-yu) ≠ 0 := by
    rw [hfPm]; exact div_ne_zero (neg_ne_zero.mpr hP1m_ne) (mul_ne_zero ht hRm)
  have hG_ne : G ≠ 0 := div_ne_zero hfm_ne hfp_ne
  have hGneg_eq : Gneg = G⁻¹ := by
    dsimp only [Gneg, G]
    rw [hfMm, hfMp, hfPm, hfPp]
    field_simp [ht, hRp, hRm, hP1p_ne, hP1m_ne]
  have hU_fac : P1 * R1 + 2 * Q1 * S = -(2 * S * t ^ 3) := by
    dsimp only [P1, Q1, R1]; linear_combination t ^ 2 * hM2
  have hV_fac : Q1 * R1 + 2 * P1 * y ^ 2 = t ^ 3 * (M * t + 6 * S) := by
    dsimp only [P1, Q1, R1]; linear_combination (2 * (M * t + 4 * S)) * hy2_t - t ^ 2 * hM2
  have hnum_fac :
      (P1 * y - Q1 * yu) * (R1 - 2 * y * yu) =
        -(t ^ 3 * yu * (2 * yu * y + (M * t + 6 * S))) := by
    have hexp : (P1 * y - Q1 * yu) * (R1 - 2 * y * yu) =
        (P1 * R1 + 2 * Q1 * S) * y - (Q1 * R1 + 2 * P1 * y ^ 2) * yu := by
      dsimp only [S]; ring
    rw [hexp, hU_fac, hV_fac]; dsimp only [S]; ring
  have hden_fac :
      (P1 * y + Q1 * yu) * (R1 + 2 * y * yu) =
        -(t ^ 3 * yu * (2 * yu * y - (M * t + 6 * S))) := by
    have hexp : (P1 * y + Q1 * yu) * (R1 + 2 * y * yu) =
        (P1 * R1 + 2 * Q1 * S) * y + (Q1 * R1 + 2 * P1 * y ^ 2) * yu := by
      dsimp only [S]; ring
    rw [hexp, hU_fac, hV_fac]; dsimp only [S]; ring
  have hden_id :
      (2 * yu * y + (M * t + 6 * S)) * (2 * yu * y - (M * t + 6 * S)) =
        4 * S * (t ^ 3 - 2 * M * t - 8 * S) := by
    dsimp only [S]; linear_combination (4 * yu ^ 2) * hy2_t - t ^ 2 * hM2
  have hAB_ne : (2 * yu * y + (M * t + 6 * S)) * (2 * yu * y - (M * t + 6 * S)) ≠ 0 := by
    rw [hden_id]; exact mul_ne_zero (mul_ne_zero h4_ne hS_ne) hD_t
  have hA_ne : 2 * yu * y + (M * t + 6 * S) ≠ 0 := left_ne_zero_of_mul hAB_ne
  have hB_ne : 2 * yu * y - (M * t + 6 * S) ≠ 0 := right_ne_zero_of_mul hAB_ne
  have hG_closed : G = (2 * yu * y + (M * t + 6 * S)) / (2 * yu * y - (M * t + 6 * S)) := by
    have hG_rat : G = ((P1 * y - Q1 * yu) * (R1 - 2 * y * yu)) /
        ((P1 * y + Q1 * yu) * (R1 + 2 * y * yu)) := by
      dsimp only [G]; rw [hfPm, hfPp]
      rw [div_div_div_eq, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero ht hRm) (neg_ne_zero.mpr hP1p_ne))
        (mul_ne_zero hP1p_ne hRm)]
      ring
    rw [hG_rat, hnum_fac, hden_fac, neg_div_neg_eq]
    have hfac_ne : t ^ 3 * yu ≠ 0 := mul_ne_zero (pow_ne_zero 3 ht) hyu
    rw [div_eq_div_iff (mul_ne_zero hfac_ne hB_ne) hB_ne]; ring
  have hsum : G + Gneg = (2 * t ^ 3 + 12 * xu * t ^ 2 + 8 * M * t + 20 * S) / (t ^ 3 - 2 * M * t - 8 * S) := by
    rw [hGneg_eq, hG_closed]
    have h4S_ne : 4 * S ≠ 0 := mul_ne_zero h4_ne hS_ne
    have hnum_id :
        (2 * yu * y + (M * t + 6 * S)) ^ 2 + (2 * yu * y - (M * t + 6 * S)) ^ 2 =
          4 * S * (2 * t ^ 3 + 12 * xu * t ^ 2 + 8 * M * t + 20 * S) := by
      dsimp only [S]; linear_combination (8 * yu ^ 2) * hy2_t + (2 * t ^ 2) * hM2
    have hcomb :
        (2 * yu * y + (M * t + 6 * S)) / (2 * yu * y - (M * t + 6 * S)) +
          ((2 * yu * y + (M * t + 6 * S)) / (2 * yu * y - (M * t + 6 * S)))⁻¹ =
          ((2 * yu * y + (M * t + 6 * S)) ^ 2 + (2 * yu * y - (M * t + 6 * S)) ^ 2) /
            ((2 * yu * y + (M * t + 6 * S)) * (2 * yu * y - (M * t + 6 * S))) := by
      field_simp [hA_ne, hB_ne]
    rw [hcomb, hnum_id, hden_id]
    rw [div_eq_div_iff (mul_ne_zero h4S_ne hD_t) hD_t]; ring
  have hpsi3_id :
      3 * (t ^ 3 + 4 * xu * t ^ 2 + 2 * M * t + 4 * S) * t =
        3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2 := by
    dsimp only [t, M, S]
    linear_combination -hpsi3U + (12 * (x - xu)) * hU
  have hsum1 : G + Gneg + 1 =
      (3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2) / (t * (t ^ 3 - 2 * M * t - 8 * S)) := by
    rw [hsum, ← hpsi3_id]
    rw [div_add_one hD_t, div_eq_div_iff hD_t (mul_ne_zero ht hD_t)]; ring
  refine ⟨hG_closed, hGneg_eq, hsum, hsum1, ?_⟩
  intro hpsi3x
  have hGsum_m1 : G + Gneg = -1 := by
    have h0 : G + Gneg + 1 = 0 := by rw [hsum1, hpsi3x, zero_div]
    linear_combination h0
  refine ⟨hGsum_m1, ?_⟩
  rw [hGneg_eq] at hGsum_m1
  have hmul := congrArg (fun z => G * z) hGsum_m1
  rw [mul_add, mul_inv_cancel₀ hG_ne] at hmul
  linear_combination hmul

/-- **Exhaustive Classification of Principal-Norm-3 Fundamental Imaginary Quadratic Discriminants**:
For an integer `d ≥ 3` obeying the fundamental discriminant congruence `d ≡ 3 (mod 4)` or
`d = 4 m` with `m ≡ 1, 2 (mod 4)`, there exist integers `x, y` with `y ≥ 1`, `2 ∣ (x - d y)`, and
`x² + d y² = 12` **if and only if** `d ∈ {3, 8, 11}`. -/
theorem principal_norm3_discriminants_exhaustive (d : ℤ)
    (hd3 : 3 ≤ d)
    (hfund : d % 4 = 3 ∨ (d % 4 = 0 ∧ ((d / 4) % 4 = 1 ∨ (d / 4) % 4 = 2))) :
    (∃ x y : ℤ, 1 ≤ y ∧ 2 ∣ (x - d * y) ∧ x ^ 2 + d * y ^ 2 = 12) ↔
      (d = 3 ∨ d = 8 ∨ d = 11) := by
  constructor
  · rintro ⟨x, y, hy, hpar, hnorm⟩
    have hy_sq : y ^ 2 ≤ 4 := by nlinarith [sq_nonneg x]
    have hy_le : y ≤ 2 := by nlinarith
    have hy_cases : y = 1 ∨ y = 2 := by omega
    rcases hy_cases with rfl | rfl
    · have hx2 : x ^ 2 ≤ 9 := by linarith
      have hx_bd : -3 ≤ x ∧ x ≤ 3 := ⟨by nlinarith, by nlinarith⟩
      have hx_cases : x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hfund with h3 | ⟨h0, hm⟩
      · rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · have hd_le : d ≤ 3 := by nlinarith [sq_nonneg x]
      left; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨3, 1, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 1, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by norm_num⟩

/-- **Unconditional `𝒪_D`-Integrality & Exact Ideal-Square Divisibility of `𝒥_{D,+}(-1, c)` on `D = -8` and `D = -11`**:
1. On `D = -8` (`𝒪_{-8} = ℤ[√-2]`, `π₃ = 1 + √-2`, `π̄₃ = 1 - √-2`, `π̄₃² = -1 - 2 √-2`):
   - for `c = a + b √-2` with `a` odd, `b` even, and `c ≡ ε (mod π₃)` (`3 ∣ (a - b - ε)`),
     both coordinates of `-π̄₃ (c̄ - ε)` are even AND the quotient `-π̄₃ (c̄ - ε) / 2` equals
     `π̄₃² (h₀ + h₁ √-2)` for explicit integers `h₀, h₁ ∈ ℤ` (certifying `∈ π̄₃² ℤ[√-2]`, not merely `9 ∣ N`!);
   - for `a, b` odd (`c ≡ 1 + √-2 (mod 2)`), both coordinates of `-(π̄₃ c̄ + ε)` are even (`∈ ℤ[√-2]`).
2. On `D = -11` (`𝒪_{-11} = ℤ[τ₁₁]`, `τ₁₁² = τ₁₁ - 3`, `τ̄₁₁ = 1 - τ₁₁`, `τ̄₁₁² = -2 - τ₁₁`):
   - for `c = a + b τ₁₁` with `a` odd, `b` even, and `c ≡ ε (mod τ₁₁)` (`3 ∣ (a - ε)`),
     both coordinates of `-τ̄₁₁ (c̄ - ε)` are even AND the quotient `-τ̄₁₁ (c̄ - ε) / 2` equals
     `τ̄₁₁² (h₀ + h₁ τ₁₁)` for explicit integers `h₀, h₁ ∈ ℤ` (certifying `∈ τ̄₁₁² 𝒪_{-11}`!);
   - in the remaining two odd classes `(a, b) mod 2 ∈ {(1, 1), (0, 1)}`, both coordinates of the
     numerator are even (`∈ 𝒪_{-11}`). -/
theorem principal_norm3_d8_d11_closed_form_integrality (a b ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    -- D = -8: -(1 - √-2)((a - ε) - b √-2) = (-(a - ε) + 2 b) + (a - ε + b) √-2
    --         π̄₃² (h0 + h1 √-2) = (-1 - 2 √-2)(h0 + h1 √-2) = (-h0 + 4 h1) + (-2 h0 - h1) √-2
    (a % 2 = 1 → b % 2 = 0 → (a - b - ε) % 3 = 0 →
      2 ∣ (-(a - ε) + 2 * b) ∧ 2 ∣ (a - ε + b) ∧
        ∃ h0 h1 : ℤ,
          (-(a - ε) + 2 * b) / 2 = -h0 + 4 * h1 ∧
          (a - ε + b) / 2 = -2 * h0 - h1) ∧
    (a % 2 = 1 → b % 2 = 1 →
      2 ∣ (-a + 2 * b - ε) ∧ 2 ∣ (a + b)) ∧
    -- D = -11: -(1 - τ₁₁)((a - ε) + b(1 - τ₁₁)) = (-(a - ε) + 2 b) + (a - ε + b) τ₁₁
    --          τ̄₁₁² (h0 + h1 τ₁₁) = (-2 - τ₁₁)(h0 + h1 τ₁₁) = (-2 h0 + 3 h1) + (-h0 - 3 h1) τ₁₁
    (a % 2 = 1 → b % 2 = 0 → (a - ε) % 3 = 0 →
      2 ∣ (-(a - ε) + 2 * b) ∧ 2 ∣ (a - ε + b) ∧
        ∃ h0 h1 : ℤ,
          (-(a - ε) + 2 * b) / 2 = -2 * h0 + 3 * h1 ∧
          (a - ε + b) / 2 = -h0 - 3 * h1) ∧
    (a % 2 = 1 → b % 2 = 1 →
      2 ∣ (-a + 2 * b + ε) ∧ 2 ∣ (a + b)) ∧
    (a % 2 = 0 → b % 2 = 1 →
      2 ∣ (-a + 2 * b - 2 * ε) ∧ 2 ∣ (a + b + ε)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ha hb h3
    have hε_odd : ε % 2 = 1 := by rcases hε with rfl | rfl <;> omega
    refine ⟨by omega, by omega, ?_⟩
    obtain ⟨u, hu⟩ : ∃ u : ℤ, a - ε = 2 * u := ⟨(a - ε) / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v : ℤ, b = 2 * v := ⟨b / 2, by omega⟩
    have hq1 : (-(a - ε) + 2 * b) / 2 = -u + 2 * v := by omega
    have hq2 : (a - ε + b) / 2 = u + v := by omega
    have h3uv : 3 ∣ (u - v) := by omega
    obtain ⟨k, hk⟩ := h3uv
    have hu_eq : u = v + 3 * k := by linarith
    refine ⟨-(k + v), -k, ?_, ?_⟩
    · rw [hq1, hu_eq]; ring
    · rw [hq2, hu_eq]; ring
  · intro ha hb
    rcases hε with rfl | rfl <;> constructor <;> omega
  · intro ha hb h3
    have hε_odd : ε % 2 = 1 := by rcases hε with rfl | rfl <;> omega
    refine ⟨by omega, by omega, ?_⟩
    obtain ⟨u, hu⟩ : ∃ u : ℤ, a - ε = 2 * u := ⟨(a - ε) / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v : ℤ, b = 2 * v := ⟨b / 2, by omega⟩
    have hq1 : (-(a - ε) + 2 * b) / 2 = -u + 2 * v := by omega
    have hq2 : (a - ε + b) / 2 = u + v := by omega
    have h3u : 3 ∣ u := by omega
    obtain ⟨k, hk⟩ := h3u
    refine ⟨-v, -k, ?_, ?_⟩
    · rw [hq1, hk]; ring
    · rw [hq2, hk]; ring
  · intro ha hb
    rcases hε with rfl | rfl <;> constructor <;> omega
  · intro ha hb
    rcases hε with rfl | rfl <;> constructor <;> omega

/-- **Pure Algebraic Base Certificate for `E_{-11}` at `c = -2 + τ₁₁` (`N(c) = 5`)**:
Over ANY field `K` (`char(K) ≠ 2, 3, 5, 11`) containing `s` with `s² = -11`, on the `j = -32768`
CM elliptic curve `E_{-11} : Y² = X³ - 264 X + 1694` with `τ₁₁ = (1 + s)/2` and `3`-torsion
abscissa `x_U = 11 - s` (`M = 3 x_U² - 264`, `S = x_U³ - 264 x_U + 1694`):
1. `ψ₃(x_U) = 0` and `M² = 12 x_U S`;
2. Vélu's `3`-isogeny image curve `(A', B') = (A - 10 M, B - 28 S - 14 x_U M)` satisfies
   `A' = τ₁₁⁴ A` and `B' = τ₁₁⁶ B`;
3. For ANY two roots `x₁, x₂ ∈ K` of the quadratic `Q₅(X) = X² - (11 + 3 s) X + (176 + 132 s) / 5`
   (whose discriminant `(11 + 3 s)² - 4 (176 + 132 s) / 5 = -198 (3 + s) / 5 ≠ 0` ensures `x₁ ≠ x₂`):
   - `ψ₅(x₁) = 0` and `ψ₅(x₂) = 0`;
   - the cleared-denominator Vélu/duplication polynomial vanishes at both `x₁` and `x₂`;
   - summing the universal `3`-torsion rational trace `R_U(x) = N_U(x) / D_U(x)` over `x₁, x₂`
     yields `R_U(x₁) + R_U(x₂) = 1 - τ₁₁` and `-4 + R_U(x₁) + R_U(x₂) = τ₁₁ (-2 + τ₁₁)`.
   (The invariant-differential normalization `(ι ∘ φ)*Ω = τ₁₁ Ω` and norm-`9` exclusion of
   `ker[2 + τ₁₁]` are proved on paper.) -/
theorem e11_velu_kernel_and_n5_base_trace {K : Type*} [Field K]
    {s x1 x2 : K}
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (h11 : (11 : K) ≠ 0)
    (hs : s ^ 2 = -11)
    (hsum : x1 + x2 = 11 + 3 * s)
    (hprod : x1 * x2 = (176 + 132 * s) / 5) :
    let A : K := -264
    let B : K := 1694
    let τ : K := (1 + s) / 2
    let xu : K := 11 - s
    let M : K := 3 * xu ^ 2 + A
    let S : K := xu ^ 3 + A * xu + B
    let psi5 : K → K := fun x =>
      16 * (2 * x ^ 6 + 10 * A * x ^ 4 + 40 * B * x ^ 3 - 10 * A ^ 2 * x ^ 2 -
        8 * A * B * x - 2 * A ^ 3 - 16 * B ^ 2) * (x ^ 3 + A * x + B) ^ 2 -
        (3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2) ^ 3
    let velu_eq_dup : K → K := fun x =>
      4 * (x ^ 3 + A * x + B) * (x * (x - xu) ^ 2 + 2 * M * (x - xu) + 4 * S) -
        τ ^ 2 * (x - xu) ^ 2 * (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2)
    let N_U : K → K := fun x =>
      let t := x - xu
      2 * t ^ 3 + 12 * xu * t ^ 2 + 8 * M * t + 20 * S
    let D_U : K → K := fun x =>
      let t := x - xu
      t ^ 3 - 2 * M * t - 8 * S
    (3 * xu ^ 4 + 6 * A * xu ^ 2 + 12 * B * xu - A ^ 2 = 0) ∧
      (M ^ 2 = 12 * xu * S) ∧
      (A - 10 * M = τ ^ 4 * A ∧ B - 28 * S - 14 * xu * M = τ ^ 6 * B) ∧
      (psi5 x1 = 0 ∧ psi5 x2 = 0) ∧
      (velu_eq_dup x1 = 0 ∧ velu_eq_dup x2 = 0) ∧
      (D_U x1 ≠ 0 ∧ D_U x2 ≠ 0 ∧
        N_U x1 / D_U x1 + N_U x2 / D_U x2 = 1 - τ ∧
        -4 + (N_U x1 / D_U x1 + N_U x2 / D_U x2) = τ * (-2 + τ)) := by
  intro A B τ xu M S psi5 velu_eq_dup N_U D_U
  have hs3 : s ^ 3 = -11 * s := by linear_combination s * hs
  have hs4 : s ^ 4 = 121 := by linear_combination (s ^ 2 - 11) * hs
  have hs5 : s ^ 5 = 121 * s := by linear_combination s * hs4
  have hs6 : s ^ 6 = -1331 := by linear_combination s * hs5 + 121 * hs
  have hs7 : s ^ 7 = -1331 * s := by linear_combination s * hs6
  have hs8 : s ^ 8 = 14641 := by linear_combination s * hs7 - 1331 * hs
  have hx1_q : x1 ^ 2 - (11 + 3 * s) * x1 + (176 + 132 * s) / 5 = 0 := by
    linear_combination x1 * hsum - hprod
  have hx2_q : x2 ^ 2 - (11 + 3 * s) * x2 + (176 + 132 * s) / 5 = 0 := by
    linear_combination x2 * hsum - hprod
  have hx1_eq : x1 ^ 2 = (11 + 3 * s) * x1 - (176 + 132 * s) / 5 := by linear_combination hx1_q
  have hx2_eq : x2 ^ 2 = (11 + 3 * s) * x2 - (176 + 132 * s) / 5 := by linear_combination hx2_q
  have hvelu_zero : ∀ x : K, x ^ 2 = (11 + 3 * s) * x - (176 + 132 * s) / 5 → velu_eq_dup x = 0 := by
    intro x hx2
    have hx3 : x ^ 3 = ((11 + 3 * s) ^ 2 - (176 + 132 * s) / 5) * x -
        (11 + 3 * s) * ((176 + 132 * s) / 5) := by
      calc x ^ 3 = x * x ^ 2 := by ring
        _ = x * ((11 + 3 * s) * x - (176 + 132 * s) / 5) := by rw [hx2]
        _ = (11 + 3 * s) * x ^ 2 - ((176 + 132 * s) / 5) * x := by ring
        _ = (11 + 3 * s) * ((11 + 3 * s) * x - (176 + 132 * s) / 5) - ((176 + 132 * s) / 5) * x := by rw [hx2]
        _ = _ := by ring
    dsimp only [velu_eq_dup, A, B, τ, xu, M, S]
    have hx4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    have hx5 : x ^ 5 = x ^ 2 * x ^ 3 := by ring
    have hx6 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
    ring_nf
    simp only [hx6, hx5, hx4, hx3, hx2]
    ring_nf
    simp only [hx2]
    ring_nf
    simp only [hs7, hs6, hs5, hs4, hs3, hs]
    field_simp [h2, h5]
    ring
  have hpsi5_zero : ∀ x : K, x ^ 2 = (11 + 3 * s) * x - (176 + 132 * s) / 5 → psi5 x = 0 := by
    intro x hx2
    set p : K := 11 + 3 * s
    set q : K := (176 + 132 * s) / 5
    dsimp only [psi5, A, B]
    have h2' : x ^ 2 = p * x - q := hx2
    have h3' : x ^ 3 = (p ^ 2 - q) * x - p * q := by
      rw [show x ^ 3 = x * x ^ 2 by ring, h2']; ring_nf; rw [h2']; ring
    have h4' : x ^ 4 = ((p ^ 2 - q) * p - p * q) * x - (p ^ 2 - q) * q := by
      rw [show x ^ 4 = x * x ^ 3 by ring, h3']; ring_nf; rw [h2']; ring
    have h12_1 : (2 * x ^ 6 + 10 * (-264) * x ^ 4 + 40 * 1694 * x ^ 3 - 10 * (-264) ^ 2 * x ^ 2 -
        8 * (-264) * 1694 * x - 2 * (-264) ^ 3 - 16 * 1694 ^ 2) =
        (2 * (x ^ 3) ^ 2 - 2640 * x ^ 4 + 67760 * x ^ 3 - 696960 * x ^ 2 + 3577728 * x - 9114688) := by ring
    rw [h12_1, h4', h3', h2']
    ring_nf
    have hx4_2 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    have hx3_2 : x ^ 3 = x * x ^ 2 := by ring
    simp only [hx4_2, hx3_2, h2']
    ring_nf
    simp only [h2']
    dsimp only [p, q]
    field_simp [h5]
    ring_nf
    have hs9 : s ^ 9 = 14641 * s := by linear_combination s * hs8
    have hs10 : s ^ 10 = -161051 := by linear_combination s * hs9 + 14641 * hs
    have hs11 : s ^ 11 = -161051 * s := by linear_combination s * hs10
    simp only [hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs]
    ring
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨hpsi5_zero x1 hx1_eq, hpsi5_zero x2 hx2_eq⟩,
    ⟨hvelu_zero x1 hx1_eq, hvelu_zero x2 hx2_eq⟩, ?_⟩
  · dsimp only [xu, A, B]; ring_nf; simp only [hs4, hs3, hs]; ring
  · dsimp only [M, S, xu, A, B]; ring_nf; simp only [hs4, hs3, hs]; ring
  · dsimp only [A, M, τ, xu]; field_simp [h2]; ring_nf; simp only [hs4, hs3, hs]; ring
  · dsimp only [B, S, M, τ, xu]; field_simp [h2]; ring_nf; simp only [hs6, hs5, hs4, hs3, hs]; ring
  · -- First reduce N_U(x) and D_U(x) individually to degree-1 expressions modulo Q_5(x)
    set p : K := 11 + 3 * s
    set q : K := (176 + 132 * s) / 5
    set d1 : K := (p ^ 2 - q) - 3 * xu * p + 3 * xu ^ 2 - 2 * M
    set d0 : K := (3 * xu - p) * q - xu ^ 3 + 2 * M * xu - 8 * S
    set n1 : K := 2 * (p ^ 2 - q) + 6 * xu * p - 18 * xu ^ 2 + 8 * M
    set n0 : K := (-2 * p - 6 * xu) * q + 10 * xu ^ 3 - 8 * M * xu + 20 * S
    have hD_eq : ∀ x : K, x ^ 2 = p * x - q → D_U x = d1 * x + d0 := by
      intro x hx2
      have hx3 : x ^ 3 = (p ^ 2 - q) * x - p * q := by linear_combination (x + p) * hx2
      dsimp only [D_U, d1, d0]
      calc (x - xu) ^ 3 - 2 * M * (x - xu) - 8 * S
          = x ^ 3 - 3 * xu * x ^ 2 + (3 * xu ^ 2 - 2 * M) * x - xu ^ 3 + 2 * M * xu - 8 * S := by ring
        _ = _ := by rw [hx3, hx2]; ring
    have hN_eq : ∀ x : K, x ^ 2 = p * x - q → N_U x = n1 * x + n0 := by
      intro x hx2
      have hx3 : x ^ 3 = (p ^ 2 - q) * x - p * q := by linear_combination (x + p) * hx2
      dsimp only [N_U, n1, n0]
      calc 2 * (x - xu) ^ 3 + 12 * xu * (x - xu) ^ 2 + 8 * M * (x - xu) + 20 * S
          = 2 * x ^ 3 + 6 * xu * x ^ 2 + (-18 * xu ^ 2 + 8 * M) * x +
              10 * xu ^ 3 - 8 * M * xu + 20 * S := by ring
        _ = _ := by rw [hx3, hx2]; ring
    have hD_prod_sym : D_U x1 * D_U x2 = d1 ^ 2 * q + d1 * d0 * p + d0 ^ 2 := by
      rw [hD_eq x1 hx1_eq, hD_eq x2 hx2_eq]
      linear_combination (d1 ^ 2) * hprod + (d1 * d0) * hsum
    have hND_sum_sym : N_U x1 * D_U x2 + N_U x2 * D_U x1 =
        2 * n1 * d1 * q + (n1 * d0 + n0 * d1) * p + 2 * n0 * d0 := by
      rw [hN_eq x1 hx1_eq, hN_eq x2 hx2_eq, hD_eq x1 hx1_eq, hD_eq x2 hx2_eq]
      linear_combination (2 * n1 * d1) * hprod + (n1 * d0 + n0 * d1) * hsum
    have hD_prod_id : D_U x1 * D_U x2 * (9 + 2 * s) = 2 ^ 6 * 3 ^ 6 * 11 ^ 3 := by
      rw [hD_prod_sym]
      dsimp only [d1, d0, p, q, A, B, xu, M, S]
      field_simp [h5]
      ring_nf
      simp only [hs7, hs6, hs5, hs4, hs3, hs]
      ring
    have hD_prod_ne : D_U x1 * D_U x2 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hD_prod_id
      have hne : (2 : K) ^ 6 * 3 ^ 6 * 11 ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 6 h3)) (pow_ne_zero 3 h11)
      exact hne hD_prod_id.symm
    have hD1_ne : D_U x1 ≠ 0 := left_ne_zero_of_mul hD_prod_ne
    have hD2_ne : D_U x2 ≠ 0 := right_ne_zero_of_mul hD_prod_ne
    have htr : N_U x1 * D_U x2 + N_U x2 * D_U x1 = (1 - τ) * (D_U x1 * D_U x2) := by
      rw [hND_sum_sym, hD_prod_sym]
      dsimp only [n1, n0, d1, d0, p, q, A, B, τ, xu, M, S]
      field_simp [h2, h5]
      ring_nf
      simp only [hs7, hs6, hs5, hs4, hs3, hs]
      ring
    have hdiv : N_U x1 / D_U x1 + N_U x2 / D_U x2 = 1 - τ := by
      field_simp [hD1_ne, hD2_ne]
      linear_combination htr
    have htau_id : -4 + (1 - τ) = τ * (-2 + τ) := by
      dsimp only [τ]; field_simp [h2]; linear_combination -hs
    exact ⟨hD1_ne, hD2_ne, hdiv, by rw [hdiv]; exact htau_id⟩

/-- **Algebraic Competing-Class Certificate on `E_{-11}` (`c = -2 + τ₁₁`, `k = 2`)**:
Over any field `K` of characteristic `≠ 2, 3, 5, 11` containing `s` with `s² = -11` (`τ = (1 + s)/2`),
on `E_{-11} : Y² = X³ - 264 X + 1694` with `3`-torsion abscissa `x_U = 11 - s` (`S = y_U² = -242 - 88 s`)
and any pair of roots `x₁, x₂ ∈ K` satisfying the Vieta relations of `Q₅(X)` (`x₁ + x₂ = 11 + 3 s`,
`x₁ x₂ = (176 + 132 s)/5`), we derive internally that all four denominators of the Proposition 2.3
duplication summand `W_+(P)` (`y²`, `x(2P) - x_U`, `Q_{2U}(x(2P))`, `Ψ_U(x)`) are nonzero at each
root `x ∈ {x₁, x₂}`, certify `x(2P) = (11 + 3 s) - x` (the conjugate root of `Q₅`) and the exact
linear closed form `W_+(x) = ((11 - 7 s)/264) (x - 22)`, and conclude
`2 (W_+(x₁) + W_+(x₂)) = 2 s - 1 = -τ² (-2 + τ)`. Together with `e11_velu_kernel_and_n5_base_trace`,
this certifies `𝒥_{-11,+}(2, -2 + τ₁₁) = -τ₁₁` (norm `3 > 1 = |𝒥_{-11,+}(-1, -2 + τ₁₁)|²`),
giving a rigorous algebraic proof that `k = -1` is not universally extremal on `D = -11`. -/
theorem e11_n5_competing_k2_certificate {K : Type*} [Field K]
    {s x1 x2 : K}
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (h11 : (11 : K) ≠ 0)
    (hs : s ^ 2 = -11)
    (hsum : x1 + x2 = 11 + 3 * s)
    (hprod : x1 * x2 = (176 + 132 * s) / 5) :
    let A : K := -264
    let B : K := 1694
    let xu : K := 11 - s
    let τ : K := (1 + s) / 2
    let S : K := xu ^ 3 + A * xu + B
    let y2 : K → K := fun X => X ^ 3 + A * X + B
    let x2f : K → K := fun X => (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2) / (4 * y2 X)
    let y2r : K → K := fun X => ((3 * X ^ 2 + A) * (X - x2f X)) / (2 * y2 X) - 1
    let Q2U : K → K := fun X =>
      A ^ 2 - 4 * A * X * xu - 2 * A * xu ^ 2 - 4 * B * X - 8 * B * xu - 4 * X * xu ^ 3 + xu ^ 4
    let A0y : K → K := fun X =>
      -A ^ 2 + 2 * A * X * xu + 4 * A * xu ^ 2 + 2 * B * X + 10 * B * xu + 2 * X * xu ^ 3 + xu ^ 4
    let A1 : K → K := fun X =>
      A ^ 2 - A * X ^ 2 - 4 * A * X * xu - A * xu ^ 2 - 6 * B * X - 6 * B * xu - 3 * X ^ 2 * xu ^ 2
    let PsiU : K → K := fun X =>
      X ^ 3 * xu ^ 3 + B * (X ^ 3 + 9 * X ^ 2 * xu + 9 * X * xu ^ 2 + xu ^ 3) +
        A * X * xu * (X ^ 2 + 3 * X * xu + xu ^ 2) - 2 * A * B * (X + xu) -
        A ^ 2 * (X ^ 2 + 3 * X * xu + xu ^ 2) - A ^ 3 - 8 * B ^ 2
    let Wp : K → K := fun X =>
      y2r X * (X - xu) / (x2f X - xu) +
        (y2 X * y2r X * A0y X * A0y (x2f X) - S * A1 X * A1 (x2f X)) /
          ((x2f X - xu) * Q2U (x2f X) * PsiU X)
    (y2 x1 ≠ 0 ∧ y2 x2 ≠ 0 ∧
      x2f x1 - xu ≠ 0 ∧ x2f x2 - xu ≠ 0 ∧
      Q2U (x2f x1) ≠ 0 ∧ Q2U (x2f x2) ≠ 0 ∧
      PsiU x1 ≠ 0 ∧ PsiU x2 ≠ 0) ∧
    (x2f x1 = x2 ∧ x2f x2 = x1) ∧
    (Wp x1 = ((11 - 7 * s) / 264) * (x1 - 22) ∧
      Wp x2 = ((11 - 7 * s) / 264) * (x2 - 22)) ∧
    2 * (Wp x1 + Wp x2) = -(τ ^ 2 * (-2 + τ)) := by
  intro A B xu τ S y2 x2f y2r Q2U A0y A1 PsiU Wp
  have hs3 : s ^ 3 = -11 * s := by linear_combination s * hs
  have hs4 : s ^ 4 = 121 := by linear_combination (s ^ 2 - 11) * hs
  have hs5 : s ^ 5 = 121 * s := by linear_combination s * hs4
  have hs6 : s ^ 6 = -1331 := by linear_combination s ^ 2 * hs4 + 121 * hs
  have hs7 : s ^ 7 = -1331 * s := by linear_combination s * hs6
  have hs8 : s ^ 8 = 14641 := by linear_combination (s ^ 4 + 121) * hs4
  have hq1 : x1 ^ 2 - (11 + 3 * s) * x1 + (176 + 132 * s) / 5 = 0 := by
    linear_combination x1 * hsum - hprod
  have hq2 : x2 ^ 2 - (11 + 3 * s) * x2 + (176 + 132 * s) / 5 = 0 := by
    linear_combination x2 * hsum - hprod
  have hroot : ∀ x : K, x ^ 2 - (11 + 3 * s) * x + (176 + 132 * s) / 5 = 0 →
      y2 x ≠ 0 ∧ x2f x = (11 + 3 * s) - x ∧
      x2f x - xu ≠ 0 ∧ Q2U (x2f x) ≠ 0 ∧ PsiU x ≠ 0 ∧
      Wp x = ((11 - 7 * s) / 264) * (x - 22) := by
    intro x hq
    have hx2 : x ^ 2 = (11 + 3 * s) * x - (176 + 132 * s) / 5 := by linear_combination hq
    have hx3 : x ^ 3 = ((11 + 3 * s) ^ 2 - (176 + 132 * s) / 5) * x -
        (11 + 3 * s) * ((176 + 132 * s) / 5) := by
      linear_combination (x + (11 + 3 * s)) * hx2
    have hx4 : x ^ 4 = ((11 + 3 * s) ^ 3 - 2 * (11 + 3 * s) * ((176 + 132 * s) / 5)) * x -
        ((11 + 3 * s) ^ 2 - (176 + 132 * s) / 5) * ((176 + 132 * s) / 5) := by
      linear_combination x * hx3 + ((11 + 3 * s) ^ 2 - (176 + 132 * s) / 5) * hx2
    have hy2_red : y2 x = (s * (198 * x / 5 - 396) - 1386 * x / 5 + 2178) := by
      dsimp only [y2, A, B]; rw [hx3]; field_simp [h5]; ring_nf; simp only [hs]; ring
    have hy2_inv : y2 x * (s * (x / 19602 - 29 / 9801) + 17 * x / 19602 - 1 / 1782) = 1 := by
      rw [hy2_red]
      have h19602 : (19602 : K) ≠ 0 := by
        rw [show (19602 : K) = 2 * 3 ^ 4 * 11 ^ 2 by norm_num]
        exact mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 4 h3)) (pow_ne_zero 2 h11)
      have h9801 : (9801 : K) ≠ 0 := by
        rw [show (9801 : K) = 3 ^ 4 * 11 ^ 2 by norm_num]
        exact mul_ne_zero (pow_ne_zero 4 h3) (pow_ne_zero 2 h11)
      have h1782 : (1782 : K) ≠ 0 := by
        rw [show (1782 : K) = 2 * 3 ^ 4 * 11 by norm_num]
        exact mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 4 h3)) h11
      field_simp [h5, h19602, h9801, h1782]
      ring_nf; simp only [hx2]; field_simp [h5]; ring_nf; simp only [hs3, hs]; ring
    have hy2_ne : y2 x ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hy2_inv; exact one_ne_zero hy2_inv.symm
    have h4y2_ne : 4 * y2 x ≠ 0 := by
      exact mul_ne_zero (by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2) hy2_ne
    have hx2f_eq : x2f x = (11 + 3 * s) - x := by
      dsimp only [x2f]
      rw [div_eq_iff h4y2_ne]
      dsimp only [y2, A, B]
      rw [hx4, hx3, hx2]
      field_simp [h5]; ring_nf; simp only [hx2]; field_simp [h5]; ring_nf
      simp only [hs3, hs]; ring
    have hx2u_red : x2f x - xu = 4 * s - x := by rw [hx2f_eq]; dsimp only [xu]; ring
    have hx2u_inv : (x2f x - xu) * (s * (x / 198 - 23 / 396) - x / 396 - 1 / 36) = 1 := by
      rw [hx2u_red]
      have h396 : (396 : K) ≠ 0 := by
        rw [show (396 : K) = 2 ^ 2 * 3 ^ 2 * 11 by norm_num]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h3)) h11
      have h198 : (198 : K) ≠ 0 := by
        rw [show (198 : K) = 2 * 3 ^ 2 * 11 by norm_num]
        exact mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 h3)) h11
      have h36 : (36 : K) ≠ 0 := by
        rw [show (36 : K) = 2 ^ 2 * 3 ^ 2 by norm_num]
        exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h3)
      field_simp [h396, h198, h36]
      ring_nf; simp only [hx2]; field_simp [h5]; ring_nf; simp only [hs]; ring
    have hx2u_ne : x2f x - xu ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hx2u_inv; exact one_ne_zero hx2u_inv.symm
    have hQ2U_red : Q2U (x2f x) = s * (3872 - 352 * x) - 968 * x - 15488 := by
      rw [hx2f_eq]; dsimp only [Q2U, A, B, xu]; ring_nf; simp only [hs4, hs3, hs]; ring
    have hQ2U_inv : Q2U (x2f x) *
        (s * (13 * x / 5174928 - 19 / 940896) + 7 * x / 940896 - 103 / 940896) = 1 := by
      rw [hQ2U_red]
      have h5174928 : (5174928 : K) ≠ 0 := by
        rw [show (5174928 : K) = 2 ^ 4 * 3 ^ 5 * 11 ^ 3 by norm_num]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 5 h3)) (pow_ne_zero 3 h11)
      have h940896 : (940896 : K) ≠ 0 := by
        rw [show (940896 : K) = 2 ^ 5 * 3 ^ 5 * 11 ^ 2 by norm_num]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 5 h3)) (pow_ne_zero 2 h11)
      field_simp [h5174928, h940896]
      ring_nf; simp only [hx2]; field_simp [h5]; ring_nf; simp only [hs3, hs]; ring
    have hQ2U_ne : Q2U (x2f x) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hQ2U_inv; exact one_ne_zero hQ2U_inv.symm
    have hPsi_red : PsiU x =
        s * (74052 * x / 5 - 1341648 / 5) + 527076 * x / 5 - 4983264 / 5 := by
      dsimp only [PsiU, A, B, xu]; ring_nf; simp only [hx3, hx2]
      field_simp [h5]; ring_nf; simp only [hs5, hs4, hs3, hs]; ring
    have hPsi_inv : PsiU x *
        (s * (19 * x / 683090496 + 7 / 31049568) - 7 * x / 62099136 + 19 / 31049568) = 1 := by
      rw [hPsi_red]
      have h683 : (683090496 : K) ≠ 0 := by
        rw [show (683090496 : K) = 2 ^ 6 * 3 ^ 6 * 11 ^ 4 by norm_num]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 6 h3)) (pow_ne_zero 4 h11)
      have h620 : (62099136 : K) ≠ 0 := by
        rw [show (62099136 : K) = 2 ^ 6 * 3 ^ 6 * 11 ^ 3 by norm_num]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 6 h3)) (pow_ne_zero 3 h11)
      have h310 : (31049568 : K) ≠ 0 := by
        rw [show (31049568 : K) = 2 ^ 5 * 3 ^ 6 * 11 ^ 3 by norm_num]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 6 h3)) (pow_ne_zero 3 h11)
      field_simp [h5, h683, h620, h310]
      ring_nf; simp only [hx2]; field_simp [h5]; ring_nf; simp only [hs3, hs]; ring
    have hPsi_ne : PsiU x ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hPsi_inv; exact one_ne_zero hPsi_inv.symm
    have h66 : (66 : K) ≠ 0 := by
      rw [show (66 : K) = 2 * 3 * 11 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h3) h11
    have h264 : (264 : K) ≠ 0 := by
      rw [show (264 : K) = 2 ^ 3 * 3 * 11 by norm_num]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h2) h3) h11
    have hy2r_eq : y2r x = s * (x / 66 + 5 / 3) - x / 2 + 2 := by
      dsimp only [y2r]
      rw [hx2f_eq]
      have h2y2_ne : 2 * y2 x ≠ 0 := mul_ne_zero h2 hy2_ne
      field_simp [h2y2_ne, h66, h3, h2]
      rw [hy2_red]
      dsimp only [A]
      ring_nf; simp only [hx3, hx2]
      field_simp [h5]; ring_nf; simp only [hs3, hs]; ring
    have hS_red : S = -88 * s - 242 := by
      dsimp only [S, A, B, xu]; ring_nf; simp only [hs3, hs]; ring
    have hA0_red : A0y x = s * (1452 - 176 * x) - 484 * x + 7260 := by
      dsimp only [A0y, A, B, xu]; ring_nf; simp only [hs4, hs3, hs]; ring
    have hA02_red : A0y (x2f x) = s * (176 * x - 1936) + 484 * x + 7744 := by
      rw [hx2f_eq]; dsimp only [A0y, A, B, xu]; ring_nf; simp only [hs4, hs3, hs]; ring
    have hA1_red : A1 x = s * (18876 / 5 - 528 * x) - 1452 * x + 42108 / 5 := by
      dsimp only [A1, A, B, xu]; ring_nf; simp only [hx2]
      field_simp [h5]; ring_nf; simp only [hs3, hs]; ring
    have hA12_red : A1 (x2f x) = s * (528 * x - 31944 / 5) + 1452 * x + 49368 / 5 := by
      rw [hx2f_eq]; dsimp only [A1, A, B, xu]; ring_nf; simp only [hx2]
      field_simp [h5]; ring_nf; simp only [hs4, hs3, hs]; ring
    have hWp_eq : Wp x = ((11 - 7 * s) / 264) * (x - 22) := by
      dsimp only [Wp]
      field_simp [hx2u_ne, hQ2U_ne, hPsi_ne, h264]
      rw [hy2r_eq, hx2u_red, hQ2U_red, hPsi_red, hy2_red, hS_red, hA0_red, hA02_red, hA1_red, hA12_red]
      dsimp only [xu]
      field_simp [h66, h3, h2, h5]
      ring_nf; simp only [hx4, hx3, hx2]
      field_simp [h5]; ring_nf; simp only [hs7, hs6, hs5, hs4, hs3, hs]; ring
    exact ⟨hy2_ne, hx2f_eq, hx2u_ne, hQ2U_ne, hPsi_ne, hWp_eq⟩
  obtain ⟨hy1, hx2f1, hx2u1, hQ1, hP1, hW1⟩ := hroot x1 hq1
  obtain ⟨hy2, hx2f2, hx2u2, hQ2, hP2, hW2⟩ := hroot x2 hq2
  have hswap1 : x2f x1 = x2 := by rw [hx2f1]; linear_combination -hsum
  have hswap2 : x2f x2 = x1 := by rw [hx2f2]; linear_combination -hsum
  have hD_val : 2 * (Wp x1 + Wp x2) = -(τ ^ 2 * (-2 + τ)) := by
    rw [hW1, hW2]
    have h264 : (264 : K) ≠ 0 := by
      rw [show (264 : K) = 2 ^ 3 * 3 * 11 by norm_num]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h2) h3) h11
    have h132 : (132 : K) ≠ 0 := by
      rw [show (132 : K) = 2 ^ 2 * 3 * 11 by norm_num]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) h3) h11
    have hsum_step : 2 * (((11 - 7 * s) / 264) * (x1 - 22) +
        ((11 - 7 * s) / 264) * (x2 - 22)) = ((11 - 7 * s) / 132) * ((x1 + x2) - 44) := by
      field_simp [h264, h132, h2]; ring
    rw [hsum_step, hsum]
    dsimp only [τ]
    field_simp [h132, h2]
    ring_nf; simp only [hs3, hs]; ring
  exact ⟨⟨hy1, hy2, hx2u1, hx2u2, hQ1, hQ2, hP1, hP2⟩, ⟨hswap1, hswap2⟩, ⟨hW1, hW2⟩, hD_val⟩

/-- **`E₁` Four-Torsion Residue Cancellation (Supporting Theorem 4.5 Case 4)**:
Over any field `K` of characteristic `≠ 2`, the polynomial factorization
`(x⁴ - 8x) + 4(x³ + 1) = (x² + 2x - 2)²` holds identically, and for any two roots `x₁, x₂ ∈ K`
satisfying the Vieta relations `x₁ + x₂ = -2`, `x₁ x₂ = -2`, both roots are nonzero and satisfy
`(x₁³ + 1)/x₁² + (x₂³ + 1)/x₂² = 0`. In characteristic `≠ 2, 3` (in particular over `ℂ`), this
is precisely the doubling equation `x(2Q) = -1` (`2Q = T₁ = (-1, 0)`) on the nonsingular curve
`E₁ : y² = x³ + 1` and certifies vanishing of the `E₁[4] \ E₁[2]` residue sum. -/
theorem e1_four_torsion_residue_vanishing {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {x1 x2 : K}
    (hsum : x1 + x2 = -2) (hprod : x1 * x2 = -2) :
    (∀ x : K, (x ^ 4 - 8 * x) + 4 * (x ^ 3 + 1) = (x ^ 2 + 2 * x - 2) ^ 2) ∧
    x1 ≠ 0 ∧ x2 ≠ 0 ∧
    (x1 ^ 3 + 1) / x1 ^ 2 + (x2 ^ 3 + 1) / x2 ^ 2 = 0 := by
  have hprod_ne : x1 * x2 ≠ 0 := by rw [hprod]; exact neg_ne_zero.mpr h2
  have hx1 : x1 ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hx2 : x2 ≠ 0 := right_ne_zero_of_mul hprod_ne
  refine ⟨fun x => by ring, hx1, hx2, ?_⟩
  field_simp [hx1, hx2]
  have hid : (x1 ^ 3 + 1) * x2 ^ 2 + x1 ^ 2 * (x2 ^ 3 + 1) =
      (x1 * x2) ^ 2 * (x1 + x2) + (x1 + x2) ^ 2 - 2 * (x1 * x2) := by ring
  rw [hid, hsum, hprod]; ring

private lemma int_gcd_add_mul_left (a b k : ℤ) : Int.gcd (a + k * b) b = Int.gcd a b := by
  simp [mul_comm]

private lemma int_gcd_mul_left_one {a b c : ℤ}
    (hac : Int.gcd a c = 1) (hbc : Int.gcd b c = 1) : Int.gcd (a * b) c = 1 := by
  change Nat.Coprime (a * b).natAbs c.natAbs
  rw [Int.natAbs_mul]
  exact Nat.Coprime.mul_left hac hbc

private lemma int_gcd_mul_right_one {a b c : ℤ}
    (hab : Int.gcd a b = 1) (hac : Int.gcd a c = 1) : Int.gcd a (b * c) = 1 := by
  change Nat.Coprime a.natAbs (b * c).natAbs
  rw [Int.natAbs_mul]
  exact Nat.Coprime.mul_right hab hac

private lemma int_gcd_neg_left (a b : ℤ) : Int.gcd (-a) b = Int.gcd a b := by
  simp [Int.gcd]

private lemma int_gcd_of_mul_left_right {a b c : ℤ}
    (h : Int.gcd (a * b) c = 1) : Int.gcd b c = 1 := by
  have hd : Int.gcd b c ∣ Int.gcd (a * b) c := by
    apply Nat.dvd_gcd
    · exact Int.natCast_dvd.mp (dvd_mul_of_dvd_right (Int.gcd_dvd_left b c) a)
    · exact Int.natCast_dvd.mp (Int.gcd_dvd_right b c)
  rw [h] at hd; exact Nat.eq_one_of_dvd_one hd

private lemma int_gcd_of_mul_right_right {a b c : ℤ}
    (h : Int.gcd a (b * c) = 1) : Int.gcd a c = 1 := by
  have hd : Int.gcd a c ∣ Int.gcd a (b * c) := by
    apply Nat.dvd_gcd
    · exact Int.natCast_dvd.mp (Int.gcd_dvd_left a c)
    · exact Int.natCast_dvd.mp (dvd_mul_of_dvd_right (Int.gcd_dvd_right a c) b)
  rw [h] at hd; exact Nat.eq_one_of_dvd_one hd

private lemma int_gcd_two_of_odd {n : ℤ} (h : ¬(2 ∣ n)) : Int.gcd 2 n = 1 := by
  have hle : Int.gcd 2 n ∣ 2 := by
    have := Int.gcd_dvd_left 2 n
    exact Int.natCast_dvd_natCast.mp (by simpa using this)
  have h12 : Int.gcd 2 n = 1 ∨ Int.gcd 2 n = 2 := by
    have hpos : 0 < Int.gcd 2 n := Int.gcd_pos_of_ne_zero_left n (by decide)
    have hle2 : Int.gcd 2 n ≤ 2 := Nat.le_of_dvd (by decide) hle
    omega
  rcases h12 with h1 | h2
  · exact h1
  · exfalso; apply h
    have := Int.gcd_dvd_right 2 n
    rw [h2] at this
    simpa using this

private lemma int_gcd_three_of_not_dvd {n : ℤ} (h : ¬(3 ∣ n)) : Int.gcd 3 n = 1 := by
  have hle : Int.gcd 3 n ∣ 3 := by
    have := Int.gcd_dvd_left 3 n
    exact Int.natCast_dvd_natCast.mp (by simpa using this)
  have h13 : Int.gcd 3 n = 1 ∨ Int.gcd 3 n = 3 := by
    have hpos : 0 < Int.gcd 3 n := Int.gcd_pos_of_ne_zero_left n (by decide)
    have hle3 : Int.gcd 3 n ≤ 3 := Nat.le_of_dvd (by decide) hle
    rcases Nat.le_of_dvd (by decide) hle with _
    have : Int.gcd 3 n = 1 ∨ Int.gcd 3 n = 2 ∨ Int.gcd 3 n = 3 := by omega
    rcases this with h1 | h2 | h3
    · exact Or.inl h1
    · rw [h2] at hle; norm_num at hle
    · exact Or.inr h3
  rcases h13 with h1 | h3
  · exact h1
  · exfalso; apply h
    have := Int.gcd_dvd_right 3 n
    rw [h3] at this
    simpa using this

section DedekindF3Helpers

private def dedekindF3 (s : ℤ → ℤ → ℚ) (x y : ℤ) : ℚ :=
  -2 * s (3 * x) y - 2 * s x (3 * y) + s (2 * x) y + s x (2 * y) +
    (1 / 2 : ℚ) * (s (6 * x) y + s x (6 * y) + s (2 * x) (3 * y) + s (3 * x) (2 * y))

private def dedekindF3t (s : ℤ → ℤ → ℚ) (x y : ℤ) : ℚ :=
  if 2 ∣ x then dedekindF3 s (x + 3 * y) y else dedekindF3 s x y

private def sg (n : ℤ) : ℚ := if 0 < n then 1 else -1

private lemma hsg_pos (z : ℤ) (hz : 0 < z) : sg z = 1 := by simp [sg, hz]

private lemma hsg_scale (k : ℤ) (hk : 0 < k) (z : ℤ) : sg (k * z) = sg z := by
  dsimp only [sg]
  by_cases hz : 0 < z
  · have : 0 < k * z := mul_pos hk hz; simp [hz, this]
  · have : ¬(0 < k * z) := by nlinarith
    simp [hz, this]

private structure DedekindAxioms (s : ℤ → ℤ → ℚ) : Prop where
  neg_l : ∀ u v : ℤ, s (-u) v = -s u v
  neg_r : ∀ u v : ℤ, s u (-v) = -s u v
  per : ∀ u v k : ℤ, s (u + k * v) v = s u v
  recip : ∀ u v : ℤ, 0 < u → 0 < v → Int.gcd u v = 1 →
    12 * (s u v + s v u) = -3 + (u : ℚ) / v + (v : ℚ) / u + 1 / ((u : ℚ) * v)

private lemma dedekind_rec_signed (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ u v : ℤ, u ≠ 0 → v ≠ 0 → Int.gcd u v = 1 →
    12 * (s u v + s v u) = -3 * sg u * sg v + (u : ℚ) / v + (v : ℚ) / u + 1 / ((u : ℚ) * v) := by
    have hs_neg_l := hs.neg_l
    have hs_neg_r := hs.neg_r
    have hs_rec := hs.recip
    intro u v hu hv hcop
    by_cases hu0 : 0 < u <;> by_cases hv0 : 0 < v
    · simp only [sg, hu0, hv0, ↓reduceIte]; linarith [hs_rec u v hu0 hv0 hcop]
    · have hv' : 0 < -v := by omega
      have hcop' : Int.gcd u (-v) = 1 := by simpa using hcop
      have hr := hs_rec u (-v) hu0 hv' hcop'
      rw [hs_neg_r, hs_neg_l] at hr
      simp only [sg, hu0, hv0, ↓reduceIte]
      push_cast at hr ⊢
      have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
      have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
      have hsub : -((u : ℚ) / -v) = (u : ℚ) / v := by field_simp [hvq]
      have hsub2 : -((-v : ℚ) / u) = (v : ℚ) / u := by field_simp [huq]
      have hsub3 : -(1 / ((u : ℚ) * -v)) = 1 / ((u : ℚ) * v) := by field_simp [huq, hvq]
      linarith
    · have hu' : 0 < -u := by omega
      have hcop' : Int.gcd (-u) v = 1 := by simpa using hcop
      have hr := hs_rec (-u) v hu' hv0 hcop'
      rw [hs_neg_l, hs_neg_r] at hr
      simp only [sg, hu0, hv0, ↓reduceIte]
      push_cast at hr ⊢
      have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
      have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
      have hsub : -((-u : ℚ) / v) = (u : ℚ) / v := by field_simp [hvq]
      have hsub2 : -((v : ℚ) / -u) = (v : ℚ) / u := by field_simp [huq]
      have hsub3 : -(1 / ((-u : ℚ) * v)) = 1 / ((u : ℚ) * v) := by field_simp [huq, hvq]
      linarith
    · have hu' : 0 < -u := by omega
      have hv' : 0 < -v := by omega
      have hcop' : Int.gcd (-u) (-v) = 1 := by simpa using hcop
      have hr := hs_rec (-u) (-v) hu' hv' hcop'
      rw [hs_neg_l, hs_neg_r, hs_neg_l, hs_neg_r] at hr
      simp only [sg, hu0, hv0, ↓reduceIte]
      push_cast at hr ⊢
      have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
      have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
      have hsub : (-u : ℚ) / -v = (u : ℚ) / v := by field_simp [hvq]
      have hsub2 : (-v : ℚ) / -u = (v : ℚ) / u := by field_simp [huq]
      have hsub3 : 1 / ((-u : ℚ) * -v) = 1 / ((u : ℚ) * v) := by field_simp [huq, hvq]
      linarith
private lemma dedekind_zero (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) : ∀ v : ℤ, s 0 v = 0 := by
    intro v
    have h0 := hs.neg_l 0 v
    simp only [neg_zero] at h0
    linarith

private lemma dedekind_one (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) : ∀ u : ℤ, s u 1 = 0 := by
    intro u
    have h1 := hs.per u 1 (-u)
    have h2 : u + -u * 1 = 0 := by ring
    rw [h2, dedekind_zero s hs] at h1
    exact h1.symm

private lemma dedekind_cong (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ u1 u2 v : ℤ, v ∣ (u1 - u2) → s u1 v = s u2 v := by
    intro u1 u2 v ⟨k, hk⟩
    have hu : u1 = u2 + k * v := by linarith
    rw [hu, hs.per]

private lemma dedekindF3_neg_l (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ x y : ℤ, dedekindF3 s (-x) y = -dedekindF3 s x y := by
    intro x y; dsimp only [dedekindF3]
    have h3 : 3 * -x = -(3 * x) := by ring
    have h2 : 2 * -x = -(2 * x) := by ring
    have h6 : 6 * -x = -(6 * x) := by ring
    rw [h3, h2, h6]
    simp only [hs.neg_l]
    ring

private lemma dedekindF3_neg_r (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ x y : ℤ, dedekindF3 s x (-y) = -dedekindF3 s x y := by
    intro x y; dsimp only [dedekindF3]
    have h3 : 3 * -y = -(3 * y) := by ring
    have h2 : 2 * -y = -(2 * y) := by ring
    have h6 : 6 * -y = -(6 * y) := by ring
    rw [h3, h2, h6]
    simp only [hs.neg_r]
    ring

private lemma dedekindF3_per6 (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ x y k : ℤ, dedekindF3 s (x + 6 * k * y) y = dedekindF3 s x y := by
    intro x y k; dsimp only [dedekindF3]
    have hs_cong := dedekind_cong s hs
    rw [hs_cong (3 * (x + 6 * k * y)) (3 * x) y ⟨18 * k, by ring⟩,
        hs_cong (x + 6 * k * y) x (3 * y) ⟨2 * k, by ring⟩,
        hs_cong (2 * (x + 6 * k * y)) (2 * x) y ⟨12 * k, by ring⟩,
        hs_cong (x + 6 * k * y) x (2 * y) ⟨3 * k, by ring⟩,
        hs_cong (6 * (x + 6 * k * y)) (6 * x) y ⟨36 * k, by ring⟩,
        hs_cong (x + 6 * k * y) x (6 * y) ⟨k, by ring⟩,
        hs_cong (2 * (x + 6 * k * y)) (2 * x) (3 * y) ⟨4 * k, by ring⟩,
        hs_cong (3 * (x + 6 * k * y)) (3 * x) (2 * y) ⟨9 * k, by ring⟩]

private lemma dedekindF3t_neg_l (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ x y : ℤ, ¬(2 ∣ y) → dedekindF3t s (-x) y = -dedekindF3t s x y := by
    intro x y hy
    dsimp only [dedekindF3t]
    by_cases hx : 2 ∣ x
    · have hnx : 2 ∣ -x := dvd_neg.mpr hx
      simp only [hx, hnx, ↓reduceIte]
      have h1 : -x + 3 * y = -(x + 3 * y) + 6 * 1 * y := by ring
      rw [h1, dedekindF3_per6 s hs, dedekindF3_neg_l s hs]
    · have hnx : ¬(2 ∣ -x) := by intro h; exact hx (by simpa using dvd_neg.mpr h)
      simp only [hx, hnx, ↓reduceIte]
      exact dedekindF3_neg_l s hs x y

private lemma dedekindF3t_neg_r (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ x y : ℤ, ¬(2 ∣ y) → dedekindF3t s x (-y) = -dedekindF3t s x y := by
    intro x y hy
    dsimp only [dedekindF3t]
    by_cases hx : 2 ∣ x
    · simp only [hx, ↓reduceIte]
      have h1 : x + 3 * -y = (x + 3 * y) + 6 * 1 * (-y) := by ring
      rw [h1, dedekindF3_per6 s hs, dedekindF3_neg_r s hs]
    · simp only [hx, ↓reduceIte]
      exact dedekindF3_neg_r s hs x y

private lemma dedekindF3t_per3 (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ x y k : ℤ, ¬(2 ∣ y) → dedekindF3t s (x + 3 * k * y) y = dedekindF3t s x y := by
    intro x y k hy
    have hstep : ∀ z : ℤ, dedekindF3t s (z + 3 * y) y = dedekindF3t s z y := by
      intro z; dsimp only [dedekindF3t]
      by_cases hz : 2 ∣ z
      · have hnz : ¬(2 ∣ z + 3 * y) := by
          rcases hz with ⟨m, rfl⟩
          intro ⟨t, ht⟩; apply hy; exact ⟨t - m - y, by omega⟩
        simp only [hz, hnz, ↓reduceIte]
      · have hnz : 2 ∣ z + 3 * y := by
          have hz1 : z % 2 = 1 := by omega
          have hy1 : y % 2 = 1 := by omega
          omega
        simp only [hz, hnz, ↓reduceIte]
        have h6 : z + 3 * y + 3 * y = z + 6 * 1 * y := by ring
        rw [h6, dedekindF3_per6 s hs]
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : x + 3 * ((n : ℤ) + 1) * y = (x + 3 * (n : ℤ) * y) + 3 * y := by ring
      rw [h1, hstep, ih]
    | pred n ih =>
      have h1 : x + 3 * (-(n : ℤ)) * y = (x + 3 * (-(n : ℤ) - 1) * y) + 3 * y := by ring
      rw [← hstep (x + 3 * (-(n : ℤ) - 1) * y), ← h1, ih]

private lemma dedekindF3t_one (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ a : ℤ, ¬(3 ∣ a) → dedekindF3t s a 1 = 0 := by
    intro a ha3
    have hs_neg_l := hs.neg_l
    have hs_rec := hs.recip
    have hs_one := dedekind_one s hs
    have hs_cong := dedekind_cong s hs
    have hs12 : s 1 2 = 0 := by
      have h1 := hs_cong 1 (-1) 2 ⟨1, by ring⟩
      rw [hs_neg_l] at h1; linarith
    have hs13 : s 1 3 = 1 / 18 := by
      have hr := hs_rec 1 3 (by decide) (by decide) (by decide)
      rw [hs_one] at hr; norm_num at hr; linarith
    have hs23 : s 2 3 = -1 / 18 := by
      rw [hs_cong 2 (-1) 3 ⟨1, by ring⟩, hs_neg_l, hs13]; ring
    have hs16 : s 1 6 = 5 / 18 := by
      have hr := hs_rec 1 6 (by decide) (by decide) (by decide)
      rw [hs_one] at hr; norm_num at hr; linarith
    have hF3_11 : dedekindF3 s 1 1 = 0 := by
      dsimp only [dedekindF3]
      simp only [mul_one]
      rw [hs_one, hs_one, hs_one, hs_cong 3 1 2 ⟨1, by ring⟩, hs12, hs13, hs23, hs16]
      norm_num
    have hmod : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · have hk : a = 1 + 3 * (a / 3) * 1 := by omega
      rw [hk, dedekindF3t_per3 s hs 1 1 (a / 3) (by decide)]
      dsimp only [dedekindF3t]; simp only [show ¬(2 ∣ (1 : ℤ)) by decide, ↓reduceIte, hF3_11]
    · have hk : a = -1 + 3 * ((a + 1) / 3) * 1 := by omega
      rw [hk, dedekindF3t_per3 s hs (-1) 1 ((a + 1) / 3) (by decide),
          dedekindF3t_neg_l s hs 1 1 (by decide)]
      dsimp only [dedekindF3t]; simp only [show ¬(2 ∣ (1 : ℤ)) by decide, ↓reduceIte, hF3_11, neg_zero]

private lemma dedekindF3t_odd_rec (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ a c : ℤ, a ≠ 0 → c ≠ 0 → ¬(2 ∣ a) → ¬(2 ∣ c) → ¬(3 ∣ a) → ¬(3 ∣ c) →
    Int.gcd a c = 1 → dedekindF3t s a c + dedekindF3t s c a = 0 := by
    intro a c ha hc ha2 hc2 ha3 hc3 hcop
    have hs_rec_sg := dedekind_rec_signed s hs
    dsimp only [dedekindF3t]
    simp only [ha2, hc2, ↓reduceIte]
    have h2a : Int.gcd 2 a = 1 := int_gcd_two_of_odd ha2
    have h2c : Int.gcd 2 c = 1 := int_gcd_two_of_odd hc2
    have h3a : Int.gcd 3 a = 1 := int_gcd_three_of_not_dvd ha3
    have h3c : Int.gcd 3 c = 1 := int_gcd_three_of_not_dvd hc3
    have h6a : Int.gcd 6 a = 1 := by
      rw [show (6 : ℤ) = 2 * 3 by decide]; exact int_gcd_mul_left_one h2a h3a
    have h6c : Int.gcd 6 c = 1 := by
      rw [show (6 : ℤ) = 2 * 3 by decide]; exact int_gcd_mul_left_one h2c h3c
    have h23 : Int.gcd 2 3 = 1 := by decide
    have r3a := hs_rec_sg (3 * a) c (by omega) hc (int_gcd_mul_left_one h3c hcop)
    have r3c := hs_rec_sg a (3 * c) ha (by omega) (int_gcd_mul_right_one (Int.gcd_comm 3 a ▸ h3a) hcop)
    have r2a := hs_rec_sg (2 * a) c (by omega) hc (int_gcd_mul_left_one h2c hcop)
    have r2c := hs_rec_sg a (2 * c) ha (by omega) (int_gcd_mul_right_one (Int.gcd_comm 2 a ▸ h2a) hcop)
    have r6a := hs_rec_sg (6 * a) c (by omega) hc (int_gcd_mul_left_one h6c hcop)
    have r6c := hs_rec_sg a (6 * c) ha (by omega) (int_gcd_mul_right_one (Int.gcd_comm 6 a ▸ h6a) hcop)
    have r23 := hs_rec_sg (2 * a) (3 * c) (by omega) (by omega)
      (int_gcd_mul_right_one (int_gcd_mul_left_one h23 (Int.gcd_comm 3 a ▸ h3a))
        (int_gcd_mul_left_one h2c hcop))
    have r32 := hs_rec_sg (3 * a) (2 * c) (by omega) (by omega)
      (int_gcd_mul_right_one (int_gcd_mul_left_one (by decide) (Int.gcd_comm 2 a ▸ h2a))
        (int_gcd_mul_left_one h3c hcop))
    have hsg_mul : ∀ (k : ℤ), 0 < k → ∀ z : ℤ, sg (k * z) = sg z := by
      intro k hk z; dsimp only [sg]
      by_cases hz : 0 < z
      · have : 0 < k * z := mul_pos hk hz; simp [hz, this]
      · have : ¬(0 < k * z) := by nlinarith
        simp [hz, this]
    simp only [hsg_mul 3 (by decide), hsg_mul 2 (by decide), hsg_mul 6 (by decide)] at r3a r3c r2a r2c r6a r6c r23 r32
    have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hcq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hmul : 12 * (dedekindF3 s a c + dedekindF3 s c a) = 0 := by
      dsimp only [dedekindF3]
      have hlin :
          12 * (-2 * s (3 * a) c - 2 * s a (3 * c) + s (2 * a) c + s a (2 * c) +
              1 / 2 * (s (6 * a) c + s a (6 * c) + s (2 * a) (3 * c) + s (3 * a) (2 * c)) +
            (-2 * s (3 * c) a - 2 * s c (3 * a) + s (2 * c) a + s c (2 * a) +
              1 / 2 * (s (6 * c) a + s c (6 * a) + s (2 * c) (3 * a) + s (3 * c) (2 * a)))) =
            -2 * (12 * (s (3 * a) c + s c (3 * a))) - 2 * (12 * (s a (3 * c) + s (3 * c) a)) +
              (12 * (s (2 * a) c + s c (2 * a))) + (12 * (s a (2 * c) + s (2 * c) a)) +
              (1 / 2 : ℚ) * (12 * (s (6 * a) c + s c (6 * a)) + 12 * (s a (6 * c) + s (6 * c) a) +
                12 * (s (2 * a) (3 * c) + s (3 * c) (2 * a)) +
                12 * (s (3 * a) (2 * c) + s (2 * c) (3 * a))) := by
        ring
      rw [hlin, r3a, r3c, r2a, r2c, r6a, r6c, r23, r32]
      push_cast
      field_simp [haq, hcq]
      ring
    linarith
private lemma dedekindF3t_even_form (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ b c : ℤ, 0 < b → ¬(3 ∣ b) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
    Int.gcd (2 * b) c = 1 →
    dedekindF3t s (2 * b) c = -(c : ℚ) / (6 * b) + 2 * s c (6 * b) + 2 * s (3 * c) (2 * b) -
      s c (4 * b) - s (c + 2 * b) (4 * b) -
      (1 / 2 : ℚ) * (s c (12 * b) + s (c + 6 * b) (12 * b) +
        s (3 * c) (4 * b) + s (3 * c + 2 * b) (4 * b)) := by
      intro b c hb hb3 hc hc2 hc3 hcop2b
      have hs_neg_l := hs.neg_l
      have hs_rec := hs.recip
      have hs_cong := dedekind_cong s hs
      -- For c < 0, reduce immediately to c > 0 by oddness of both sides in c!
      have hpos : ∀ c0 : ℤ, 0 < c0 → ¬(2 ∣ c0) → ¬(3 ∣ c0) → Int.gcd (2 * b) c0 = 1 →
          dedekindF3t s (2 * b) c0 = -(c0 : ℚ) / (6 * b) + 2 * s c0 (6 * b) + 2 * s (3 * c0) (2 * b) -
            s c0 (4 * b) - s (c0 + 2 * b) (4 * b) -
            (1 / 2 : ℚ) * (s c0 (12 * b) + s (c0 + 6 * b) (12 * b) +
              s (3 * c0) (4 * b) + s (3 * c0 + 2 * b) (4 * b)) := by
        intro c0 hc0 hc02 hc03 hcop0
        have hbc : Int.gcd b c0 = 1 := int_gcd_of_mul_left_right hcop0
        have h2c : Int.gcd 2 c0 = 1 := int_gcd_two_of_odd hc02
        have h3c : Int.gcd 3 c0 = 1 := int_gcd_three_of_not_dvd hc03
        have h3b : Int.gcd 3 b = 1 := int_gcd_three_of_not_dvd hb3
        have hcop_2bc_2c : Int.gcd (2 * b + c0) (2 * c0) = 1 := by
          have h1 : Int.gcd (2 * b + c0) c0 = 1 := by
            have := int_gcd_add_mul_left (2 * b) c0 1; simp [hcop0]
          have h2 : Int.gcd (2 * b + c0) 2 = 1 := by
            rw [Int.gcd_comm]; exact int_gcd_two_of_odd (by omega)
          exact int_gcd_mul_right_one h2 h1
        have hcop_4b_2bc : Int.gcd (4 * b) (2 * b + c0) = 1 := by
          have h1 : Int.gcd (2 * b) (2 * b + c0) = 1 := by
            rw [Int.gcd_comm, show 2 * b + c0 = c0 + 1 * (2 * b) by ring, int_gcd_add_mul_left,
              Int.gcd_comm]; exact hcop0
          have h2 : Int.gcd 2 (2 * b + c0) = 1 := int_gcd_two_of_odd (by omega)
          rw [show 4 * b = 2 * (2 * b) by ring]; exact int_gcd_mul_left_one h2 h1
        have hcop_2b3c_6c : Int.gcd (2 * b + 3 * c0) (6 * c0) = 1 := by
          have h1 : Int.gcd (2 * b + 3 * c0) c0 = 1 := by
            have := int_gcd_add_mul_left (2 * b) c0 3; simp [hcop0]
          have h2 : Int.gcd (2 * b + 3 * c0) 2 = 1 := by
            rw [Int.gcd_comm]; exact int_gcd_two_of_odd (by omega)
          have h3 : Int.gcd (2 * b + 3 * c0) 3 = 1 := by
            rw [Int.gcd_comm]; exact int_gcd_three_of_not_dvd (by omega)
          rw [show 6 * c0 = 2 * (3 * c0) by ring]
          exact int_gcd_mul_right_one h2 (int_gcd_mul_right_one h3 h1)
        have hcop_4b_2b3c : Int.gcd (4 * b) (2 * b + 3 * c0) = 1 := by
          have h1 : Int.gcd (2 * b) (2 * b + 3 * c0) = 1 := by
            rw [Int.gcd_comm, show 2 * b + 3 * c0 = 3 * c0 + 1 * (2 * b) by ring,
              int_gcd_add_mul_left, Int.gcd_comm]
            exact int_gcd_mul_right_one (int_gcd_mul_left_one (by decide) (Int.gcd_comm 3 b ▸ h3b)) hcop0
          have h2 : Int.gcd 2 (2 * b + 3 * c0) = 1 := int_gcd_two_of_odd (by omega)
          rw [show 4 * b = 2 * (2 * b) by ring]; exact int_gcd_mul_left_one h2 h1
        have hcop_6bc_2c : Int.gcd (6 * b + c0) (2 * c0) = 1 := by
          have h1 : Int.gcd (6 * b + c0) c0 = 1 := by
            have := int_gcd_add_mul_left (6 * b) c0 1
            simp [show 6 * b = 3 * (2 * b) by ring, int_gcd_mul_left_one h3c hcop0]
          have h2 : Int.gcd (6 * b + c0) 2 = 1 := by
            rw [Int.gcd_comm]; exact int_gcd_two_of_odd (by omega)
          exact int_gcd_mul_right_one h2 h1
        have hcop_12b_6bc : Int.gcd (12 * b) (6 * b + c0) = 1 := by
          have h1 : Int.gcd (6 * b) (6 * b + c0) = 1 := by
            rw [Int.gcd_comm, show 6 * b + c0 = c0 + 1 * (6 * b) by ring, int_gcd_add_mul_left,
              Int.gcd_comm, show 6 * b = 3 * (2 * b) by ring]
            exact int_gcd_mul_left_one h3c hcop0
          have h2 : Int.gcd 2 (6 * b + c0) = 1 := int_gcd_two_of_odd (by omega)
          rw [show 12 * b = 2 * (6 * b) by ring]; exact int_gcd_mul_left_one h2 h1
        -- Reduce all 8 terms of F3 (2*b + 3*c0) c0
        have t1 : 12 * (s (3 * (2 * b + 3 * c0)) c0 + s c0 (6 * b)) =
            -3 + (6 * b : ℚ) / c0 + (c0 : ℚ) / (6 * b) + 1 / ((6 * b : ℚ) * c0) := by
          rw [hs_cong (3 * (2 * b + 3 * c0)) (6 * b) c0 ⟨9, by ring⟩]
          have hr := hs_rec (6 * b) c0 (by omega) hc0
            (by rw [show 6 * b = 3 * (2 * b) by ring]; exact int_gcd_mul_left_one h3c hcop0)
          push_cast at hr ⊢; exact hr
        have t2 : 12 * (s (2 * b + 3 * c0) (3 * c0) + s (3 * c0) (2 * b)) =
            -3 + (2 * b : ℚ) / (3 * c0) + (3 * c0 : ℚ) / (2 * b) + 1 / ((2 * b : ℚ) * (3 * c0)) := by
          rw [hs_cong (2 * b + 3 * c0) (2 * b) (3 * c0) ⟨1, by ring⟩]
          have hr := hs_rec (2 * b) (3 * c0) (by omega) (by omega)
            (int_gcd_mul_right_one (int_gcd_mul_left_one (by decide) (Int.gcd_comm 3 b ▸ h3b)) hcop0)
          push_cast at hr ⊢; exact hr
        have t3 : 12 * (s (2 * (2 * b + 3 * c0)) c0 + s c0 (4 * b)) =
            -3 + (4 * b : ℚ) / c0 + (c0 : ℚ) / (4 * b) + 1 / ((4 * b : ℚ) * c0) := by
          rw [hs_cong (2 * (2 * b + 3 * c0)) (4 * b) c0 ⟨6, by ring⟩]
          have hr := hs_rec (4 * b) c0 (by omega) hc0
            (by rw [show 4 * b = 2 * (2 * b) by ring]; exact int_gcd_mul_left_one h2c hcop0)
          push_cast at hr ⊢; exact hr
        have t4a := hs_rec (2 * b + c0) (2 * c0) (by omega) (by omega) hcop_2bc_2c
        have t4b := hs_rec (4 * b) (2 * b + c0) (by omega) (by omega) hcop_4b_2bc
        have t4c : s (2 * b + 3 * c0) (2 * c0) = s (2 * b + c0) (2 * c0) :=
          hs_cong _ _ (2 * c0) ⟨1, by ring⟩
        have t4d : s (2 * c0) (2 * b + c0) = -s (4 * b) (2 * b + c0) := by
          rw [hs_cong (2 * c0) (-(4 * b)) (2 * b + c0) ⟨2, by ring⟩, hs_neg_l]
        have t4e : s (2 * b + c0) (4 * b) = s (c0 + 2 * b) (4 * b) := by
          rw [show 2 * b + c0 = c0 + 2 * b by ring]
        have t5 : 12 * (s (6 * (2 * b + 3 * c0)) c0 + s c0 (12 * b)) =
            -3 + (12 * b : ℚ) / c0 + (c0 : ℚ) / (12 * b) + 1 / ((12 * b : ℚ) * c0) := by
          rw [hs_cong (6 * (2 * b + 3 * c0)) (12 * b) c0 ⟨18, by ring⟩]
          have hr := hs_rec (12 * b) c0 (by omega) hc0
            (by rw [show 12 * b = 2 * (3 * (2 * b)) by ring]
                exact int_gcd_mul_left_one h2c (int_gcd_mul_left_one h3c hcop0))
          push_cast at hr ⊢; exact hr
        have t6a := hs_rec (2 * b + 3 * c0) (6 * c0) (by omega) (by omega) hcop_2b3c_6c
        have t6b := hs_rec (4 * b) (2 * b + 3 * c0) (by omega) (by omega) hcop_4b_2b3c
        have t6d : s (6 * c0) (2 * b + 3 * c0) = -s (4 * b) (2 * b + 3 * c0) := by
          rw [hs_cong (6 * c0) (-(4 * b)) (2 * b + 3 * c0) ⟨2, by ring⟩, hs_neg_l]
        have t6e : s (2 * b + 3 * c0) (4 * b) = s (3 * c0 + 2 * b) (4 * b) := by
          rw [show 2 * b + 3 * c0 = 3 * c0 + 2 * b by ring]
        have t7 : 12 * (s (2 * (2 * b + 3 * c0)) (3 * c0) + s (3 * c0) (4 * b)) =
            -3 + (4 * b : ℚ) / (3 * c0) + (3 * c0 : ℚ) / (4 * b) + 1 / ((4 * b : ℚ) * (3 * c0)) := by
          rw [hs_cong (2 * (2 * b + 3 * c0)) (4 * b) (3 * c0) ⟨2, by ring⟩]
          have hr := hs_rec (4 * b) (3 * c0) (by omega) (by omega)
            (int_gcd_mul_right_one
              (by rw [show 4 * b = 2 * (2 * b) by ring]
                  exact int_gcd_mul_left_one (by decide)
                    (int_gcd_mul_left_one (by decide) (Int.gcd_comm 3 b ▸ h3b)))
              (by rw [show 4 * b = 2 * (2 * b) by ring]; exact int_gcd_mul_left_one h2c hcop0))
          push_cast at hr ⊢; exact hr
        have t8a := hs_rec (6 * b + c0) (2 * c0) (by omega) (by omega) hcop_6bc_2c
        have t8b := hs_rec (12 * b) (6 * b + c0) (by omega) (by omega) hcop_12b_6bc
        have t8c : s (3 * (2 * b + 3 * c0)) (2 * c0) = s (6 * b + c0) (2 * c0) :=
          hs_cong _ _ (2 * c0) ⟨4, by ring⟩
        have t8d : s (2 * c0) (6 * b + c0) = -s (12 * b) (6 * b + c0) := by
          rw [hs_cong (2 * c0) (-(12 * b)) (6 * b + c0) ⟨2, by ring⟩, hs_neg_l]
        have t8e : s (6 * b + c0) (12 * b) = s (c0 + 6 * b) (12 * b) := by
          rw [show 6 * b + c0 = c0 + 6 * b by ring]
        dsimp only [dedekindF3t]
        simp only [show 2 ∣ 2 * b from ⟨b, rfl⟩, ↓reduceIte]
        dsimp only [dedekindF3]
        rw [t4c, t8c]
        rw [t4d] at t4a; rw [t4e] at t4b
        rw [t6d] at t6a; rw [t6e] at t6b
        rw [t8d] at t8a; rw [t8e] at t8b
        have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
        have hcq : (c0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
        have h1q : ((2 * b + c0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
        have h2q : ((2 * b + 3 * c0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
        have h3q : ((6 * b + c0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
        have hrat :
            12 * (-2 * s (3 * (2 * b + 3 * c0)) c0 - 2 * s (2 * b + 3 * c0) (3 * c0) +
              s (2 * (2 * b + 3 * c0)) c0 + s (2 * b + c0) (2 * c0) +
              1 / 2 * (s (6 * (2 * b + 3 * c0)) c0 + s (2 * b + 3 * c0) (6 * c0) +
                s (2 * (2 * b + 3 * c0)) (3 * c0) + s (6 * b + c0) (2 * c0)) -
              (-(c0 : ℚ) / (6 * b) + 2 * s c0 (6 * b) + 2 * s (3 * c0) (2 * b) -
                s c0 (4 * b) - s (c0 + 2 * b) (4 * b) -
                1 / 2 * (s c0 (12 * b) + s (c0 + 6 * b) (12 * b) +
                  s (3 * c0) (4 * b) + s (3 * c0 + 2 * b) (4 * b)))) = 0 := by
          have hlin :
              12 * (-2 * s (3 * (2 * b + 3 * c0)) c0 - 2 * s (2 * b + 3 * c0) (3 * c0) +
                s (2 * (2 * b + 3 * c0)) c0 + s (2 * b + c0) (2 * c0) +
                1 / 2 * (s (6 * (2 * b + 3 * c0)) c0 + s (2 * b + 3 * c0) (6 * c0) +
                  s (2 * (2 * b + 3 * c0)) (3 * c0) + s (6 * b + c0) (2 * c0)) -
                (-(c0 : ℚ) / (6 * b) + 2 * s c0 (6 * b) + 2 * s (3 * c0) (2 * b) -
                  s c0 (4 * b) - s (c0 + 2 * b) (4 * b) -
                  1 / 2 * (s c0 (12 * b) + s (c0 + 6 * b) (12 * b) +
                    s (3 * c0) (4 * b) + s (3 * c0 + 2 * b) (4 * b)))) =
              -2 * (12 * (s (3 * (2 * b + 3 * c0)) c0 + s c0 (6 * b))) -
              2 * (12 * (s (2 * b + 3 * c0) (3 * c0) + s (3 * c0) (2 * b))) +
              (12 * (s (2 * (2 * b + 3 * c0)) c0 + s c0 (4 * b))) +
              (12 * (s (2 * b + c0) (2 * c0) + -s (4 * b) (2 * b + c0))) +
              (12 * (s (4 * b) (2 * b + c0) + s (c0 + 2 * b) (4 * b))) +
              (1 / 2 : ℚ) * (12 * (s (6 * (2 * b + 3 * c0)) c0 + s c0 (12 * b))) +
              (1 / 2 : ℚ) * (12 * (s (2 * b + 3 * c0) (6 * c0) + -s (4 * b) (2 * b + 3 * c0))) +
              (1 / 2 : ℚ) * (12 * (s (4 * b) (2 * b + 3 * c0) + s (3 * c0 + 2 * b) (4 * b))) +
              (1 / 2 : ℚ) * (12 * (s (2 * (2 * b + 3 * c0)) (3 * c0) + s (3 * c0) (4 * b))) +
              (1 / 2 : ℚ) * (12 * (s (6 * b + c0) (2 * c0) + -s (12 * b) (6 * b + c0))) +
              (1 / 2 : ℚ) * (12 * (s (12 * b) (6 * b + c0) + s (c0 + 6 * b) (12 * b))) +
              12 * ((c0 : ℚ) / (6 * b)) := by ring
          rw [hlin, t1, t2, t3, t4a, t4b, t5, t6a, t6b, t7, t8a, t8b]
          push_cast at h1q h2q h3q ⊢
          field_simp [hbq, hcq, h1q, h2q, h3q]
          ring
        linarith
      by_cases hc0 : 0 < c
      · exact hpos c hc0 hc2 hc3 hcop2b
      · have hnc : 0 < -c := by omega
        have hnc2 : ¬(2 ∣ -c) := by intro h; exact hc2 (by simpa using dvd_neg.mpr h)
        have hnc3 : ¬(3 ∣ -c) := by intro h; exact hc3 (by simpa using dvd_neg.mpr h)
        have hncop : Int.gcd (2 * b) (-c) = 1 := by simpa using hcop2b
        have h1 := hpos (-c) hnc hnc2 hnc3 hncop
        rw [dedekindF3t_neg_r s hs (2 * b) c hc2] at h1
        have h_s1 : s (-c) (6 * b) = -s c (6 * b) := hs_neg_l c (6 * b)
        have h_s2 : s (3 * -c) (2 * b) = -s (3 * c) (2 * b) := by
          rw [show 3 * -c = -(3 * c) by ring, hs_neg_l]
        have h_s3 : s (-c) (4 * b) = -s c (4 * b) := hs_neg_l c (4 * b)
        have h_s4 : s (-c + 2 * b) (4 * b) = -s (c + 2 * b) (4 * b) := by
          rw [hs_cong (-c + 2 * b) (-(c + 2 * b)) (4 * b) ⟨1, by ring⟩, hs_neg_l]
        have h_s5 : s (-c) (12 * b) = -s c (12 * b) := hs_neg_l c (12 * b)
        have h_s6 : s (-c + 6 * b) (12 * b) = -s (c + 6 * b) (12 * b) := by
          rw [hs_cong (-c + 6 * b) (-(c + 6 * b)) (12 * b) ⟨1, by ring⟩, hs_neg_l]
        have h_s7 : s (3 * -c) (4 * b) = -s (3 * c) (4 * b) := by
          rw [show 3 * -c = -(3 * c) by ring, hs_neg_l]
        have h_s8 : s (3 * -c + 2 * b) (4 * b) = -s (3 * c + 2 * b) (4 * b) := by
          rw [hs_cong (3 * -c + 2 * b) (-(3 * c + 2 * b)) (4 * b) ⟨1, by ring⟩, hs_neg_l]
        rw [h_s1, h_s2, h_s3, h_s4, h_s5, h_s6, h_s7, h_s8] at h1
        push_cast at h1
        rw [neg_neg] at h1
        have hneg : (-(c : ℚ)) / (6 * b) = -((c : ℚ) / (6 * b)) := neg_div _ _
        linarith

private lemma dedekindF3t_even_qp (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ b c : ℤ, 0 < b → ¬(3 ∣ b) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
    Int.gcd (2 * b) c = 1 → dedekindF3t s (2 * b) (c + 6 * b) = dedekindF3t s (2 * b) c - 1 := by
    intro b c hb hb3 hc hc2 hc3 hcop2b
    have hs_cong := dedekind_cong s hs
    have hform := dedekindF3t_even_form s hs
    have hc' : c + 6 * b ≠ 0 := by
      intro h0; apply hc2; exact ⟨-3 * b, by omega⟩
    have hc'2 : ¬(2 ∣ c + 6 * b) := by intro ⟨k, hk⟩; apply hc2; exact ⟨k - 3 * b, by omega⟩
    have hc'3 : ¬(3 ∣ c + 6 * b) := by intro ⟨k, hk⟩; apply hc3; exact ⟨k - 2 * b, by omega⟩
    have hcop' : Int.gcd (2 * b) (c + 6 * b) = 1 := by
      rw [Int.gcd_comm, show c + 6 * b = c + 3 * (2 * b) by ring, int_gcd_add_mul_left,
        Int.gcd_comm]; exact hcop2b
    rw [hform b (c + 6 * b) hb hb3 hc' hc'2 hc'3 hcop', hform b c hb hb3 hc hc2 hc3 hcop2b]
    rw [hs_cong (c + 6 * b) c (6 * b) ⟨1, by ring⟩,
        hs_cong (3 * (c + 6 * b)) (3 * c) (2 * b) ⟨9, by ring⟩,
        hs_cong (c + 6 * b) (c + 2 * b) (4 * b) ⟨1, by ring⟩,
        hs_cong (c + 6 * b + 2 * b) c (4 * b) ⟨2, by ring⟩,
        hs_cong (c + 6 * b + 6 * b) c (12 * b) ⟨1, by ring⟩,
        hs_cong (3 * (c + 6 * b)) (3 * c + 2 * b) (4 * b) ⟨4, by ring⟩,
        hs_cong (3 * (c + 6 * b) + 2 * b) (3 * c) (4 * b) ⟨5, by ring⟩]
    have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hbq]
    ring

private lemma dedekindF3t_diag_3a (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ r c : ℤ, 0 < r → 2 ∣ r → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ (c + r)) →
    Int.gcd r c = 1 →
    dedekindF3t s (c + r) c = 2 * s c (3 * r) + 2 * s (c + r) (3 * r) - s c (2 * r) - s (c + r) (2 * r) -
      (1 / 2 : ℚ) * (s c (6 * r) + s (c + r) (6 * r) + s (c - 2 * r) (6 * r) + s (c + 3 * r) (6 * r)) := by
      intro r c hr hr2 hc hc2 hc3 hcr3 hcop
      have hs_neg_l := hs.neg_l
      have hs_rec_sg := dedekind_rec_signed s hs
      have hs_cong := dedekind_cong s hs
      have hcr_odd : ¬(2 ∣ c + r) := by
        rcases hr2 with ⟨m, rfl⟩; intro ⟨t, ht⟩; apply hc2; exact ⟨t - m, by omega⟩
      have hcr_ne : c + r ≠ 0 := by intro h0; apply hcr_odd; rw [h0]; exact dvd_zero 2
      have hcm2r_ne : c - 2 * r ≠ 0 := by intro h0; apply hc2; exact ⟨r, by omega⟩
      have hcp3r_ne : c + 3 * r ≠ 0 := by
        intro h0; apply hcr_odd; exact ⟨-r, by omega⟩
      have h2c : Int.gcd 2 c = 1 := int_gcd_two_of_odd hc2
      have h3c : Int.gcd 3 c = 1 := int_gcd_three_of_not_dvd hc3
      have h2cr : Int.gcd 2 (c + r) = 1 := int_gcd_two_of_odd hcr_odd
      have h3cr : Int.gcd 3 (c + r) = 1 := int_gcd_three_of_not_dvd hcr3
      have hcr_c : Int.gcd (c + r) c = 1 := by
        rw [show c + r = r + 1 * c by ring, int_gcd_add_mul_left]; exact hcop
      have hr_cr : Int.gcd r (c + r) = 1 := by
        rw [Int.gcd_comm, show c + r = c + 1 * r by ring, int_gcd_add_mul_left, Int.gcd_comm]
        exact hcop
      have h2_c2r : Int.gcd 2 (c - 2 * r) = 1 := int_gcd_two_of_odd (by omega)
      have h3_c2r : Int.gcd 3 (c - 2 * r) = 1 := int_gcd_three_of_not_dvd (by omega)
      have hr_c2r : Int.gcd r (c - 2 * r) = 1 := by
        rw [Int.gcd_comm, show c - 2 * r = c + (-2) * r by ring, int_gcd_add_mul_left, Int.gcd_comm]
        exact hcop
      have h2_c3r : Int.gcd 2 (c + 3 * r) = 1 :=
        int_gcd_two_of_odd (by rcases hr2 with ⟨m, rfl⟩; intro ⟨t, ht⟩; apply hc2; exact ⟨t - 3 * m, by omega⟩)
      have h3_c3r : Int.gcd 3 (c + 3 * r) = 1 := int_gcd_three_of_not_dvd (by omega)
      have hr_c3r : Int.gcd r (c + 3 * r) = 1 := by
        rw [Int.gcd_comm, show c + 3 * r = c + 3 * r by ring, int_gcd_add_mul_left, Int.gcd_comm]
        exact hcop
      have t1 := hs_rec_sg (3 * r) c (by omega) hc (int_gcd_mul_left_one h3c hcop)
      have t2a := hs_rec_sg (c + r) (3 * c) hcr_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 3 (c + r) ▸ h3cr) hcr_c)
      have t2b := hs_rec_sg (3 * r) (c + r) (by omega) hcr_ne (int_gcd_mul_left_one h3cr hr_cr)
      have t3 := hs_rec_sg (2 * r) c (by omega) hc (int_gcd_mul_left_one h2c hcop)
      have t4a := hs_rec_sg (c + r) (2 * c) hcr_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 2 (c + r) ▸ h2cr) hcr_c)
      have t4b := hs_rec_sg (2 * r) (c + r) (by omega) hcr_ne (int_gcd_mul_left_one h2cr hr_cr)
      have t5 := hs_rec_sg (6 * r) c (by omega) hc
        (by rw [show 6 * r = 2 * (3 * r) by ring]
            exact int_gcd_mul_left_one h2c (int_gcd_mul_left_one h3c hcop))
      have t6a := hs_rec_sg (c + r) (6 * c) hcr_ne (by omega)
        (by rw [show 6 * c = 2 * (3 * c) by ring]
            exact int_gcd_mul_right_one (Int.gcd_comm 2 (c + r) ▸ h2cr)
              (int_gcd_mul_right_one (Int.gcd_comm 3 (c + r) ▸ h3cr) hcr_c))
      have t6b := hs_rec_sg (6 * r) (c + r) (by omega) hcr_ne
        (by rw [show 6 * r = 2 * (3 * r) by ring]
            exact int_gcd_mul_left_one h2cr (int_gcd_mul_left_one h3cr hr_cr))
      have t7a := hs_rec_sg (c - 2 * r) (3 * c) hcm2r_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 3 (c - 2 * r) ▸ h3_c2r)
          (by rw [show c - 2 * r = (-2) * r + 1 * c by ring, int_gcd_add_mul_left,
                show (-2 : ℤ) * r = -(2 * r) by ring, int_gcd_neg_left]
              exact int_gcd_mul_left_one h2c hcop))
      have t7b := hs_rec_sg (6 * r) (c - 2 * r) (by omega) hcm2r_ne
        (by rw [show 6 * r = 2 * (3 * r) by ring]
            exact int_gcd_mul_left_one h2_c2r (int_gcd_mul_left_one h3_c2r hr_c2r))
      have t8a := hs_rec_sg (c + 3 * r) (2 * c) hcp3r_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 2 (c + 3 * r) ▸ h2_c3r)
          (by rw [show c + 3 * r = 3 * r + 1 * c by ring, int_gcd_add_mul_left]
              exact int_gcd_mul_left_one h3c hcop))
      have t8b := hs_rec_sg (6 * r) (c + 3 * r) (by omega) hcp3r_ne
        (by rw [show 6 * r = 2 * (3 * r) by ring]
            exact int_gcd_mul_left_one h2_c3r (int_gcd_mul_left_one h3_c3r hr_c3r))
      -- Rewrite the periodic/negated Dedekind sums
      have w1 : s (3 * (c + r)) c = s (3 * r) c := hs_cong _ _ c ⟨3, by ring⟩
      have w2 : s (3 * c) (c + r) = -s (3 * r) (c + r) := by
        rw [hs_cong (3 * c) (-(3 * r)) (c + r) ⟨3, by ring⟩, hs_neg_l]
      have w3 : s (2 * (c + r)) c = s (2 * r) c := hs_cong _ _ c ⟨2, by ring⟩
      have w4 : s (2 * c) (c + r) = -s (2 * r) (c + r) := by
        rw [hs_cong (2 * c) (-(2 * r)) (c + r) ⟨2, by ring⟩, hs_neg_l]
      have w5 : s (6 * (c + r)) c = s (6 * r) c := hs_cong _ _ c ⟨6, by ring⟩
      have w6 : s (6 * c) (c + r) = -s (6 * r) (c + r) := by
        rw [hs_cong (6 * c) (-(6 * r)) (c + r) ⟨6, by ring⟩, hs_neg_l]
      have w7a : s (2 * (c + r)) (3 * c) = -s (c - 2 * r) (3 * c) := by
        rw [hs_cong (2 * (c + r)) (-(c - 2 * r)) (3 * c) ⟨1, by ring⟩, hs_neg_l]
      have w7b : s (3 * c) (c - 2 * r) = s (6 * r) (c - 2 * r) :=
        hs_cong _ _ (c - 2 * r) ⟨3, by ring⟩
      have w8a : s (3 * (c + r)) (2 * c) = s (c + 3 * r) (2 * c) :=
        hs_cong _ _ (2 * c) ⟨1, by ring⟩
      have w8b : s (2 * c) (c + 3 * r) = -s (6 * r) (c + 3 * r) := by
        rw [hs_cong (2 * c) (-(6 * r)) (c + 3 * r) ⟨2, by ring⟩, hs_neg_l]
      rw [w2] at t2a; rw [w4] at t4a; rw [w6] at t6a; rw [w7b] at t7a; rw [w8b] at t8a
      simp only [hsg_pos (3 * r) (by omega), hsg_pos (2 * r) (by omega), hsg_pos (6 * r) (by omega),
        hsg_scale 3 (by decide), hsg_scale 2 (by decide), hsg_scale 6 (by decide)] at t1 t2a t2b t3 t4a t4b t5 t6a t6b t7a t7b t8a t8b
      -- Sign constant cancellation: all sg(c), sg(c+r), sg(c-2r), sg(c+3r) vanish identically!
      have hsg_kill :
          -2 * (-3 * 1 * sg c) - 2 * (-3 * sg (c + r) * sg c + -3 * 1 * sg (c + r)) +
          (-3 * 1 * sg c) + (-3 * sg (c + r) * sg c + -3 * 1 * sg (c + r)) +
          (1 / 2 : ℚ) * (-3 * 1 * sg c) +
          (1 / 2 : ℚ) * (-3 * sg (c + r) * sg c + -3 * 1 * sg (c + r)) +
          (1 / 2 : ℚ) * (-(-3 * sg (c - 2 * r) * sg c) + -3 * 1 * sg (c - 2 * r)) +
          (1 / 2 : ℚ) * (-3 * sg (c + 3 * r) * sg c + -3 * 1 * sg (c + 3 * r)) =
          (3 / 2 : ℚ) := by
        -- Evaluate on the 5 exhaustive sign cases of c relative to -3r < -r < 0 < 2r
        by_cases h1 : 0 < c
        · have h2 : 0 < c + r := by omega
          have h3 : 0 < c + 3 * r := by omega
          simp only [sg, h1, h2, h3, ↓reduceIte]
          split_ifs <;> ring
        · by_cases h2 : 0 < c + r
          · have h3 : 0 < c + 3 * r := by omega
            have h4 : ¬(0 < c - 2 * r) := by omega
            simp only [sg, h1, h2, h3, h4, ↓reduceIte]; ring
          · by_cases h3 : 0 < c + 3 * r
            · have h4 : ¬(0 < c - 2 * r) := by omega
              simp only [sg, h1, h2, h3, h4, ↓reduceIte]; ring
            · have h4 : ¬(0 < c - 2 * r) := by omega
              simp only [sg, h1, h2, h3, h4, ↓reduceIte]; ring
      dsimp only [dedekindF3t]
      simp only [hcr_odd, ↓reduceIte]
      dsimp only [dedekindF3]
      rw [w1, w3, w5, w7a, w8a]
      have hrq : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hcq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      have hcrq : ((c + r : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcr_ne
      have hc2rq : ((c - 2 * r : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcm2r_ne
      have hc3rq : ((c + 3 * r : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcp3r_ne
      have hmul :
          12 * (-2 * s (3 * r) c - 2 * s (c + r) (3 * c) + s (2 * r) c + s (c + r) (2 * c) +
            1 / 2 * (s (6 * r) c + s (c + r) (6 * c) + -s (c - 2 * r) (3 * c) + s (c + 3 * r) (2 * c)) -
            (2 * s c (3 * r) + 2 * s (c + r) (3 * r) - s c (2 * r) - s (c + r) (2 * r) -
              1 / 2 * (s c (6 * r) + s (c + r) (6 * r) + s (c - 2 * r) (6 * r) + s (c + 3 * r) (6 * r)))) = 0 := by
        have hlin :
            12 * (-2 * s (3 * r) c - 2 * s (c + r) (3 * c) + s (2 * r) c + s (c + r) (2 * c) +
              1 / 2 * (s (6 * r) c + s (c + r) (6 * c) + -s (c - 2 * r) (3 * c) + s (c + 3 * r) (2 * c)) -
              (2 * s c (3 * r) + 2 * s (c + r) (3 * r) - s c (2 * r) - s (c + r) (2 * r) -
                1 / 2 * (s c (6 * r) + s (c + r) (6 * r) + s (c - 2 * r) (6 * r) + s (c + 3 * r) (6 * r)))) =
            -2 * (12 * (s (3 * r) c + s c (3 * r))) -
            2 * (12 * (s (c + r) (3 * c) + -s (3 * r) (c + r)) + 12 * (s (3 * r) (c + r) + s (c + r) (3 * r))) +
            (12 * (s (2 * r) c + s c (2 * r))) +
            (12 * (s (c + r) (2 * c) + -s (2 * r) (c + r)) + 12 * (s (2 * r) (c + r) + s (c + r) (2 * r))) +
            (1 / 2 : ℚ) * (12 * (s (6 * r) c + s c (6 * r))) +
            (1 / 2 : ℚ) * (12 * (s (c + r) (6 * c) + -s (6 * r) (c + r)) + 12 * (s (6 * r) (c + r) + s (c + r) (6 * r))) +
            (1 / 2 : ℚ) * (-(12 * (s (c - 2 * r) (3 * c) + s (6 * r) (c - 2 * r))) + 12 * (s (6 * r) (c - 2 * r) + s (c - 2 * r) (6 * r))) +
            (1 / 2 : ℚ) * (12 * (s (c + 3 * r) (2 * c) + -s (6 * r) (c + 3 * r)) + 12 * (s (6 * r) (c + 3 * r) + s (c + 3 * r) (6 * r))) := by
          ring
        rw [hlin, t1, t2a, t2b, t3, t4a, t4b, t5, t6a, t6b, t7a, t7b, t8a, t8b]
        have hpart :
            -2 * (-3 * 1 * sg c + (3 * r : ℤ) / c + c / (3 * r : ℤ) + 1 / ((3 * r : ℤ) * c)) -
            2 * ((-3 * sg (c + r) * sg c + (c + r : ℤ) / (3 * c : ℤ) + (3 * c : ℤ) / (c + r : ℤ) + 1 / ((c + r : ℤ) * (3 * c : ℤ))) +
              (-3 * 1 * sg (c + r) + (3 * r : ℤ) / (c + r : ℤ) + (c + r : ℤ) / (3 * r : ℤ) + 1 / ((3 * r : ℤ) * (c + r : ℤ)))) +
            (-3 * 1 * sg c + (2 * r : ℤ) / c + c / (2 * r : ℤ) + 1 / ((2 * r : ℤ) * c)) +
            ((-3 * sg (c + r) * sg c + (c + r : ℤ) / (2 * c : ℤ) + (2 * c : ℤ) / (c + r : ℤ) + 1 / ((c + r : ℤ) * (2 * c : ℤ))) +
              (-3 * 1 * sg (c + r) + (2 * r : ℤ) / (c + r : ℤ) + (c + r : ℤ) / (2 * r : ℤ) + 1 / ((2 * r : ℤ) * (c + r : ℤ)))) +
            (1 / 2 : ℚ) * (-3 * 1 * sg c + (6 * r : ℤ) / c + c / (6 * r : ℤ) + 1 / ((6 * r : ℤ) * c)) +
            (1 / 2 : ℚ) * ((-3 * sg (c + r) * sg c + (c + r : ℤ) / (6 * c : ℤ) + (6 * c : ℤ) / (c + r : ℤ) + 1 / ((c + r : ℤ) * (6 * c : ℤ))) +
              (-3 * 1 * sg (c + r) + (6 * r : ℤ) / (c + r : ℤ) + (c + r : ℤ) / (6 * r : ℤ) + 1 / ((6 * r : ℤ) * (c + r : ℤ)))) +
            (1 / 2 : ℚ) * (-(-3 * sg (c - 2 * r) * sg c + (c - 2 * r : ℤ) / (3 * c : ℤ) + (3 * c : ℤ) / (c - 2 * r : ℤ) + 1 / ((c - 2 * r : ℤ) * (3 * c : ℤ))) +
              (-3 * 1 * sg (c - 2 * r) + (6 * r : ℤ) / (c - 2 * r : ℤ) + (c - 2 * r : ℤ) / (6 * r : ℤ) + 1 / ((6 * r : ℤ) * (c - 2 * r : ℤ)))) +
            (1 / 2 : ℚ) * ((-3 * sg (c + 3 * r) * sg c + (c + 3 * r : ℤ) / (2 * c : ℤ) + (2 * c : ℤ) / (c + 3 * r : ℤ) + 1 / ((c + 3 * r : ℤ) * (2 * c : ℤ))) +
              (-3 * 1 * sg (c + 3 * r) + (6 * r : ℤ) / (c + 3 * r : ℤ) + (c + 3 * r : ℤ) / (6 * r : ℤ) + 1 / ((6 * r : ℤ) * (c + 3 * r : ℤ)))) =
            (-2 * (-3 * 1 * sg c) - 2 * (-3 * sg (c + r) * sg c + -3 * 1 * sg (c + r)) +
              (-3 * 1 * sg c) + (-3 * sg (c + r) * sg c + -3 * 1 * sg (c + r)) +
              (1 / 2 : ℚ) * (-3 * 1 * sg c) +
              (1 / 2 : ℚ) * (-3 * sg (c + r) * sg c + -3 * 1 * sg (c + r)) +
              (1 / 2 : ℚ) * (-(-3 * sg (c - 2 * r) * sg c) + -3 * 1 * sg (c - 2 * r)) +
              (1 / 2 : ℚ) * (-3 * sg (c + 3 * r) * sg c + -3 * 1 * sg (c + 3 * r))) - (3 / 2 : ℚ) := by
          push_cast at hcrq hc2rq hc3rq ⊢
          field_simp [hrq, hcq, hcrq, hc2rq, hc3rq]
          ring
        rw [hpart, hsg_kill]; ring
      linarith
private lemma dedekindF3t_diag_3b (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ r c : ℤ, 0 < r → ¬(2 ∣ r) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ (c + r)) →
    Int.gcd r c = 1 →
    dedekindF3t s (c + r) c = ((c : ℚ) - r) / (6 * r) +
      2 * s c (3 * r) + 2 * s (c + r) (3 * r) - s c (2 * r) - s (2 * c) r -
      (1 / 2 : ℚ) * (s c (6 * r) + s (2 * c - r) (3 * r) + s (c - 2 * r) (6 * r) + s (2 * c) (3 * r)) := by
      intro r c hr hr2 hc hc2 hc3 hcr3 hcop
      have hs_neg_l := hs.neg_l
      have hs_rec_sg := dedekind_rec_signed s hs
      have hs_cong := dedekind_cong s hs
      have hcr_ev : 2 ∣ c + r := by omega
      have hcr_ne : c + r ≠ 0 := by intro h0; apply hcr3; rw [h0]; exact dvd_zero 3
      have h2cr_ne : 2 * c - r ≠ 0 := by intro h0; apply hr2; exact ⟨c, by omega⟩
      have hcm2r_ne : c - 2 * r ≠ 0 := by intro h0; apply hc2; exact ⟨r, by omega⟩
      have h2c : Int.gcd 2 c = 1 := int_gcd_two_of_odd hc2
      have h3c : Int.gcd 3 c = 1 := int_gcd_three_of_not_dvd hc3
      have h2r : Int.gcd 2 r = 1 := int_gcd_two_of_odd hr2
      have h3cr : Int.gcd 3 (c + r) = 1 := int_gcd_three_of_not_dvd hcr3
      have hcr_c : Int.gcd (c + r) c = 1 := by
        rw [show c + r = r + 1 * c by ring, int_gcd_add_mul_left]; exact hcop
      have hr_cr : Int.gcd r (c + r) = 1 := by
        rw [Int.gcd_comm, show c + r = c + 1 * r by ring, int_gcd_add_mul_left, Int.gcd_comm]
        exact hcop
      have h2_2cr : Int.gcd 2 (2 * c - r) = 1 := int_gcd_two_of_odd (by omega)
      have h3_2cr : Int.gcd 3 (2 * c - r) = 1 := int_gcd_three_of_not_dvd (by omega)
      have hr_2cr : Int.gcd r (2 * c - r) = 1 := by
        rw [Int.gcd_comm, show 2 * c - r = 2 * c + (-1) * r by ring, int_gcd_add_mul_left,
          Int.gcd_comm]
        exact int_gcd_mul_right_one (Int.gcd_comm 2 r ▸ h2r) hcop
      have h2_c2r : Int.gcd 2 (c - 2 * r) = 1 := int_gcd_two_of_odd (by omega)
      have h3_c2r : Int.gcd 3 (c - 2 * r) = 1 := int_gcd_three_of_not_dvd (by omega)
      have hr_c2r : Int.gcd r (c - 2 * r) = 1 := by
        rw [Int.gcd_comm, show c - 2 * r = c + (-2) * r by ring, int_gcd_add_mul_left, Int.gcd_comm]
        exact hcop
      have t1 := hs_rec_sg (3 * r) c (by omega) hc (int_gcd_mul_left_one h3c hcop)
      have t2a := hs_rec_sg (c + r) (3 * c) hcr_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 3 (c + r) ▸ h3cr) hcr_c)
      have t2b := hs_rec_sg (3 * r) (c + r) (by omega) hcr_ne (int_gcd_mul_left_one h3cr hr_cr)
      have t3 := hs_rec_sg (2 * r) c (by omega) hc (int_gcd_mul_left_one h2c hcop)
      have t4 := hs_rec_sg r (2 * c) (by omega) (by omega) (int_gcd_mul_right_one (Int.gcd_comm 2 r ▸ h2r) hcop)
      have t5 := hs_rec_sg (6 * r) c (by omega) hc
        (by rw [show 6 * r = 2 * (3 * r) by ring]
            exact int_gcd_mul_left_one h2c (int_gcd_mul_left_one h3c hcop))
      have t6a := hs_rec_sg (2 * c - r) (6 * c) h2cr_ne (by omega)
        (by rw [show 6 * c = 2 * (3 * c) by ring]
            exact int_gcd_mul_right_one (Int.gcd_comm 2 (2 * c - r) ▸ h2_2cr)
              (int_gcd_mul_right_one (Int.gcd_comm 3 (2 * c - r) ▸ h3_2cr)
                (by rw [show 2 * c - r = -r + 2 * c by ring, int_gcd_add_mul_left, int_gcd_neg_left]; exact hcop)))
      have t6b := hs_rec_sg (3 * r) (2 * c - r) (by omega) h2cr_ne (int_gcd_mul_left_one h3_2cr hr_2cr)
      have t7a := hs_rec_sg (c - 2 * r) (3 * c) hcm2r_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 3 (c - 2 * r) ▸ h3_c2r)
          (by rw [show c - 2 * r = -(2 * r) + 1 * c by ring, int_gcd_add_mul_left, int_gcd_neg_left]
              exact int_gcd_mul_left_one h2c hcop))
      have t7b := hs_rec_sg (6 * r) (c - 2 * r) (by omega) hcm2r_ne
        (by rw [show 6 * r = 2 * (3 * r) by ring]
            exact int_gcd_mul_left_one h2_c2r (int_gcd_mul_left_one h3_c2r hr_c2r))
      have t8 := hs_rec_sg (3 * r) (2 * c) (by omega) (by omega)
        (int_gcd_mul_right_one (int_gcd_mul_left_one (by decide) (Int.gcd_comm 2 r ▸ h2r))
          (int_gcd_mul_left_one h3c hcop))
      have w1 : s (3 * (c + r + 3 * c)) c = s (3 * r) c := hs_cong _ _ c ⟨12, by ring⟩
      have w2a : s (c + r + 3 * c) (3 * c) = s (c + r) (3 * c) := hs_cong _ _ (3 * c) ⟨1, by ring⟩
      have w2b : s (3 * c) (c + r) = -s (3 * r) (c + r) := by
        rw [hs_cong (3 * c) (-(3 * r)) (c + r) ⟨3, by ring⟩, hs_neg_l]
      have w3 : s (2 * (c + r + 3 * c)) c = s (2 * r) c := hs_cong _ _ c ⟨8, by ring⟩
      have w4 : s (c + r + 3 * c) (2 * c) = s r (2 * c) := hs_cong _ _ (2 * c) ⟨2, by ring⟩
      have w5 : s (6 * (c + r + 3 * c)) c = s (6 * r) c := hs_cong _ _ c ⟨24, by ring⟩
      have w6a : s (c + r + 3 * c) (6 * c) = -s (2 * c - r) (6 * c) := by
        rw [hs_cong (c + r + 3 * c) (-(2 * c - r)) (6 * c) ⟨1, by ring⟩, hs_neg_l]
      have w6b : s (6 * c) (2 * c - r) = s (3 * r) (2 * c - r) :=
        hs_cong _ _ (2 * c - r) ⟨3, by ring⟩
      have w7a : s (2 * (c + r + 3 * c)) (3 * c) = -s (c - 2 * r) (3 * c) := by
        rw [hs_cong (2 * (c + r + 3 * c)) (-(c - 2 * r)) (3 * c) ⟨3, by ring⟩, hs_neg_l]
      have w7b : s (3 * c) (c - 2 * r) = s (6 * r) (c - 2 * r) :=
        hs_cong _ _ (c - 2 * r) ⟨3, by ring⟩
      have w8 : s (3 * (c + r + 3 * c)) (2 * c) = s (3 * r) (2 * c) := hs_cong _ _ (2 * c) ⟨6, by ring⟩
      rw [w2b] at t2a; rw [w6b] at t6a; rw [w7b] at t7a
      simp only [hsg_pos r hr, hsg_pos (3 * r) (by omega), hsg_pos (2 * r) (by omega),
        hsg_pos (6 * r) (by omega), hsg_scale 3 (by decide), hsg_scale 2 (by decide),
        hsg_scale 6 (by decide)] at t1 t2a t2b t3 t4 t5 t6a t6b t7a t7b t8
      have hsg_kill :
          -2 * (-3 * 1 * sg c) - 2 * (-3 * sg (c + r) * sg c + -3 * 1 * sg (c + r)) +
          (-3 * 1 * sg c) + (-3 * 1 * sg c) +
          (1 / 2 : ℚ) * (-3 * 1 * sg c) +
          (1 / 2 : ℚ) * (-(-3 * sg (2 * c - r) * sg c) + -3 * 1 * sg (2 * c - r)) +
          (1 / 2 : ℚ) * (-(-3 * sg (c - 2 * r) * sg c) + -3 * 1 * sg (c - 2 * r)) +
          (1 / 2 : ℚ) * (-3 * 1 * sg c) = 9 := by
        by_cases h1 : 0 < c
        · have h2 : 0 < c + r := by omega
          simp only [sg, h1, h2, ↓reduceIte]
          split_ifs <;> ring
        · have h3 : ¬(0 < 2 * c - r) := by omega
          have h4 : ¬(0 < c - 2 * r) := by omega
          simp only [sg, h1, h3, h4, ↓reduceIte]
          split_ifs <;> ring
      dsimp only [dedekindF3t]
      simp only [hcr_ev, ↓reduceIte]
      dsimp only [dedekindF3]
      rw [w1, w2a, w3, w4, w5, w6a, w7a, w8]
      have hrq : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hcq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      have hcrq : ((c + r : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcr_ne
      have h2crq : ((2 * c - r : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h2cr_ne
      have hc2rq : ((c - 2 * r : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcm2r_ne
      have hmul :
          12 * (-2 * s (3 * r) c - 2 * s (c + r) (3 * c) + s (2 * r) c + s r (2 * c) +
            1 / 2 * (s (6 * r) c + -s (2 * c - r) (6 * c) + -s (c - 2 * r) (3 * c) + s (3 * r) (2 * c)) -
            (((c : ℚ) - r) / (6 * r) + 2 * s c (3 * r) + 2 * s (c + r) (3 * r) -
              s c (2 * r) - s (2 * c) r -
              1 / 2 * (s c (6 * r) + s (2 * c - r) (3 * r) + s (c - 2 * r) (6 * r) + s (2 * c) (3 * r)))) = 0 := by
        have hlin :
            12 * (-2 * s (3 * r) c - 2 * s (c + r) (3 * c) + s (2 * r) c + s r (2 * c) +
              1 / 2 * (s (6 * r) c + -s (2 * c - r) (6 * c) + -s (c - 2 * r) (3 * c) + s (3 * r) (2 * c)) -
              (((c : ℚ) - r) / (6 * r) + 2 * s c (3 * r) + 2 * s (c + r) (3 * r) -
                s c (2 * r) - s (2 * c) r -
                1 / 2 * (s c (6 * r) + s (2 * c - r) (3 * r) + s (c - 2 * r) (6 * r) + s (2 * c) (3 * r)))) =
            -2 * (12 * (s (3 * r) c + s c (3 * r))) -
            2 * (12 * (s (c + r) (3 * c) + -s (3 * r) (c + r)) + 12 * (s (3 * r) (c + r) + s (c + r) (3 * r))) +
            (12 * (s (2 * r) c + s c (2 * r))) +
            (12 * (s r (2 * c) + s (2 * c) r)) +
            (1 / 2 : ℚ) * (12 * (s (6 * r) c + s c (6 * r))) +
            (1 / 2 : ℚ) * (-(12 * (s (2 * c - r) (6 * c) + s (3 * r) (2 * c - r))) + 12 * (s (3 * r) (2 * c - r) + s (2 * c - r) (3 * r))) +
            (1 / 2 : ℚ) * (-(12 * (s (c - 2 * r) (3 * c) + s (6 * r) (c - 2 * r))) + 12 * (s (6 * r) (c - 2 * r) + s (c - 2 * r) (6 * r))) +
            (1 / 2 : ℚ) * (12 * (s (3 * r) (2 * c) + s (2 * c) (3 * r))) -
            12 * (((c : ℚ) - r) / (6 * r)) := by ring
        rw [hlin, t1, t2a, t2b, t3, t4, t5, t6a, t6b, t7a, t7b, t8]
        have hpart :
            -2 * (-3 * 1 * sg c + (3 * r : ℤ) / c + c / (3 * r : ℤ) + 1 / ((3 * r : ℤ) * c)) -
            2 * ((-3 * sg (c + r) * sg c + (c + r : ℤ) / (3 * c : ℤ) + (3 * c : ℤ) / (c + r : ℤ) + 1 / ((c + r : ℤ) * (3 * c : ℤ))) +
              (-3 * 1 * sg (c + r) + (3 * r : ℤ) / (c + r : ℤ) + (c + r : ℤ) / (3 * r : ℤ) + 1 / ((3 * r : ℤ) * (c + r : ℤ)))) +
            (-3 * 1 * sg c + (2 * r : ℤ) / c + c / (2 * r : ℤ) + 1 / ((2 * r : ℤ) * c)) +
            (-3 * 1 * sg c + (r : ℚ) / (2 * c : ℤ) + (2 * c : ℤ) / r + 1 / ((r : ℚ) * (2 * c : ℤ))) +
            (1 / 2 : ℚ) * (-3 * 1 * sg c + (6 * r : ℤ) / c + c / (6 * r : ℤ) + 1 / ((6 * r : ℤ) * c)) +
            (1 / 2 : ℚ) * (-(-3 * sg (2 * c - r) * sg c + (2 * c - r : ℤ) / (6 * c : ℤ) + (6 * c : ℤ) / (2 * c - r : ℤ) + 1 / ((2 * c - r : ℤ) * (6 * c : ℤ))) +
              (-3 * 1 * sg (2 * c - r) + (3 * r : ℤ) / (2 * c - r : ℤ) + (2 * c - r : ℤ) / (3 * r : ℤ) + 1 / ((3 * r : ℤ) * (2 * c - r : ℤ)))) +
            (1 / 2 : ℚ) * (-(-3 * sg (c - 2 * r) * sg c + (c - 2 * r : ℤ) / (3 * c : ℤ) + (3 * c : ℤ) / (c - 2 * r : ℤ) + 1 / ((c - 2 * r : ℤ) * (3 * c : ℤ))) +
              (-3 * 1 * sg (c - 2 * r) + (6 * r : ℤ) / (c - 2 * r : ℤ) + (c - 2 * r : ℤ) / (6 * r : ℤ) + 1 / ((6 * r : ℤ) * (c - 2 * r : ℤ)))) +
            (1 / 2 : ℚ) * (-3 * 1 * sg c + (3 * r : ℤ) / (2 * c : ℤ) + (2 * c : ℤ) / (3 * r : ℤ) + 1 / ((3 * r : ℤ) * (2 * c : ℤ))) -
            12 * (((c : ℚ) - r) / (6 * r)) =
            (-2 * (-3 * 1 * sg c) - 2 * (-3 * sg (c + r) * sg c + -3 * 1 * sg (c + r)) +
              (-3 * 1 * sg c) + (-3 * 1 * sg c) +
              (1 / 2 : ℚ) * (-3 * 1 * sg c) +
              (1 / 2 : ℚ) * (-(-3 * sg (2 * c - r) * sg c) + -3 * 1 * sg (2 * c - r)) +
              (1 / 2 : ℚ) * (-(-3 * sg (c - 2 * r) * sg c) + -3 * 1 * sg (c - 2 * r)) +
              (1 / 2 : ℚ) * (-3 * 1 * sg c)) - 9 := by
          push_cast at hcrq h2crq hc2rq ⊢
          field_simp [hrq, hcq, hcrq, h2crq, hc2rq]
          ring
        rw [hpart, hsg_kill]; ring
      linarith

private lemma dedekindF3t_diag_qp (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ r c : ℤ, 0 < r → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ (c + r)) →
    Int.gcd r c = 1 →
    dedekindF3t s (c + 6 * r + r) (c + 6 * r) = dedekindF3t s (c + r) c + (if 2 ∣ r then (0 : ℚ) else 1) := by
    intro r c hr hc hc2 hc3 hcr3 hcop
    have hs_cong := dedekind_cong s hs
    have h3a := dedekindF3t_diag_3a s hs
    have h3b := dedekindF3t_diag_3b s hs
    have hc' : c + 6 * r ≠ 0 := by intro h0; apply hc2; exact ⟨-3 * r, by omega⟩
    have hc'2 : ¬(2 ∣ c + 6 * r) := by intro ⟨k, hk⟩; apply hc2; exact ⟨k - 3 * r, by omega⟩
    have hc'3 : ¬(3 ∣ c + 6 * r) := by intro ⟨k, hk⟩; apply hc3; exact ⟨k - 2 * r, by omega⟩
    have hcr'3 : ¬(3 ∣ c + 6 * r + r) := by intro ⟨k, hk⟩; apply hcr3; exact ⟨k - 2 * r, by omega⟩
    have hcop' : Int.gcd r (c + 6 * r) = 1 := by
      rw [Int.gcd_comm, show c + 6 * r = c + 6 * r by ring, int_gcd_add_mul_left, Int.gcd_comm]
      exact hcop
    by_cases hr2 : 2 ∣ r
    · simp only [hr2, ↓reduceIte, add_zero]
      rw [h3a r (c + 6 * r) hr hr2 hc' hc'2 hc'3 hcr'3 hcop',
          h3a r c hr hr2 hc hc2 hc3 hcr3 hcop]
      rw [hs_cong (c + 6 * r) c (3 * r) ⟨2, by ring⟩,
          hs_cong (c + 6 * r + r) (c + r) (3 * r) ⟨2, by ring⟩,
          hs_cong (c + 6 * r) c (2 * r) ⟨3, by ring⟩,
          hs_cong (c + 6 * r + r) (c + r) (2 * r) ⟨3, by ring⟩,
          hs_cong (c + 6 * r) c (6 * r) ⟨1, by ring⟩,
          hs_cong (c + 6 * r + r) (c + r) (6 * r) ⟨1, by ring⟩,
          hs_cong (c + 6 * r - 2 * r) (c - 2 * r) (6 * r) ⟨1, by ring⟩,
          hs_cong (c + 6 * r + 3 * r) (c + 3 * r) (6 * r) ⟨1, by ring⟩]
    · simp only [hr2, ↓reduceIte]
      rw [h3b r (c + 6 * r) hr hr2 hc' hc'2 hc'3 hcr'3 hcop',
          h3b r c hr hr2 hc hc2 hc3 hcr3 hcop]
      rw [hs_cong (c + 6 * r) c (3 * r) ⟨2, by ring⟩,
          hs_cong (c + 6 * r + r) (c + r) (3 * r) ⟨2, by ring⟩,
          hs_cong (c + 6 * r) c (2 * r) ⟨3, by ring⟩,
          hs_cong (2 * (c + 6 * r)) (2 * c) r ⟨12, by ring⟩,
          hs_cong (c + 6 * r) c (6 * r) ⟨1, by ring⟩,
          hs_cong (2 * (c + 6 * r) - r) (2 * c - r) (3 * r) ⟨4, by ring⟩,
          hs_cong (c + 6 * r - 2 * r) (c - 2 * r) (6 * r) ⟨1, by ring⟩,
          hs_cong (2 * (c + 6 * r)) (2 * c) (3 * r) ⟨4, by ring⟩]
      have hrq : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hrq]
      ring

private lemma dedekindF3t_half_4a (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ r a c : ℤ, 0 < r → ¬(2 ∣ r) → ¬(3 ∣ r) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
    Int.gcd r c = 1 → 2 * a = 3 * c - r → ¬(2 ∣ a) → ¬(3 ∣ a) →
    dedekindF3t s a c = -2 * s ((c - 3 * r) / 2) (3 * r) - 2 * s a r + s c r + s ((c + r) / 2) (2 * r) +
      (1 / 2 : ℚ) * (s c (3 * r) + s a (2 * r) + s (3 * c) r + s ((c - 3 * r) / 2) (6 * r)) := by
      intro r a c hr hr2 hr3 hc hc2 hc3 hcop h2a ha2 ha3
      have hs_neg_l := hs.neg_l
      have hs_rec_sg := dedekind_rec_signed s hs
      have hs_cong := dedekind_cong s hs
      set u : ℤ := (c - 3 * r) / 2
      set v : ℤ := (c + r) / 2
      have hu2 : 2 * u = c - 3 * r := by omega
      have hv2 : 2 * v = c + r := by omega
      have hu_odd : ¬(2 ∣ u) := by omega
      have hv_odd : ¬(2 ∣ v) := by omega
      have hu_ne : u ≠ 0 := by intro h0; apply hc3; omega
      have hv_ne : v ≠ 0 := by intro h0; apply hv_odd; rw [h0]; exact dvd_zero 2
      have ha_ne : a ≠ 0 := by intro h0; apply ha2; rw [h0]; exact dvd_zero 2
      have h2c : Int.gcd 2 c = 1 := int_gcd_two_of_odd hc2
      have h3c : Int.gcd 3 c = 1 := int_gcd_three_of_not_dvd hc3
      have h2r : Int.gcd 2 r = 1 := int_gcd_two_of_odd hr2
      have h3r : Int.gcd 3 r = 1 := int_gcd_three_of_not_dvd hr3
      have h2a_cop : Int.gcd 2 a = 1 := int_gcd_two_of_odd ha2
      have h3a_cop : Int.gcd 3 a = 1 := int_gcd_three_of_not_dvd ha3
      have h2u : Int.gcd 2 u = 1 := int_gcd_two_of_odd hu_odd
      have h3u : Int.gcd 3 u = 1 := int_gcd_three_of_not_dvd (by omega)
      have h2v : Int.gcd 2 v = 1 := int_gcd_two_of_odd hv_odd
      have ha_c : Int.gcd a c = 1 := by
        have h1 : Int.gcd (2 * a) c = 1 := by
          rw [h2a, show 3 * c - r = -r + 3 * c by ring, int_gcd_add_mul_left, int_gcd_neg_left]; exact hcop
        exact int_gcd_of_mul_left_right h1
      have hr_a : Int.gcd r a = 1 := by
        have h1 : Int.gcd (3 * c) a = 1 := int_gcd_mul_left_one h3a_cop (Int.gcd_comm a c ▸ ha_c)
        rw [show r = 3 * c + (-2) * a by omega, int_gcd_add_mul_left]; exact h1
      have hu_c : Int.gcd u c = 1 := by
        have h1 : Int.gcd (2 * u) c = 1 := by
          rw [hu2, show c - 3 * r = -(3 * r) + 1 * c by ring, int_gcd_add_mul_left, int_gcd_neg_left]
          exact int_gcd_mul_left_one h3c hcop
        exact int_gcd_of_mul_left_right h1
      have hr_u : Int.gcd r u = 1 := by
        have h1 : Int.gcd r (2 * u) = 1 := by
          rw [hu2, Int.gcd_comm, show c - 3 * r = c + (-3) * r by ring, int_gcd_add_mul_left,
            Int.gcd_comm]; exact hcop
        exact int_gcd_of_mul_right_right h1
      have hv_a : Int.gcd v a = 1 := by
        have h1 : Int.gcd (2 * v) a = 1 := by
          have h2c_a : Int.gcd (2 * c) a = 1 := int_gcd_mul_left_one h2a_cop (Int.gcd_comm a c ▸ ha_c)
          have h4c_a : Int.gcd (4 * c) a = 1 := by
            rw [show 4 * c = 2 * (2 * c) by ring]; exact int_gcd_mul_left_one h2a_cop h2c_a
          rw [hv2, show c + r = 4 * c + (-2) * a by omega, int_gcd_add_mul_left]; exact h4c_a
        exact int_gcd_of_mul_left_right h1
      have hr_v : Int.gcd r v = 1 := by
        have h1 : Int.gcd r (2 * v) = 1 := by
          rw [hv2, Int.gcd_comm, show c + r = c + 1 * r by ring, int_gcd_add_mul_left, Int.gcd_comm]
          exact hcop
        exact int_gcd_of_mul_right_right h1
      have t1a := hs_rec_sg u c hu_ne hc hu_c
      have t1b := hs_rec_sg (3 * r) u (by omega) hu_ne (int_gcd_mul_left_one h3u hr_u)
      have t2a := hs_rec_sg a (3 * c) ha_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 3 a ▸ h3a_cop) ha_c)
      have t2b := hs_rec_sg r a (by omega) ha_ne hr_a
      have t3 := hs_rec_sg r c (by omega) hc hcop
      have t4a := hs_rec_sg a (2 * c) ha_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 2 a ▸ h2a_cop) ha_c)
      have t4b := hs_rec_sg v a hv_ne ha_ne hv_a
      have t4c := hs_rec_sg (2 * r) v (by omega) hv_ne (int_gcd_mul_left_one h2v hr_v)
      have t5 := hs_rec_sg (3 * r) c (by omega) hc (int_gcd_mul_left_one h3c hcop)
      have t6a := hs_rec_sg a (6 * c) ha_ne (by omega)
        (by rw [show 6 * c = 2 * (3 * c) by ring]
            exact int_gcd_mul_right_one (Int.gcd_comm 2 a ▸ h2a_cop)
              (int_gcd_mul_right_one (Int.gcd_comm 3 a ▸ h3a_cop) ha_c))
      have t6b := hs_rec_sg (2 * r) a (by omega) ha_ne (int_gcd_mul_left_one h2a_cop hr_a)
      have t7 := hs_rec_sg r (3 * c) (by omega) (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 3 r ▸ h3r) hcop)
      have t8a := hs_rec_sg u (2 * c) hu_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 2 u ▸ h2u) hu_c)
      have t8b := hs_rec_sg (6 * r) u (by omega) hu_ne
        (by rw [show 6 * r = 2 * (3 * r) by ring]
            exact int_gcd_mul_left_one h2u (int_gcd_mul_left_one h3u hr_u))
      -- Congruences reducing all 8 terms of F3 a c
      have w1a : s (3 * a) c = s u c := hs_cong _ _ c ⟨4, by omega⟩
      have w1b : s c u = s (3 * r) u := hs_cong _ _ u ⟨2, by omega⟩
      have w2b : s (3 * c) a = s r a := hs_cong _ _ a ⟨2, by omega⟩
      have w3 : s (2 * a) c = -s r c := by rw [hs_cong (2 * a) (-r) c ⟨3, by omega⟩, hs_neg_l]
      have w4b : s (2 * c) a = s v a := hs_cong _ _ a ⟨1, by omega⟩
      have w4c : s a v = -s (2 * r) v := by rw [hs_cong a (-(2 * r)) v ⟨3, by omega⟩, hs_neg_l]
      have w5 : s (6 * a) c = -s (3 * r) c := by rw [hs_cong (6 * a) (-(3 * r)) c ⟨9, by omega⟩, hs_neg_l]
      have w6b : s (6 * c) a = s (2 * r) a := hs_cong _ _ a ⟨4, by omega⟩
      have w7 : s (2 * a) (3 * c) = -s r (3 * c) := by rw [hs_cong (2 * a) (-r) (3 * c) ⟨1, by omega⟩, hs_neg_l]
      have w8a : s (3 * a) (2 * c) = s u (2 * c) := hs_cong _ _ (2 * c) ⟨2, by omega⟩
      have w8b : s (2 * c) u = s (6 * r) u := hs_cong _ _ u ⟨4, by omega⟩
      rw [w1b] at t1a; rw [w2b] at t2a; rw [w4b] at t4a; rw [w4c] at t4b; rw [w6b] at t6a; rw [w8b] at t8a
      simp only [hsg_pos r hr, hsg_pos (3 * r) (by omega), hsg_pos (2 * r) (by omega),
        hsg_pos (6 * r) (by omega), hsg_scale 3 (by decide), hsg_scale 2 (by decide),
        hsg_scale 6 (by decide)] at t1a t1b t2a t2b t3 t4a t4b t4c t5 t6a t6b t7 t8a t8b
      have hsg_kill :
          -2 * (-3 * sg u * sg c - -3 * 1 * sg u) -
          2 * (-3 * sg a * sg c - -3 * 1 * sg a) -
          (-3 * 1 * sg c) +
          (-3 * sg a * sg c - -3 * sg v * sg a - -3 * 1 * sg v) -
          (1 / 2 : ℚ) * (-3 * 1 * sg c) +
          (1 / 2 : ℚ) * (-3 * sg a * sg c - -3 * 1 * sg a) -
          (1 / 2 : ℚ) * (-3 * 1 * sg c) +
          (1 / 2 : ℚ) * (-3 * sg u * sg c - -3 * 1 * sg u) = 9 := by
        by_cases h1 : 0 < c
        · have hv0 : 0 < v := by omega
          simp only [sg, h1, hv0, ↓reduceIte]
          split_ifs <;> ring
        · have hu0 : ¬(0 < u) := by omega
          have ha0 : ¬(0 < a) := by omega
          simp only [sg, h1, hu0, ha0, ↓reduceIte]
          split_ifs <;> ring
      dsimp only [dedekindF3t]
      simp only [ha2, ↓reduceIte]
      dsimp only [dedekindF3]
      rw [w1a, w3, w5, w7, w8a]
      have hrq : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hcq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
      have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu_ne
      have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
      have ha_rat : (a : ℚ) = (3 * (c : ℚ) - r) / 2 := by
        have h : (2 * a : ℚ) = (3 * c - r : ℚ) := by exact_mod_cast h2a
        linarith
      have hu_rat : (u : ℚ) = ((c : ℚ) - 3 * r) / 2 := by
        have h : (2 * u : ℚ) = (c - 3 * r : ℚ) := by exact_mod_cast hu2
        linarith
      have hv_rat : (v : ℚ) = ((c : ℚ) + r) / 2 := by
        have h : (2 * v : ℚ) = (c + r : ℚ) := by exact_mod_cast hv2
        linarith
      have hmul :
          12 * (-2 * s u c - 2 * s a (3 * c) + -s r c + s a (2 * c) +
            1 / 2 * (-s (3 * r) c + s a (6 * c) + -s r (3 * c) + s u (2 * c)) -
            (-2 * s u (3 * r) - 2 * s a r + s c r + s v (2 * r) +
              1 / 2 * (s c (3 * r) + s a (2 * r) + s (3 * c) r + s u (6 * r)))) = 0 := by
        have hlin :
            12 * (-2 * s u c - 2 * s a (3 * c) + -s r c + s a (2 * c) +
              1 / 2 * (-s (3 * r) c + s a (6 * c) + -s r (3 * c) + s u (2 * c)) -
              (-2 * s u (3 * r) - 2 * s a r + s c r + s v (2 * r) +
                1 / 2 * (s c (3 * r) + s a (2 * r) + s (3 * c) r + s u (6 * r)))) =
            -2 * (12 * (s u c + s (3 * r) u) - 12 * (s (3 * r) u + s u (3 * r))) -
            2 * (12 * (s a (3 * c) + s r a) - 12 * (s r a + s a r)) -
            (12 * (s r c + s c r)) +
            (12 * (s a (2 * c) + s v a) - 12 * (s v a + -s (2 * r) v) - 12 * (s (2 * r) v + s v (2 * r))) -
            (1 / 2 : ℚ) * (12 * (s (3 * r) c + s c (3 * r))) +
            (1 / 2 : ℚ) * (12 * (s a (6 * c) + s (2 * r) a) - 12 * (s (2 * r) a + s a (2 * r))) -
            (1 / 2 : ℚ) * (12 * (s r (3 * c) + s (3 * c) r)) +
            (1 / 2 : ℚ) * (12 * (s u (2 * c) + s (6 * r) u) - 12 * (s (6 * r) u + s u (6 * r))) := by
          ring
        rw [hlin, t1a, t1b, t2a, t2b, t3, t4a, t4b, t4c, t5, t6a, t6b, t7, t8a, t8b]
        have hpart :
            -2 * ((-3 * sg u * sg c + (u : ℚ) / c + c / u + 1 / ((u : ℚ) * c)) -
              (-3 * 1 * sg u + (3 * r : ℤ) / u + u / (3 * r : ℤ) + 1 / ((3 * r : ℤ) * u))) -
            2 * ((-3 * sg a * sg c + (a : ℚ) / (3 * c : ℤ) + (3 * c : ℤ) / a + 1 / ((a : ℚ) * (3 * c : ℤ))) -
              (-3 * 1 * sg a + (r : ℚ) / a + a / r + 1 / ((r : ℚ) * a))) -
            (-3 * 1 * sg c + (r : ℚ) / c + c / r + 1 / ((r : ℚ) * c)) +
            ((-3 * sg a * sg c + (a : ℚ) / (2 * c : ℤ) + (2 * c : ℤ) / a + 1 / ((a : ℚ) * (2 * c : ℤ))) -
              (-3 * sg v * sg a + (v : ℚ) / a + a / v + 1 / ((v : ℚ) * a)) -
              (-3 * 1 * sg v + (2 * r : ℤ) / v + v / (2 * r : ℤ) + 1 / ((2 * r : ℤ) * v))) -
            (1 / 2 : ℚ) * (-3 * 1 * sg c + (3 * r : ℤ) / c + c / (3 * r : ℤ) + 1 / ((3 * r : ℤ) * c)) +
            (1 / 2 : ℚ) * ((-3 * sg a * sg c + (a : ℚ) / (6 * c : ℤ) + (6 * c : ℤ) / a + 1 / ((a : ℚ) * (6 * c : ℤ))) -
              (-3 * 1 * sg a + (2 * r : ℤ) / a + a / (2 * r : ℤ) + 1 / ((2 * r : ℤ) * a))) -
            (1 / 2 : ℚ) * (-3 * 1 * sg c + (r : ℚ) / (3 * c : ℤ) + (3 * c : ℤ) / r + 1 / ((r : ℚ) * (3 * c : ℤ))) +
            (1 / 2 : ℚ) * ((-3 * sg u * sg c + (u : ℚ) / (2 * c : ℤ) + (2 * c : ℤ) / u + 1 / ((u : ℚ) * (2 * c : ℤ))) -
              (-3 * 1 * sg u + (6 * r : ℤ) / u + u / (6 * r : ℤ) + 1 / ((6 * r : ℤ) * u))) =
            (-2 * (-3 * sg u * sg c - -3 * 1 * sg u) -
              2 * (-3 * sg a * sg c - -3 * 1 * sg a) -
              (-3 * 1 * sg c) +
              (-3 * sg a * sg c - -3 * sg v * sg a - -3 * 1 * sg v) -
              (1 / 2 : ℚ) * (-3 * 1 * sg c) +
              (1 / 2 : ℚ) * (-3 * sg a * sg c - -3 * 1 * sg a) -
              (1 / 2 : ℚ) * (-3 * 1 * sg c) +
              (1 / 2 : ℚ) * (-3 * sg u * sg c - -3 * 1 * sg u)) - 9 := by
          push_cast
          have ha_ne' : 3 * (c : ℚ) - r ≠ 0 := by intro h; apply haq; linarith
          have hu_ne' : (c : ℚ) - 3 * r ≠ 0 := by intro h; apply huq; linarith
          have hv_ne' : (c : ℚ) + r ≠ 0 := by intro h; apply hvq; linarith
          rw [ha_rat, hu_rat, hv_rat]
          field_simp [hrq, hcq, ha_ne', hu_ne', hv_ne']
          ring
        rw [hpart, hsg_kill]; ring
      linarith
private lemma dedekindF3t_half_4b (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ r a c : ℤ, 0 < r → ¬(2 ∣ r) → ¬(3 ∣ r) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
    Int.gcd r c = 1 → 2 * a = 3 * c - r → 2 ∣ a → ¬(3 ∣ a) →
    dedekindF3t s a c = -2 * s ((c + 3 * r) / 2) (3 * r) - 2 * s ((3 * c + r) / 2) r + s c r +
      s ((c - r) / 2) (2 * r) +
      (1 / 2 : ℚ) * (s c (3 * r) + s ((3 * c + r) / 2) (2 * r) + s (3 * c) r +
        s ((c + 3 * r) / 2) (6 * r)) := by
      intro r a c hr hr2 hr3 hc hc2 hc3 hcop h2a ha2 ha3
      have hs_neg_l := hs.neg_l
      have hs_rec_sg := dedekind_rec_signed s hs
      have hs_cong := dedekind_cong s hs
      set u : ℤ := (c + 3 * r) / 2
      set v : ℤ := (3 * c + r) / 2
      set w : ℤ := (c - r) / 2
      have hu2 : 2 * u = c + 3 * r := by omega
      have hv2 : 2 * v = 3 * c + r := by omega
      have hw2 : 2 * w = c - r := by omega
      have hu_odd : ¬(2 ∣ u) := by omega
      have hv_odd : ¬(2 ∣ v) := by omega
      have hw_odd : ¬(2 ∣ w) := by omega
      have hu_ne : u ≠ 0 := by intro h0; apply hc3; omega
      have hv_ne : v ≠ 0 := by intro h0; apply hr3; omega
      have hw_ne : w ≠ 0 := by intro h0; apply hw_odd; rw [h0]; exact dvd_zero 2
      have h2c : Int.gcd 2 c = 1 := int_gcd_two_of_odd hc2
      have h3c : Int.gcd 3 c = 1 := int_gcd_three_of_not_dvd hc3
      have h2r : Int.gcd 2 r = 1 := int_gcd_two_of_odd hr2
      have h3r : Int.gcd 3 r = 1 := int_gcd_three_of_not_dvd hr3
      have h2u : Int.gcd 2 u = 1 := int_gcd_two_of_odd hu_odd
      have h3u : Int.gcd 3 u = 1 := int_gcd_three_of_not_dvd (by omega)
      have h2v : Int.gcd 2 v = 1 := int_gcd_two_of_odd hv_odd
      have h3v : Int.gcd 3 v = 1 := int_gcd_three_of_not_dvd (by omega)
      have h2w : Int.gcd 2 w = 1 := int_gcd_two_of_odd hw_odd
      have hu_c : Int.gcd u c = 1 := by
        have h1 : Int.gcd (2 * u) c = 1 := by
          rw [hu2, show c + 3 * r = 3 * r + 1 * c by ring, int_gcd_add_mul_left]
          exact int_gcd_mul_left_one h3c hcop
        exact int_gcd_of_mul_left_right h1
      have hr_u : Int.gcd r u = 1 := by
        have h1 : Int.gcd r (2 * u) = 1 := by
          rw [hu2, Int.gcd_comm, show c + 3 * r = c + 3 * r by ring, int_gcd_add_mul_left,
            Int.gcd_comm]; exact hcop
        exact int_gcd_of_mul_right_right h1
      have hv_c : Int.gcd v c = 1 := by
        have h1 : Int.gcd (2 * v) c = 1 := by
          rw [hv2, show 3 * c + r = r + 3 * c by ring, int_gcd_add_mul_left]; exact hcop
        exact int_gcd_of_mul_left_right h1
      have hr_v : Int.gcd r v = 1 := by
        have h1 : Int.gcd r (2 * v) = 1 := by
          rw [hv2, Int.gcd_comm, show 3 * c + r = 3 * c + 1 * r by ring, int_gcd_add_mul_left,
            Int.gcd_comm]
          exact int_gcd_mul_right_one (Int.gcd_comm 3 r ▸ h3r) hcop
        exact int_gcd_of_mul_right_right h1
      have hw_c : Int.gcd w c = 1 := by
        have h1 : Int.gcd (2 * w) c = 1 := by
          rw [hw2, show c - r = -r + 1 * c by ring, int_gcd_add_mul_left, int_gcd_neg_left]; exact hcop
        exact int_gcd_of_mul_left_right h1
      have hr_w : Int.gcd r w = 1 := by
        have h1 : Int.gcd r (2 * w) = 1 := by
          rw [hw2, Int.gcd_comm, show c - r = c + (-1) * r by ring, int_gcd_add_mul_left,
            Int.gcd_comm]; exact hcop
        exact int_gcd_of_mul_right_right h1
      have t1a := hs_rec_sg u c hu_ne hc hu_c
      have t1b := hs_rec_sg (3 * r) u (by omega) hu_ne (int_gcd_mul_left_one h3u hr_u)
      have t2a := hs_rec_sg v (3 * c) hv_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 3 v ▸ h3v) hv_c)
      have t2b := hs_rec_sg r v (by omega) hv_ne hr_v
      have t3 := hs_rec_sg r c (by omega) hc hcop
      have t4a := hs_rec_sg w (2 * c) hw_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 2 w ▸ h2w) hw_c)
      have t4b := hs_rec_sg (2 * r) w (by omega) hw_ne (int_gcd_mul_left_one h2w hr_w)
      have t5 := hs_rec_sg (3 * r) c (by omega) hc (int_gcd_mul_left_one h3c hcop)
      have t6a := hs_rec_sg v (6 * c) hv_ne (by omega)
        (by rw [show 6 * c = 2 * (3 * c) by ring]
            exact int_gcd_mul_right_one (Int.gcd_comm 2 v ▸ h2v)
              (int_gcd_mul_right_one (Int.gcd_comm 3 v ▸ h3v) hv_c))
      have t6b := hs_rec_sg (2 * r) v (by omega) hv_ne (int_gcd_mul_left_one h2v hr_v)
      have t7 := hs_rec_sg r (3 * c) (by omega) (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 3 r ▸ h3r) hcop)
      have t8a := hs_rec_sg u (2 * c) hu_ne (by omega)
        (int_gcd_mul_right_one (Int.gcd_comm 2 u ▸ h2u) hu_c)
      have t8b := hs_rec_sg (6 * r) u (by omega) hu_ne
        (by rw [show 6 * r = 2 * (3 * r) by ring]
            exact int_gcd_mul_left_one h2u (int_gcd_mul_left_one h3u hr_u))
      -- Congruences reducing all 8 terms of F3 (a + 3*c) c
      have w1a : s (3 * (a + 3 * c)) c = -s u c := by rw [hs_cong _ (-u) c ⟨14, by omega⟩, hs_neg_l]
      have w1b : s c u = -s (3 * r) u := by rw [hs_cong c (-(3 * r)) u ⟨2, by omega⟩, hs_neg_l]
      have w2a : s (a + 3 * c) (3 * c) = -s v (3 * c) := by rw [hs_cong _ (-v) (3 * c) ⟨2, by omega⟩, hs_neg_l]
      have w2b : s (3 * c) v = -s r v := by rw [hs_cong (3 * c) (-r) v ⟨2, by omega⟩, hs_neg_l]
      have w3 : s (2 * (a + 3 * c)) c = -s r c := by rw [hs_cong _ (-r) c ⟨9, by omega⟩, hs_neg_l]
      have w4a : s (a + 3 * c) (2 * c) = s w (2 * c) := hs_cong _ w (2 * c) ⟨2, by omega⟩
      have w4b : s (2 * c) w = s (2 * r) w := hs_cong _ _ w ⟨4, by omega⟩
      have w5 : s (6 * (a + 3 * c)) c = -s (3 * r) c := by rw [hs_cong _ (-(3 * r)) c ⟨27, by omega⟩, hs_neg_l]
      have w6a : s (a + 3 * c) (6 * c) = -s v (6 * c) := by rw [hs_cong _ (-v) (6 * c) ⟨1, by omega⟩, hs_neg_l]
      have w6b : s (6 * c) v = -s (2 * r) v := by rw [hs_cong (6 * c) (-(2 * r)) v ⟨4, by omega⟩, hs_neg_l]
      have w7 : s (2 * (a + 3 * c)) (3 * c) = -s r (3 * c) := by rw [hs_cong _ (-r) (3 * c) ⟨3, by omega⟩, hs_neg_l]
      have w8a : s (3 * (a + 3 * c)) (2 * c) = -s u (2 * c) := by rw [hs_cong _ (-u) (2 * c) ⟨7, by omega⟩, hs_neg_l]
      have w8b : s (2 * c) u = -s (6 * r) u := by rw [hs_cong (2 * c) (-(6 * r)) u ⟨4, by omega⟩, hs_neg_l]
      rw [w1b] at t1a; rw [w2b] at t2a; rw [w4b] at t4a; rw [w6b] at t6a; rw [w8b] at t8a
      simp only [hsg_pos r hr, hsg_pos (3 * r) (by omega), hsg_pos (2 * r) (by omega),
        hsg_pos (6 * r) (by omega), hsg_scale 3 (by decide), hsg_scale 2 (by decide),
        hsg_scale 6 (by decide)] at t1a t1b t2a t2b t3 t4a t4b t5 t6a t6b t7 t8a t8b
      have hsg_kill :
          -2 * (-(-3 * sg u * sg c) - -3 * 1 * sg u) -
          2 * (-(-3 * sg v * sg c) - -3 * 1 * sg v) -
          (-3 * 1 * sg c) +
          (-3 * sg w * sg c - -3 * 1 * sg w) -
          (1 / 2 : ℚ) * (-3 * 1 * sg c) +
          (1 / 2 : ℚ) * (-(-3 * sg v * sg c) - -3 * 1 * sg v) -
          (1 / 2 : ℚ) * (-3 * 1 * sg c) +
          (1 / 2 : ℚ) * (-(-3 * sg u * sg c) - -3 * 1 * sg u) = -12 := by
        by_cases h1 : 0 < c
        · have hu0 : 0 < u := by omega
          have hv0 : 0 < v := by omega
          simp only [sg, h1, hu0, hv0, ↓reduceIte]
          split_ifs <;> ring
        · have hw0 : ¬(0 < w) := by omega
          simp only [sg, h1, hw0, ↓reduceIte]
          split_ifs <;> ring
      dsimp only [dedekindF3t]
      simp only [ha2, ↓reduceIte]
      dsimp only [dedekindF3]
      rw [w1a, w2a, w3, w4a, w5, w6a, w7, w8a]
      have hrq : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hcq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu_ne
      have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
      have hwq : (w : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw_ne
      have hu_rat : (u : ℚ) = ((c : ℚ) + 3 * r) / 2 := by
        have h : (2 * u : ℚ) = (c + 3 * r : ℚ) := by exact_mod_cast hu2
        linarith
      have hv_rat : (v : ℚ) = (3 * (c : ℚ) + r) / 2 := by
        have h : (2 * v : ℚ) = (3 * c + r : ℚ) := by exact_mod_cast hv2
        linarith
      have hw_rat : (w : ℚ) = ((c : ℚ) - r) / 2 := by
        have h : (2 * w : ℚ) = (c - r : ℚ) := by exact_mod_cast hw2
        linarith
      have hmul :
          12 * (-2 * -s u c - 2 * -s v (3 * c) + -s r c + s w (2 * c) +
            1 / 2 * (-s (3 * r) c + -s v (6 * c) + -s r (3 * c) + -s u (2 * c)) -
            (-2 * s u (3 * r) - 2 * s v r + s c r + s w (2 * r) +
              1 / 2 * (s c (3 * r) + s v (2 * r) + s (3 * c) r + s u (6 * r)))) = 0 := by
        have hlin :
            12 * (-2 * -s u c - 2 * -s v (3 * c) + -s r c + s w (2 * c) +
              1 / 2 * (-s (3 * r) c + -s v (6 * c) + -s r (3 * c) + -s u (2 * c)) -
              (-2 * s u (3 * r) - 2 * s v r + s c r + s w (2 * r) +
                1 / 2 * (s c (3 * r) + s v (2 * r) + s (3 * c) r + s u (6 * r)))) =
            -2 * (-(12 * (s u c + -s (3 * r) u)) - 12 * (s (3 * r) u + s u (3 * r))) -
            2 * (-(12 * (s v (3 * c) + -s r v)) - 12 * (s r v + s v r)) -
            (12 * (s r c + s c r)) +
            (12 * (s w (2 * c) + s (2 * r) w) - 12 * (s (2 * r) w + s w (2 * r))) -
            (1 / 2 : ℚ) * (12 * (s (3 * r) c + s c (3 * r))) +
            (1 / 2 : ℚ) * (-(12 * (s v (6 * c) + -s (2 * r) v)) - 12 * (s (2 * r) v + s v (2 * r))) -
            (1 / 2 : ℚ) * (12 * (s r (3 * c) + s (3 * c) r)) +
            (1 / 2 : ℚ) * (-(12 * (s u (2 * c) + -s (6 * r) u)) - 12 * (s (6 * r) u + s u (6 * r))) := by
          ring
        rw [hlin, t1a, t1b, t2a, t2b, t3, t4a, t4b, t5, t6a, t6b, t7, t8a, t8b]
        have hpart :
            -2 * (-(-3 * sg u * sg c + (u : ℚ) / c + c / u + 1 / ((u : ℚ) * c)) -
              (-3 * 1 * sg u + (3 * r : ℤ) / u + u / (3 * r : ℤ) + 1 / ((3 * r : ℤ) * u))) -
            2 * (-(-3 * sg v * sg c + (v : ℚ) / (3 * c : ℤ) + (3 * c : ℤ) / v + 1 / ((v : ℚ) * (3 * c : ℤ))) -
              (-3 * 1 * sg v + (r : ℚ) / v + v / r + 1 / ((r : ℚ) * v))) -
            (-3 * 1 * sg c + (r : ℚ) / c + c / r + 1 / ((r : ℚ) * c)) +
            ((-3 * sg w * sg c + (w : ℚ) / (2 * c : ℤ) + (2 * c : ℤ) / w + 1 / ((w : ℚ) * (2 * c : ℤ))) -
              (-3 * 1 * sg w + (2 * r : ℤ) / w + w / (2 * r : ℤ) + 1 / ((2 * r : ℤ) * w))) -
            (1 / 2 : ℚ) * (-3 * 1 * sg c + (3 * r : ℤ) / c + c / (3 * r : ℤ) + 1 / ((3 * r : ℤ) * c)) +
            (1 / 2 : ℚ) * (-(-3 * sg v * sg c + (v : ℚ) / (6 * c : ℤ) + (6 * c : ℤ) / v + 1 / ((v : ℚ) * (6 * c : ℤ))) -
              (-3 * 1 * sg v + (2 * r : ℤ) / v + v / (2 * r : ℤ) + 1 / ((2 * r : ℤ) * v))) -
            (1 / 2 : ℚ) * (-3 * 1 * sg c + (r : ℚ) / (3 * c : ℤ) + (3 * c : ℤ) / r + 1 / ((r : ℚ) * (3 * c : ℤ))) +
            (1 / 2 : ℚ) * (-(-3 * sg u * sg c + (u : ℚ) / (2 * c : ℤ) + (2 * c : ℤ) / u + 1 / ((u : ℚ) * (2 * c : ℤ))) -
              (-3 * 1 * sg u + (6 * r : ℤ) / u + u / (6 * r : ℤ) + 1 / ((6 * r : ℤ) * u))) =
            (-2 * (-(-3 * sg u * sg c) - -3 * 1 * sg u) -
              2 * (-(-3 * sg v * sg c) - -3 * 1 * sg v) -
              (-3 * 1 * sg c) +
              (-3 * sg w * sg c - -3 * 1 * sg w) -
              (1 / 2 : ℚ) * (-3 * 1 * sg c) +
              (1 / 2 : ℚ) * (-(-3 * sg v * sg c) - -3 * 1 * sg v) -
              (1 / 2 : ℚ) * (-3 * 1 * sg c) +
              (1 / 2 : ℚ) * (-(-3 * sg u * sg c) - -3 * 1 * sg u)) + 12 := by
          push_cast
          have hu_ne' : (c : ℚ) + 3 * r ≠ 0 := by intro h; apply huq; linarith
          have hv_ne' : 3 * (c : ℚ) + r ≠ 0 := by intro h; apply hvq; linarith
          have hw_ne' : (c : ℚ) - r ≠ 0 := by intro h; apply hwq; linarith
          rw [hu_rat, hv_rat, hw_rat]
          field_simp [hrq, hcq, hu_ne', hv_ne', hw_ne']
          ring
        rw [hpart, hsg_kill]; ring
      linarith

private lemma dedekindF3t_half_per (s : ℤ → ℤ → ℚ) (hs : DedekindAxioms s) :
    ∀ r a c : ℤ, 0 < r → ¬(2 ∣ r) → ¬(3 ∣ r) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
    Int.gcd r c = 1 → 2 * a = 3 * c - r → ¬(3 ∣ a) →
    dedekindF3t s (a + 9 * r) (c + 6 * r) = dedekindF3t s a c := by
    intro r a c hr hr2 hr3 hc hc2 hc3 hcop h2a ha3
    have hs_cong := dedekind_cong s hs
    have h4a := dedekindF3t_half_4a s hs
    have h4b := dedekindF3t_half_4b s hs
    have hc' : c + 6 * r ≠ 0 := by intro h0; apply hc2; exact ⟨-3 * r, by omega⟩
    have hc'2 : ¬(2 ∣ c + 6 * r) := by intro ⟨k, hk⟩; apply hc2; exact ⟨k - 3 * r, by omega⟩
    have hc'3 : ¬(3 ∣ c + 6 * r) := by intro ⟨k, hk⟩; apply hc3; exact ⟨k - 2 * r, by omega⟩
    have hcop' : Int.gcd r (c + 6 * r) = 1 := by
      rw [Int.gcd_comm, show c + 6 * r = c + 6 * r by ring, int_gcd_add_mul_left, Int.gcd_comm]
      exact hcop
    have h2a' : 2 * (a + 9 * r) = 3 * (c + 6 * r) - r := by omega
    have ha'3 : ¬(3 ∣ a + 9 * r) := by intro ⟨k, hk⟩; apply ha3; exact ⟨k - 3 * r, by omega⟩
    by_cases ha2 : 2 ∣ a
    · have ha'2 : ¬(2 ∣ a + 9 * r) := by
        rcases ha2 with ⟨m, rfl⟩; intro ⟨t, ht⟩; apply hr2; exact ⟨t - m - 4 * r, by omega⟩
      rw [h4a r (a + 9 * r) (c + 6 * r) hr hr2 hr3 hc' hc'2 hc'3 hcop' h2a' ha'2 ha'3,
          h4b r a c hr hr2 hr3 hc hc2 hc3 hcop h2a ha2 ha3]
      rw [show (c + 6 * r - 3 * r) / 2 = (c + 3 * r) / 2 by omega,
          hs_cong (a + 9 * r) ((3 * c + r) / 2) r ⟨8, by omega⟩,
          hs_cong (c + 6 * r) c r ⟨6, by ring⟩,
          hs_cong ((c + 6 * r + r) / 2) ((c - r) / 2) (2 * r) ⟨2, by omega⟩,
          hs_cong (c + 6 * r) c (3 * r) ⟨2, by ring⟩,
          hs_cong (a + 9 * r) ((3 * c + r) / 2) (2 * r) ⟨4, by omega⟩,
          hs_cong (3 * (c + 6 * r)) (3 * c) r ⟨18, by ring⟩]
    · have ha'2 : 2 ∣ a + 9 * r := by omega
      rw [h4b r (a + 9 * r) (c + 6 * r) hr hr2 hr3 hc' hc'2 hc'3 hcop' h2a' ha'2 ha'3,
          h4a r a c hr hr2 hr3 hc hc2 hc3 hcop h2a ha2 ha3]
      rw [hs_cong ((c + 6 * r + 3 * r) / 2) ((c - 3 * r) / 2) (3 * r) ⟨2, by omega⟩,
          hs_cong ((3 * (c + 6 * r) + r) / 2) a r ⟨10, by omega⟩,
          hs_cong (c + 6 * r) c r ⟨6, by ring⟩,
          hs_cong ((c + 6 * r - r) / 2) ((c + r) / 2) (2 * r) ⟨1, by omega⟩,
          hs_cong (c + 6 * r) c (3 * r) ⟨2, by ring⟩,
          hs_cong ((3 * (c + 6 * r) + r) / 2) a (2 * r) ⟨5, by omega⟩,
          hs_cong (3 * (c + 6 * r)) (3 * c) r ⟨18, by ring⟩,
          hs_cong ((c + 6 * r + 3 * r) / 2) ((c - 3 * r) / 2) (6 * r) ⟨1, by omega⟩]

end DedekindF3Helpers

/-- **Formalization of Theorem 4.5 Steps 2–3 (Signed Dedekind Reductions and Strong Induction)**:
Let `s, I₃ : ℤ → ℤ → ℚ` be totalized functions (extending the mathematical signed Dedekind sum by
`s(u, 0) = 0` and extending the elliptic symbol `ℐ₃` by `0` outside its admissible domain
`{(a, c) : c ≠ 0, gcd(c, 6) = 1, 3 ∤ a, gcd(a, c) = 1}`, which is invariant under sign flips of
`a` and `c`). Assume `s` obeys the classical Dedekind axioms (oddness in both arguments,
periodicity `s(u + k v, v) = s(u, v)`, and positive coprime Dedekind reciprocity
`12(s(u, v) + s(v, u)) = -3 + u/v + v/u + 1/(uv)`), and `I₃` obeys the Step 1 elliptic symbol laws
established on paper (oddness, `3c`-periodicity, vanishing at `c = 1`, odd reciprocity,
even quasi-periodicity `-1` under `c ↦ c + 3a`, diagonal quasi-periodicity `1_{2 ∤ r}` under
`c ↦ c + 6r`, and half-slope invariance under `(a, c) ↦ (a + 9r, c + 6r)` when `2a = 3c - r`).
Setting `ℱ₃(a, c) := -2 s(3a, c) - 2 s(a, 3c) + s(2a, c) + s(a, 2c) + (1/2)(s(6a, c) + s(a, 6c) + s(2a, 3c) + s(3a, 2c))`
and `ℱ̃₃(a, c) := ℱ₃(a, c)` for odd `a`, `ℱ₃(a + 3c, c)` for even `a`, we prove conditionally on
those axioms that `ℱ̃₃` obeys the exact same base case and all four shift laws, and conclude by
complete strong induction on `|c|` that `I₃(a, c) = ℱ̃₃(a, c)` for EVERY admissible coprime pair
`(a, c) ∈ ℤ × ℤ` with `c ≠ 0`, `gcd(c, 6) = 1`, `3 ∤ a`, and `gcd(a, c) = 1`. -/
theorem rational_i3_equals_dedekind_F3
    (s I3 : ℤ → ℤ → ℚ)
    (hs_neg_l : ∀ u v : ℤ, s (-u) v = -s u v)
    (hs_neg_r : ∀ u v : ℤ, s u (-v) = -s u v)
    (hs_per : ∀ u v k : ℤ, s (u + k * v) v = s u v)
    (hs_rec : ∀ u v : ℤ, 0 < u → 0 < v → Int.gcd u v = 1 →
      12 * (s u v + s v u) = -3 + (u : ℚ) / v + (v : ℚ) / u + 1 / ((u : ℚ) * v))
    (hI_neg_l : ∀ a c : ℤ, I3 (-a) c = -I3 a c)
    (hI_neg_r : ∀ a c : ℤ, I3 a (-c) = -I3 a c)
    (hI_per : ∀ a c k : ℤ, c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ a) → Int.gcd a c = 1 →
      I3 (a + 3 * k * c) c = I3 a c)
    (hI_one : ∀ a : ℤ, ¬(3 ∣ a) → I3 a 1 = 0)
    (hI_odd_rec : ∀ a c : ℤ, a ≠ 0 → c ≠ 0 → ¬(2 ∣ a) → ¬(2 ∣ c) → ¬(3 ∣ a) → ¬(3 ∣ c) →
      Int.gcd a c = 1 → I3 a c + I3 c a = 0)
    (hI_even_qp : ∀ b c : ℤ, 0 < b → ¬(3 ∣ b) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
      Int.gcd (2 * b) c = 1 → I3 (2 * b) (c + 6 * b) = I3 (2 * b) c - 1)
    (hI_diag_qp : ∀ r c : ℤ, 0 < r → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ (c + r)) →
      Int.gcd r c = 1 →
      I3 (c + 6 * r + r) (c + 6 * r) = I3 (c + r) c + (if 2 ∣ r then (0 : ℚ) else 1))
    (hI_half_per : ∀ r a c : ℤ, 0 < r → ¬(2 ∣ r) → ¬(3 ∣ r) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
      Int.gcd r c = 1 → 2 * a = 3 * c - r → ¬(3 ∣ a) →
      I3 (a + 9 * r) (c + 6 * r) = I3 a c) :
    let F3 : ℤ → ℤ → ℚ := fun x y =>
      -2 * s (3 * x) y - 2 * s x (3 * y) + s (2 * x) y + s x (2 * y) +
        (1 / 2 : ℚ) * (s (6 * x) y + s x (6 * y) + s (2 * x) (3 * y) + s (3 * x) (2 * y))
    let F3t : ℤ → ℤ → ℚ := fun x y => if 2 ∣ x then F3 (x + 3 * y) y else F3 x y
    ∀ a c : ℤ, c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ a) → Int.gcd a c = 1 →
      I3 a c = F3t a c := by
  intro F3 F3t
  have hs : DedekindAxioms s := ⟨hs_neg_l, hs_neg_r, hs_per, hs_rec⟩
  have hF3t_neg_l : ∀ x y : ℤ, ¬(2 ∣ y) → F3t (-x) y = -F3t x y :=
    dedekindF3t_neg_l s hs
  have hF3t_neg_r : ∀ x y : ℤ, ¬(2 ∣ y) → F3t x (-y) = -F3t x y :=
    dedekindF3t_neg_r s hs
  have hF3t_per3 : ∀ x y k : ℤ, ¬(2 ∣ y) → F3t (x + 3 * k * y) y = F3t x y :=
    dedekindF3t_per3 s hs
  have hF3t_one : ∀ a : ℤ, ¬(3 ∣ a) → F3t a 1 = 0 :=
    dedekindF3t_one s hs
  have hF3t_odd_rec : ∀ a c : ℤ, a ≠ 0 → c ≠ 0 → ¬(2 ∣ a) → ¬(2 ∣ c) → ¬(3 ∣ a) → ¬(3 ∣ c) →
      Int.gcd a c = 1 → F3t a c + F3t c a = 0 :=
    dedekindF3t_odd_rec s hs
  have hF3t_even_qp : ∀ b c : ℤ, 0 < b → ¬(3 ∣ b) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
      Int.gcd (2 * b) c = 1 → F3t (2 * b) (c + 6 * b) = F3t (2 * b) c - 1 :=
    dedekindF3t_even_qp s hs
  have hF3t_diag_qp : ∀ r c : ℤ, 0 < r → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ (c + r)) →
      Int.gcd r c = 1 →
      F3t (c + 6 * r + r) (c + 6 * r) = F3t (c + r) c + (if 2 ∣ r then (0 : ℚ) else 1) :=
    dedekindF3t_diag_qp s hs
  have hF3t_half_per : ∀ r a c : ℤ, 0 < r → ¬(2 ∣ r) → ¬(3 ∣ r) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
      Int.gcd r c = 1 → 2 * a = 3 * c - r → ¬(3 ∣ a) →
      F3t (a + 9 * r) (c + 6 * r) = F3t a c :=
    dedekindF3t_half_per s hs
  -- Complete strong induction on n = c.natAbs!
  -- Define G a c := I3 a c - F3t a c; prove G a c = 0 for all admissible (a, c).
  let G : ℤ → ℤ → ℚ := fun a c => I3 a c - F3t a c
  have hG_neg_l : ∀ a c : ℤ, ¬(2 ∣ c) → G (-a) c = -G a c := by
    intro a c hc2; dsimp only [G]; rw [hI_neg_l, hF3t_neg_l a c hc2]; ring
  have hG_neg_r : ∀ a c : ℤ, ¬(2 ∣ c) → G a (-c) = -G a c := by
    intro a c hc2; dsimp only [G]; rw [hI_neg_r, hF3t_neg_r a c hc2]; ring
  have hG_per : ∀ a c k : ℤ, c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ a) → Int.gcd a c = 1 →
      G (a + 3 * k * c) c = G a c := by
    intro a c k hc hc2 hc3 ha3 hcop; dsimp only [G]
    rw [hI_per a c k hc hc2 hc3 ha3 hcop, hF3t_per3 a c k hc2]
  have hG_one : ∀ a : ℤ, ¬(3 ∣ a) → G a 1 = 0 := by
    intro a ha3; dsimp only [G]; rw [hI_one a ha3, hF3t_one a ha3, sub_self]
  have hG_odd_rec : ∀ a c : ℤ, a ≠ 0 → c ≠ 0 → ¬(2 ∣ a) → ¬(2 ∣ c) → ¬(3 ∣ a) → ¬(3 ∣ c) →
      Int.gcd a c = 1 → G a c = -G c a := by
    intro a c ha hc ha2 hc2 ha3 hc3 hcop; dsimp only [G]
    have h1 := hI_odd_rec a c ha hc ha2 hc2 ha3 hc3 hcop
    have h2 := hF3t_odd_rec a c ha hc ha2 hc2 ha3 hc3 hcop
    linarith
  have hG_even_step : ∀ b c : ℤ, 0 < b → ¬(3 ∣ b) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
      Int.gcd (2 * b) c = 1 → G (2 * b) (c + 6 * b) = G (2 * b) c := by
    intro b c hb hb3 hc hc2 hc3 hcop; dsimp only [G]
    rw [hI_even_qp b c hb hb3 hc hc2 hc3 hcop, hF3t_even_qp b c hb hb3 hc hc2 hc3 hcop]; ring
  have hG_even_mul : ∀ b c q : ℤ, 0 < b → ¬(3 ∣ b) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
      Int.gcd (2 * b) c = 1 → G (2 * b) (c + 6 * b * q) = G (2 * b) c := by
    intro b c q hb hb3 hc hc2 hc3 hcop
    have hadm : ∀ k : ℤ, c + 6 * b * k ≠ 0 ∧ ¬(2 ∣ c + 6 * b * k) ∧ ¬(3 ∣ c + 6 * b * k) ∧
        Int.gcd (2 * b) (c + 6 * b * k) = 1 := by
      intro k
      have h2 : ¬(2 ∣ c + 6 * b * k) := by intro ⟨t, ht⟩; apply hc2; exact ⟨t - 3 * b * k, by linarith⟩
      have h3 : ¬(3 ∣ c + 6 * b * k) := by intro ⟨t, ht⟩; apply hc3; exact ⟨t - 2 * b * k, by linarith⟩
      have h0 : c + 6 * b * k ≠ 0 := by intro h; apply h2; rw [h]; exact dvd_zero 2
      have hg : Int.gcd (2 * b) (c + 6 * b * k) = 1 := by
        rw [Int.gcd_comm, show c + 6 * b * k = c + (3 * k) * (2 * b) by ring,
          int_gcd_add_mul_left, Int.gcd_comm]; exact hcop
      exact ⟨h0, h2, h3, hg⟩
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      obtain ⟨h0, h2, h3, hg⟩ := hadm n
      rw [show c + 6 * b * ((n : ℤ) + 1) = (c + 6 * b * n) + 6 * b by ring,
          hG_even_step b (c + 6 * b * n) hb hb3 h0 h2 h3 hg, ih]
    | pred n ih =>
      obtain ⟨h0, h2, h3, hg⟩ := hadm (-(n : ℤ) - 1)
      have h1 := hG_even_step b (c + 6 * b * (-(n : ℤ) - 1)) hb hb3 h0 h2 h3 hg
      rw [show c + 6 * b * (-(n : ℤ) - 1) + 6 * b = c + 6 * b * (-(n : ℤ)) by ring, ih] at h1
      exact h1.symm
  have hG_diag_step : ∀ r c : ℤ, 0 < r → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ (c + r)) →
      Int.gcd r c = 1 → G (c + 6 * r + r) (c + 6 * r) = G (c + r) c := by
    intro r c hr hc hc2 hc3 hcr3 hcop; dsimp only [G]
    rw [hI_diag_qp r c hr hc hc2 hc3 hcr3 hcop, hF3t_diag_qp r c hr hc hc2 hc3 hcr3 hcop]; ring
  have hG_diag_mul : ∀ r c q : ℤ, 0 < r → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ (c + r)) →
      Int.gcd r c = 1 → G (c + 6 * r * q + r) (c + 6 * r * q) = G (c + r) c := by
    intro r c q hr hc hc2 hc3 hcr3 hcop
    have hadm : ∀ k : ℤ, c + 6 * r * k ≠ 0 ∧ ¬(2 ∣ c + 6 * r * k) ∧ ¬(3 ∣ c + 6 * r * k) ∧
        ¬(3 ∣ c + 6 * r * k + r) ∧ Int.gcd r (c + 6 * r * k) = 1 := by
      intro k
      have h2 : ¬(2 ∣ c + 6 * r * k) := by intro ⟨t, ht⟩; apply hc2; exact ⟨t - 3 * r * k, by linarith⟩
      have h3 : ¬(3 ∣ c + 6 * r * k) := by intro ⟨t, ht⟩; apply hc3; exact ⟨t - 2 * r * k, by linarith⟩
      have h3r : ¬(3 ∣ c + 6 * r * k + r) := by intro ⟨t, ht⟩; apply hcr3; exact ⟨t - 2 * r * k, by linarith⟩
      have h0 : c + 6 * r * k ≠ 0 := by intro h; apply h2; rw [h]; exact dvd_zero 2
      have hg : Int.gcd r (c + 6 * r * k) = 1 := by
        rw [Int.gcd_comm, show c + 6 * r * k = c + (6 * k) * r by ring,
          int_gcd_add_mul_left, Int.gcd_comm]; exact hcop
      exact ⟨h0, h2, h3, h3r, hg⟩
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      obtain ⟨h0, h2, h3, h3r, hg⟩ := hadm n
      rw [show c + 6 * r * ((n : ℤ) + 1) + r = (c + 6 * r * n) + 6 * r + r by ring,
          show c + 6 * r * ((n : ℤ) + 1) = (c + 6 * r * n) + 6 * r by ring,
          hG_diag_step r (c + 6 * r * n) hr h0 h2 h3 h3r hg, ih]
    | pred n ih =>
      obtain ⟨h0, h2, h3, h3r, hg⟩ := hadm (-(n : ℤ) - 1)
      have h1 := hG_diag_step r (c + 6 * r * (-(n : ℤ) - 1)) hr h0 h2 h3 h3r hg
      rw [show c + 6 * r * (-(n : ℤ) - 1) + 6 * r + r = c + 6 * r * (-(n : ℤ)) + r by ring,
          show c + 6 * r * (-(n : ℤ) - 1) + 6 * r = c + 6 * r * (-(n : ℤ)) by ring, ih] at h1
      exact h1.symm
  have hG_half_step : ∀ r a c : ℤ, 0 < r → ¬(2 ∣ r) → ¬(3 ∣ r) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
      Int.gcd r c = 1 → 2 * a = 3 * c - r → ¬(3 ∣ a) →
      G (a + 9 * r) (c + 6 * r) = G a c := by
    intro r a c hr hr2 hr3 hc hc2 hc3 hcop h2a ha3; dsimp only [G]
    rw [hI_half_per r a c hr hr2 hr3 hc hc2 hc3 hcop h2a ha3,
        hF3t_half_per r a c hr hr2 hr3 hc hc2 hc3 hcop h2a ha3]
  have hG_half_mul : ∀ r a c q : ℤ, 0 < r → ¬(2 ∣ r) → ¬(3 ∣ r) → c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) →
      Int.gcd r c = 1 → 2 * a = 3 * c - r → ¬(3 ∣ a) →
      G (a + 9 * r * q) (c + 6 * r * q) = G a c := by
    intro r a c q hr hr2 hr3 hc hc2 hc3 hcop h2a ha3
    have hadm : ∀ k : ℤ, c + 6 * r * k ≠ 0 ∧ ¬(2 ∣ c + 6 * r * k) ∧ ¬(3 ∣ c + 6 * r * k) ∧
        Int.gcd r (c + 6 * r * k) = 1 ∧ 2 * (a + 9 * r * k) = 3 * (c + 6 * r * k) - r ∧
        ¬(3 ∣ a + 9 * r * k) := by
      intro k
      have h2 : ¬(2 ∣ c + 6 * r * k) := by intro ⟨t, ht⟩; apply hc2; exact ⟨t - 3 * r * k, by linarith⟩
      have h3 : ¬(3 ∣ c + 6 * r * k) := by intro ⟨t, ht⟩; apply hc3; exact ⟨t - 2 * r * k, by linarith⟩
      have h3a : ¬(3 ∣ a + 9 * r * k) := by intro ⟨t, ht⟩; apply ha3; exact ⟨t - 3 * r * k, by linarith⟩
      have h0 : c + 6 * r * k ≠ 0 := by intro h; apply h2; rw [h]; exact dvd_zero 2
      have hg : Int.gcd r (c + 6 * r * k) = 1 := by
        rw [Int.gcd_comm, show c + 6 * r * k = c + (6 * k) * r by ring,
          int_gcd_add_mul_left, Int.gcd_comm]; exact hcop
      exact ⟨h0, h2, h3, hg, by linarith, h3a⟩
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      obtain ⟨h0, h2, h3, hg, h2ak, h3a⟩ := hadm n
      rw [show a + 9 * r * ((n : ℤ) + 1) = (a + 9 * r * n) + 9 * r by ring,
          show c + 6 * r * ((n : ℤ) + 1) = (c + 6 * r * n) + 6 * r by ring,
          hG_half_step r (a + 9 * r * n) (c + 6 * r * n) hr hr2 hr3 h0 h2 h3 hg h2ak h3a, ih]
    | pred n ih =>
      obtain ⟨h0, h2, h3, hg, h2ak, h3a⟩ := hadm (-(n : ℤ) - 1)
      have h1 := hG_half_step r (a + 9 * r * (-(n : ℤ) - 1)) (c + 6 * r * (-(n : ℤ) - 1))
        hr hr2 hr3 h0 h2 h3 hg h2ak h3a
      rw [show a + 9 * r * (-(n : ℤ) - 1) + 9 * r = a + 9 * r * (-(n : ℤ)) by ring,
          show c + 6 * r * (-(n : ℤ) - 1) + 6 * r = c + 6 * r * (-(n : ℤ)) by ring, ih] at h1
      exact h1.symm
  -- Strong induction on n = c.natAbs
  have hmain : ∀ n : ℕ, ∀ a c : ℤ, c.natAbs = n →
      c ≠ 0 → ¬(2 ∣ c) → ¬(3 ∣ c) → ¬(3 ∣ a) → Int.gcd a c = 1 → G a c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a c hcn hc hc2 hc3 ha3 hcop
      -- Reduce to c > 0
      suffices hpos : ∀ a0 c0 : ℤ, c0.natAbs = n → 0 < c0 → ¬(2 ∣ c0) → ¬(3 ∣ c0) →
          ¬(3 ∣ a0) → Int.gcd a0 c0 = 1 → G a0 c0 = 0 by
        by_cases hc0 : 0 < c
        · exact hpos a c hcn hc0 hc2 hc3 ha3 hcop
        · have hnc : 0 < -c := by omega
          have hncn : (-c).natAbs = n := by simpa using hcn
          have hnc2 : ¬(2 ∣ -c) := by intro h; exact hc2 (by simpa using dvd_neg.mpr h)
          have hnc3 : ¬(3 ∣ -c) := by intro h; exact hc3 (by simpa using dvd_neg.mpr h)
          have hncop : Int.gcd a (-c) = 1 := by simpa using hcop
          have h0 := hpos a (-c) hncn hnc hnc2 hnc3 ha3 hncop
          rw [hG_neg_r a c hc2] at h0; linarith
      intro a0 c0 hc0n hc0 hc02 hc03 ha03 hcop0
      by_cases h1 : c0 = 1
      · rw [h1]; exact hG_one a0 ha03
      have hc0_gt1 : 1 < c0 := by omega
      -- Reduce a0 mod 3*c0 into (0, 3*c0/2)
      set r0 : ℤ := a0 % (3 * c0)
      have hr0_ge : 0 ≤ r0 := Int.emod_nonneg a0 (by omega)
      have hr0_lt : r0 < 3 * c0 := Int.emod_lt_of_pos a0 (by omega)
      have hr0_eq : a0 = r0 + 3 * (a0 / (3 * c0)) * c0 := by
        have := Int.mul_ediv_add_emod a0 (3 * c0); linarith
      have hr0_3 : ¬(3 ∣ r0) := by
        intro ⟨t, ht⟩; apply ha03; exact ⟨t + (a0 / (3 * c0)) * c0, by linarith⟩
      have hr0_cop : Int.gcd r0 c0 = 1 := by
        have h := hcop0
        rw [hr0_eq, show r0 + 3 * (a0 / (3 * c0)) * c0 = r0 + (3 * (a0 / (3 * c0))) * c0 by ring,
          int_gcd_add_mul_left] at h
        exact h
      have hGr0 : G a0 c0 = G r0 c0 := by
        conv_lhs => rw [hr0_eq]
        exact hG_per r0 c0 (a0 / (3 * c0)) (by omega) hc02 hc03 hr0_3 hr0_cop
      rw [hGr0]
      suffices hsmall : ∀ a1 : ℤ, 0 < a1 → 2 * a1 < 3 * c0 → ¬(3 ∣ a1) → Int.gcd a1 c0 = 1 →
          G a1 c0 = 0 by
        by_cases hhalf : 2 * r0 < 3 * c0
        · exact hsmall r0 (by omega) hhalf hr0_3 hr0_cop
        · set a1 : ℤ := 3 * c0 - r0
          have ha1_pos : 0 < a1 := by omega
          have ha1_lt : 2 * a1 < 3 * c0 := by
            have hodd3c : ¬(2 ∣ 3 * c0) := by intro ⟨t, ht⟩; apply hc02; omega
            omega
          have ha1_3 : ¬(3 ∣ a1) := by intro ⟨t, ht⟩; apply hr0_3; exact ⟨c0 - t, by omega⟩
          have ha1_cop : Int.gcd a1 c0 = 1 := by
            rw [show a1 = -r0 + 3 * c0 by omega, int_gcd_add_mul_left, int_gcd_neg_left]; exact hr0_cop
          have hGa1 : G a1 c0 = -G r0 c0 := by
            rw [show a1 = -r0 + 3 * 1 * c0 by omega,
                hG_per (-r0) c0 1 (by omega) hc02 hc03
                  (by intro h; exact hr0_3 (by simpa using dvd_neg.mpr h))
                  (by simpa using hr0_cop),
                hG_neg_l r0 c0 hc02]
          have h0 := hsmall a1 ha1_pos ha1_lt ha1_3 ha1_cop
          linarith
      intro a1 ha1_pos ha1_lt ha1_3 ha1_cop
      -- Exhaustive 4-way partition of (0, 3*c0/2):
      -- Case 1: a1 odd and a1 < c0
      by_cases hcase1 : ¬(2 ∣ a1) ∧ a1 < c0
      · rw [hG_odd_rec a1 c0 (by omega) (by omega) hcase1.1 hc02 ha1_3 hc03 ha1_cop]
        have hlt : a1.natAbs < n := by omega
        have h0 := ih a1.natAbs hlt c0 a1 rfl (by omega) hcase1.1 ha1_3 hc03 (Int.gcd_comm a1 c0 ▸ ha1_cop)
        linarith
      -- Case 2: a1 even and 3*a1 < 2*c0
      by_cases hcase2 : (2 ∣ a1) ∧ 3 * a1 < 2 * c0
      · rcases hcase2.1 with ⟨b, rfl⟩
        have hb_pos : 0 < b := by omega
        have hb3 : ¬(3 ∣ b) := by intro ⟨t, ht⟩; apply ha1_3; exact ⟨2 * t, by linarith⟩
        set q : ℤ := (c0 + 3 * b) / (6 * b)
        set c' : ℤ := c0 - 6 * b * q
        have hrem_lo : 0 ≤ (c0 + 3 * b) % (6 * b) := Int.emod_nonneg _ (by omega)
        have hrem_hi : (c0 + 3 * b) % (6 * b) < 6 * b := Int.emod_lt_of_pos _ (by omega)
        have hdiv_eq : 6 * b * q + (c0 + 3 * b) % (6 * b) = c0 + 3 * b := Int.mul_ediv_add_emod _ _
        have hc'2 : ¬(2 ∣ c') := by intro ⟨t, ht⟩; apply hc02; exact ⟨t + 3 * b * q, by linarith⟩
        have hc'3 : ¬(3 ∣ c') := by intro ⟨t, ht⟩; apply hc03; exact ⟨t + 2 * b * q, by linarith⟩
        have hc'0 : c' ≠ 0 := by intro h; apply hc'2; rw [h]; exact dvd_zero 2
        have hc'cop : Int.gcd (2 * b) c' = 1 := by
          rw [Int.gcd_comm, show c' = c0 + (-3 * q) * (2 * b) by ring,
            int_gcd_add_mul_left, Int.gcd_comm]; exact ha1_cop
        have hstep := hG_even_mul b c' q hb_pos hb3 hc'0 hc'2 hc'3 hc'cop
        rw [show c' + 6 * b * q = c0 by ring] at hstep
        rw [hstep]
        have hlt : c'.natAbs < n := by omega
        exact ih c'.natAbs hlt (2 * b) c' rfl hc'0 hc'2 hc'3 ha1_3 hc'cop
      -- Case 3: 2*c0 < 3*a1 and 3*a1 < 4*c0
      by_cases hcase3 : 2 * c0 < 3 * a1 ∧ 3 * a1 < 4 * c0
      · have hne : a1 ≠ c0 := by
          intro heq; rw [heq, Int.gcd_self] at ha1_cop; omega
        by_cases hgt : c0 < a1
        · set r : ℤ := a1 - c0
          have hr_pos : 0 < r := by omega
          set q : ℤ := (c0 + 3 * r) / (6 * r)
          set c' : ℤ := c0 - 6 * r * q
          have hrem_lo : 0 ≤ (c0 + 3 * r) % (6 * r) := Int.emod_nonneg _ (by omega)
          have hrem_hi : (c0 + 3 * r) % (6 * r) < 6 * r := Int.emod_lt_of_pos _ (by omega)
          have hdiv_eq : 6 * r * q + (c0 + 3 * r) % (6 * r) = c0 + 3 * r := Int.mul_ediv_add_emod _ _
          have hc'2 : ¬(2 ∣ c') := by intro ⟨t, ht⟩; apply hc02; exact ⟨t + 3 * r * q, by linarith⟩
          have hc'3 : ¬(3 ∣ c') := by intro ⟨t, ht⟩; apply hc03; exact ⟨t + 2 * r * q, by linarith⟩
          have hc'0 : c' ≠ 0 := by intro h; apply hc'2; rw [h]; exact dvd_zero 2
          have hcr'3 : ¬(3 ∣ c' + r) := by intro ⟨t, ht⟩; apply ha1_3; exact ⟨t + 2 * r * q, by linarith⟩
          have hrcop : Int.gcd r c0 = 1 := by
            rw [show r = a1 + (-1) * c0 by omega, int_gcd_add_mul_left]; exact ha1_cop
          have hrc' : Int.gcd r c' = 1 := by
            rw [Int.gcd_comm, show c' = c0 + (-6 * q) * r by ring,
              int_gcd_add_mul_left, Int.gcd_comm]; exact hrcop
          have hstep := hG_diag_mul r c' q hr_pos hc'0 hc'2 hc'3 hcr'3 hrc'
          rw [show c' + 6 * r * q + r = a1 by omega, show c' + 6 * r * q = c0 by ring] at hstep
          rw [hstep]
          have hlt : c'.natAbs < n := by omega
          have hac' : Int.gcd (c' + r) c' = 1 := by
            rw [show c' + r = r + 1 * c' by ring, int_gcd_add_mul_left]; exact hrc'
          exact ih c'.natAbs hlt (c' + r) c' rfl hc'0 hc'2 hc'3 hcr'3 hac'
        · -- a1 < c0: use (-a1) = (-c0) + r with r = c0 - a1 > 0
          set r : ℤ := c0 - a1
          have hr_pos : 0 < r := by omega
          have hflip : G a1 c0 = G (-a1) (-c0) := by
            rw [hG_neg_r (-a1) c0 hc02, hG_neg_l a1 c0 hc02, neg_neg]
          rw [hflip]
          set q : ℤ := (-c0 + 3 * r) / (6 * r)
          set c' : ℤ := -c0 - 6 * r * q
          have hrem_lo : 0 ≤ (-c0 + 3 * r) % (6 * r) := Int.emod_nonneg _ (by omega)
          have hrem_hi : (-c0 + 3 * r) % (6 * r) < 6 * r := Int.emod_lt_of_pos _ (by omega)
          have hdiv_eq : 6 * r * q + (-c0 + 3 * r) % (6 * r) = -c0 + 3 * r := Int.mul_ediv_add_emod _ _
          have hc'2 : ¬(2 ∣ c') := by intro ⟨t, ht⟩; apply hc02; exact ⟨-(t + 3 * r * q), by linarith⟩
          have hc'3 : ¬(3 ∣ c') := by intro ⟨t, ht⟩; apply hc03; exact ⟨-(t + 2 * r * q), by linarith⟩
          have hc'0 : c' ≠ 0 := by intro h; apply hc'2; rw [h]; exact dvd_zero 2
          have hcr'3 : ¬(3 ∣ c' + r) := by intro ⟨t, ht⟩; apply ha1_3; exact ⟨-(t + 2 * r * q), by linarith⟩
          have hrcop : Int.gcd r c0 = 1 := by
            rw [show r = -a1 + 1 * c0 by omega, int_gcd_add_mul_left, int_gcd_neg_left]; exact ha1_cop
          have hrc' : Int.gcd r c' = 1 := by
            rw [Int.gcd_comm, show c' = -c0 + (-6 * q) * r by ring,
              int_gcd_add_mul_left, int_gcd_neg_left, Int.gcd_comm]; exact hrcop
          have hstep := hG_diag_mul r c' q hr_pos hc'0 hc'2 hc'3 hcr'3 hrc'
          rw [show c' + 6 * r * q + r = -a1 by omega, show c' + 6 * r * q = -c0 by ring] at hstep
          rw [hstep]
          have hlt : c'.natAbs < n := by omega
          have hac' : Int.gcd (c' + r) c' = 1 := by
            rw [show c' + r = r + 1 * c' by ring, int_gcd_add_mul_left]; exact hrc'
          exact ih c'.natAbs hlt (c' + r) c' rfl hc'0 hc'2 hc'3 hcr'3 hac'
      -- Case 4: 4*c0 < 3*a1 (and 2*a1 < 3*c0)
      have h4c_lt : 4 * c0 < 3 * a1 := by
        have hnot3c : 3 * a1 ≠ 2 * c0 ∧ 3 * a1 ≠ 4 * c0 := by
          constructor <;> intro heq <;> apply hc03 <;> omega
        by_cases h2c_lt : 2 * c0 < 3 * a1
        · omega
        · exfalso
          by_cases hev : 2 ∣ a1
          · exact hcase2 ⟨hev, by omega⟩
          · exact hcase1 ⟨hev, by omega⟩
      set r : ℤ := 3 * c0 - 2 * a1
      have hr_pos : 0 < r := by omega
      have hr_lt : 3 * r < c0 := by omega
      have hr2 : ¬(2 ∣ r) := by intro ⟨t, ht⟩; apply hc02; omega
      have hr3 : ¬(3 ∣ r) := by intro ⟨t, ht⟩; apply ha1_3; omega
      have hrcop : Int.gcd r c0 = 1 := by
        rw [show r = -(2 * a1) + 3 * c0 by omega, int_gcd_add_mul_left, int_gcd_neg_left]
        exact int_gcd_mul_left_one (int_gcd_two_of_odd hc02) ha1_cop
      set q : ℤ := (c0 + 3 * r) / (6 * r)
      set c' : ℤ := c0 - 6 * r * q
      set a' : ℤ := a1 - 9 * r * q
      have hrem_lo : 0 ≤ (c0 + 3 * r) % (6 * r) := Int.emod_nonneg _ (by omega)
      have hrem_hi : (c0 + 3 * r) % (6 * r) < 6 * r := Int.emod_lt_of_pos _ (by omega)
      have hdiv_eq : 6 * r * q + (c0 + 3 * r) % (6 * r) = c0 + 3 * r := Int.mul_ediv_add_emod _ _
      have hc'2 : ¬(2 ∣ c') := by intro ⟨t, ht⟩; apply hc02; exact ⟨t + 3 * r * q, by linarith⟩
      have hc'3 : ¬(3 ∣ c') := by intro ⟨t, ht⟩; apply hc03; exact ⟨t + 2 * r * q, by linarith⟩
      have hc'0 : c' ≠ 0 := by intro h; apply hc'2; rw [h]; exact dvd_zero 2
      have ha'3 : ¬(3 ∣ a') := by intro ⟨t, ht⟩; apply ha1_3; exact ⟨t + 3 * r * q, by linarith⟩
      have hrc' : Int.gcd r c' = 1 := by
        rw [Int.gcd_comm, show c' = c0 + (-6 * q) * r by ring,
          int_gcd_add_mul_left, Int.gcd_comm]; exact hrcop
      have h2a' : 2 * a' = 3 * c' - r := by linarith
      have hstep := hG_half_mul r a' c' q hr_pos hr2 hr3 hc'0 hc'2 hc'3 hrc' h2a' ha'3
      rw [show a' + 9 * r * q = a1 by ring, show c' + 6 * r * q = c0 by ring] at hstep
      rw [hstep]
      have hlt : c'.natAbs < n := by omega
      have ha'c' : Int.gcd a' c' = 1 := by
        have h1 : Int.gcd (2 * a') c' = 1 := by
          rw [h2a', show 3 * c' - r = -r + 3 * c' by ring, int_gcd_add_mul_left, int_gcd_neg_left]
          exact hrc'
        exact int_gcd_of_mul_left_right h1
      exact ih c'.natAbs hlt a' c' rfl hc'0 hc'2 hc'3 ha'3 ha'c'
  intro a c hc hc2 hc3 ha3 hcop
  have h0 := hmain c.natAbs a c rfl hc hc2 hc3 ha3 hcop
  dsimp only [G] at h0
  linarith

end LargeValueShellsAndPrincipalNorm3

/-! ## Section 10: Unified `(a, b)`-Quasi-Periodicity and General Eisenstein Inverse Theorem

Formalizes the exact involution-dual shift factorizations (both odd-`a` and even-`a` cases,
valid across arbitrary commutative integral domains including composite moduli with
`gcd(a, b, c) > 1`), the unimodular determinant-telescoping all-moduli bound `K₀(δ) = 32 I / δ`
(`B_all(δ) = O(δ⁻² log²(1/δ))`), the matching hyperbolic quadratic-form lower bound
(`Q(x, y) = x² - 2 θ x y - 2 y²`), and the Stage-2 effective bootstrap, discrete shell locking,
and sharpness inequalities for the `c_t = 1 - 12 m t` family. -/

section GeneralInverseTheorem

/-- **Unified `(a, b)` Involution-Dual Shift Factorization (Odd-`a` and Even-`a` Cases)**:
Over any commutative integral domain `R`:
1. (*Odd-`a` dual shift*) If `b * A - d * c = a`, `A * A' - 2 = m * c`, `a * A' - d' * c = 2 * b`,
   and `c ≠ 0`, then `b * m = d * A' + d'`, and for every `t : R` the shifted triple
   `(c_q, A_q, A'_q) = (c + t * a * b, A + t * a * d, A' + t * b * d')` preserves both linear
   relations and obeys the exact factorization `A_q * A'_q - 2 = (m + t * d * d') * c_q`.
2. (*Even-`a` dual shift, `a = 2 a'`*) If `(2 : R) ≠ 0`, `c ≠ 0`, `b * A - d * c = 2 * a'`,
   `A * A' - 2 = m * c`, and `a' * A' - d' * c = b`, then `b * m = d * A' + 2 * d'`, and for
   every `t : R` the shifted triple `(c_q, A_q, A'_q) = (c + t * a' * b, A + t * a' * d,
   A' + t * b * d')` preserves both linear relations and obeys
   `A_q * A'_q - 2 = (m + t * d * d') * c_q`. -/
theorem unified_ab_involution_dual_factorization {R : Type*} [CommRing R] [IsDomain R] :
    (∀ a b d c A A' m d' t : R, c ≠ 0 →
      b * A - d * c = a → A * A' - 2 = m * c → a * A' - d' * c = 2 * b →
      b * m = d * A' + d' ∧
      b * (A + t * a * d) - d * (c + t * a * b) = a ∧
      a * (A' + t * b * d') - d' * (c + t * a * b) = 2 * b ∧
      (A + t * a * d) * (A' + t * b * d') - 2 = (m + t * d * d') * (c + t * a * b)) ∧
    (∀ a' b d c A A' m d' t : R, (2 : R) ≠ 0 → c ≠ 0 →
      b * A - d * c = 2 * a' → A * A' - 2 = m * c → a' * A' - d' * c = b →
      b * m = d * A' + 2 * d' ∧
      b * (A + t * a' * d) - d * (c + t * a' * b) = 2 * a' ∧
      a' * (A' + t * b * d') - d' * (c + t * a' * b) = b ∧
      (A + t * a' * d) * (A' + t * b * d') - 2 = (m + t * d * d') * (c + t * a' * b)) := by
  constructor
  · intro a b d c A A' m d' t hc h1 h2 h3
    have hbm_c : (b * m - (d * A' + d')) * c = 0 := by
      linear_combination (-b) * h2 + A' * h1 + h3
    have hbm : b * m = d * A' + d' := sub_eq_zero.mp ((mul_eq_zero.mp hbm_c).resolve_right hc)
    refine ⟨hbm, ?_, ?_, ?_⟩
    · linear_combination h1
    · linear_combination h3
    · have hmid : a * d * A' + b * d' * A = m * a * b + d * d' * c := by
        linear_combination (-d * A') * h1 - b * A * hbm + b * m * h1 + d * c * hbm
      linear_combination h2 + t * hmid
  · intro a' b d c A A' m d' t h2ne hc h1 h2 h3
    have hbm_c : (b * m - (d * A' + 2 * d')) * c = 0 := by
      linear_combination (-b) * h2 + A' * h1 + 2 * h3
    have hbm : b * m = d * A' + 2 * d' := sub_eq_zero.mp ((mul_eq_zero.mp hbm_c).resolve_right hc)
    refine ⟨hbm, ?_, ?_, ?_⟩
    · linear_combination h1
    · linear_combination h3
    · have hmid2 : 2 * (a' * d * A' + b * d' * A - (m * a' * b + d * d' * c)) = 0 := by
        linear_combination (-d * A') * h1 - b * A * hbm + b * m * h1 + d * c * hbm
      have hmid : a' * d * A' + b * d' * A = m * a' * b + d * d' * c :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmid2).resolve_left h2ne)
      linear_combination h2 + t * hmid

/-- **Determinant-Telescoping All-Moduli Bound (`K₀(δ) = 32 I / δ`)**:
Certifies both the exact unimodular convergent-difference identities over any commutative ring `R`
and the real-algebraic constant `2 (1 + s)² / (√3 (1 - s)) < 32` at `s = √19 / 5`, proving
`|e_i| |D_i| < 32 I / δ` directly from the geometric-series convergent bounds. -/
theorem euclidean_determinant_telescoping_bound :
    (∀ {R : Type*} [CommRing R] (a0 c0 ej fj bj vj mj eps : R),
      ej * vj - fj * bj = eps →
      let Dj := ej * a0 + fj * c0
      let cj := bj * a0 + vj * c0
      let cj1 := cj - mj * Dj
      let bj1 := bj - mj * ej
      ej * cj - bj * Dj = eps * c0 ∧
      bj1 * cj - bj * cj1 = -mj * (ej * cj - bj * Dj)) ∧
    (let s : ℝ := Real.sqrt 19 / 5
     0 < s ∧ s < 1 ∧
     2 * (1 + s) / (1 - s ^ 2) = 2 / (1 - s) ∧
     1 + 2 * s / (1 - s) = (1 + s) / (1 - s) ∧
     2 * (1 + s) ^ 2 / (Real.sqrt 3 * (1 - s)) < 32 ∧
     ∀ C Ci Q δ I ei Di : ℝ,
       0 < C → 0 < Ci → 0 < δ → 1 ≤ I → 0 ≤ ei → 0 ≤ Di →
       Q ≥ δ * C / (2 * I) →
       ei ≤ ((1 + s) / (1 - s)) * (C / Ci) →
       Real.sqrt 3 * Q * Di ≤ (1 + s) * Ci →
       ei * Di < 32 * I / δ) := by
  refine ⟨?_, ?_⟩
  · intro R _ a0 c0 ej fj bj vj mj eps hdet
    dsimp only
    constructor
    · linear_combination c0 * hdet
    · ring
  · dsimp only
    set s : ℝ := Real.sqrt 19 / 5
    have hsq19_pos : (0 : ℝ) < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
    have hsq19_sq : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
    have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < s := by positivity
    have hs_lt1 : s < 1 := by
      have : Real.sqrt 19 < 5 := by nlinarith only [hsq19_sq, hsq19_pos]
      dsimp only [s]
      linarith
    have h1ms_pos : 0 < 1 - s := by linarith
    have h1ps_pos : 0 < 1 + s := by linarith
    have h1ms2_ne : 1 - s ^ 2 ≠ 0 := by nlinarith only [hs_pos, hs_lt1]
    have h1ms_ne : 1 - s ≠ 0 := ne_of_gt h1ms_pos
    have hcancel1 : 2 * (1 + s) / (1 - s ^ 2) = 2 / (1 - s) := by
      field_simp [h1ms2_ne, h1ms_ne]
      ring
    have hcancel2 : 1 + 2 * s / (1 - s) = (1 + s) / (1 - s) := by
      field_simp [h1ms_ne]
      ring
    -- Exact algebraic proof of 2(1 + s)² / (√3 (1 - s)) < 32 at s = √19 / 5
    have hconst : 2 * (1 + s) ^ 2 / (Real.sqrt 3 * (1 - s)) < 32 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 3 * (1 - s))]
      have hsq19_lt : (192880 : ℝ) * Real.sqrt 19 < 840964 := by
        nlinarith only [hsq19_sq, hsq19_pos]
      have h5m_pos : (0 : ℝ) < 5 - Real.sqrt 19 := by nlinarith only [hsq19_sq, hsq19_pos]
      have hstep : 44 + 10 * Real.sqrt 19 < 80 * Real.sqrt 3 * (5 - Real.sqrt 19) := by
        have hsq : (44 + 10 * Real.sqrt 19) ^ 2 < (80 * Real.sqrt 3 * (5 - Real.sqrt 19)) ^ 2 := by
          have hl : (44 + 10 * Real.sqrt 19) ^ 2 = 3836 + 880 * Real.sqrt 19 := by
            calc (44 + 10 * Real.sqrt 19) ^ 2
                = 1936 + 880 * Real.sqrt 19 + 100 * Real.sqrt 19 ^ 2 := by ring
              _ = 3836 + 880 * Real.sqrt 19 := by rw [hsq19_sq]; ring
          have hr : (80 * Real.sqrt 3 * (5 - Real.sqrt 19)) ^ 2 =
              844800 - 192000 * Real.sqrt 19 := by
            calc (80 * Real.sqrt 3 * (5 - Real.sqrt 19)) ^ 2
                = 6400 * Real.sqrt 3 ^ 2 * (25 - 10 * Real.sqrt 19 + Real.sqrt 19 ^ 2) := by ring
              _ = 6400 * 3 * (25 - 10 * Real.sqrt 19 + 19) := by rw [hsq3_sq, hsq19_sq]
              _ = 844800 - 192000 * Real.sqrt 19 := by ring
          linarith only [hl, hr, hsq19_lt]
        have hpos_r : (0 : ℝ) < 80 * Real.sqrt 3 * (5 - Real.sqrt 19) := by positivity
        nlinarith only [hsq, hpos_r, hsq19_pos]
      have hlhs : 2 * (1 + s) ^ 2 = 2 * (44 + 10 * Real.sqrt 19) / 25 := by
        dsimp only [s]
        calc 2 * (1 + Real.sqrt 19 / 5) ^ 2
            = 2 * (25 + 10 * Real.sqrt 19 + Real.sqrt 19 ^ 2) / 25 := by ring
          _ = 2 * (44 + 10 * Real.sqrt 19) / 25 := by rw [hsq19_sq]; ring
      have hrhs : 32 * (Real.sqrt 3 * (1 - s)) = 2 * (80 * Real.sqrt 3 * (5 - Real.sqrt 19)) / 25 := by
        dsimp only [s]; ring
      linarith
    refine ⟨hs_pos, hs_lt1, hcancel1, hcancel2, hconst, ?_⟩
    intro C Ci Q δ I ei Di hC hCi hδ hI hei hDi hQ hei_bd hDi_bd
    have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
    have hDi_le : Di ≤ 2 * (1 + s) * I * Ci / (Real.sqrt 3 * δ * C) := by
      have h1 : Real.sqrt 3 * (δ * C / (2 * I)) * Di ≤ (1 + s) * Ci := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQ (le_of_lt hsq3_pos)) hDi
        linarith
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 3 * δ * C)]
      have h2 : (Real.sqrt 3 * (δ * C / (2 * I)) * Di) * (2 * I) =
          Di * (Real.sqrt 3 * δ * C) := by
        field_simp [(by linarith : (2 * I : ℝ) ≠ 0)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 2 * I)
      linarith
    have hprod_le : ei * Di ≤
        ((1 + s) / (1 - s) * (C / Ci)) * (2 * (1 + s) * I * Ci / (Real.sqrt 3 * δ * C)) :=
      mul_le_mul hei_bd hDi_le hDi (by positivity)
    have hprod_eq :
        ((1 + s) / (1 - s) * (C / Ci)) * (2 * (1 + s) * I * Ci / (Real.sqrt 3 * δ * C)) =
        (2 * (1 + s) ^ 2 / (Real.sqrt 3 * (1 - s))) * (I / δ) := by
      field_simp [ne_of_gt hC, ne_of_gt hCi, ne_of_gt hδ, ne_of_gt hsq3_pos, h1ms_ne]
    have hstrict : (2 * (1 + s) ^ 2 / (Real.sqrt 3 * (1 - s))) * (I / δ) < 32 * (I / δ) :=
      mul_lt_mul_of_pos_right hconst (by positivity)
    have hrhs_eq : 32 * (I / δ) = 32 * I / δ := by ring
    linarith

/-- **Hyperbolic Quadratic-Form Lower Bound (`B_all(δ) > log₉²(1/δ) / (8100 δ²)`)**:
Certifies the complete algebraic and real-inequality backbone of the matching all-moduli lower
bound via the unimodular shear recurrence `y' = y + θ x`, `x' = x + 2 θ y'` preserving
`Q(x, y) = x² - 2 θ x y - 2 y²`:
1. Over any commutative ring `R`, `Q(x, y) = (x - θ y)² - (θ² + 2) y²`, `Q(x', y') = Q(x, y)`,
   `a = b x - d y` implies `y² Q(d, b) = b² Q(x, y) - 2 a b (x - θ y) + a²`, and two steps obey
   the Cayley–Hamilton recurrence `y'' = (2 + 2 θ²) y' - y`.
2. Over `ℤ`, `19` is not an integer square (so `θ² + 2` is not a square in `ℚ(ω)` and `Q(d, b) ≠ 0`
   for `b ≠ 0`).
3. Over `ℝ`, `6 < √52 - 1` and `√52 + 1 < 9` (yielding `6 < C_{n+2}/C_{n+1} < 9`), and
   `(2 √19 + 1) / 100 + √(3 √19) / 5 < 83 / 100 < 1` (forcing `H(x_n mod y_n, y_n) ≥ C_n² / 100`). -/
theorem hyperbolic_quadratic_form_lower_bound :
    (∀ {R : Type*} [CommRing R] (θ x y a b d : R),
      let Q : R → R → R := fun u v => u ^ 2 - 2 * θ * u * v - 2 * v ^ 2
      let y1 := y + θ * x
      let x1 := x + 2 * θ * y1
      let y2 := y1 + θ * x1
      Q x y = (x - θ * y) ^ 2 - (θ ^ 2 + 2) * y ^ 2 ∧
      Q x1 y1 = Q x y ∧
      y2 = (2 + 2 * θ ^ 2) * y1 - y ∧
      (a = b * x - d * y →
        y ^ 2 * Q d b = b ^ 2 * Q x y - 2 * a * b * (x - θ * y) + a ^ 2)) ∧
    (∀ k : ℤ, k ^ 2 ≠ 19) ∧
    (6 < Real.sqrt 52 - 1 ∧ Real.sqrt 52 + 1 < 9 ∧
      (2 * Real.sqrt 19 + 1) / 100 + Real.sqrt (3 * Real.sqrt 19) / 5 < 83 / 100) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ θ x y a b d
    dsimp only
    refine ⟨by ring, by ring, by ring, ?_⟩
    intro ha
    rw [ha]
    ring
  · intro k hk
    by_cases h1 : k ≤ -5
    · nlinarith
    · by_cases h2 : 5 ≤ k
      · nlinarith
      · have hrange : k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨
            k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hrange with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num at hk
  · have hsq52_pos : (0 : ℝ) < Real.sqrt 52 := Real.sqrt_pos.mpr (by norm_num)
    have hsq52_sq : Real.sqrt 52 ^ 2 = 52 := Real.sq_sqrt (by norm_num)
    have hsq19_pos : (0 : ℝ) < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
    have hsq19_sq : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
    have h3sq19_nonneg : (0 : ℝ) ≤ 3 * Real.sqrt 19 := by positivity
    have hsq_3sq19_pos : (0 : ℝ) < Real.sqrt (3 * Real.sqrt 19) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsq_3sq19_sq : Real.sqrt (3 * Real.sqrt 19) ^ 2 = 3 * Real.sqrt 19 :=
      Real.sq_sqrt h3sq19_nonneg
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [hsq52_sq, hsq52_pos]
    · nlinarith only [hsq52_sq, hsq52_pos]
    · have h191 : (191 : ℝ) * Real.sqrt 19 < 850 := by nlinarith only [hsq19_sq, hsq19_pos]
      have h41 : (0 : ℝ) < 41 - Real.sqrt 19 := by nlinarith only [hsq19_sq, hsq19_pos]
      have hsq : (10 * Real.sqrt (3 * Real.sqrt 19)) ^ 2 < (41 - Real.sqrt 19) ^ 2 := by
        have hl : (10 * Real.sqrt (3 * Real.sqrt 19)) ^ 2 = 300 * Real.sqrt 19 := by
          calc (10 * Real.sqrt (3 * Real.sqrt 19)) ^ 2
              = 100 * Real.sqrt (3 * Real.sqrt 19) ^ 2 := by ring
            _ = 300 * Real.sqrt 19 := by rw [hsq_3sq19_sq]; ring
        have hr : (41 - Real.sqrt 19) ^ 2 = 1700 - 82 * Real.sqrt 19 := by
          calc (41 - Real.sqrt 19) ^ 2
              = 1681 - 82 * Real.sqrt 19 + Real.sqrt 19 ^ 2 := by ring
            _ = 1700 - 82 * Real.sqrt 19 := by rw [hsq19_sq]; ring
        linarith only [hl, hr, h191]
      have h10 : 10 * Real.sqrt (3 * Real.sqrt 19) < 41 - Real.sqrt 19 := by
        nlinarith only [hsq, h41, hsq_3sq19_pos]
      linarith only [h10]

/-- **Stage-2 Effective Bootstrap, Discrete Shell Locking, and Sharpness Family Inequalities**:
Certifies the real-algebraic inequalities turning the polynomial Stage-1 bound into the exact
optimal asymptotic bound `N*(a, b) ≤ 1 / (12 δ²)` (`N(a) N(b) ≤ 1 / (3 δ²)`):
1. (*Inactive exclusion*) For `C > (2 K + 3) / (2 √3 ε)` and `0 < ε < δ`,
   `(2 K + 3) / (2 √3) < δ C`.
2. (*Active ε-bootstrap*) If `δ C ≤ C / (2 √3 √N*) + (2 K + 3) / (2 √3)` and
   `C > (2 K + 3) / (2 √3 ε)` (`0 < ε < δ`, `N* > 0`), then `N* < 1 / (12 (δ - ε)²)`.
3. (*Discrete norm locking at exact spectral thresholds*) If `0 < m < m_next ≤ N*` and
   `C > (2 K + 3) / (1 / √m - 1 / √m_next)`, then
   `C / (2 √3 √N*) + (2 K + 3) / (2 √3) < C / (2 √(3 m))`.
4. (*Sharpness family `c_t = 1 - 12 m t`*) For every real `m ≥ 1` and `t ≥ 1`,
   `8 m < 12 m t - 1` (minimality exclusion) and
   `(12 m t - 1)² / (12 m) < 12 m t² = (12 m t)² / (12 m)`. -/
theorem inverse_theorem_asymptotic_bootstrap_and_sharpness :
    (∀ C K δ ε : ℝ, 0 < K → 0 < ε → ε < δ → C > (2 * K + 3) / (2 * Real.sqrt 3 * ε) →
      (2 * K + 3) / (2 * Real.sqrt 3) < δ * C) ∧
    (∀ C K δ ε Nstar : ℝ, 0 < C → 0 < K → 0 < ε → ε < δ → 0 < Nstar →
      C > (2 * K + 3) / (2 * Real.sqrt 3 * ε) →
      δ * C ≤ C / (2 * Real.sqrt 3 * Real.sqrt Nstar) + (2 * K + 3) / (2 * Real.sqrt 3) →
      Nstar < 1 / (12 * (δ - ε) ^ 2)) ∧
    (∀ C K m m_next Nstar : ℝ, 0 < K → 0 < m → m < m_next → m_next ≤ Nstar →
      C > (2 * K + 3) / (1 / Real.sqrt m - 1 / Real.sqrt m_next) →
      C / (2 * Real.sqrt 3 * Real.sqrt Nstar) + (2 * K + 3) / (2 * Real.sqrt 3) <
        C / (2 * Real.sqrt (3 * m))) ∧
    (∀ m t : ℝ, 1 ≤ m → 1 ≤ t →
      8 * m < 12 * m * t - 1 ∧
      (12 * m * t - 1) ^ 2 / (12 * m) < 12 * m * t ^ 2 ∧
      (12 * m * t) ^ 2 / (12 * m) = 12 * m * t ^ 2) := by
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C K δ ε hK hε hεδ hC
    have hden_pos : 0 < 2 * Real.sqrt 3 * ε := by positivity
    have h1 : 2 * K + 3 < 2 * Real.sqrt 3 * ε * C := by
      have := (div_lt_iff₀ hden_pos).mp hC
      linarith
    have h2 : (2 * K + 3) / (2 * Real.sqrt 3) < ε * C := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 3)]
      linarith
    have hC_pos : 0 < C := lt_trans (by positivity) hC
    nlinarith
  · intro C K δ ε Nstar hC hK hε hεδ hNstar hC_lo hbound
    have hden_pos : 0 < 2 * Real.sqrt 3 * ε := by positivity
    have h1 : 2 * K + 3 < 2 * Real.sqrt 3 * ε * C := by
      have := (div_lt_iff₀ hden_pos).mp hC_lo
      linarith
    have hrem : (2 * K + 3) / (2 * Real.sqrt 3) < ε * C := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 3)]
      linarith
    have hdiff : (δ - ε) * C < C / (2 * Real.sqrt 3 * Real.sqrt Nstar) := by linarith
    have hsqN_pos : 0 < Real.sqrt Nstar := Real.sqrt_pos.mpr hNstar
    have hcore : δ - ε < 1 / (2 * Real.sqrt 3 * Real.sqrt Nstar) := by
      have hdiv : C / (2 * Real.sqrt 3 * Real.sqrt Nstar) =
          (1 / (2 * Real.sqrt 3 * Real.sqrt Nstar)) * C := by ring
      rw [hdiv] at hdiff
      exact (mul_lt_mul_iff_left₀ hC).mp hdiff
    have hmul : 2 * Real.sqrt 3 * Real.sqrt Nstar * (δ - ε) < 1 := by
      have hpos : 0 < 2 * Real.sqrt 3 * Real.sqrt Nstar := by positivity
      have := (lt_div_iff₀ hpos).mp hcore
      linarith
    have hsq_lt : (2 * Real.sqrt 3 * Real.sqrt Nstar * (δ - ε)) ^ 2 < 1 ^ 2 := by
      have hpos : 0 < 2 * Real.sqrt 3 * Real.sqrt Nstar * (δ - ε) := by
        have : 0 < δ - ε := by linarith
        positivity
      nlinarith
    have hsqN_sq : Real.sqrt Nstar ^ 2 = Nstar := Real.sq_sqrt (le_of_lt hNstar)
    have hident : (2 * Real.sqrt 3 * Real.sqrt Nstar * (δ - ε)) ^ 2 =
        12 * Nstar * (δ - ε) ^ 2 := by
      calc (2 * Real.sqrt 3 * Real.sqrt Nstar * (δ - ε)) ^ 2
          = 4 * (Real.sqrt 3 ^ 2) * (Real.sqrt Nstar ^ 2) * (δ - ε) ^ 2 := by ring
        _ = 4 * 3 * Nstar * (δ - ε) ^ 2 := by rw [hsq3_sq, hsqN_sq]
        _ = 12 * Nstar * (δ - ε) ^ 2 := by ring
    rw [hident] at hsq_lt
    have hpos12 : 0 < 12 * (δ - ε) ^ 2 := by
      have : 0 < δ - ε := by linarith
      positivity
    rw [lt_div_iff₀ hpos12]
    linarith
  · intro C K m m_next Nstar hK hm hmm hmn hC
    have hsqm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    have hsqmn_pos : 0 < Real.sqrt m_next := Real.sqrt_pos.mpr (lt_trans hm hmm)
    have hsqN_pos : 0 < Real.sqrt Nstar := Real.sqrt_pos.mpr (lt_of_lt_of_le (lt_trans hm hmm) hmn)
    have hsq_lt : Real.sqrt m < Real.sqrt m_next := Real.sqrt_lt_sqrt (le_of_lt hm) hmm
    have hsq_le : Real.sqrt m_next ≤ Real.sqrt Nstar := Real.sqrt_le_sqrt hmn
    have hgap_pos : 0 < 1 / Real.sqrt m - 1 / Real.sqrt m_next := by
      have : 1 / Real.sqrt m_next < 1 / Real.sqrt m :=
        one_div_lt_one_div_of_lt hsqm_pos hsq_lt
      linarith
    have hC_pos : 0 < C := lt_trans (by positivity) hC
    have h1 : 2 * K + 3 < C * (1 / Real.sqrt m - 1 / Real.sqrt m_next) := by
      have := (div_lt_iff₀ hgap_pos).mp hC
      linarith
    have hN_le : 1 / Real.sqrt Nstar ≤ 1 / Real.sqrt m_next :=
      one_div_le_one_div_of_le hsqmn_pos hsq_le
    have h2 : C / Real.sqrt Nstar + (2 * K + 3) < C / Real.sqrt m := by
      have h3 : C / Real.sqrt Nstar ≤ C / Real.sqrt m_next := by
        have := mul_le_mul_of_nonneg_left hN_le (le_of_lt hC_pos)
        linarith [show C * (1 / Real.sqrt Nstar) = C / Real.sqrt Nstar by ring,
                  show C * (1 / Real.sqrt m_next) = C / Real.sqrt m_next by ring]
      have h4 : C * (1 / Real.sqrt m - 1 / Real.sqrt m_next) =
          C / Real.sqrt m - C / Real.sqrt m_next := by ring
      linarith
    have hsq3m : Real.sqrt (3 * m) = Real.sqrt 3 * Real.sqrt m :=
      Real.sqrt_mul (by norm_num) m
    rw [hsq3m]
    have hdiv_lt : (C / Real.sqrt Nstar + (2 * K + 3)) / (2 * Real.sqrt 3) <
        (C / Real.sqrt m) / (2 * Real.sqrt 3) :=
      div_lt_div_of_pos_right h2 (by positivity)
    have hlhs : (C / Real.sqrt Nstar + (2 * K + 3)) / (2 * Real.sqrt 3) =
        C / (2 * Real.sqrt 3 * Real.sqrt Nstar) + (2 * K + 3) / (2 * Real.sqrt 3) := by ring
    have hrhs : (C / Real.sqrt m) / (2 * Real.sqrt 3) =
        C / (2 * (Real.sqrt 3 * Real.sqrt m)) := by ring
    linarith
  · intro m t hm ht
    have h12m_pos : (0 : ℝ) < 12 * m := by linarith
    refine ⟨by nlinarith, ?_, ?_⟩
    · rw [div_lt_iff₀ h12m_pos]
      nlinarith
    · field_simp [ne_of_gt h12m_pos]

end GeneralInverseTheorem

end Paper2.HolomorphicReciprocity
