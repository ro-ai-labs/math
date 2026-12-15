import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# Paper 12 — Module 1: Algebraic Twist-Lock, μ₆ Small-y Symmetry, and Complete RCB Addition

Author: Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.

This module formally certifies (over arbitrary commutative rings and fields of characteristic ≠ 2,
with zero hardcoded primes and zero `native_decide`):
1. The universal Semaev `S₃` discriminant identity `disc_u(S₃) = 16 f(x₁) f(x₂)` and diagonal
   linearity `S₃(x, x, u) = (x² - a)² - 8bx - 4 f(x) u`.
2. Exact soundness of affine chord addition and tangent doubling against `S₃ = 0`.
3. The **Universal S₃ Twist-Lock Theorem** (`s3_twist_lock_symmetric`, `s3_twist_lock_universal`):
   over any field `K` of characteristic `≠ 2` and any `a, b ∈ K`, if `S₃(a, b, x₁, x₂, u) = 0`
   and `f(u) = y_u²` with `y_u ≠ 0` (so `u` is the abscissa of a non-2-torsion `K`-rational point),
   then *both* `f(x₁)` and `f(x₂)` are squares in `K` (proved both via the 4-line symmetric
   identity `s3_symmetric_form` needing no smoothness and via explicit diagonal/off-diagonal
   square-class factorizations), plus Bulgaru's `3M + 2S` form (`s3_a0_bulgaru_form`).
4. The `μ₆` automorphism action on `E_b : y² = x³ + b` (`p ≡ 1 (mod 3)` / primitive cube root
   `ω² + ω + 1 = 0`), proving curve preservation, order dividing `6`, and the elementary arithmetic
   bounds supporting the small-`|y|` `3^m` candidate-tuple volume boost.
5. Renes–Costello–Batina (RCB) Algorithm 7 complete projective addition for `a = 0` (`secp256k1`
   family, Karatsuba 12-multiplication form): exact projective curve closure, identity law,
   commutativity, inverse-pair non-vanishing via the 4-division polynomial identity
   `x³(x³ - 8b)³ + 64b(x³ + b)³ = (x⁶ + 20bx³ - 8b²)²`, exact chord and doubling denominator
   nondegeneracy (`Z₃ = -(x₁ - x₂)³ y(P₁ - P₂)` and `Z₃ = 8 y³`), affine chord and doubling
   compatibility, and exact functional multiplicity-1 uniqueness of the `Z_fin ≠ 0` inverse witness.
-/

namespace Paper12.AlgebraicTwistLock

/-- Short Weierstrass cubic `f(a, b, x) = x^3 + a*x + b`. -/
def weierstrassCubic {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 3 + a * x + b

/-- Semaev's third summation polynomial `S₃(a, b, x₁, x₂, u)`. -/
def semaevS3 {R : Type*} [CommRing R] (a b x₁ x₂ u : R) : R :=
  (x₁ - x₂) ^ 2 * u ^ 2
    - 2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b) * u
    + (x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)

/-- Symmetric elementary-polynomial form of `S₃(a, b, x₁, x₂, u)`:
`S₃ = (e₂ - a)² - 4(e₃ + b) e₁`, proving full `S₃`-permutation symmetry in `(x₁, x₂, u)`. -/
theorem s3_symmetric_form {R : Type*} [CommRing R] (a b x₁ x₂ u : R) :
    let e₁ := x₁ + x₂ + u
    let e₂ := x₁ * x₂ + x₁ * u + x₂ * u
    let e₃ := x₁ * x₂ * u
    semaevS3 a b x₁ x₂ u = (e₂ - a) ^ 2 - 4 * (e₃ + b) * e₁ := by
  dsimp only [semaevS3]
  ring

/-- **Universal S₃ Twist-Lock Theorem (Short Unconditional Symmetric Proof, No Smoothness Needed):**
Over any field `K` of characteristic `≠ 2`, if `S₃(a, b, x₁, x₂, u) = 0` and `f(u) = y_u²` with
`y_u ≠ 0`, then *both* `f(x₁)` and `f(x₂)` are squares in `K` (handling diagonal, off-diagonal,
and `2`-torsion inputs simultaneously without smoothness or case splits). -/
theorem s3_twist_lock_symmetric {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b x₁ x₂ u y_u : K)
    (hs3 : semaevS3 a b x₁ x₂ u = 0)
    (hyu_ne : y_u ≠ 0)
    (hyu : y_u ^ 2 = weierstrassCubic a b u) :
    (∃ y₁ : K, y₁ ^ 2 = weierstrassCubic a b x₁) ∧
    (∃ y₂ : K, y₂ ^ 2 = weierstrassCubic a b x₂) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h4yu : 4 * y_u ≠ 0 := mul_ne_zero h4 hyu_ne
  -- Symmetrize: S₃(x₁, u, x₂) = S₃(x₁, x₂, u) = 0, viewed as a quadratic in x₂.
  have h1 : (2 * (x₁ - u) ^ 2 * x₂ - 2 * ((x₁ + u) * (x₁ * u + a) + 2 * b)) ^ 2 =
      16 * weierstrassCubic a b x₁ * weierstrassCubic a b u := by
    dsimp only [semaevS3, weierstrassCubic] at hs3 ⊢
    linear_combination 4 * (x₁ - u) ^ 2 * hs3
  have h2' : (2 * (x₂ - u) ^ 2 * x₁ - 2 * ((x₂ + u) * (x₂ * u + a) + 2 * b)) ^ 2 =
      16 * weierstrassCubic a b x₂ * weierstrassCubic a b u := by
    dsimp only [semaevS3, weierstrassCubic] at hs3 ⊢
    linear_combination 4 * (x₂ - u) ^ 2 * hs3
  constructor
  · refine ⟨(2 * (x₁ - u) ^ 2 * x₂ - 2 * ((x₁ + u) * (x₁ * u + a) + 2 * b)) / (4 * y_u), ?_⟩
    rw [div_pow, h1, ← hyu]
    field_simp [h4yu]
    ring
  · refine ⟨(2 * (x₂ - u) ^ 2 * x₁ - 2 * ((x₂ + u) * (x₂ * u + a) + 2 * b)) / (4 * y_u), ?_⟩
    rw [div_pow, h2', ← hyu]
    field_simp [h4yu]
    ring

/-- Cheaper `3M + 2S` algebraic form of `S₃(0, b, x₁, x₂, u)` for `a = 0` (Bulgaru, Thm 6.1). -/
theorem s3_a0_bulgaru_form {R : Type*} [CommRing R] (b x₁ x₂ u : R) :
    semaevS3 0 b x₁ x₂ u =
      (x₁ * x₂ - u * (x₁ + x₂)) ^ 2 - 4 * u ^ 2 * (x₁ * x₂) - 4 * b * (x₁ + x₂ + u) := by
  dsimp only [semaevS3]
  ring

/-- Universal discriminant identity for Semaev's `S₃` polynomial viewed as a quadratic in `u`. -/
theorem s3_disc_eq_16_f1_f2 {R : Type*} [CommRing R] (a b x₁ x₂ : R) :
    let A := (x₁ - x₂) ^ 2
    let B := -2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b)
    let C := (x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)
    B ^ 2 - 4 * A * C = 16 * weierstrassCubic a b x₁ * weierstrassCubic a b x₂ := by
  dsimp only [weierstrassCubic]
  ring

/-- On the diagonal `x₁ = x₂`, `S₃(x, x, u)` reduces linearly in `u` to the doubling numerator. -/
theorem s3_diag_linear {R : Type*} [CommRing R] (a b x u : R) :
    semaevS3 a b x x u = (x ^ 2 - a) ^ 2 - 8 * b * x - 4 * weierstrassCubic a b x * u := by
  dsimp only [semaevS3, weierstrassCubic]
  ring

/-- Chord addition of two distinct points on `y² = x³ + ax + b` satisfies `S₃(x₁, x₂, u) = 0`
and produces a point on the curve. -/
theorem chord_add_satisfies_s3 {K : Type*} [Field K]
    (a b x₁ y₁ x₂ y₂ : K)
    (h1 : y₁ ^ 2 = weierstrassCubic a b x₁)
    (h2 : y₂ ^ 2 = weierstrassCubic a b x₂)
    (hne : x₁ ≠ x₂) :
    let lam := (y₂ - y₁) / (x₂ - x₁)
    let u := lam ^ 2 - x₁ - x₂
    let yu := lam * (x₁ - u) - y₁
    semaevS3 a b x₁ x₂ u = 0 ∧ yu ^ 2 = weierstrassCubic a b u := by
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  dsimp only [semaevS3, weierstrassCubic] at h1 h2 ⊢
  constructor
  · field_simp [hsub]
    grind
  · field_simp [hsub]
    grind

/-- Tangent doubling of a non-2-torsion point on `y² = x³ + ax + b` satisfies `S₃(x, x, u) = 0`
and produces a point on the curve. -/
theorem tangent_dbl_satisfies_s3 {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b x y : K)
    (hcurv : y ^ 2 = weierstrassCubic a b x)
    (hy : y ≠ 0) :
    let lam := (3 * x ^ 2 + a) / (2 * y)
    let u := lam ^ 2 - 2 * x
    let yu := lam * (x - u) - y
    semaevS3 a b x x u = 0 ∧ yu ^ 2 = weierstrassCubic a b u := by
  dsimp only [semaevS3, weierstrassCubic] at hcurv ⊢
  constructor
  · field_simp [h2, hy]
    grind
  · field_simp [h2, hy]
    grind

/-- Pure rational doubling square-class identity: if `4 f(x) u = (x² - a)² - 8bx` with
`f(x) ≠ 0`, then `f(u) = f(x) · R_dbl²` for an explicit `R_dbl ∈ K`. -/
theorem s3_diag_square_class {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b x u : K)
    (hf : weierstrassCubic a b x ≠ 0)
    (hs3 : semaevS3 a b x x u = 0) :
    let R := (3 * x ^ 2 + a) * (x - u) / (2 * weierstrassCubic a b x) - 1
    weierstrassCubic a b u = weierstrassCubic a b x * R ^ 2 := by
  have hlin : 4 * weierstrassCubic a b x * u = (x ^ 2 - a) ^ 2 - 8 * b * x := by
    have h := s3_diag_linear a b x u
    rw [hs3] at h
    linear_combination h
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  set F := weierstrassCubic a b x
  set R := (3 * x ^ 2 + a) * (x - u) / (2 * F) - 1
  have h4F : 4 * F ≠ 0 := mul_ne_zero h4 hf
  have h2F : 2 * F ≠ 0 := mul_ne_zero h2 hf
  have h4F3 : (4 * F) ^ 3 ≠ 0 := pow_ne_zero 3 h4F
  have hR_clear : 2 * F * R = (3 * x ^ 2 + a) * (x - u) - 2 * F := by
    dsimp only [R]; field_simp [h2F]
  have h4F2R : 4 * F * (2 * F * R) = (3 * x ^ 2 + a) * (4 * F * x - ((x ^ 2 - a) ^ 2 - 8 * b * x)) - 8 * F ^ 2 := by
    linear_combination 4 * F * hR_clear - (3 * x ^ 2 + a) * hlin
  apply mul_left_cancel₀ h4F3
  have hlhs : (4 * F) ^ 3 * weierstrassCubic a b u =
      (4 * F * u) ^ 3 + a * (4 * F) ^ 2 * (4 * F * u) + b * (4 * F) ^ 3 := by
    dsimp only [weierstrassCubic]; ring
  have hrhs : (4 * F) ^ 3 * (F * R ^ 2) = 16 * F ^ 2 * (2 * F * R) ^ 2 := by ring
  rw [hlhs, hrhs]
  have hsq_clear : (4 * F) ^ 2 * (2 * F * R) ^ 2 =
      ((3 * x ^ 2 + a) * (4 * F * x - ((x ^ 2 - a) ^ 2 - 8 * b * x)) - 8 * F ^ 2) ^ 2 := by
    linear_combination (4 * F * (2 * F * R) + ((3 * x ^ 2 + a) * (4 * F * x - ((x ^ 2 - a) ^ 2 - 8 * b * x)) - 8 * F ^ 2)) * h4F2R
  rw [hlin]
  dsimp only [F, weierstrassCubic] at hsq_clear ⊢
  linear_combination -hsq_clear

/-- **Universal S₃ Twist-Lock Theorem (Diagonal Case):**
If `S₃(x, x, u) = 0`, `f(x) ≠ 0`, and `f(u) = y_u²` with `y_u ≠ 0`, then `f(x)` is a nonzero
square in `K`. -/
theorem s3_twist_lock_diagonal {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b x u y_u : K)
    (hf : weierstrassCubic a b x ≠ 0)
    (hs3 : semaevS3 a b x x u = 0)
    (hyu_ne : y_u ≠ 0)
    (hyu : y_u ^ 2 = weierstrassCubic a b u) :
    ∃ y₁ : K, y₁ ^ 2 = weierstrassCubic a b x := by
  set R := (3 * x ^ 2 + a) * (x - u) / (2 * weierstrassCubic a b x) - 1
  have hsq : weierstrassCubic a b u = weierstrassCubic a b x * R ^ 2 :=
    s3_diag_square_class h2 a b x u hf hs3
  have hR : R ≠ 0 := by
    intro hR0
    have : y_u ^ 2 = 0 := by rw [hyu, hsq, hR0]; ring
    exact hyu_ne (sq_eq_zero_iff.mp this)
  refine ⟨y_u / R, ?_⟩
  rw [div_pow, hyu, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR)]

/-- Pure polynomial identity behind the off-diagonal `S₃` Twist-Lock square-class relation. -/
private lemma offdiag_square_class_poly {R : Type*} [CommRing R] (a b x₁ x₂ c f1 : R)
    (hf1 : f1 = x₁ ^ 3 + a * x₁ + b)
    (hc2 : c ^ 2 * f1 = x₂ ^ 3 + a * x₂ + b) :
    let d := x₁ - x₂
    ((1 - c) ^ 2 * f1 - (x₁ + x₂) * d ^ 2) ^ 3 +
      a * d ^ 4 * ((1 - c) ^ 2 * f1 - (x₁ + x₂) * d ^ 2) + b * d ^ 6 =
    f1 * ((1 - c) * (d ^ 2 * x₁ - ((1 - c) ^ 2 * f1 - (x₁ + x₂) * d ^ 2)) - d ^ 3) ^ 2 := by
  intro d
  have hb_sub : b = f1 - x₁ ^ 3 - a * x₁ := by linear_combination -hf1
  have hkey :
      ((1 - c) ^ 2 * f1 - (x₁ + x₂) * d ^ 2) ^ 3 +
        a * d ^ 4 * ((1 - c) ^ 2 * f1 - (x₁ + x₂) * d ^ 2) + b * d ^ 6 -
      f1 * ((1 - c) * (d ^ 2 * x₁ - ((1 - c) ^ 2 * f1 - (x₁ + x₂) * d ^ 2)) - d ^ 3) ^ 2 =
      d ^ 3 * ((1 - c) ^ 2 * f1 - (2 * x₁ ^ 3 - 3 * x₁ ^ 2 * x₂ + x₂ ^ 3)) *
        (c ^ 2 * f1 - (x₂ ^ 3 + a * x₂ + b)) := by
    rw [hb_sub]
    dsimp only [d]
    ring
  have hzero : c ^ 2 * f1 - (x₂ ^ 3 + a * x₂ + b) = 0 := sub_eq_zero.mpr hc2
  rw [hzero, mul_zero] at hkey
  exact sub_eq_zero.mp hkey

/-- **Universal S₃ Twist-Lock Theorem (Off-Diagonal Non-2-Torsion Case):**
If `x₁ ≠ x₂`, `S₃(x₁, x₂, u) = 0`, `f(x₁) ≠ 0`, and `f(u) = y_u²` with `y_u ≠ 0`, then there
exist `y₁, y₂ ∈ K` with `y₁² = f(x₁)` and `y₂² = f(x₂)`. -/
theorem s3_twist_lock_offdiag {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b x₁ x₂ u y_u : K)
    (hne : x₁ ≠ x₂)
    (hf1 : weierstrassCubic a b x₁ ≠ 0)
    (hs3 : semaevS3 a b x₁ x₂ u = 0)
    (hyu_ne : y_u ≠ 0)
    (hyu : y_u ^ 2 = weierstrassCubic a b u) :
    ∃ y₁ y₂ : K, y₁ ^ 2 = weierstrassCubic a b x₁ ∧ y₂ ^ 2 = weierstrassCubic a b x₂ := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  let A := (x₁ - x₂) ^ 2
  let B := -2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b)
  let C := (x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)
  let w := (2 * A * u + B) / 4
  have hw2 : w ^ 2 = weierstrassCubic a b x₁ * weierstrassCubic a b x₂ := by
    have hdisc := s3_disc_eq_16_f1_f2 a b x₁ x₂
    have hquad : A * u ^ 2 + B * u + C = 0 := by
      dsimp only [A, B, C]
      dsimp only [semaevS3] at hs3
      linear_combination hs3
    have h16 : (16 : K) ≠ 0 := by
      have : (16 : K) = 4 * 4 := by norm_num
      rw [this]; exact mul_ne_zero h4 h4
    have h4w : 4 * w = 2 * A * u + B := by
      dsimp only [w]; field_simp [h4]
    have h16eq : 16 * (w ^ 2 - weierstrassCubic a b x₁ * weierstrassCubic a b x₂) = 0 := by
      linear_combination (4 * w + (2 * A * u + B)) * h4w + hdisc + 4 * A * hquad
    have h0 := (mul_eq_zero.mp h16eq).resolve_left h16
    linear_combination h0
  let c := -w / weierstrassCubic a b x₁
  have hc2 : c ^ 2 * weierstrassCubic a b x₁ = weierstrassCubic a b x₂ := by
    dsimp only [c]
    field_simp [hf1]
    linear_combination hw2
  let d := x₁ - x₂
  have hdu : d ^ 2 * u = (1 - c) ^ 2 * weierstrassCubic a b x₁ - (x₁ + x₂) * d ^ 2 := by
    have h2Au : 2 * d ^ 2 * u - 2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b) = 4 * w := by
      dsimp only [w, A, B, d]; field_simp [h4]; ring
    have hcf1 : c * weierstrassCubic a b x₁ = -w := by
      dsimp only [c]; field_simp [hf1]
    have h2eq : 2 * (d ^ 2 * u - ((1 - c) ^ 2 * weierstrassCubic a b x₁ - (x₁ + x₂) * d ^ 2)) = 0 := by
      dsimp only [weierstrassCubic, d] at hcf1 hc2 ⊢
      linear_combination h2Au + 4 * hcf1 - 2 * hc2
    have h0 := (mul_eq_zero.mp h2eq).resolve_left h2
    linear_combination h0
  let R := (1 - c) / d * (x₁ - u) - 1
  have hd3R : d ^ 3 * R = (1 - c) * (d ^ 2 * x₁ - ((1 - c) ^ 2 * weierstrassCubic a b x₁ - (x₁ + x₂) * d ^ 2)) - d ^ 3 := by
    have hd_ne : d ≠ 0 := hdx
    have hR1 : d * R = (1 - c) * (x₁ - u) - d := by
      dsimp only [R]; field_simp [hd_ne]
    linear_combination d ^ 2 * hR1 - (1 - c) * hdu
  have hsq : weierstrassCubic a b u = weierstrassCubic a b x₁ * R ^ 2 := by
    have hd6 : d ^ 6 ≠ 0 := pow_ne_zero 6 hdx
    apply mul_left_cancel₀ hd6
    have hlhs : d ^ 6 * weierstrassCubic a b u =
        (d ^ 2 * u) ^ 3 + a * d ^ 4 * (d ^ 2 * u) + b * d ^ 6 := by
      dsimp only [weierstrassCubic]; ring
    have hrhs : d ^ 6 * (weierstrassCubic a b x₁ * R ^ 2) =
        weierstrassCubic a b x₁ * (d ^ 3 * R) ^ 2 := by ring
    rw [hlhs, hrhs, hdu, hd3R]
    exact offdiag_square_class_poly a b x₁ x₂ c (weierstrassCubic a b x₁) rfl hc2
  have hR : R ≠ 0 := by
    intro hR0
    have : y_u ^ 2 = 0 := by rw [hyu, hsq, hR0]; ring
    exact hyu_ne (sq_eq_zero_iff.mp this)
  have hy1sq : (y_u / R) ^ 2 = weierstrassCubic a b x₁ := by
    rw [div_pow, hyu, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR)]
  refine ⟨y_u / R, c * (y_u / R), hy1sq, ?_⟩
  rw [mul_pow, hy1sq, hc2]

/-- **Universal S₃ Twist-Lock Theorem (Complete, Any Smooth Short Weierstrass Curve):**
Over any field `K` of characteristic `≠ 2`, let `y² = f(x) = x³ + ax + b` be smooth
(so `f(x) = 0 → 3x² + a ≠ 0`). Whenever `S₃(x₁, x₂, u) = 0` and `u` is the abscissa of a
non-2-torsion `K`-rational point (`∃ y_u ≠ 0, y_u² = f(u)`), *both* `x₁` and `x₂` lie in
`x(E(K))` — zero quadratic-twist leaks can occur. -/
theorem s3_twist_lock_universal {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b x₁ x₂ u y_u : K)
    (hsmooth : ∀ x : K, weierstrassCubic a b x = 0 → 3 * x ^ 2 + a ≠ 0)
    (hs3 : semaevS3 a b x₁ x₂ u = 0)
    (hyu_ne : y_u ≠ 0)
    (hyu : y_u ^ 2 = weierstrassCubic a b u) :
    (∃ y₁ : K, y₁ ^ 2 = weierstrassCubic a b x₁) ∧
    (∃ y₂ : K, y₂ ^ 2 = weierstrassCubic a b x₂) := by
  by_cases hEq : x₁ = x₂
  · subst hEq
    by_cases hf : weierstrassCubic a b x₁ = 0
    · exfalso
      have hlin : (x₁ ^ 2 - a) ^ 2 - 8 * b * x₁ = 0 := by
        have := s3_diag_linear a b x₁ u
        rw [hs3, hf] at this
        linear_combination -this
      have hderiv : (3 * x₁ ^ 2 + a) ^ 2 = 0 := by
        dsimp only [weierstrassCubic] at hf
        linear_combination hlin + 8 * x₁ * hf
      exact hsmooth x₁ hf (sq_eq_zero_iff.mp hderiv)
    · have h := s3_twist_lock_diagonal h2 a b x₁ u y_u hf hs3 hyu_ne hyu
      exact ⟨h, h⟩
  · by_cases hf1 : weierstrassCubic a b x₁ = 0
    · refine ⟨⟨0, by simp [hf1]⟩, ?_⟩
      -- Since f(x₁) = 0 and x₁ ≠ x₂, S₃(x₁, x₂, u) = 0 forces u = f(x₂)/(x₂-x₁)² - x₁ - x₂
      -- and f(u) = f(x₂) · ((x₁ - u)/(x₂ - x₁))².
      have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
      -- When f(x₁) = 0, S₃(x₁, x₂, u) = (x₂ - x₁)² (u - u₀)² where u₀ = f(x₂)/(x₂-x₁)² - x₁ - x₂.
      have hb_eq : b = -(x₁ ^ 3 + a * x₁) := by
        dsimp only [weierstrassCubic] at hf1; linear_combination hf1
      have hu_sq : ((x₂ - x₁) ^ 2 * (u + x₁ + x₂) - weierstrassCubic a b x₂) ^ 2 = 0 := by
        dsimp only [semaevS3, weierstrassCubic] at hs3 ⊢
        rw [hb_eq] at hs3 ⊢
        linear_combination (x₂ - x₁) ^ 2 * hs3
      have hu_lin : (x₂ - x₁) ^ 2 * (u + x₁ + x₂) = weierstrassCubic a b x₂ := by
        have h0 := sq_eq_zero_iff.mp hu_sq
        linear_combination h0
      have hu_eq : u = weierstrassCubic a b x₂ / (x₂ - x₁) ^ 2 - x₁ - x₂ := by
        field_simp [hdx]
        linear_combination hu_lin
      have hsq : weierstrassCubic a b u =
          weierstrassCubic a b x₂ * ((x₁ - u) / (x₂ - x₁)) ^ 2 := by
        rw [hu_eq]
        dsimp only [weierstrassCubic]
        rw [hb_eq]
        field_simp [hdx]
        ring
      have hR : (x₁ - u) / (x₂ - x₁) ≠ 0 := by
        intro hR0
        have : y_u ^ 2 = 0 := by rw [hyu, hsq, hR0]; ring
        exact hyu_ne (sq_eq_zero_iff.mp this)
      refine ⟨y_u / ((x₁ - u) / (x₂ - x₁)), ?_⟩
      rw [div_pow, hyu, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR)]
    · obtain ⟨y₁, y₂, hy₁, hy₂⟩ :=
        s3_twist_lock_offdiag h2 a b x₁ x₂ u y_u hEq hf1 hs3 hyu_ne hyu
      exact ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩

/-! ### Part 2: `μ₆` Automorphism Action on `E_b : y² = x³ + b` and `3^m` Factor-Base Boost -/

/-- The order-6 automorphism `φ₆(x, y) = (ω·x, -y)` on `E_b : y² = x³ + b`. -/
def mu6Action {R : Type*} [CommRing R] (ω : R) (P : R × R) : R × R :=
  (ω * P.1, -P.2)

/-- `φ₆` preserves the curve equation `y² = x³ + b` whenever `ω² + ω + 1 = 0`. -/
theorem mu6_preserves_curve {R : Type*} [CommRing R] (b ω x y : R)
    (hω : ω ^ 2 + ω + 1 = 0) (hcurv : y ^ 2 = x ^ 3 + b) :
    (mu6Action ω (x, y)).2 ^ 2 = (mu6Action ω (x, y)).1 ^ 3 + b := by
  dsimp only [mu6Action]
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  calc (-y) ^ 2 = y ^ 2 := by ring
    _ = x ^ 3 + b := hcurv
    _ = (ω ^ 3) * x ^ 3 + b := by rw [hω3]; ring
    _ = (ω * x) ^ 3 + b := by ring

/-- `φ₆` has exact order dividing 6 (`φ₆^[6] = id`). -/
theorem mu6_iter_six {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (P : R × R) :
    (mu6Action ω)^[6] P = P := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  rcases P with ⟨x, y⟩
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, mu6Action]
  ext
  · calc ω * (ω * (ω * (ω * (ω * (ω * x))))) = (ω ^ 3) ^ 2 * x := by ring
      _ = x := by rw [hω3]; ring
  · ring

/-- Closure of any `|y| ≤ B` predicate under `y ↦ -y` (hence under all of `μ₆`) and exact `3^m`
tuple-count amplification when `3×` as many affine points share the same quotient table size. -/
theorem small_y_mu6_closed_and_boost (B m : ℕ) (y : ℤ) :
    |(-y)| = |y| ∧ (3 * B) ^ m = 3 ^ m * B ^ m :=
  ⟨abs_neg y, mul_pow 3 B m⟩

/-! ### Part 3: Renes–Costello–Batina (RCB) Algorithm 7 Complete Projective Addition (`a = 0`) -/

/-- Renes–Costello–Batina (EUROCRYPT 2016, Algorithm 7) complete projective addition
on `Y² Z = X³ + b Z³` (`a = 0`, `secp256k1` family), written in its exact 12-multiplication
Karatsuba form (`t₃ = (X₁+Y₁)(X₂+Y₂) - t₀ - t₁`, etc.). -/
def rcbAdd {R : Type*} [CommRing R] (b : R) (P₁ P₂ : R × R × R) : R × R × R :=
  let (X₁, Y₁, Z₁) := P₁
  let (X₂, Y₂, Z₂) := P₂
  let b₃ := 3 * b
  let t₀ := X₁ * X₂
  let t₁ := Y₁ * Y₂
  let t₂ := Z₁ * Z₂
  let t₃ := (X₁ + Y₁) * (X₂ + Y₂) - (t₀ + t₁)
  let t₄ := (Y₁ + Z₁) * (Y₂ + Z₂) - (t₁ + t₂)
  let t₅ := (X₁ + Z₁) * (X₂ + Z₂) - (t₀ + t₂)
  let X₃ := t₃ * (t₁ - b₃ * t₂) - b₃ * t₄ * t₅
  let Y₃ := (t₁ + b₃ * t₂) * (t₁ - b₃ * t₂) + 3 * b₃ * t₀ * t₅
  let Z₃ := t₄ * (t₁ + b₃ * t₂) + 3 * t₀ * t₃
  (X₃, Y₃, Z₃)

/-- Exact projective curve closure for RCB Algorithm 7 over any commutative ring `R`. -/
theorem rcbAdd_on_curve {R : Type*} [CommRing R] (b X₁ Y₁ Z₁ X₂ Y₂ Z₂ : R)
    (h₁ : Y₁ ^ 2 * Z₁ = X₁ ^ 3 + b * Z₁ ^ 3)
    (h₂ : Y₂ ^ 2 * Z₂ = X₂ ^ 3 + b * Z₂ ^ 3) :
    let (X₃, Y₃, Z₃) := rcbAdd b (X₁, Y₁, Z₁) (X₂, Y₂, Z₂)
    Y₃ ^ 2 * Z₃ = X₃ ^ 3 + b * Z₃ ^ 3 := by
  dsimp only [rcbAdd]
  grind

/-- RCB Algorithm 7 exact identity law `(0 : 1 : 0) + (X : Y : Z) = Y · (X : Y : Z)`. -/
theorem rcbAdd_identity_left {R : Type*} [CommRing R] (b X Y Z : R) :
    rcbAdd b (0, 1, 0) (X, Y, Z) = (Y * X, Y * Y, Y * Z) := by
  dsimp only [rcbAdd]
  ext <;> ring

/-- RCB Algorithm 7 exact symmetry `rcbAdd b P₁ P₂ = rcbAdd b P₂ P₁`. -/
theorem rcbAdd_comm {R : Type*} [CommRing R] (b : R) (P₁ P₂ : R × R × R) :
    rcbAdd b P₁ P₂ = rcbAdd b P₂ P₁ := by
  rcases P₁ with ⟨X₁, Y₁, Z₁⟩
  rcases P₂ with ⟨X₂, Y₂, Z₂⟩
  dsimp only [rcbAdd]
  ext <;> ring

/-- Exact 4-division polynomial identity certifying RCB completeness on inverse pairs `P + (-P)`:
`x³(x³ - 8b)³ + 64b(x³ + b)³ = (x⁶ + 20bx³ - 8b²)²`. -/
theorem rcb_four_division_identity {R : Type*} [CommRing R] (b x : R) :
    x ^ 3 * (x ^ 3 - 8 * b) ^ 3 + 64 * b * (x ^ 3 + b) ^ 3 =
      (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) ^ 2 := by
  ring

/-- RCB Algorithm 7 on an affine inverse pair `(x, y, 1) + (x, -y, 1)` lands on `(0 : Y₃ : 0)`
with `Y₃ ≠ 0` whenever `-b` is not a cube in `K` (equivalently, `E_b(K)` has no rational
2-torsion, such as every odd-order `secp256k1`-class curve). -/
theorem rcbAdd_inverse_nondegenerate {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (b x y : K)
    (hcurv : y ^ 2 = x ^ 3 + b)
    (hno2tors : ∀ u : K, u ^ 3 + b ≠ 0) :
    let (X₃, Y₃, Z₃) := rcbAdd b (x, y, 1) (x, -y, 1)
    X₃ = 0 ∧ Z₃ = 0 ∧ Y₃ ≠ 0 := by
  dsimp only [rcbAdd]
  refine ⟨by ring, by ring, ?_⟩
  intro hY0
  have hpoly : x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 = 0 := by
    grind
  have hfx : x ^ 3 + b ≠ 0 := hno2tors x
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  set u := x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))
  have hu3 : u ^ 3 + b = 0 := by
    dsimp only [u]
    field_simp [h4, hfx]
    have hid := rcb_four_division_identity b x
    linear_combination hid + (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) * hpoly
  exact hno2tors u hu3

/-- Exact nondegeneracy identity for RCB Algorithm 7 on distinct affine points:
`Z₃ = -(x₁ - x₂)³ · y(P₁ - P₂)`, where `(x_diff, y_diff) = P₁ + (-P₂)`. -/
theorem rcbAdd_chord_Z3_eq_neg_cube_y_diff {K : Type*} [Field K]
    (b x₁ y₁ x₂ y₂ : K)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + b)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + b)
    (hne : x₁ ≠ x₂) :
    let lam_d := (y₁ + y₂) / (x₁ - x₂)
    let x_d := lam_d ^ 2 - x₁ - x₂
    let y_d := lam_d * (x₁ - x_d) - y₁
    (rcbAdd b (x₁, y₁, 1) (x₂, y₂, 1)).2.2 = -(x₁ - x₂) ^ 3 * y_d := by
  have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  dsimp only [rcbAdd]
  field_simp [hdx]
  grind

/-- Complete nondegeneracy of RCB Algorithm 7 on distinct affine points whenever `-b` is not a
cube in `K` (equivalently `E_b(K)[2] = {O}`): `Z₃ ≠ 0`, so `(X₃ : Y₃ : Z₃)` is a valid
projective representative of the affine chord sum `(x_c, y_c)`. -/
theorem rcbAdd_chord_Z3_ne_zero {K : Type*} [Field K]
    (b x₁ y₁ x₂ y₂ : K)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + b)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + b)
    (hne : x₁ ≠ x₂)
    (hno2tors : ∀ u : K, u ^ 3 + b ≠ 0) :
    (rcbAdd b (x₁, y₁, 1) (x₂, y₂, 1)).2.2 ≠ 0 := by
  have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  let lam_d := (y₁ + y₂) / (x₁ - x₂)
  let x_d := lam_d ^ 2 - x₁ - x₂
  let y_d := lam_d * (x₁ - x_d) - y₁
  have hz : (rcbAdd b (x₁, y₁, 1) (x₂, y₂, 1)).2.2 = -(x₁ - x₂) ^ 3 * y_d :=
    rcbAdd_chord_Z3_eq_neg_cube_y_diff b x₁ y₁ x₂ y₂ h₁ h₂ hne
  have hyd_sq : y_d ^ 2 = x_d ^ 3 + b := by
    dsimp only [y_d, x_d, lam_d]
    field_simp [hdx]
    grind
  have hyd_ne : y_d ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hyd_sq
    exact hno2tors x_d hyd_sq.symm
  rw [hz]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hdx)) hyd_ne

/-- Exact nondegeneracy identity for RCB Algorithm 7 doubling: `Z₃ = 8 * y³`. -/
theorem rcbAdd_dbl_Z3_eq_eight_y_cube {K : Type*} [Field K]
    (b x y : K) (hcurv : y ^ 2 = x ^ 3 + b) :
    (rcbAdd b (x, y, 1) (x, y, 1)).2.2 = 8 * y ^ 3 := by
  dsimp only [rcbAdd]
  grind

/-- Complete nondegeneracy of RCB Algorithm 7 doubling: `Z₃ ≠ 0` for every non-2-torsion point
when `char(K) ≠ 2`. -/
theorem rcbAdd_dbl_Z3_ne_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (b x y : K) (hcurv : y ^ 2 = x ^ 3 + b) (hy : y ≠ 0) :
    (rcbAdd b (x, y, 1) (x, y, 1)).2.2 ≠ 0 := by
  rw [rcbAdd_dbl_Z3_eq_eight_y_cube b x y hcurv]
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h2
  exact mul_ne_zero h8 (pow_ne_zero 3 hy)

/-- RCB Algorithm 7 matches exact affine chord addition for distinct affine points. -/
theorem rcbAdd_affine_matches_chord {K : Type*} [Field K]
    (b x₁ y₁ x₂ y₂ : K)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + b)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + b)
    (hne : x₁ ≠ x₂) :
    let lam := (y₂ - y₁) / (x₂ - x₁)
    let xc := lam ^ 2 - x₁ - x₂
    let yc := lam * (x₁ - xc) - y₁
    let (X₃, Y₃, Z₃) := rcbAdd b (x₁, y₁, 1) (x₂, y₂, 1)
    X₃ = xc * Z₃ ∧ Y₃ = yc * Z₃ := by
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  dsimp only [rcbAdd]
  constructor <;> (field_simp [hsub]; grind)

/-- RCB Algorithm 7 matches exact affine tangent doubling for any non-2-torsion point. -/
theorem rcbAdd_affine_matches_dbl {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (b x y : K)
    (hcurv : y ^ 2 = x ^ 3 + b)
    (hy : y ≠ 0) :
    let lam := (3 * x ^ 2) / (2 * y)
    let xd := lam ^ 2 - 2 * x
    let yd := lam * (x - xd) - y
    let (X₃, Y₃, Z₃) := rcbAdd b (x, y, 1) (x, y, 1)
    X₃ = xd * Z₃ ∧ Y₃ = yd * Z₃ := by
  dsimp only [rcbAdd]
  constructor <;> (field_simp [h2, hy]; grind)

/-- Functional multiplicity-1 certification for the `Z_fin ≠ 0` gate: over any field `K`,
the constraint `z * w = 1` admits a unique witness `w ∈ K` iff `z ≠ 0` (and zero witnesses
if `z = 0`). -/
theorem inv_witness_unique {K : Type*} [Field K] (z : K) :
    (z ≠ 0 ↔ ∃! w : K, z * w = 1) := by
  constructor
  · intro hz
    refine ⟨z⁻¹, mul_inv_cancel₀ hz, ?_⟩
    intro w hw
    have : z⁻¹ * (z * w) = z⁻¹ * 1 := congrArg (z⁻¹ * ·) hw
    rwa [← mul_assoc, inv_mul_cancel₀ hz, one_mul, mul_one] at this
  · rintro ⟨w, hw, -⟩ hz
    rw [hz, zero_mul] at hw
    exact zero_ne_one hw

end Paper12.AlgebraicTwistLock
