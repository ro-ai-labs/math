module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Reconstructing a genus-two trace sequence from two point counts

For actual traces `t n = q^n + 1 - #C(𝔽_{q^n})`, the Weil numerator `P`
satisfies `P · ∑ t(n+1) X^n = -P'`. The first two coefficients of this
identity determine both unknown coefficients of the reciprocal genus-two
numerator. The product rule then identifies every positive trace.
-/

@[expose] public section

namespace TraceCriterion.WeilTraceReconstruction

open PowerSeries

/-- Degree zero of this series records the trace over the ground field. -/
noncomputable def traceSeries (t : ℕ → ℤ) : PowerSeries ℤ :=
  mk fun n => t (n+1)

/-- The numerator attached to a rank-two Frobenius of trace `a` and determinant `p`. -/
noncomputable def ellipticNumerator (p a : ℤ) : PowerSeries ℤ :=
  1 - C a * X + C p * X^2

/-- Reciprocity leaves two unknown integer coefficients in genus two. -/
noncomputable def genusTwoNumerator (p s b : ℤ) : PowerSeries ℤ :=
  1 - C s * X + C b * X^2 - C (p*s) * X^3 + C (p^2) * X^4

/-- The trace form of the zeta identity for a specified Weil numerator. -/
def HasWeilNumerator (t : ℕ → ℤ) (P : PowerSeries ℤ) : Prop :=
  P * traceSeries t = -derivative P

/-- The elliptic zeta identity, with its usual numerator determined by the ground trace. -/
def EllipticWeilForm (p a : ℤ) (t : ℕ → ℤ) : Prop :=
  HasWeilNumerator t (ellipticNumerator p a)

/-- The genus-two zeta identity with arbitrary coefficients in the reciprocal quartic. -/
def GenusTwoWeilForm (p : ℤ) (t : ℕ → ℤ) : Prop :=
  ∃ s b : ℤ, HasWeilNumerator t (genusTwoNumerator p s b)

/-- Newton's first two identities read directly from the trace generating series. -/
theorem first_two_of_genusTwoNumerator {p s b : ℤ} {t : ℕ → ℤ}
    (h : HasWeilNumerator t (genusTwoNumerator p s b)) :
    t 1 = s ∧ t 2 = s^2 - 2*b := by
  let P := genusTwoNumerator p s b
  have h₀ : constantCoeff P = 1 := by simp [P, genusTwoNumerator]
  have h₁ : coeff 1 P = -s := by
    simp only [P, genusTwoNumerator, map_add, map_sub, coeff_C_mul,
      coeff_X, coeff_one]
    norm_num
  have h₂ : coeff 2 P = b := by
    simp only [P, genusTwoNumerator, map_add, map_sub, coeff_C_mul,
      coeff_X, coeff_one]
    norm_num
  have h' : P * traceSeries t = -derivative P := h
  have e₀ := congrArg (coeff (R := ℤ) 0) h'
  rw [coeff_zero_eq_constantCoeff, map_mul, h₀, one_mul, ← coeff_zero_eq_constantCoeff,
    traceSeries, coeff_mk, map_neg, coeff_derivative] at e₀
  simp [h₁] at e₀
  have e₁ := congrArg (coeff (R := ℤ) 1) h'
  rw [coeff_one_mul, h₀, h₁, ← coeff_zero_eq_constantCoeff, traceSeries, coeff_mk,
    coeff_mk, map_neg, coeff_derivative] at e₁
  norm_num [h₂, e₀] at e₁
  exact ⟨e₀, by linear_combination e₁⟩

/-- The two measurements force the quartic to equal this product of elliptic numerators. -/
theorem factor_of_first_two {p a d s b : ℤ} {t : ℕ → ℤ}
    (h : HasWeilNumerator t (genusTwoNumerator p s b))
    (h₁ : t 1 = a+d) (h₂ : t 2 = a^2+d^2-4*p) :
    genusTwoNumerator p s b = ellipticNumerator p a * ellipticNumerator p d := by
  obtain ⟨e₁,e₂⟩ := first_two_of_genusTwoNumerator h
  have hs : s = a+d := e₁.symm.trans h₁
  rw [hs] at e₂
  have hb : b = a*d+2*p := by
    have H := e₂.symm.trans h₂
    ring_nf at H ⊢
    omega
  simp only [genusTwoNumerator, ellipticNumerator, hs, hb, map_add, map_mul, map_pow,
    map_ofNat]
  ring

/-- Positive-degree traces of a genus-two curve agree with the sum of the two elliptic
traces whenever the three zeta functions have the Weil forms and the first two
genus-two point counts give the specified traces. -/
theorem trace_eq_add_of_first_two {p a d : ℤ} {C A D : ℕ → ℤ}
    (hC : GenusTwoWeilForm p C) (hA : EllipticWeilForm p a A)
    (hD : EllipticWeilForm p d D)
    (h₁ : C 1 = a+d) (h₂ : C 2 = a^2+d^2-4*p)
    {n : ℕ} (hn : 0 < n) : C n = A n + D n := by
  obtain ⟨s,b,h⟩ := hC
  let P := ellipticNumerator p a
  let Q := ellipticNumerator p d
  have hf : genusTwoNumerator p s b = P * Q := factor_of_first_two h h₁ h₂
  have hc : P * Q * traceSeries C = -derivative (P * Q) := hf ▸ h
  have ha : P * traceSeries A = -derivative P := hA
  have hd : Q * traceSeries D = -derivative Q := hD
  have hne (u : ℤ) : ellipticNumerator p u ≠ 0 := by
    intro hz
    have hz' := congrArg (constantCoeff (R := ℤ)) hz
    simp [ellipticNumerator] at hz'
  have series : traceSeries C = traceSeries A + traceSeries D := by
    apply mul_left_cancel₀ (mul_ne_zero (hne a) (hne d))
    change P * Q * traceSeries C = P * Q * (traceSeries A + traceSeries D)
    rw [hc, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination -Q * ha - P * hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa [traceSeries, coeff_mk] using congrArg (coeff (R := ℤ) k) series

/-- The reciprocal roots of a numerator, counted with multiplicity, give the traces
over all positive-degree extensions by their power sums. -/
def HasWeilRoots {m : ℕ} (t : ℕ → ℤ) (P : PowerSeries ℤ) (z : Fin m → ℂ) : Prop :=
  map (Int.castRingHom ℂ) P = ∏ i, (1 - C (z i) * X) ∧
  ∀ n : ℕ, 0 < n → (t n : ℂ) = ∑ i, (z i)^n

private theorem linear_factor_trace (z : ℂ) :
    (1 - C z * X) * (mk fun n => z^(n+1)) = -derivative (1 - C z * X) := by
  rw [map_sub, derivative_one, derivative_C_mul_X, zero_sub, neg_neg, sub_mul, one_mul,
    mul_assoc, mul_comm X]
  ext n
  cases n with
  | zero => simp
  | succ k =>
    rw [map_sub, coeff_C_mul, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_C]
    simp [pow_succ, mul_comm]

private theorem product_trace {m : ℕ} (z : Fin m → ℂ) (s : Finset (Fin m)) :
    let P := ∏ i ∈ s, (1 - C (z i) * X)
    P * (∑ i ∈ s, mk fun n => (z i)^(n+1)) = -derivative P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (∏ j ∈ s, (1 - C (z j) * X)) * linear_factor_trace (z i) +
      (1 - C (z i) * X) * ih

/-- The complex reciprocal-root description implies the integral generating-series
identity. This allows the Weil theorem to be supplied directly in eigenvalue form. -/
theorem hasWeilNumerator_of_roots {m : ℕ} {t : ℕ → ℤ} {P : PowerSeries ℤ} {z : Fin m → ℂ}
    (h : HasWeilRoots t P z) : HasWeilNumerator t P := by
  let f := Int.castRingHom ℂ
  have series : map f (traceSeries t) = ∑ i, mk fun n => (z i)^(n+1) := by
    ext n
    simpa [f, coeff_map, traceSeries, coeff_mk] using h.2 (n+1) (by omega)
  have D : map f (derivative P) = derivative (map f P) := by
    ext n
    simp [coeff_map, coeff_derivative, f]
  apply map_injective f (Int.cast_injective (α := ℂ))
  rw [map_mul, map_neg, D, series, show map f P = _ from h.1]
  exact product_trace z Finset.univ

/-- The rank-four Weil estimate at extension degree two, from the triangle
inequality and the common absolute value of the four reciprocal roots. -/
theorem second_trace_bound_of_roots {p t₂ : ℤ} {z : Fin 4 → ℂ}
    (hs : (t₂ : ℂ) = ∑ i, (z i)^2) (hw : ∀ i, ‖z i‖^2 = (p : ℝ)) :
    |t₂| ≤ 4*p := by
  have H := norm_sum_le Finset.univ (fun i => (z i)^2)
  rw [← hs, Complex.norm_intCast] at H
  simp only [Complex.norm_pow, hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at H
  exact_mod_cast H

/-- The ordinary genus-two Weil data in reciprocal-root form, including purity. -/
def GenusTwoWeilRoots (p : ℤ) (t : ℕ → ℤ) : Prop :=
  ∃ (s b : ℤ) (z : Fin 4 → ℂ), HasWeilRoots t (genusTwoNumerator p s b) z ∧
    ∀ i, ‖z i‖^2 = (p : ℝ)

/-- The standard root form supplies both inputs needed to reconstruct the genus-two tower. -/
theorem GenusTwoWeilRoots.form_and_bound {p : ℤ} {t : ℕ → ℤ} (h : GenusTwoWeilRoots p t) :
    GenusTwoWeilForm p t ∧ |t 2| ≤ 4*p := by
  obtain ⟨s,b,z,hz,hw⟩ := h
  exact ⟨⟨s,b,hasWeilNumerator_of_roots hz⟩, second_trace_bound_of_roots (hz.2 2 (by decide)) hw⟩

end TraceCriterion.WeilTraceReconstruction
