import TraceCriterion.MarkedScales
import TraceCriterion.SexticTwistTrace
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Coefficients computing the marked sextic's trace in the prime field. -/

namespace TraceCriterion.SexticTraceCoefficients

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- The sextic in the affine chart of the marked two-orbit family. -/
noncomputable def sextic (b c : ZMod p) : (ZMod p)[X] :=
  (C b + X ^ 3) * (C b + C c * X ^ 3)

private theorem degree_sextic (b c : ZMod p) : (sextic b c).natDegree ≤ 6 := by
  unfold sextic
  compute_degree

private theorem coeff_sextic_six (b c : ZMod p) : (sextic b c).coeff 6 = c := by
  unfold sextic
  rw [show 6 = 3 + 3 by decide, coeff_mul_add_eq_of_natDegree_le (by compute_degree) (by compute_degree)]
  simp

/-- A polynomial of degree at most `3(p-1)` has just three possibly nonzero monomial
contributions to its sum of values over the whole prime field. -/
theorem sum_eval_le_three (hp : 2 < p) (f : (ZMod p)[X]) (hf : f.natDegree ≤ 3 * (p - 1)) :
    ∑ x : ZMod p, f.eval x = -(f.coeff (p - 1) + f.coeff (2 * (p - 1)) + f.coeff (3 * (p - 1))) := by
  let q := p - 1
  have hq : 0 < q := by dsimp [q]; omega
  let S : Finset ℕ := {q, 2 * q, 3 * q}
  have hs : S ⊆ range (3 * q + 1) := by
    intro j hj
    simp only [S, mem_insert, mem_singleton] at hj
    rw [mem_range]
    rcases hj with rfl | rfl | rfl <;> omega
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  rw [sum_comm]
  simp_rw [← mul_sum]
  change (∑ i ∈ range (3*q+1), f.coeff i * ∑ x : ZMod p, x ^ i) = _
  rw [← sum_subset hs]
  · have hm (n : ℕ) (hn : 0 < n) : (∑ x : ZMod p, x ^ (n * q)) = -1 := by
      rw [SexticTwist.sum_pow_pos (Nat.mul_pos hn hq), ite_eq_left (dvd_mul_left _ _)]
    have h₁ := hm 1 (by decide)
    simp only [one_mul] at h₁
    simp [S, h₁, hm 2 (by decide), hm 3 (by decide), show q ≠ 2*q by omega,
      show q ≠ 3*q by omega, show 2*q ≠ 3*q by omega, q]
    ring
  · intro j hj hjS
    rw [mem_range] at hj
    by_cases hj0 : j = 0
    · simp [hj0, ZMod.card]
    apply mul_eq_zero_of_right
    rw [SexticTwist.sum_pow_pos (by omega : 0 < j), ite_eq_right]
    rintro ⟨m, hm⟩
    change j = q * m at hm
    have h₄ : m < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left q h
      omega
    interval_cases m <;> simp_all [S, Nat.mul_comm]

/-- The coefficient formula uses the two middle multiples of `p-1`. The leading
coefficient at `3(p-1)` cancels the contribution of the fiber at infinity. -/
theorem sexticTrace_eq_coefficients (hp : 2 < p) (b c : ZMod p) :
    (MarkedScales.sexticTrace b c : ZMod p) =
      (sextic b c ^ (p / 2)).coeff (p - 1) + (sextic b c ^ (p / 2)).coeff (2 * (p - 1)) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨l, hl⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  have hn : (p / 2) * 6 = 3 * (p - 1) := by omega
  have he (x : ZMod p) : (sextic b c).eval x = (b + x ^ 3) * (b + c * x ^ 3) := by simp [sextic]
  have hs : MarkedScales.sexticTrace b c =
      -(∑ x : ZMod p, quadraticChar (ZMod p) ((sextic b c).eval x)) - quadraticChar (ZMod p) c := by
    simp only [MarkedScales.sexticTrace, MarkedScales.sexticPoints, MarkedScales.fiberSize,
      quadraticChar_card_sqrts hchar, he, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [hs, Int.cast_sub, Int.cast_neg, Int.cast_sum]
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hchar, ZMod.card, ← eval_pow]
  have hd : (sextic b c ^ (p / 2)).natDegree ≤ 3 * (p - 1) :=
    hn ▸ (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (degree_sextic b c)))
  rw [sum_eval_le_three hp _ hd, ← hn, coeff_pow_of_natDegree_le (degree_sextic b c), coeff_sextic_six]
  ring

/-- Reflection through a degree bound commutes with powers when the bound is scaled. -/
theorem reflect_pow {R : Type*} [CommRing R] (f : R[X]) {d : ℕ} (hf : f.natDegree ≤ d) (n : ℕ) :
    reflect (n * d) (f ^ n) = (reflect d f) ^ n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ, reflect_mul _ _ (natDegree_pow_le.trans (Nat.mul_le_mul_left n hf)) hf,
      ih, pow_succ]

/-- The upper of the two trace coefficients becomes the lower one on reversing a sextic. -/
theorem second_coefficient_eq_reflected_first (hp : 2 < p) (f : (ZMod p)[X]) (hf : f.natDegree ≤ 6) :
    (f ^ (p / 2)).coeff (2 * (p - 1)) = (reflect 6 f ^ (p / 2)).coeff (p - 1) := by
  obtain ⟨l, hl⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  rw [← reflect_pow f hf, coeff_reflect, revAt_le (by omega), show p / 2 * 6 - (p - 1) = 2*(p-1) by omega]

end TraceCriterion.SexticTraceCoefficients
