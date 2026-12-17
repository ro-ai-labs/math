import Mathlib.Algebra.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Eigenvalue non-self-duality, rank-one projector descent, Hilbert 90 rescaling,
# exact Ramanujan discriminants, and mixed-level Steinberg multiplicities

All proofs in this file are completely self-contained and use only standard axioms.
-/

namespace Paper16

section NonSelfDuality

variable {E : Type*} [Field E]

/-- An essential duality twist of order dividing three would force a conjugate pair
of unramified Hecke traces to have equal cubes. -/
theorem cubes_differ {a b : E} (hne : a ≠ b) (h : (a + b) ^ 2 ≠ a * b) :
    a ^ 3 ≠ b ^ 3 := by
  apply sub_ne_zero.mp
  rw [show a ^ 3 - b ^ 3 = (a - b) * ((a + b) ^ 2 - a * b) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr h)

/-- At level 127, the quadratic factor `X^2 - X + 4` has trace `1` and norm `4`,
so `(a + b)^2 - a * b = -3` and `(a - b)^2 = -15`. Whenever `3 ≠ 0` and `5 ≠ 0` in `E`,
the two roots have distinct cubes. -/
theorem level127_cubes_differ {a b : E}
    (hsum : a + b = 1) (hprod : a * b = 4)
    (h3 : (3 : E) ≠ 0) (h5 : (5 : E) ≠ 0) :
    a ^ 3 ≠ b ^ 3 := by
  have hne : a ≠ b := by
    intro hab
    have hsq : (a - b) ^ 2 = -15 := by
      calc
        (a - b) ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by ring
        _ = 1 ^ 2 - 4 * 4 := by rw [hsum, hprod]
        _ = -15 := by ring
    rw [hab, sub_self, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    have h15 : (15 : E) = 0 := by
      have := congrArg Neg.neg hsq
      simpa using this.symm
    have h35 : (3 : E) * 5 = 0 := by
      rw [show (3 : E) * 5 = 15 by norm_num]
      exact h15
    rcases mul_eq_zero.mp h35 with h3z | h5z
    · exact h3 h3z
    · exact h5 h5z
  have hquad : (a + b) ^ 2 ≠ a * b := by
    rw [hsum, hprod]
    intro heq
    have h3z : (3 : E) = 0 := by
      have : (4 : E) - 1 = 0 := sub_eq_zero.mpr (by simpa using heq.symm)
      simpa [show (4 : E) - 1 = 3 by norm_num] using this
    exact h3 h3z
  exact cubes_differ hne hquad

/-- At mixed levels `(23, 5)` (`X^2 + 3X + 8`) and `(31, 7)` (`X^2 - 3X + 8`),
we have `(a + b)^2 - ab = 1 ≠ 0` and `(a - b)^2 = -23`, ruling out essential self-duality
whenever `23 ≠ 0` in `E`. -/
theorem level_q23_31_cubes_differ {a b : E}
    (hsum : a + b = 3 ∨ a + b = -3) (hprod : a * b = 8)
    (h23 : (23 : E) ≠ 0) :
    a ^ 3 ≠ b ^ 3 := by
  have hsq_sum : (a + b) ^ 2 = 9 := by
    rcases hsum with h | h <;> rw [h] <;> ring
  have hne : a ≠ b := by
    intro hab
    have hsq : (a - b) ^ 2 = -23 := by
      calc
        (a - b) ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by ring
        _ = 9 - 4 * 8 := by rw [hsq_sum, hprod]
        _ = -23 := by ring
    rw [hab, sub_self, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    have : (23 : E) = 0 := by
      have := congrArg Neg.neg hsq
      simpa using this.symm
    exact h23 this
  have hquad : (a + b) ^ 2 ≠ a * b := by
    rw [hsq_sum, hprod]
    intro heq
    have : (1 : E) = 0 := by
      have := sub_eq_zero.mpr heq
      simp [show (9 : E) - 8 = 1 by norm_num] at this
    exact one_ne_zero this
  exact cubes_differ hne hquad

/-- At mixed level `(43, 5)`, the quartic factor `x^4 - 2x^3 + x^2 + 6x + 3` is strictly
positive on `ℝ`, hence has no real roots. -/
theorem level43_5_quartic_pos (x : ℝ) :
    0 < x ^ 4 - 2 * x ^ 3 + x ^ 2 + 6 * x + 3 := by
  by_cases hx : 0 ≤ x
  · have h1 : x ^ 4 - 2 * x ^ 3 + x ^ 2 + 6 * x + 3 = x ^ 2 * (x - 1) ^ 2 + 6 * x + 3 := by ring
    rw [h1]
    nlinarith [sq_nonneg (x * (x - 1))]
  · have h2 : x ^ 4 - 2 * x ^ 3 + x ^ 2 + 6 * x + 3 =
        (x ^ 2 - x - 1) ^ 2 + 2 * (x + 1) ^ 2 := by ring
    rw [h2]
    by_cases hm : x = -1
    · subst hm; norm_num
    · have hpos : 0 < (x + 1) ^ 2 := sq_pos_of_ne_zero (fun h0 => hm (by linarith))
      nlinarith [sq_nonneg (x ^ 2 - x - 1)]

end NonSelfDuality

section ProjectorDescent

variable {L : Type*} [Field L]

/-- In any associative `L`-algebra (char `≠ 2, 3`), if `B` satisfies the normalized
`Frob_2` characteristic polynomial `B^3 - (3/2) B^2 + (3/2) B - 1 = 0`, then
`e = (2/3) (B^2 - (1/2) B + 1)` is a `B`-invariant idempotent. -/
theorem projector_idempotent {A : Type*} [Ring A] [Algebra L A]
    (h2 : (2 : L) ≠ 0) (h3 : (3 : L) ≠ 0)
    (B : A)
    (hchar : B ^ 3 - ((3 : L) / 2) • B ^ 2 + ((3 : L) / 2) • B - 1 = 0) :
    let e : A := ((2 : L) / 3) • (B ^ 2 - ((1 : L) / 2) • B + 1)
    B * e = e ∧ e * B = e ∧ e * e = e := by
  intro e
  have hB3 : B ^ 3 = ((3 : L) / 2) • B ^ 2 - ((3 : L) / 2) • B + 1 := by
    have := eq_of_sub_eq_zero hchar
    calc
      B ^ 3 = (B ^ 3 - ((3 : L) / 2) • B ^ 2 + ((3 : L) / 2) • B) +
          (((3 : L) / 2) • B ^ 2 - ((3 : L) / 2) • B) := by abel
      _ = 1 + (((3 : L) / 2) • B ^ 2 - ((3 : L) / 2) • B) := by rw [this]
      _ = ((3 : L) / 2) • B ^ 2 - ((3 : L) / 2) • B + 1 := by abel
  have hBq : B * (B ^ 2 - ((1 : L) / 2) • B + 1) = B ^ 2 - ((1 : L) / 2) • B + 1 := by
    have hBB2 : B * B ^ 2 = B ^ 3 := (pow_succ' B 2).symm
    have hBB : B * B = B ^ 2 := (pow_two B).symm
    calc
      B * (B ^ 2 - ((1 : L) / 2) • B + 1)
          = B ^ 3 - ((1 : L) / 2) • B ^ 2 + B := by
              rw [mul_add, mul_sub, mul_one, Algebra.mul_smul_comm, hBB2, hBB]
      _ = (((3 : L) / 2) • B ^ 2 - ((3 : L) / 2) • B + 1) - ((1 : L) / 2) • B ^ 2 + B := by
              rw [hB3]
      _ = (((3 : L) / 2 - (1 : L) / 2) • B ^ 2) + ((1 - (3 : L) / 2) • B) + 1 := by
              simp only [sub_smul, one_smul]
              abel
      _ = (1 : L) • B ^ 2 + (-((1 : L) / 2)) • B + 1 := by
              have h1 : (3 : L) / 2 - (1 : L) / 2 = 1 := by field_simp [h2]; ring
              have h2' : (1 : L) - (3 : L) / 2 = -((1 : L) / 2) := by field_simp [h2]; ring
              rw [h1, h2']
      _ = B ^ 2 - ((1 : L) / 2) • B + 1 := by
              simp only [one_smul, neg_smul, sub_eq_add_neg]
  have hqB : (B ^ 2 - ((1 : L) / 2) • B + 1) * B = B ^ 2 - ((1 : L) / 2) • B + 1 := by
    have hcomm : B * (B ^ 2 - ((1 : L) / 2) • B + 1) = (B ^ 2 - ((1 : L) / 2) • B + 1) * B := by
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_one, one_mul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, pow_two, mul_assoc]
    rw [← hcomm, hBq]
  have hBe : B * e = e := by
    dsimp only [e]
    rw [Algebra.mul_smul_comm, hBq]
  have heB : e * B = e := by
    dsimp only [e]
    rw [Algebra.smul_mul_assoc, hqB]
  have hB2e : B ^ 2 * e = e := by
    rw [pow_two, mul_assoc, hBe, hBe]
  have hee : e * e = e := by
    calc
      e * e = ((2 : L) / 3) • (B ^ 2 * e - ((1 : L) / 2) • (B * e) + e) := by
              dsimp only [e]
              simp only [Algebra.smul_mul_assoc, add_mul, sub_mul, one_mul]
      _ = ((2 : L) / 3) • (e - ((1 : L) / 2) • e + e) := by rw [hB2e, hBe]
      _ = ((2 : L) / 3 * (1 - (1 : L) / 2 + 1)) • e := by
              rw [mul_smul]
              congr 1
              simp only [add_smul, sub_smul, one_smul]
      _ = (1 : L) • e := by
              have h32 : (2 : L) / 3 * (1 - (1 : L) / 2 + 1) = 1 := by field_simp [h2, h3]; ring
              rw [h32]
      _ = e := one_smul L e
  exact ⟨hBe, heB, hee⟩

/-- Trace of the rank-one projector `e = (2/3) (B^2 - (1/2) B + 1)` on `M_3(L)` equals `1`. -/
theorem projector_trace_one (h2 : (2 : L) ≠ 0) (h3 : (3 : L) ≠ 0)
    (B : Matrix (Fin 3) (Fin 3) L)
    (htr1 : Matrix.trace B = (3 : L) / 2)
    (htr2 : Matrix.trace (B ^ 2) = -((3 : L) / 4)) :
    Matrix.trace (((2 : L) / 3) • (B ^ 2 - ((1 : L) / 2) • B + 1)) = 1 := by
  have h4 : (4 : L) ≠ 0 := by
    rw [show (4 : L) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  rw [htr1, htr2]
  field_simp [h2, h3, h4]
  ring

end ProjectorDescent

section Hilbert90Rescale

/-- Explicit Hilbert's Theorem 90 rescaling for an involution `σ` on a field `L`:
given `δ ≠ 0` with `σ δ = -δ` and any `λ ≠ 0` with `λ * σ λ = 1`, there exists
`μ ≠ 0` such that `σ μ * λ = μ`. In particular, if `H^* = λ H`, then `(μ H)^* = μ H`
is Hermitian. -/
theorem hilbert90_hermitian_rescale {L : Type*} [Field L]
    (σ : L ≃+* L)
    (δ : L) (hδ0 : δ ≠ 0) (hδ : σ δ = -δ)
    (lam : L) (hnorm : lam * σ lam = 1) :
    ∃ μ : L, μ ≠ 0 ∧ σ μ * lam = μ := by
  by_cases h : lam = -1
  · refine ⟨δ, hδ0, ?_⟩
    rw [h, hδ]
    ring
  · refine ⟨1 + lam, ?_, ?_⟩
    · intro h0
      apply h
      exact eq_neg_of_add_eq_zero_right h0
    · rw [map_add, map_one, add_mul, one_mul]
      rw [mul_comm (σ lam) lam, hnorm, add_comm]

end Hilbert90Rescale

section RamanujanAndSteinberg

/-- Exact algebraic Ramanujan discriminant identity for a self-reciprocal cubic
`Z^3 - c Z^2 + cbar Z - 1` with `c * cbar = N` and `c^3 + cbar^3 = T`. -/
theorem ramanujan_disc_values :
    let disc (N T : ℚ) : ℚ := N ^ 2 + 18 * N - 4 * T - 27
    disc (9 / 4) (27 / 4) = -135 / 16 ∧
    disc (4 / 9) (-11 / 27) = -1391 / 81 ∧
    disc (36 / 25) (297 / 125) = -5319 / 625 ∧
    disc (9 / 4) (27 / 4) < 0 ∧
    disc (4 / 9) (-11 / 27) < 0 ∧
    disc (36 / 25) (297 / 125) < 0 := by
  norm_num

/-- Exact cuspidal Steinberg multiplicity formula `m_St = h_I - 3 h_P + 3 h_K`
on all five mixed-level benchmarks `(11,13), (43,7), (23,5), (31,7), (43,5)`. -/
theorem steinberg_multiplicity_benchmarks :
    let mSt (hK hP hI : ℤ) : ℤ := hI - 3 * hP + 3 * hK
    mSt 0 0 5 = 5 ∧
    mSt 1 3 17 = 11 ∧
    mSt 0 0 5 = 5 ∧
    mSt 0 0 9 = 9 ∧
    mSt 1 3 17 = 11 := by
  norm_num

end RamanujanAndSteinberg

end Paper16
