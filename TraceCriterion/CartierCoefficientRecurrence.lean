import TraceCriterion.SingleCartierCoefficient
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Prime.Factorial

/-! The factorial-scaled coefficient recurrence for the normalized quadratic. -/

namespace TraceCriterion.CartierCoefficientRecurrence

open Polynomial SingleCartierCoefficient

variable {F : Type*} [Field F]

/-- Factorial scaling removes the division from each coefficient step. -/
noncomputable def scaled (c : F) (h n : ℕ) : F := n.factorial * H c h n

private theorem differential (c : F) (h : ℕ) :
    let S := (quadratic 1 c)^h
    S.derivative + C (1+c) * (X * S.derivative) + C c * (X * (X * S.derivative)) =
      C (h : F) * (C (1+c) * S + C (2*c) * (X * S)) := by
  let Q := quadratic (1 : F) c
  have hQ : Q = 1 + C (1+c)*X + C c*(X*X) := by
    simp [Q, quadratic]
    ring
  have hdQ : Q.derivative = C (1+c) + C (2*c)*X := by
    rw [hQ]
    simp [derivative_mul, C_ofNat]
    ring
  have hpow : Q * (Q^h).derivative = C (h : F) * Q.derivative * Q^h := by
    cases h with
    | zero => simp
    | succ k => rw [derivative_pow_succ, pow_succ, Nat.cast_succ]; ring
  change (Q^h).derivative + _ + _ = _
  calc
    _ = Q * (Q^h).derivative := by
      change (Q^h).derivative + C (1+c)*(X*(Q^h).derivative) +
        C c*(X*(X*(Q^h).derivative)) = _
      conv_rhs => lhs; rw [hQ]
      ring
    _ = C (h : F) * Q.derivative * Q^h := hpow
    _ = _ := by rw [hdQ]; change _ = C (h : F) * (C (1+c) * Q^h + C (2*c) * (X*Q^h)); ring

private theorem euler_coeff (P : F[X]) (n : ℕ) :
    (X * P.derivative).coeff n = (n : F) * P.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

theorem scaled_zero (c : F) (h : ℕ) : scaled c h 0 = 1 := by
  simp [scaled, H, quadratic, coeff_zero_eq_eval_zero]

theorem scaled_one (c : F) (h : ℕ) : scaled c h 1 = h*(1+c) := by
  have he := congrArg (fun P : F[X] => P.coeff 0) (differential c h)
  simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero, coeff_derivative,
    Nat.cast_zero, zero_add, mul_one] at he
  have hz : (quadratic 1 c ^ h).coeff 0 = 1 := by simpa [scaled, H] using scaled_zero c h
  simpa [scaled, H, hz] using he

/-- All differences involving the exponent and index are taken in the field. -/
theorem scaled_succ (c : F) (h n : ℕ) :
    scaled c h (n+1) = ((h : F)-n)*(1+c)*scaled c h n +
      (n : F)*(2*h-n+1)*c*scaled c h (n-1) := by
  cases n with
  | zero => simp [scaled_zero, scaled_one]
  | succ n =>
    have he := congrArg (fun P : F[X] => P.coeff (n+1)) (differential c h)
    simp only [coeff_add, coeff_C_mul, coeff_X_mul, euler_coeff, coeff_derivative,
      Nat.cast_succ] at he
    simp only [scaled, H, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_one_sub_one]
    linear_combination ((n.factorial : F) * (n+1)) * he

/-- The state consists of the previous and current scaled coefficients and the current factorial. -/
structure State (F : Type*) where
  previous : F
  current : F
  factorial : F

private def step (c : F) (h n : ℕ) (state : State F) : State F :=
  ⟨state.current, ((h : F)-n)*(1+c)*state.current + (n : F)*(2*h-n+1)*c*state.previous,
    ((n : F)+1)*state.factorial⟩

/-- One forward pass through the indices, with the initial previous coefficient set to zero.
Lean compiles `Nat.fold` to a tail-recursive loop. -/
def run (c : F) (h j : ℕ) : State F :=
  j.fold (fun n _ state => step c h n state) ⟨0, 1, 1⟩

/-- State invariant after exactly `j` updates. -/
theorem run_eq (c : F) (h j : ℕ) :
    run c h j = ⟨if j = 0 then 0 else scaled c h (j-1), scaled c h j, j.factorial⟩ := by
  induction j with
  | zero => simp [run, scaled_zero]
  | succ j ih =>
    unfold run
    rw [Nat.fold_succ]
    change step c h j (run c h j) = _
    rw [ih, scaled_succ, Nat.factorial_succ]
    cases j <;> simp [step, Nat.cast_mul, scaled_zero]

/-- Recover the unscaled coefficient using one division at the end of the loop. -/
def coefficient (c : F) (h j : ℕ) : F :=
  let state := run c h j
  state.current / state.factorial

/-- Below the characteristic, division by the accumulated factorial gives the
polynomial coefficient used in the Cartier calculation. -/
theorem coefficient_eq_H {p : ℕ} [Fact p.Prime] (c : ZMod p) (h : ℕ) {j : ℕ} (hj : j < p) :
    coefficient c h j = H c h j := by
  have hfac : (j.factorial : ZMod p) ≠ 0 := fun he =>
    (Nat.not_le_of_lt hj) (((Fact.out : p.Prime).dvd_factorial).mp ((ZMod.natCast_eq_zero_iff _ _).mp he))
  rw [coefficient, run_eq]
  exact (div_eq_iff hfac).mpr (mul_comm _ _)

end TraceCriterion.CartierCoefficientRecurrence
