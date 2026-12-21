import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Abel

/-!
# A derivative on the quotient of a cyclic orbit

The ramified ideal fixes the auxiliary point in Paper 07. The orbit of
length 2m therefore repeats after m steps. These identities use only
that periodicity, the given trace relation and the Frobenius equation.
The arithmetic of the CM points and the Selmer conditions is separate.
-/

namespace HalfOrbit

variable {G : Type*} [AddCommGroup G]

/-- Sum of the first m translates, starting at Z. -/
def orbitTrace (σ : G ≃+ G) (m : ℕ) (Z : G) : G :=
  ∑ i ∈ Finset.range m, σ^[i] Z

/-- Kolyvagin's derivative on the shorter orbit. -/
def derivative (σ : G ≃+ G) (m : ℕ) (Z : G) : G :=
  ∑ i ∈ Finset.range m, i • σ^[i] Z

variable (σ : G ≃+ G) (m : ℕ) (Z : G)

/-- The trace before passing to the quotient counts each term twice. -/
theorem trace_double (period : σ^[m] Z = Z) :
    orbitTrace σ (2 * m) Z = (2 : ℤ) • orbitTrace σ m Z := by
  rw [two_mul, orbitTrace, Finset.sum_range_add, two_zsmul]
  have repeatTerm (i : ℕ) : σ^[m + i] Z = σ^[i] Z := by
    rw [Nat.add_comm, Function.iterate_add_apply, period]
  simp only [repeatTerm, orbitTrace]

/-- An odd trace coefficient gives an explicit half of the base point.
This works for negative as well as positive odd coefficients. -/
theorem half_of_odd_trace (period : σ^[m] Z = Z) (k : ℤ) (Q : G)
    (trace_eq : orbitTrace σ (2 * m) Z = (2 * k + 1) • Q) :
    (2 : ℤ) • (orbitTrace σ m Z - k • Q) = Q := by
  rw [trace_double σ m Z period] at trace_eq
  rw [zsmul_sub, trace_eq, add_zsmul, one_zsmul, mul_zsmul]
  abel

/-- If the base point is twice A, the trace on the shorter orbit has
the original coefficient on A. Only the fixed subgroup needs to be
free of two-torsion. -/
theorem shorter_trace (period : σ^[m] Z = Z) (a : ℤ) (A : G) (fixed : σ A = A)
    (trace_eq : orbitTrace σ (2 * m) Z = a • (2 : ℤ) • A)
    (noTwo : ∀ x : G, σ x = x → (2 : ℤ) • x = 0 → x = 0) :
    orbitTrace σ m Z = a • A := by
  have inv : σ (orbitTrace σ m Z) = orbitTrace σ m Z := by
    have h := Finset.sum_range_succ' (fun i => σ^[i] Z) m
    rw [Finset.sum_range_succ, period, Function.iterate_zero_apply] at h
    unfold orbitTrace
    rw [map_sum]
    simp only [Function.iterate_succ_apply'] at h
    exact (add_right_cancel h).symm
  rw [trace_double σ m Z period, zsmul_comm A 2 a] at trace_eq
  apply sub_eq_zero.mp
  apply noTwo
  · rw [map_sub, map_zsmul, fixed, inv]
  · rw [zsmul_sub, trace_eq, sub_self]

/-- At the totally ramified prime the translates have the same reduction
2P, so the derivative reduces to a multiple of m. -/
theorem derivative_reduction {H : Type*} [AddCommGroup H] (red : G →+ H) (P : H)
    (common : ∀ i : ℕ, red (σ^[i] Z) = (2 : ℕ) • P) :
    red (derivative σ m Z) = (m * (m - 1)) • P := by
  unfold derivative
  simp only [map_sum, map_nsmul, common]
  induction m with
  | zero => simp
  | succ k ih =>
    have step : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ, two_mul, add_assoc]
    rw [Finset.sum_range_succ, ih, Nat.succ_sub_one, step, add_nsmul, mul_nsmul P 2 k]

/-- Telescoping the weighted sum gives the derivative relation. -/
theorem derivative_step (period : σ^[m] Z = Z) :
    σ (derivative σ m Z) - derivative σ m Z = m • Z - orbitTrace σ m Z := by
  have aux (k : ℕ) :
      σ (derivative σ k Z) - derivative σ k Z =
        k • σ^[k] Z - orbitTrace σ k Z + (Z - σ^[k] Z) := by
    induction k with
    | zero => simp [derivative, orbitTrace]
    | succ k ih =>
      have step : derivative σ (k + 1) Z = derivative σ k Z + k • σ^[k] Z :=
        Finset.sum_range_succ _ _
      rw [step, map_add, map_nsmul, add_sub_add_comm, ih, Function.iterate_succ_apply',
        add_nsmul, one_nsmul]
      rw [show orbitTrace σ (k + 1) Z = orbitTrace σ k Z + σ^[k] Z from
        Finset.sum_range_succ _ _]
      abel
  simpa only [period, sub_self, add_zero] using aux m

/-- At modulus n write m = n r and the Hecke coefficient as n b.
The correction term for the derivative is a cyclic cocycle. -/
theorem descent_correction (period : σ^[m] Z = Z) (A : G) (fixed : σ A = A)
    (n r b : ℤ) (length_eq : (m : ℤ) = n * r)
    (trace_eq : orbitTrace σ m Z = (n * b) • A) :
    σ (derivative σ m Z) - derivative σ m Z = n • (r • Z - b • A) ∧
      orbitTrace σ m (r • Z - b • A) = 0 := by
  constructor
  · rw [derivative_step σ m Z period, trace_eq, ← natCast_zsmul, length_eq,
      mul_zsmul, mul_zsmul, zsmul_sub]
  · have term (i : ℕ) : σ^[i] (r • Z - b • A) = r • σ^[i] Z - b • A := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, map_sub, map_zsmul, map_zsmul, fixed,
          Function.iterate_succ_apply']
    unfold orbitTrace at trace_eq ⊢
    simp only [term, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
      Finset.card_range, trace_eq]
    rw [← natCast_zsmul, length_eq, mul_zsmul, mul_zsmul]
    rw [zsmul_comm (b • A) n r, zsmul_comm (r • A) n b, zsmul_comm A b r, sub_self]

/-- A zero norm makes the partial sums independent of the chosen
representative of a cyclic exponent. -/
theorem partial_trace_mod (R : G) (zero : orbitTrace σ m R = 0) (i : ℕ) :
    orbitTrace σ (i % m) R = orbitTrace σ i R := by
  have shift (j : ℕ) : ∑ k ∈ Finset.range m, σ^[j + k] R = 0 := by
    induction j with
    | zero => simpa only [Nat.zero_add, orbitTrace] using zero
    | succ j ih =>
      simp only [Nat.succ_add, Function.iterate_succ_apply', ← map_sum, ih, map_zero]
  have addPeriod (j : ℕ) : orbitTrace σ (j + m) R = orbitTrace σ j R := by
    rw [orbitTrace, Finset.sum_range_add, shift, add_zero, orbitTrace]
  have times (a : ℕ) : orbitTrace σ (i % m + m * a) R = orbitTrace σ (i % m) R := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, addPeriod, ih]
  simpa only [Nat.mod_add_div] using (times (i / m)).symm

/-- For a division point T of Y the corrected coboundary is a cocycle
killed by n. The action τ need only factor through the cyclic quotient
on Y and on the translates of R. It may act nontrivially on T even in
the kernel of the quotient map. -/
theorem corrected_cocycle {Γ : Type*} [Group Γ] (τ : Γ → G ≃+ G)
    (action : ∀ g h t, τ (g * h) t = τ g (τ h t))
    (e : Γ → ℕ) (exponent : ∀ g h, e (g * h) = (e g + e h) % m)
    (n : ℤ) (Y R T : G) (division : n • T = Y)
    (step : σ Y - Y = n • R) (zero : orbitTrace σ m R = 0)
    (onY : ∀ g, τ g Y = σ^[e g] Y)
    (onR : ∀ g i, τ g (σ^[i] R) = σ^[e g + i] R) :
    let κ := fun g => τ g T - T - orbitTrace σ (e g) R
    (∀ g, n • κ g = 0) ∧ (∀ g h, κ (g * h) = κ g + τ g (κ h)) := by
  have step_sum (i : ℕ) : orbitTrace σ (i + 1) R = σ (orbitTrace σ i R) + R := by
    unfold orbitTrace
    rw [Finset.sum_range_succ', map_sum]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have telescoping (i : ℕ) : σ^[i] Y - Y = n • orbitTrace σ i R := by
    induction i with
    | zero => simp [orbitTrace]
    | succ i ih =>
      rw [step_sum, zsmul_add, ← map_zsmul, ← ih, ← step, map_sub,
        Function.iterate_succ_apply']
      abel
  have correction (g h : Γ) :
      orbitTrace σ (e (g * h)) R = orbitTrace σ (e g) R + τ g (orbitTrace σ (e h) R) := by
    rw [exponent, partial_trace_mod σ m R zero]
    unfold orbitTrace
    rw [Finset.sum_range_add, map_sum]
    simp only [onR]
  dsimp only
  constructor
  · intro g
    rw [zsmul_sub, zsmul_sub, ← map_zsmul, division, onY, telescoping, sub_self]
  · intro g h
    rw [action, correction, map_sub, map_sub]
    abel

/-- Linear form of the Frobenius comparison, with the sign retained. -/
theorem frobenius_factor (Φ : G →+ G) (q a : ℤ) (X : G)
    (charpoly : Φ (Φ X) = a • Φ X - q • X) :
    (q + 1) • Φ X - a • X = -(Φ (Φ (Φ X) - X) - a • (Φ (Φ X) - X)) := by
  have cubic := congrArg Φ charpoly
  rw [map_sub, map_zsmul, map_zsmul] at cubic
  rw [map_sub, cubic, zsmul_sub, add_zsmul, one_zsmul]
  abel

/-- The reduction of the correction term equals the same Frobenius
expression as for the Kummer class of the half point A. -/
theorem reduced_correction (Φ : G →+ G) (q a n r b : ℤ) (X A W : G)
    (charpoly : Φ (Φ X) = a • Φ X - q • X)
    (order : q + 1 = 2 * (n * r)) (trace_coeff : a = n * b)
    (division : n • X = A) (reduction : W = (2 : ℤ) • Φ A) :
    r • W - b • A = -(Φ (Φ (Φ X) - X) - a • (Φ (Φ X) - X)) := by
  rw [← frobenius_factor Φ q a X charpoly, order, trace_coeff, reduction, ← division,
    map_zsmul, mul_zsmul, mul_zsmul, mul_zsmul, zsmul_comm X n b]
  rw [zsmul_comm (n • Φ X) 2 r, zsmul_comm (Φ X) n r]

#print axioms trace_double
#print axioms half_of_odd_trace
#print axioms shorter_trace
#print axioms derivative_reduction
#print axioms derivative_step
#print axioms descent_correction
#print axioms partial_trace_mod
#print axioms corrected_cocycle
#print axioms frobenius_factor
#print axioms reduced_correction

end HalfOrbit
