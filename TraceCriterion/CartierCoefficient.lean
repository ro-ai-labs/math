import TraceCriterion.ScaleCoverCoefficients
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # A coefficient detected by a separable elliptic cover
The argument clears denominators before differentiating in characteristic p.
It uses only polynomials, so it applies to the two affine charts without any
assumption about the Jacobian or about a point-counting algorithm.
-/

namespace TraceCriterion.CartierCoefficient

set_option maxHeartbeats 850000

open Polynomial Finset
variable {p k : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- Below degree 3p, a p-th power of a polynomial in a constant plus X³ times
a polynomial contributes only its constant term. -/
private theorem low_frob {n : ℕ} (hn : n < 3*p) (a : K) (h g : K[X]) :
    (g * (C a + X^3 * h)^p).coeff n = g.coeff n * a := by
  rw [add_pow_char, ← map_pow, ZMod.pow_card, mul_pow, ← pow_mul, mul_add,
    show g * (X ^ (3*p) * h ^ p) = X ^ (3*p) * (g * h ^ p) by ring,
    coeff_add, coeff_mul_C, coeff_X_pow_mul', ite_eq_right (by omega)]
  ring

private theorem low_frob_pow {n : ℕ} (hn : n < 3*p) (a : K) (h g : K[X]) (e : ℕ) :
    (g * ((C a + X^3*h)^p)^e).coeff n = g.coeff n * a^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, low_frob hn, ih, pow_succ]
    ring

/-- A multiple of a derivative by a power is exact when the integrated exponent
is invertible. Its coefficient in degree `n` vanishes if `p ∣ n+1`. -/
theorem derivative_term_zero {j n : ℕ} (hn : p ∣ n+1) (hj : ¬ p ∣ 3*j+1) (q : K[X]) :
    (q^(3*j)*q.derivative).coeff n = 0 := by
  have h : (q^(3*j+1)).derivative.coeff n = 0 := by
    rw [coeff_derivative]
    have hcast : ((n : ℕ) : K) + 1 = 0 := by
      rw [← Nat.cast_add_one, ZMod.natCast_eq_zero_iff]
      exact hn
    rw [hcast, mul_zero]
  rw [derivative_pow, Nat.add_sub_cancel, mul_assoc, coeff_C_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (fun h₀ => hj ((ZMod.natCast_eq_zero_iff _ _).mp h₀))

private theorem vanish (hp : p=6*k+1) (q : K[X]) {j : ℕ} (hj : j ≤ 3*k) (hne : j ≠ 2*k) :
    (q^(3*j)*q.derivative).coeff (12*k+1) = 0 := by
  apply derivative_term_zero (show p ∣ 12*k+1+1 from ⟨2, by omega⟩) _ q
  intro hd
  have := Nat.eq_of_dvd_of_lt_two_mul (by omega : 3*j+1 ≠ 0) hd (by omega)
  omega

private theorem resonant (hp : p=6*k+1) (g : K[X]) :
    ((X^2*g)^(6*k)*(X^2*g).derivative).coeff (12*k+1) = 2*g.coeff 0 := by
  have hpoly : (X^2*g)^(6*k)*(X^2*g).derivative =
      X^(12*k+1)*(g^(6*k)*(2*g+X*g.derivative)) := by
    rw [mul_pow, ← pow_mul, show 2*(6*k)=12*k by omega, pow_succ (X : K[X]) (12*k), derivative_mul,
      derivative_X_pow]
    norm_num [map_ofNat]
    ring
  rw [hpoly, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  rw [coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_add, eval_mul, eval_mul, eval_X]
  simp only [zero_mul, add_zero, eval_ofNat]
  have h : (g.eval 0)^(6*k+1) = g.eval 0 := (congrArg (fun t : ℕ => (g.eval 0)^t) hp.symm).trans (ZMod.pow_card _)
  rw [pow_succ] at h
  rw [coeff_zero_eq_eval_zero]
  linear_combination 2 * h

/-- Binomial expansion of the derivative pullback in degrees below the first
nonconstant Frobenius term of the chart denominator. -/
theorem target_expansion (m n : ℕ) (hn : n < 3*p) (q v : K[X]) (D : K) :
    let V := (1:K[X])+X^3*v
    ((q^3+C D*(V^p)^3)^m*q.derivative).coeff n =
      ∑ j ∈ range (m+1), (q^(3*j)*q.derivative).coeff n * (D^(m-j)*(m.choose j : K)) := by
  dsimp only
  rw [add_pow, sum_mul, finsetSum_coeff]
  have term (j : ℕ) :
      ((q^3)^j*(C D*(((1:K[X])+X^3*v)^p)^3)^(m-j)*
        (m.choose j : K[X])*q.derivative).coeff n =
        (q^(3*j)*q.derivative).coeff n *
          (D^(m-j)*(m.choose j : K)) := by
    let V : K[X] := (1:K[X])+X^3*v
    have hpoly : (q^3)^j*(C D*(V^p)^3)^(m-j)*(m.choose j : K[X])*q.derivative =
        ((q^(3*j)*q.derivative)*C (D^(m-j)*(m.choose j : K))) *
          (V^p)^(3*(m-j)) := by
      rw [mul_pow (C D), ← pow_mul q, ← pow_mul (V^p),
        C_mul, C_pow, map_natCast C]
      ring
    change ((q^3)^j*(C D*(V^p)^3)^(m-j)*(m.choose j : K[X])*q.derivative).coeff _ = _
    rw [hpoly]
    simpa only [map_one, one_pow, mul_one, V, coeff_mul_C] using
      low_frob_pow (p:=p) (n:=n) hn (1:K) v
        ((q^(3*j)*q.derivative)*C (D^(m-j)*(m.choose j : K))) (3*(m-j))
  simp_rw [term]

/-- The nonzero coefficient at degree 2p−1 of the derivative pullback from Y²=X³+D. -/
private theorem target_coeff (hp : p=6*k+1) (g v : K[X]) (D : K) :
    let q := X^2*g
    let V := (1:K[X])+X^3*v
    ((q^3+C D*(V^p)^3)^(3*k)*q.derivative).coeff (12*k+1) =
      ((3*k).choose (2*k) : K)*D^k*(2*g.coeff 0) := by
  dsimp only
  rw [target_expansion (3*k) (12*k+1) (by omega)]
  rw [sum_eq_single (2*k)]
  · rw [show 3*(2*k)=6*k by omega, resonant hp, show 3*k-2*k=k by omega]
    ring
  · intro j hj hne
    rw [vanish hp _ (by have := mem_range.mp hj; omega) hne, zero_mul]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

/-- Clearing the chart denominators in characteristic `p=2m+1` identifies the
source coefficient in degree `d` with the derivative pullback in degree `d+1`. -/
theorem chart_source_coeff {m d : ℕ} (hp : p=2*m+1) (hn : d+1 < 3*p) {f : K[X]} {D : K}
    (c : TraceCriterion.ScaleCoverCoefficients.ClearedChart f D) :
    let Q := (X^2*c.A)*c.V^(2*m)
    ((Q^3+C D*(c.V^p)^3)^m*Q.derivative).coeff (d+1) = c.L*c.n*(f^m).coeff d := by
  have hp₁ := (Fact.out : p.Prime).one_lt
  have hm : 0 < m := by omega
  let U := X^2*c.A
  let Q := U*c.V^(2*m)
  have he : ((2*m : ℕ) : K) + 1 = 0 := by
    simpa only [Nat.cast_add_one] using
      (congrArg (fun t : ℕ => (t : K)) hp.symm).trans (CharP.cast_eq_zero K p)
  have hcast : ((2*m : ℕ) : K) = -1 := by linear_combination he
  have dq : Q.derivative = (C c.L * X * c.N) * c.V^(2*m-1) := by
    dsimp only [Q]
    rw [derivative_mul, derivative_pow, hcast, map_neg, map_one, ← c.deriv]
    change U.derivative*c.V^(2*m)+U*(-1*c.V^(2*m-1)*c.V.derivative) =
      (U.derivative*c.V-U*c.V.derivative)*c.V^(2*m-1)
    rw [show c.V^(2*m)=c.V^(2*m-1)*c.V from by rw [← pow_succ]; congr 1; omega]
    ring
  have cover : Q^3+C D*(c.V^p)^3 = (f*c.N^2)*c.V^(6*m-1) := by
    rw [c.curve]
    change (U*c.V^(2*m))^3+C D*(c.V^p)^3 = (U^3*c.V+C D*c.V^4)*c.V^(6*m-1)
    rw [mul_pow, add_mul, mul_assoc (U^3), mul_assoc (C D), ← pow_succ',
      ← pow_add, ← pow_mul, ← pow_mul]
    congr 2 <;> congr 1 <;> omega
  have eV : (6*m-1)*m+(2*m-1)=p*(3*m-1) := by
    zify [show 1 ≤ 6*m by omega, show 1 ≤ 2*m by omega, show 1 ≤ 3*m by omega] at *
    nlinarith
  have poly : (Q^3+C D*(c.V^p)^3)^m*Q.derivative =
      (((C c.L * X * f^m)*c.N^p)*(c.V^p)^(3*m-1)) := by
    rw [cover, dq]
    calc
      _ = ((C c.L*X * f^m)*(c.N^((2*m)+1))) *
          c.V^((6*m-1)*m+(2*m-1)) := by
        rw [mul_pow (f*c.N^2), mul_pow f, pow_succ c.N (2*m),
          pow_add c.V ((6*m-1)*m) (2*m-1), pow_mul c.N 2 m,
          pow_mul c.V (6*m-1) m]
        ring
      _ = _ := by
        rw [show 2*m+1=p by omega, eV, pow_mul c.V p (3*m-1)]
  change ((Q^3+C D*(c.V^p)^3)^m*Q.derivative).coeff (d+1) = _
  rw [poly, c.V_eq, ← map_one (C : K →+* K[X]),
    low_frob_pow hn, one_pow, mul_one, c.N_eq, low_frob hn,
    mul_assoc (C c.L), coeff_C_mul, coeff_X_mul]
  ring

/-- For a sextic chart admitting the displayed degree-two or degree-five cover,
its upper trace coefficient equals the elliptic trace coefficient. -/
theorem high_coeff (hp : p=6*k+1) {f : K[X]} {D : K}
    (c : TraceCriterion.ScaleCoverCoefficients.ClearedChart f D) :
    (f^(3*k)).coeff (12*k) = ((3*k).choose (2*k) : K)*D^k := by
  let U := X^2*c.A
  let Q := U*c.V^(6*k)
  have source : ((Q^3+C D*(c.V^p)^3)^(3*k)*Q.derivative).coeff (12*k+1) =
      c.L*c.n*(f^(3*k)).coeff (12*k) := by
    simpa only [show 2*(3*k)=6*k by omega] using
      chart_source_coeff (m := 3*k) (d := 12*k) (by omega) (by omega) c
  have htarget := target_coeff hp (c.A*c.V^(6*k)) c.v D
  have qeq : X^2*(c.A*c.V^(6*k)) = Q := by dsimp [Q,U]; ring
  rw [qeq, ← c.V_eq, coeff_zero_eq_eval_zero, eval_mul, eval_pow, c.V_eq,
    eval_add, eval_mul, eval_pow, eval_X] at htarget
  simp only [zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero, eval_one,
    one_pow, mul_one, ← coeff_zero_eq_eval_zero, c.A_coeff] at htarget
  rw [← c.V_eq, source, c.leading] at htarget
  have h2 : (2 : K) ≠ 0 := by
    change ((2:ℕ) : K) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    have := (Fact.out : p.Prime).one_lt
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  apply mul_left_cancel₀ (mul_ne_zero h2 c.a_ne)
  linear_combination htarget

end TraceCriterion.CartierCoefficient
