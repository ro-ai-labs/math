import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Self-Contained Integral `p`-Adic Lifting for `SU_3(Z_p)` (`p ≥ 5`)

Proves every algebraic step of the elementary surjectivity criterion:
  if `H ≤ U(Z_p)` is a closed subgroup surjecting onto `SU_3(F_p)` for a prime `p ≥ 5`,
  then `H = U(Z_p)`.

Key theorems formalized universally (zero black-box lifting theorems):
1. `transvection_pow_mod_sq`: for ANY ring `R`, any `a, b ∈ R` with `a^2 = 0`, and ANY
   prime `p ≥ 5`, `(1 + a + p * b)^p = 1 + p * a + p^2 * c` for some `c ∈ R`.
2. `hensel_pow_mod_succ`: for ANY ring `R`, any `X ∈ R`, ANY prime `p ≥ 3`, and ANY
   `m ≥ 1`, `(1 + p^m * X)^p = 1 + p^{m+1} * X + p^{m+2} * c` for some `c ∈ R`.
3. `su3_eight_conjugates_span`: over ANY field `k` with `2 ≠ 0, 3 ≠ 0` and ANY `d ≠ 0`,
   eight explicit matrices `g_0, ..., g_7 ∈ SU_3(k[δ]/(δ^2 - d))` satisfy `g_i^* J g_i = J`,
   `det(g_i) = 1`, and their conjugates `g_i (δ E_{13}) g_i^{-1}` span the entire 8-dimensional
   Lie algebra `su_3(k)` with an explicit universal linear reconstruction formula (denominator `6 d`).
4. `profinite_filtration_density` and `profinite_lift_surjective`: abstract induction on
   congruence filtrations `K_m` deducing `H K_m = G` for all `m ≥ 1` and `H = ⊤` when closed.
-/

namespace Paper16

open Finset

section TransvectionAndHensel

/-- Noncommutative first-order perturbation of an `n`-th power in an arbitrary ring `R`:
`(A + p * B)^n = A^n + p * ∑_{j < n} A^j * B * A^{n - 1 - j} + p^2 * c`. -/
theorem noncomm_perturbation_pow {R : Type*} [Ring R] (A B : R) (p : ℕ) :
    ∀ n : ℕ, ∃ c : R,
      (A + (p : R) * B) ^ n =
        A ^ n + (p : R) * (∑ j ∈ range n, A ^ j * B * A ^ (n - 1 - j)) + (p : R) ^ 2 * c := by
  intro n
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ k ih =>
    rcases ih with ⟨c, hc⟩
    let S : R := ∑ j ∈ range k, A ^ j * B * A ^ (k - 1 - j)
    refine ⟨c * A + S * B + (p : R) * c * B, ?_⟩
    have hsum :
        ∑ j ∈ range (k + 1), A ^ j * B * A ^ (k - j) =
          S * A + A ^ k * B := by
      dsimp only [S]
      rw [sum_range_succ, sum_mul]
      congr 1
      · refine sum_congr rfl fun j hj => ?_
        have hjk : j < k := mem_range.mp hj
        have hsub : k - j = (k - 1 - j) + 1 := by omega
        rw [hsub, pow_succ, ← mul_assoc]
      · simp
    have hpcomm : ∀ x : R, x * (p : R) = (p : R) * x := fun x =>
      (Nat.cast_commute p x).symm
    have h1 : A ^ k * ((p : R) * B) = (p : R) * (A ^ k * B) := by
      rw [← mul_assoc, hpcomm, mul_assoc]
    have h2 : (p : R) * S * ((p : R) * B) = (p : R) ^ 2 * (S * B) := by
      rw [pow_two, mul_assoc (p : R) S, ← mul_assoc S, hpcomm S, ← mul_assoc,
        ← mul_assoc (p : R) (p : R), mul_assoc ((p : R) * (p : R))]
    have h3 : (p : R) ^ 2 * c * ((p : R) * B) = (p : R) ^ 2 * ((p : R) * c * B) := by
      rw [mul_assoc ((p : R) ^ 2) c, ← mul_assoc c, hpcomm c, mul_assoc (p : R) c B]
    have h4 : (p : R) * S * A = (p : R) * (S * A) := mul_assoc _ _ _
    have h5 : (p : R) ^ 2 * c * A = (p : R) ^ 2 * (c * A) := mul_assoc _ _ _
    calc
      (A + (p : R) * B) ^ (k + 1)
          = (A + (p : R) * B) ^ k * (A + (p : R) * B) := pow_succ _ _
      _ = (A ^ k + (p : R) * S + (p : R) ^ 2 * c) * (A + (p : R) * B) := by rw [hc]
      _ = (A ^ k * A + (p : R) * S * A + (p : R) ^ 2 * c * A) +
            (A ^ k * ((p : R) * B) + (p : R) * S * ((p : R) * B) +
             (p : R) ^ 2 * c * ((p : R) * B)) := by
            simp only [mul_add, add_mul]
      _ = (A ^ k * A + (p : R) * (S * A) + (p : R) ^ 2 * (c * A)) +
            ((p : R) * (A ^ k * B) + (p : R) ^ 2 * (S * B) +
             (p : R) ^ 2 * ((p : R) * c * B)) := by
            rw [h1, h2, h3, h4, h5]
      _ = A ^ k * A + (p : R) * (S * A + A ^ k * B) +
            (p : R) ^ 2 * (c * A + S * B + (p : R) * c * B) := by
            simp only [mul_add]
            abel
      _ = A ^ (k + 1) + (p : R) * (∑ j ∈ range (k + 1), A ^ j * B * A ^ (k + 1 - 1 - j)) +
            (p : R) ^ 2 * (c * A + S * B + (p : R) * c * B) := by
            rw [← pow_succ A k, Nat.add_sub_cancel, hsum]

/-- Power of `1 + a` when `a^2 = 0`. -/
theorem one_add_nilpotent_pow {R : Type*} [Ring R] {a : R} (ha : a * a = 0) :
    ∀ n : ℕ, (1 + a) ^ n = 1 + (n : R) * a := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one, mul_assoc, ha, mul_zero, add_zero, Nat.cast_add,
      Nat.cast_one]
    abel

/-- Combinatorial identity: `∑_{j < n} j = n.choose 2`. -/
theorem sum_range_id_eq_choose_two : ∀ n : ℕ, ∑ j ∈ range n, j = n.choose 2 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Combinatorial identity: `∑_{j < n} (n - 1 - j) = n.choose 2`. -/
theorem sum_range_rev_eq_choose_two (n : ℕ) :
    ∑ j ∈ range n, (n - 1 - j) = n.choose 2 := by
  rw [← sum_range_id_eq_choose_two n]
  exact sum_range_reflect (fun j => j) n

/-- Combinatorial identity: `∑_{j < n} j * (n - 1 - j) = n.choose 3`. -/
theorem sum_range_prod_eq_choose_three :
    ∀ n : ℕ, ∑ j ∈ range n, j * (n - 1 - j) = n.choose 3 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      rw [sum_range_succ]
      have hlast : (m + 1) * (m + 1 + 1 - 1 - (m + 1)) = 0 := by simp
      rw [hlast, add_zero]
      have hsplit :
          ∑ j ∈ range (m + 1), j * (m + 1 + 1 - 1 - j) =
            (∑ j ∈ range (m + 1), j * (m + 1 - 1 - j)) + ∑ j ∈ range (m + 1), j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        have hjm : j < m + 1 := mem_range.mp hj
        have hsub : m + 1 + 1 - 1 - j = (m + 1 - 1 - j) + 1 := by omega
        rw [hsub, mul_add, mul_one]
      rw [hsplit, ih, sum_range_id_eq_choose_two, add_comm, ← Nat.choose_succ_succ]

/-- **Universal Transvection Powering Theorem (`p ≥ 5`):**
In ANY associative ring `R`, for any `a, b ∈ R` with `a^2 = 0` and any prime `p ≥ 5`,
`(1 + a + p * b)^p ≡ 1 + p * a (mod p^2 R)`. -/
theorem transvection_pow_mod_sq {R : Type*} [Ring R] {a b : R} (ha : a * a = 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ c : R, (1 + a + (p : R) * b) ^ p = 1 + (p : R) * a + (p : R) ^ 2 * c := by
  rcases noncomm_perturbation_pow (1 + a) b p p with ⟨c0, hc0⟩
  have hS :
      ∑ j ∈ range p, (1 + a) ^ j * b * (1 + a) ^ (p - 1 - j) =
        (p : R) * b +
        ((p.choose 2 : ℕ) : R) * (a * b + b * a) +
        ((p.choose 3 : ℕ) : R) * (a * b * a) := by
    have hterm : ∀ j ∈ range p,
        (1 + a) ^ j * b * (1 + a) ^ (p - 1 - j) =
          b + (j : R) * (a * b) + ((p - 1 - j : ℕ) : R) * (b * a) +
          ((j * (p - 1 - j) : ℕ) : R) * (a * b * a) := by
      intro j _
      rw [one_add_nilpotent_pow ha j, one_add_nilpotent_pow ha (p - 1 - j)]
      have hcomm1 : ∀ (n : ℕ) (x : R), x * (n : R) = (n : R) * x := fun n x =>
        (Nat.cast_commute n x).symm
      have ht1 : b * (((p - 1 - j : ℕ) : R) * a) = ((p - 1 - j : ℕ) : R) * (b * a) := by
        rw [← mul_assoc, hcomm1, mul_assoc]
      have ht2 : (j : R) * a * b * (((p - 1 - j : ℕ) : R) * a) =
          ((j * (p - 1 - j) : ℕ) : R) * (a * b * a) := by
        rw [Nat.cast_mul, ← mul_assoc ((j : R) * a * b), hcomm1 (p - 1 - j) ((j : R) * a * b)]
        have hswap : ((p - 1 - j : ℕ) : R) * ((j : R) * a * b) =
            (j : R) * ((p - 1 - j : ℕ) : R) * (a * b) := by
          rw [mul_assoc (j : R) a b, ← mul_assoc ((p - 1 - j : ℕ) : R),
            hcomm1 (p - 1 - j) (j : R)]
        rw [hswap, mul_assoc]
      simp only [add_mul, mul_add, one_mul, mul_one]
      rw [ht1, ht2, mul_assoc (j : R) a b]
      abel
    rw [sum_congr rfl hterm]
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]
    have h1 : (∑ j ∈ range p, (j : R)) = ((p.choose 2 : ℕ) : R) := by
      rw [← Nat.cast_sum, sum_range_id_eq_choose_two]
    have h2 : (∑ j ∈ range p, ((p - 1 - j : ℕ) : R)) = ((p.choose 2 : ℕ) : R) := by
      rw [← Nat.cast_sum, sum_range_rev_eq_choose_two]
    have h3 : (∑ j ∈ range p, ((j * (p - 1 - j) : ℕ) : R)) = ((p.choose 3 : ℕ) : R) := by
      rw [← Nat.cast_sum, sum_range_prod_eq_choose_three]
    rw [h1, h2, h3, mul_add]
    abel
  have hdvd2 : p ∣ p.choose 2 := hp.dvd_choose_self (by norm_num) (by omega)
  have hdvd3 : p ∣ p.choose 3 := hp.dvd_choose_self (by norm_num) (by omega)
  rcases hdvd2 with ⟨q2, hq2⟩
  rcases hdvd3 with ⟨q3, hq3⟩
  refine ⟨b + (q2 : R) * (a * b + b * a) + (q3 : R) * (a * b * a) + c0, ?_⟩
  rw [hc0, one_add_nilpotent_pow ha p, hS, hq2, hq3]
  simp only [Nat.cast_mul, mul_add, pow_two, mul_assoc]
  abel

/-- **Universal Hensel `p`-th Powering Theorem (`p ≥ 3, m ≥ 1`):**
In ANY associative ring `R`, for any `X ∈ R`, prime `p ≥ 3`, and `m ≥ 1`,
`(1 + p^m * X)^p ≡ 1 + p^{m+1} * X (mod p^{m+2} R)`. -/
theorem hensel_pow_mod_succ {R : Type*} [Ring R] (X : R)
    {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    ∃ c : R, (1 + (p : R) ^ m * X) ^ p =
      1 + (p : R) ^ (m + 1) * X + (p : R) ^ (m + 2) * c := by
  rw [add_comm (1 : R) ((p : R) ^ m * X)]
  have hcomm : Commute ((p : R) ^ m * X) (1 : R) := Commute.one_right _
  rw [hcomm.add_pow]
  have hsplit :
      ∑ k ∈ range (p + 1), ((p : R) ^ m * X) ^ k * (1 : R) ^ (p - k) * (p.choose k : R) =
        1 + (p : R) ^ (m + 1) * X +
        ∑ k ∈ Ico 2 (p + 1), ((p : R) ^ m * X) ^ k * (p.choose k : R) := by
    have hp2 : 2 ≤ p + 1 := by omega
    rw [← sum_range_add_sum_Ico _ hp2]
    have h01 :
        ∑ k ∈ range 2, ((p : R) ^ m * X) ^ k * (1 : R) ^ (p - k) * (p.choose k : R) =
          1 + (p : R) ^ (m + 1) * X := by
      rw [sum_range_succ, sum_range_one]
      simp only [pow_zero, one_pow, mul_one, pow_one, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one]
      rw [pow_succ, mul_assoc, (Nat.cast_commute p X).symm, ← mul_assoc]
    rw [h01]
    congr 1
    refine sum_congr rfl fun k _ => by simp
  rw [hsplit]
  have hterm_dvd : ∀ k ∈ Ico 2 (p + 1),
      ∃ r : R, ((p : R) ^ m * X) ^ k * (p.choose k : R) = (p : R) ^ (m + 2) * r := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    have hkp : k ≤ p := Nat.lt_succ_iff.mp (mem_Ico.mp hk).2
    have hpow : ((p : R) ^ m * X) ^ k = (p : R) ^ (m * k) * X ^ k := by
      rw [Commute.mul_pow (Commute.pow_left (Nat.cast_commute p X) m), ← pow_mul]
    rw [hpow]
    by_cases hkeq : k = p
    · subst k
      have hexp : m + 2 ≤ m * p := by nlinarith
      refine ⟨(p : R) ^ (m * p - (m + 2)) * X ^ p, ?_⟩
      rw [Nat.choose_self, Nat.cast_one, mul_one, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le hexp]
    · have hklt : k < p := Nat.lt_of_le_of_ne hkp hkeq
      rcases hp.dvd_choose_self (by omega) hklt with ⟨q, hq⟩
      have hexp : m + 2 ≤ m * k + 1 := by nlinarith
      refine ⟨(p : R) ^ (m * k + 1 - (m + 2)) * X ^ k * (q : R), ?_⟩
      rw [hq, Nat.cast_mul]
      have hswap : X ^ k * ((p : R) * (q : R)) = (p : R) * (X ^ k * (q : R)) := by
        rw [← mul_assoc, (Nat.cast_commute p (X ^ k)).symm, mul_assoc]
      rw [mul_assoc ((p : R) ^ (m * k)), hswap, ← mul_assoc ((p : R) ^ (m * k)),
        ← pow_succ, ← mul_assoc ((p : R) ^ (m + 2)), ← mul_assoc ((p : R) ^ (m + 2)),
        ← pow_add, Nat.add_sub_of_le hexp, mul_assoc]
  choose f hf using hterm_dvd
  refine ⟨∑ k ∈ (Ico 2 (p + 1)).attach, f k.1 k.2, ?_⟩
  rw [mul_sum]
  congr 1
  rw [← sum_attach (s := Ico 2 (p + 1))]
  exact sum_congr rfl fun k _ => hf k.1 k.2

end TransvectionAndHensel

section LieAlgebraSpan

variable {k : Type*} [Field k]

/-- Representation of a `3 x 3` matrix over `k[δ] / (δ^2 - d)` as a pair `(A0, A1)` of
`3 x 3` matrices over `k` (meaning `A0 + δ A1`). -/
abbrev QMat (k : Type*) := Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k

def qMul (d : k) (A B : QMat k) : QMat k :=
  (A.1 * B.1 + d • (A.2 * B.2), A.1 * B.2 + A.2 * B.1)

def antiJ (k : Type*) [Field k] : Matrix (Fin 3) (Fin 3) k :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

/-- Entrywise flip `rev3 : Fin 3 → Fin 3` implementing `J M^T J` (`(J M^T J)_{r, c} = M_{2-c, 2-r}`). -/
def rev3 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

/-- Hermitian adjoint `J A^* J` with respect to `J = antidiag(1, 1, 1)` and `σ(δ) = -δ`. -/
def qAdjoint (A : QMat k) : QMat k :=
  (Matrix.of fun r c => A.1 (rev3 c) (rev3 r),
   Matrix.of fun r c => -(A.2 (rev3 c) (rev3 r)))

/-- `qAdjoint A` equals `(J A_0^T J, -J A_1^T J)` identically. -/
theorem qAdjoint_eq_antiJ (A : QMat k) :
    qAdjoint A = (antiJ k * A.1.transpose * antiJ k, -(antiJ k * A.2.transpose * antiJ k)) := by
  ext r c
  · fin_cases r <;> fin_cases c <;>
      simp [qAdjoint, rev3, antiJ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · fin_cases r <;> fin_cases c <;>
      simp [qAdjoint, rev3, antiJ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

def qOne (k : Type*) [Field k] : QMat k := (1, 0)

/-- The nilpotent Lie algebra generator `δ E_{13} ∈ su_3(k)`. -/
def deltaE13 (k : Type*) [Field k] : QMat k :=
  (0, !![0, 0, 1; 0, 0, 0; 0, 0, 0])

/-- Explicit upper-unipotent unitary matrix `u(a, t)` with `α = a ∈ k`, `β = -a^2/2 + t δ`. -/
def uMat (a t : k) : QMat k :=
  (!![1, a, -(a ^ 2 / 2); 0, 1, -a; 0, 0, 1],
   !![0, 0, t; 0, 0, 0; 0, 0, 0])

/-- Anti-diagonal Weyl element `J_- = !![0,0,1; 0,-1,0; 1,0,0] ∈ SU_3`. -/
def jMinus (k : Type*) [Field k] : QMat k :=
  (!![0, 0, 1; 0, -1, 0; 1, 0, 0], 0)

/-- Explicit lower-unipotent unitary matrix `l(a, t) = J_- u(a, t) J_-`. -/
def lMat (a t : k) : QMat k :=
  (!![1, 0, 0; a, 1, 0; -(a ^ 2 / 2), -a, 1],
   !![0, 0, 0; 0, 0, 0; t, 0, 0])

/-- Explicit product `u(a, t) J_-`. -/
def uJMat (a t : k) : QMat k :=
  (!![-(a ^ 2 / 2), -a, 1; -a, -1, 0; 1, 0, 0],
   !![t, 0, 0; 0, 0, 0; 0, 0, 0])

/-- The 8 explicit generators `g_0, ..., g_7 ∈ SU_3(k[δ]/(δ^2 - d))`,
all realized as specializations of the two families `lMat a t` and `uJMat a t`. -/
def su3Gen (k : Type*) [Field k] : Fin 8 → QMat k
  | 0 => lMat 0 0
  | 1 => uJMat 0 0
  | 2 => lMat 0 1
  | 3 => lMat 1 0
  | 4 => lMat (-1) 0
  | 5 => uJMat 1 0
  | 6 => lMat 1 1
  | 7 => uJMat 1 1

/-- Determinant of a `3 x 3` matrix over `k[δ] / (δ^2 - d)` returned as `(det_0, det_1)`. -/
def qDet (d : k) (A : QMat k) : k × k :=
  let m (x y : k × k) : k × k := (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  let s (x y : k × k) : k × k := (x.1 + y.1, x.2 + y.2)
  let sub (x y : k × k) : k × k := (x.1 - y.1, x.2 - y.2)
  let e (i j : Fin 3) : k × k := (A.1 i j, A.2 i j)
  let c0 := sub (m (e 1 1) (e 2 2)) (m (e 1 2) (e 2 1))
  let c1 := sub (m (e 1 0) (e 2 2)) (m (e 1 2) (e 2 0))
  let c2 := sub (m (e 1 0) (e 2 1)) (m (e 1 1) (e 2 0))
  s (sub (m (e 0 0) c0) (m (e 0 1) c1)) (m (e 0 2) c2)

/-- General lower-unipotent matrix `l(a, t)` lies in `SU_3` for ALL `a, t ∈ k`. -/
theorem lMat_unitary_and_det_one (h2 : (2 : k) ≠ 0) (d a t : k) :
    qMul d (qAdjoint (lMat a t)) (lMat a t) = qOne k ∧ qDet d (lMat a t) = (1, 0) := by
  constructor
  · ext r c
    · fin_cases r <;> fin_cases c <;>
        simp [lMat, qOne, qMul, qAdjoint, rev3, Matrix.mul_apply, Fin.sum_univ_three]
      field_simp [h2]; ring
    · fin_cases r <;> fin_cases c <;>
        simp [lMat, qOne, qMul, qAdjoint, rev3, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [qDet, lMat]

/-- General product `u(a, t) J_-` lies in `SU_3` for ALL `a, t ∈ k`. -/
theorem uJMat_unitary_and_det_one (h2 : (2 : k) ≠ 0) (d a t : k) :
    qMul d (qAdjoint (uJMat a t)) (uJMat a t) = qOne k ∧ qDet d (uJMat a t) = (1, 0) := by
  constructor
  · ext r c
    · fin_cases r <;> fin_cases c <;>
        simp [uJMat, qOne, qMul, qAdjoint, rev3, Matrix.mul_apply, Fin.sum_univ_three]
      field_simp [h2]; ring
    · fin_cases r <;> fin_cases c <;>
        simp [uJMat, qOne, qMul, qAdjoint, rev3, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [qDet, uJMat]

/-- Every one of the 8 explicit generators lies in `SU_3` (`g^* J g = J` and `det g = 1`)
over ANY field `k` of characteristic `≠ 2` and ANY `d ∈ k`. -/
theorem su3Gen_unitary_and_det_one (h2 : (2 : k) ≠ 0) (d : k) (i : Fin 8) :
    qMul d (qAdjoint (su3Gen k i)) (su3Gen k i) = qOne k ∧ qDet d (su3Gen k i) = (1, 0) := by
  match i with
  | 0 => exact lMat_unitary_and_det_one h2 d 0 0
  | 1 => exact uJMat_unitary_and_det_one h2 d 0 0
  | 2 => exact lMat_unitary_and_det_one h2 d 0 1
  | 3 => exact lMat_unitary_and_det_one h2 d 1 0
  | 4 => exact lMat_unitary_and_det_one h2 d (-1) 0
  | 5 => exact uJMat_unitary_and_det_one h2 d 1 0
  | 6 => exact lMat_unitary_and_det_one h2 d 1 1
  | 7 => exact uJMat_unitary_and_det_one h2 d 1 1

/-- Coordinate extraction `su_3(k) → k^8`:
`(X0_{00}, X0_{01}, X0_{10}, X1_{00}, X1_{01}, X1_{10}, X1_{02}, X1_{20})`. -/
def su3Coords (X : QMat k) : Fin 8 → k
  | 0 => X.1 0 0
  | 1 => X.1 0 1
  | 2 => X.1 1 0
  | 3 => X.2 0 0
  | 4 => X.2 0 1
  | 5 => X.2 1 0
  | 6 => X.2 0 2
  | 7 => X.2 2 0

/-- Reconstruction of a general matrix in `su_3(k)` from its 8 independent coordinates. -/
def su3OfCoords (v : Fin 8 → k) : QMat k :=
  (!![v 0, v 1, 0; v 2, 0, -v 1; 0, -v 2, -v 0],
   !![v 3, v 4, v 6; v 5, -2 * v 3, v 4; v 7, v 5, v 3])

/-- Every element of `su_3(k)` (`J X^* J = -X`, `tr X_1 = 0`) is determined by its 8 coordinates
`su3Coords X` (note `tr X_0 = 0` follows automatically from `J X_0^T J = -X_0` and `2 ≠ 0`). -/
theorem su3_eq_of_coords (h2 : (2 : k) ≠ 0) (X : QMat k)
    (hskew : qAdjoint X = (-X.1, -X.2))
    (htr1 : Matrix.trace X.2 = 0) :
    X = su3OfCoords (su3Coords X) := by
  have hskew0 : (qAdjoint X).1 = -X.1 := (Prod.mk.inj hskew).1
  have hskew1 : (qAdjoint X).2 = -X.2 := (Prod.mk.inj hskew).2
  have hent0 : ∀ r c : Fin 3, X.1 (rev3 c) (rev3 r) = -X.1 r c := fun r c => by
    simpa [qAdjoint] using congrFun (congrFun hskew0 r) c
  have hent1 : ∀ r c : Fin 3, X.2 (rev3 c) (rev3 r) = X.2 r c := fun r c => by
    have h := congrFun (congrFun hskew1 r) c
    simp only [qAdjoint, Matrix.of_apply, Matrix.neg_apply] at h
    exact neg_inj.mp h
  have ht1 : X.2 0 0 + X.2 1 1 + X.2 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three] using htr1
  have h00_22 : X.1 2 2 = -X.1 0 0 := by simpa [rev3] using hent0 0 0
  have h11 : X.1 1 1 = 0 := by
    have h : X.1 1 1 = -X.1 1 1 := by simpa [rev3] using hent0 1 1
    have htwo : (2 : k) * X.1 1 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp htwo).resolve_left h2
  have h02 : X.1 0 2 = 0 := by
    have h : X.1 0 2 = -X.1 0 2 := by simpa [rev3] using hent0 0 2
    have htwo : (2 : k) * X.1 0 2 = 0 := by linear_combination h
    exact (mul_eq_zero.mp htwo).resolve_left h2
  have h20 : X.1 2 0 = 0 := by
    have h : X.1 2 0 = -X.1 2 0 := by simpa [rev3] using hent0 2 0
    have htwo : (2 : k) * X.1 2 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp htwo).resolve_left h2
  have h12 : X.1 1 2 = -X.1 0 1 := by simpa [rev3] using hent0 0 1
  have h21 : X.1 2 1 = -X.1 1 0 := by simpa [rev3] using hent0 1 0
  have k22 : X.2 2 2 = X.2 0 0 := by simpa [rev3] using hent1 0 0
  have k12 : X.2 1 2 = X.2 0 1 := by simpa [rev3] using hent1 0 1
  have k21 : X.2 2 1 = X.2 1 0 := by simpa [rev3] using hent1 1 0
  have k11 : X.2 1 1 = -2 * X.2 0 0 := by linear_combination ht1 - k22
  ext r c
  · fin_cases r <;> fin_cases c <;>
      simp [su3OfCoords, su3Coords, h00_22, h11, h02, h20, h12, h21]
  · fin_cases r <;> fin_cases c <;>
      simp [su3OfCoords, su3Coords, k22, k12, k21, k11]

/-- The 8 conjugates `C_i = g_i (δ E_{13}) g_i^{-1}` for `i : Fin 8`. -/
def su3Conj (d : k) (i : Fin 8) : QMat k :=
  qMul d (qMul d (su3Gen k i) (deltaE13 k)) (qAdjoint (su3Gen k i))

/-- Entry formula for `A * (δ E_{13}) * A^*`: since `E_{13} = e_0 e_2^T`,
`(A * (δ E_{13}) * B)_{r, c}` depends only on column `0` of `A` and row `2` of `B`. -/
theorem qConj_deltaE13_apply (d : k) (A : QMat k) (r c : Fin 3) :
    (qMul d (qMul d A (deltaE13 k)) (qAdjoint A)).1 r c =
      d * (A.2 r 0 * (qAdjoint A).1 2 c + A.1 r 0 * (qAdjoint A).2 2 c) ∧
    (qMul d (qMul d A (deltaE13 k)) (qAdjoint A)).2 r c =
      A.1 r 0 * (qAdjoint A).1 2 c + d * (A.2 r 0 * (qAdjoint A).2 2 c) := by
  constructor <;>
    · simp [qMul, deltaE13, Matrix.mul_apply, Fin.sum_univ_three]
      ring

/-- Explicit coordinate vectors of the 8 conjugates `su3Conj d i`. -/
def su3ConjCoords (d : k) : Fin 8 → Fin 8 → k
  | 0, 6 => 1
  | 1, 7 => 1
  | 2, 0 => -d
  | 2, 6 => 1
  | 2, 7 => -d
  | 3, 3 => -(1 / 2)
  | 3, 4 => 1
  | 3, 5 => -(1 / 2)
  | 3, 6 => 1
  | 3, 7 => 1 / 4
  | 4, 3 => -(1 / 2)
  | 4, 4 => -1
  | 4, 5 => 1 / 2
  | 4, 6 => 1
  | 4, 7 => 1 / 4
  | 5, 3 => -(1 / 2)
  | 5, 4 => 1 / 2
  | 5, 5 => -1
  | 5, 6 => 1 / 4
  | 5, 7 => 1
  | 6, 0 => -d
  | 6, 2 => -d
  | 6, 3 => -(1 / 2)
  | 6, 4 => 1
  | 6, 5 => -(1 / 2)
  | 6, 6 => 1
  | 6, 7 => 1 / 4 - d
  | 7, 0 => d
  | 7, 1 => -d
  | 7, 3 => -(1 / 2)
  | 7, 4 => 1 / 2
  | 7, 5 => -1
  | 7, 6 => 1 / 4 - d
  | 7, 7 => 1
  | _, _ => 0

/-- General conjugation formula for `l(a, t) (δ E_{13}) l(a, t)^*`. -/
theorem qConj_lMat (h2 : (2 : k) ≠ 0) (d a t : k) :
    qMul d (qMul d (lMat a t) (deltaE13 k)) (qAdjoint (lMat a t)) =
      su3OfCoords (fun
        | 0 => -(t * d)
        | 2 => -(a * t * d)
        | 3 => -(a ^ 2 / 2)
        | 4 => a
        | 5 => -(a ^ 3 / 2)
        | 6 => 1
        | 7 => a ^ 4 / 4 - t ^ 2 * d
        | _ => 0) := by
  have h4 : (4 : k) ≠ 0 := by rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  ext r c
  · rw [(qConj_deltaE13_apply d (lMat a t) r c).1]
    fin_cases r <;> fin_cases c <;>
      simp [lMat, su3OfCoords, qAdjoint, rev3, -mul_eq_zero]
    all_goals ring
  · rw [(qConj_deltaE13_apply d (lMat a t) r c).2]
    fin_cases r <;> fin_cases c <;>
      simp [lMat, su3OfCoords, qAdjoint, rev3]
    all_goals field_simp [h2, h4]
    ring

/-- General conjugation formula for `(u(a, t) J_-) (δ E_{13}) (u(a, t) J_-)^*`. -/
theorem qConj_uJMat (h2 : (2 : k) ≠ 0) (d a t : k) :
    qMul d (qMul d (uJMat a t) (deltaE13 k)) (qAdjoint (uJMat a t)) =
      su3OfCoords (fun
        | 0 => t * d
        | 1 => -(a * t * d)
        | 3 => -(a ^ 2 / 2)
        | 4 => a ^ 3 / 2
        | 5 => -a
        | 6 => a ^ 4 / 4 - t ^ 2 * d
        | 7 => 1
        | _ => 0) := by
  have h4 : (4 : k) ≠ 0 := by rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  ext r c
  · rw [(qConj_deltaE13_apply d (uJMat a t) r c).1]
    fin_cases r <;> fin_cases c <;>
      simp [uJMat, su3OfCoords, qAdjoint, rev3, -mul_eq_zero]
    all_goals ring
  · rw [(qConj_deltaE13_apply d (uJMat a t) r c).2]
    fin_cases r <;> fin_cases c <;>
      simp [uJMat, su3OfCoords, qAdjoint, rev3]
    all_goals field_simp [h2, h4]
    ring

/-- Every conjugate `g_i (δ E_{13}) g_i^{-1}` lies in `su_3(k)` with the explicit
coordinate vector `su3ConjCoords d i`. -/
theorem su3Conj_eq (h2 : (2 : k) ≠ 0) (d : k) (i : Fin 8) :
    su3Conj d i = su3OfCoords (su3ConjCoords d i) := by
  match i with
  | 0 =>
    change qMul d (qMul d (lMat 0 0) (deltaE13 k)) (qAdjoint (lMat 0 0)) = _
    rw [qConj_lMat h2 d 0 0]; congr 1; funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [su3ConjCoords]
  | 1 =>
    change qMul d (qMul d (uJMat 0 0) (deltaE13 k)) (qAdjoint (uJMat 0 0)) = _
    rw [qConj_uJMat h2 d 0 0]; congr 1; funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [su3ConjCoords]
  | 2 =>
    change qMul d (qMul d (lMat 0 1) (deltaE13 k)) (qAdjoint (lMat 0 1)) = _
    rw [qConj_lMat h2 d 0 1]; congr 1; funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [su3ConjCoords]
  | 3 =>
    change qMul d (qMul d (lMat 1 0) (deltaE13 k)) (qAdjoint (lMat 1 0)) = _
    rw [qConj_lMat h2 d 1 0]; congr 1; funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [su3ConjCoords]
  | 4 =>
    change qMul d (qMul d (lMat (-1) 0) (deltaE13 k)) (qAdjoint (lMat (-1) 0)) = _
    rw [qConj_lMat h2 d (-1) 0]; congr 1; funext j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 6 => simp [su3ConjCoords]
    | 5 | 7 => simp [su3ConjCoords]; ring
  | 5 =>
    change qMul d (qMul d (uJMat 1 0) (deltaE13 k)) (qAdjoint (uJMat 1 0)) = _
    rw [qConj_uJMat h2 d 1 0]; congr 1; funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [su3ConjCoords]
  | 6 =>
    change qMul d (qMul d (lMat 1 1) (deltaE13 k)) (qAdjoint (lMat 1 1)) = _
    rw [qConj_lMat h2 d 1 1]; congr 1; funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [su3ConjCoords]
  | 7 =>
    change qMul d (qMul d (uJMat 1 1) (deltaE13 k)) (qAdjoint (uJMat 1 1)) = _
    rw [qConj_uJMat h2 d 1 1]; congr 1; funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [su3ConjCoords]

/-- Explicit universal linear-combination coefficients `c_i(v)` expressing ANY
element `su3OfCoords v ∈ su_3(k)` as `∑_{i : Fin 8} c_i(v) • su3Conj d i`.
Valid over EVERY field `k` with `2 ≠ 0`, `3 ≠ 0`, and `d ≠ 0` (in particular every `F_p` with `p ≥ 5`). -/
def su3SpanCoeffs (d : k) (v : Fin 8 → k) : Fin 8 → k
  | 0 => (6 * v 0 + 6 * (1 - d) * v 1 - 6 * v 2 + 12 * d * v 3 - 3 * d * v 4 -
          6 * d * v 5 + 6 * d * v 6) / (6 * d)
  | 1 => (-6 * d * v 0 - 6 * d * v 1 + 3 * d * v 3 + 3 * d * v 4 + 6 * d * v 5 +
          6 * d * v 7) / (6 * d)
  | 2 => (-6 * v 0 - 6 * v 1 + 6 * v 2) / (6 * d)
  | 3 => (6 * v 2 - 6 * d * v 3 + 6 * d * v 4 + 6 * d * v 5) / (6 * d)
  | 4 => (-6 * d * v 3 - 2 * d * v 4 + 2 * d * v 5) / (6 * d)
  | 5 => (6 * v 1 - 4 * d * v 4 - 8 * d * v 5) / (6 * d)
  | 6 => (-6 * v 2) / (6 * d)
  | 7 => (-6 * v 1) / (6 * d)

/-- Coordinate-level reconstruction: `∑_{i : Fin 8} c_i(v) * su3ConjCoords d i j = v j`. -/
theorem su3SpanCoeffs_coords (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (d : k) (hd : d ≠ 0) (v : Fin 8 → k) (j : Fin 8) :
    ∑ i : Fin 8, su3SpanCoeffs d v i * su3ConjCoords d i j = v j := by
  have h4 : (4 : k) ≠ 0 := by rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h6 : (6 : k) ≠ 0 := by rw [show (6 : k) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h6d : (6 : k) * d ≠ 0 := mul_ne_zero h6 hd
  have h24d : (24 : k) * d ≠ 0 := by
    rw [show (24 : k) * d = 4 * (6 * d) by ring]
    exact mul_ne_zero h4 h6d
  apply mul_left_cancel₀ h24d
  rw [Finset.mul_sum]
  have hc1 : ∀ x : k, (24 : k) * d * (x / (6 * d)) = 4 * x := fun x => by
    field_simp [h6d]; ring
  have hc2 : ∀ x y : k, (24 : k) * d * (x / (6 * d) * y) = 4 * x * y := fun x y => by
    rw [← mul_assoc, hc1]
  have hc_half : ∀ x : k, 4 * x * (1 / 2 : k) = 2 * x := fun x => by field_simp [h2]; ring
  have hc_nhalf : ∀ x : k, 4 * x * (-(1 / 2 : k)) = -(2 * x) := fun x => by field_simp [h2]; ring
  have hc_qtr : ∀ x : k, 4 * x * (1 / 4 : k) = x := fun x => by field_simp [h4]
  have hc_qtrd : ∀ x : k, 4 * x * (1 / 4 - d : k) = x - 4 * x * d := fun x => by
    rw [mul_sub, hc_qtr]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    rw [Fin.sum_univ_eight]
    dsimp only [su3SpanCoeffs, su3ConjCoords]
    simp only [mul_zero, mul_one, add_zero, zero_add, hc1, hc2, hc_half, hc_nhalf, hc_qtr, hc_qtrd]
    ring

/-- **Universal `su_3` Spanning Theorem (`char k ≠ 2, 3`, `d ≠ 0`):**
Every element `X ∈ su_3(k)` is an explicit `k`-linear combination of the eight
`SU_3`-conjugates `g_i (δ E_{13}) g_i^{-1}`. -/
theorem su3_eight_conjugates_span (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (d : k) (hd : d ≠ 0) (v : Fin 8 → k) :
    (∑ i : Fin 8, (su3SpanCoeffs d v i) • (su3Conj d i).1,
     ∑ i : Fin 8, (su3SpanCoeffs d v i) • (su3Conj d i).2) = su3OfCoords v := by
  have hconj : ∀ i : Fin 8, su3Conj d i = su3OfCoords (su3ConjCoords d i) :=
    fun i => su3Conj_eq h2 d i
  have hc : ∀ j : Fin 8, ∑ i : Fin 8, su3SpanCoeffs d v i * su3ConjCoords d i j = v j :=
    fun j => su3SpanCoeffs_coords h2 h3 d hd v j
  ext r c
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hconj]
    fin_cases r <;> fin_cases c <;>
      simp [su3OfCoords, mul_neg, Finset.sum_neg_distrib, hc]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hconj]
    fin_cases r <;> fin_cases c <;>
      simp [su3OfCoords, mul_left_comm, ← Finset.mul_sum, hc]

end LieAlgebraSpan

section SL3LieSpanAndPerfectness

variable {R : Type*} [CommRing R]

/-- The nilpotent generator `E_{13} ∈ sl_3(R)` (`E_{13}^2 = 0`). -/
def sl3E13 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 1; 0, 0, 0; 0, 0, 0]

/-- Eight explicit matrices `g_0, ..., g_7 ∈ SL_3(R)` (six signed permutations plus two
elementary transvections `I + E_{31}` and `(I + E_{32}) P_{12}`) whose conjugates of `E_{13}`
form a zero-denominator `Z`-basis of `sl_3(R)`. -/
def sl3Gen (R : Type*) [CommRing R] : Fin 8 → Matrix (Fin 3) (Fin 3) R
  | 0 => !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  | 1 => !![0, 0, 1; 0, -1, 0; 1, 0, 0]
  | 2 => !![1, 0, 0; 0, 0, 1; 0, -1, 0]
  | 3 => !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  | 4 => !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  | 5 => !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  | 6 => !![1, 0, 0; 0, 1, 0; 1, 0, 1]
  | 7 => !![0, -1, 0; 1, 0, 0; 1, 0, 1]

/-- Explicit inverses `g_0^{-1}, ..., g_7^{-1} ∈ SL_3(R)`. -/
def sl3GenInv (R : Type*) [CommRing R] : Fin 8 → Matrix (Fin 3) (Fin 3) R
  | 0 => !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  | 1 => !![0, 0, 1; 0, -1, 0; 1, 0, 0]
  | 2 => !![1, 0, 0; 0, 0, -1; 0, 1, 0]
  | 3 => !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  | 4 => !![0, 1, 0; -1, 0, 0; 0, 0, 1]
  | 5 => !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  | 6 => !![1, 0, 0; 0, 1, 0; -1, 0, 1]
  | 7 => !![0, 1, 0; -1, 0, 0; 0, -1, 1]

/-- **Universal Zero-Denominator `sl_3(R)` Spanning Theorem (any commutative ring `R`):**
1. Each of the eight matrices `g_i` lies in `SL_3(R)` (`g_i * g_i⁻¹ = 1` and `det g_i = 1`).
2. Every trace-zero matrix `X ∈ sl_3(R)` (`X_{00} + X_{11} + X_{22} = 0`) is an explicit
   integer-coefficient linear combination of the eight conjugates `g_i E_{13} g_i⁻¹`
   (valid in EVERY characteristic with determinant `±1` over `ℤ`). -/
theorem sl3_eight_conjugates_span (X : Matrix (Fin 3) (Fin 3) R)
    (htr : X 0 0 + X 1 1 + X 2 2 = 0) :
    (∀ i : Fin 8, sl3Gen R i * sl3GenInv R i = 1 ∧ (sl3Gen R i).det = 1) ∧
    (X 0 2 + X 0 0) • (sl3Gen R 0 * sl3E13 R * sl3GenInv R 0) +
    (X 2 0 - X 0 0) • (sl3Gen R 1 * sl3E13 R * sl3GenInv R 1) +
    X 0 1 • (sl3Gen R 2 * sl3E13 R * sl3GenInv R 2) +
    X 1 0 • (sl3Gen R 3 * sl3E13 R * sl3GenInv R 3) +
    (X 1 2 + X 1 1) • (sl3Gen R 4 * sl3E13 R * sl3GenInv R 4) +
    (X 2 1 - X 1 1) • (sl3Gen R 5 * sl3E13 R * sl3GenInv R 5) +
    (-X 0 0) • (sl3Gen R 6 * sl3E13 R * sl3GenInv R 6) +
    (-X 1 1) • (sl3Gen R 7 * sl3E13 R * sl3GenInv R 7) = X := by
  constructor
  · intro i
    fin_cases i <;>
    · constructor
      · ext r c
        fin_cases r <;> fin_cases c <;>
          simp [sl3Gen, sl3GenInv, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [sl3Gen, Matrix.det_fin_three]
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [sl3Gen, sl3GenInv, sl3E13]
    linear_combination -htr

/-- **Explicit Elementary Commutator Identities for Perfectness of `SL_3(R)`:**
All six elementary transvections `I + a E_{ij}` (`i ≠ j`) are commutators of elementary
transvections in `SL_3(R)` over ANY commutative ring `R`. -/
theorem sl3_elementary_commutator_identity (a b : R) :
    let E01 (x : R) : Matrix (Fin 3) (Fin 3) R := !![1, x, 0; 0, 1, 0; 0, 0, 1]
    let E10 (x : R) : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; x, 1, 0; 0, 0, 1]
    let E02 (x : R) : Matrix (Fin 3) (Fin 3) R := !![1, 0, x; 0, 1, 0; 0, 0, 1]
    let E20 (x : R) : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 1, 0; x, 0, 1]
    let E12 (x : R) : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 1, x; 0, 0, 1]
    let E21 (x : R) : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 1, 0; 0, x, 1]
    E01 a * E12 b * E01 (-a) * E12 (-b) = E02 (a * b) ∧
    E02 a * E21 b * E02 (-a) * E21 (-b) = E01 (a * b) ∧
    E10 a * E02 b * E10 (-a) * E02 (-b) = E12 (a * b) ∧
    E12 a * E20 b * E12 (-a) * E20 (-b) = E10 (a * b) ∧
    E20 a * E01 b * E20 (-a) * E01 (-b) = E21 (a * b) ∧
    E21 a * E10 b * E21 (-a) * E10 (-b) = E20 (a * b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]

end SL3LieSpanAndPerfectness

section ProfiniteFiltration

/-- **Abstract Congruence-Filtration Density Lemma:**
If `H ≤ G` satisfies `H K_1 = G` and `(H ∩ K_m) K_{m+1} = K_m` for every `m ≥ 1`,
then `H K_m = G` for every `m ≥ 1`. -/
theorem profinite_filtration_density {G : Type*} [Group G]
    (H : Subgroup G) (K : ℕ → Subgroup G)
    (h1 : ∀ g : G, ∃ h ∈ H, h⁻¹ * g ∈ K 1)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ K m, ∃ h ∈ H, h ∈ K m ∧ h⁻¹ * x ∈ K (m + 1)) :
    ∀ m : ℕ, 1 ≤ m → ∀ g : G, ∃ h ∈ H, h⁻¹ * g ∈ K m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact h1
    | succ r =>
      intro g
      obtain ⟨h0, hh0, hx⟩ := ih (Nat.succ_pos r) g
      obtain ⟨h1', hh1', _, hrem⟩ := hstep (r + 1) (Nat.succ_pos r) (h0⁻¹ * g) hx
      refine ⟨h0 * h1', H.mul_mem hh0 hh1', ?_⟩
      simpa [mul_inv_rev, mul_assoc] using hrem

/-- If `H` is closed in the sense that any `g` approximated in every `g K_m` belongs to `H`,
then the filtration hypotheses force `H = ⊤`. -/
theorem profinite_lift_surjective {G : Type*} [Group G]
    (H : Subgroup G) (K : ℕ → Subgroup G)
    (h1 : ∀ g : G, ∃ h ∈ H, h⁻¹ * g ∈ K 1)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ K m, ∃ h ∈ H, h ∈ K m ∧ h⁻¹ * x ∈ K (m + 1))
    (hclosed : ∀ g : G, (∀ m : ℕ, 1 ≤ m → ∃ h ∈ H, h⁻¹ * g ∈ K m) → g ∈ H) :
    H = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  exact hclosed g (fun m hm => profinite_filtration_density H K h1 hstep m hm g)

end ProfiniteFiltration

end Paper16
