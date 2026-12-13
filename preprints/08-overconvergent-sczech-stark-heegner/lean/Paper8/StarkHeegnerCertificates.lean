import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Paper 08, Module 2: Pure-Kernel Arithmetic, Polynomial, Resultant, Class-Field Basis,
# and Two-Prime Order-Incompatibility Certificates for All 17 Algebraic Points

Proves inside the pure Lean 4.36.0 kernel (`0` sorry, `0` nonstandard axioms, zero `native_decide`):
1. **Universal Two-Prime Order Incompatibility (`two_prime_order_incompatibility` &
   `two_prime_coprime_orders_incompatible`):**
   if `m = ℓ₁^a₁ * o₁ = ℓ₂^a₂ * o₂`, then the prime-to-`{ℓ₁, ℓ₂}` parts of `o₁` and `o₂` must agree.
2. **Universal Mod-`q` No-Rational-Root Criteria over `ℚ`** (`quad_no_rational_root_of_mod_prime`,
   `cubic_no_rational_root_of_mod_prime`): if a prime `q ∤ lc(f)` has no root of `f` in `ℤ/qℤ`,
   then `f` has no rational root (hence is irreducible over `ℚ` for `deg f ∈ {2, 3}`).
3. **Exact `5 × 5` Sylvester Resultant Formula (`sylvester23_eq_det`):**
   proves `Matrix.det (sylvesterMat23 ...) = sylvester23 ...` identically in `ℤ`.
4. **Universal `D_8` Non-Square Norm Criterion (`d8_non_square_norm_criterion`):**
   if `d2` and `d1 * d2` are non-squares in `ℚ`, then `d2` is not a square in `ℚ[√d1]`.
5. **Exact Curve Equations, Conditional Weierstrass Implication, Discriminants,
   Resultants, Polynomial Substitutions into Monic Cubics of Discriminant `D`, and Reduced-`β₀`
   Arithmetic Certificates** for all **17** explicit algebraic points (`2` genus-field, `5` `D_12`
   cubics including the `4` collinear `E_11a1` cubics with primitive `D = 316`, and `10` `D_8`
   quartics with primitive `D = 876`). (Field isomorphisms, the geometric collinear trace-zero sum
   `P_1 + P_2 + P_3 = O`, local unramifiedness, and class-field membership deductions sit on paper.)
6. **Hardened Pure-Kernel Finite-Field Order Verifier & All 34 Unramified Simple-Root Witnesses:**
   enforces all bounded-fuel and domain preconditions internally (`ℓ ∈ witnessPrimeList`, `rx < ℓ`,
   `ry < ℓ`, `1 ≤ ord < 64`), rejects the `ord = 64` fuel-overflow counterexample
   (`false_order_64_rejected`), certifies exact modular inverses for all `11` witness primes,
   verifies all `34` finite-field order witnesses, and establishes the arithmetic incompatibility
   `¬ ∃ m a₁ a₂, m = ℓ₁^a₁ * o₁ ∧ m = ℓ₂^a₂ * o₂` for all `17 / 17` points.
   (Hensel lifting, good-reduction injectivity, the link between `ecAddMod` and the abstract
   elliptic-curve group law, and class-field unramifiedness deductions sit on paper.)
-/

namespace Paper8

/-! ## 1. Universal Two-Prime Infinite-Order Criterion -/

/-- **THEOREM (Universal Two-Prime Order Incompatibility):**
Suppose a point `P` of hypothetical finite order `m` reduces at two distinct good primes
`ℓ₁, ℓ₂` to points of orders `o₁, o₂` with `m = ℓ₁^a₁ * o₁ = ℓ₂^a₂ * o₂`.
Writing `o₁ = ℓ₁^b₁ * ℓ₂^b₂ * c₁` and `o₂ = ℓ₁^d₁ * ℓ₂^d₂ * c₂` with `c₁, c₂` coprime
to `ℓ₁ * ℓ₂`, we must have `c₁ = c₂`. -/
theorem two_prime_order_incompatibility
    {ℓ₁ ℓ₂ m a₁ a₂ o₁ o₂ b₁ b₂ d₁ d₂ c₁ c₂ : ℕ}
    (hm₁ : m = ℓ₁ ^ a₁ * o₁) (hm₂ : m = ℓ₂ ^ a₂ * o₂)
    (ho₁ : o₁ = ℓ₁ ^ b₁ * ℓ₂ ^ b₂ * c₁) (ho₂ : o₂ = ℓ₁ ^ d₁ * ℓ₂ ^ d₂ * c₂)
    (hc₁ : Nat.Coprime c₁ (ℓ₁ * ℓ₂)) (hc₂ : Nat.Coprime c₂ (ℓ₁ * ℓ₂)) :
    c₁ = c₂ := by
  have heq : ℓ₁ ^ (a₁ + b₁) * ℓ₂ ^ b₂ * c₁ = ℓ₁ ^ d₁ * ℓ₂ ^ (a₂ + d₂) * c₂ := by
    calc ℓ₁ ^ (a₁ + b₁) * ℓ₂ ^ b₂ * c₁
        = ℓ₁ ^ a₁ * (ℓ₁ ^ b₁ * ℓ₂ ^ b₂ * c₁) := by rw [pow_add]; ring
      _ = ℓ₁ ^ a₁ * o₁ := by rw [ho₁]
      _ = m := hm₁.symm
      _ = ℓ₂ ^ a₂ * o₂ := hm₂
      _ = ℓ₂ ^ a₂ * (ℓ₁ ^ d₁ * ℓ₂ ^ d₂ * c₂) := by rw [ho₂]
      _ = ℓ₁ ^ d₁ * ℓ₂ ^ (a₂ + d₂) * c₂ := by rw [pow_add]; ring
  have hcop1 : Nat.Coprime c₁ (ℓ₁ ^ d₁ * ℓ₂ ^ (a₂ + d₂)) :=
    (hc₁.coprime_mul_right_right.pow_right d₁).mul_right (hc₁.coprime_mul_left_right.pow_right (a₂ + d₂))
  have hcop2 : Nat.Coprime c₂ (ℓ₁ ^ (a₁ + b₁) * ℓ₂ ^ b₂) :=
    (hc₂.coprime_mul_right_right.pow_right (a₁ + b₁)).mul_right (hc₂.coprime_mul_left_right.pow_right b₂)
  have hdvd12 : c₁ ∣ c₂ :=
    hcop1.dvd_of_dvd_mul_left ⟨ℓ₁ ^ (a₁ + b₁) * ℓ₂ ^ b₂, by rw [← heq]; ring⟩
  have hdvd21 : c₂ ∣ c₁ :=
    hcop2.dvd_of_dvd_mul_left ⟨ℓ₁ ^ d₁ * ℓ₂ ^ (a₂ + d₂), by rw [heq]; ring⟩
  exact Nat.dvd_antisymm hdvd12 hdvd21

/-- Specialized two-prime impossibility corollary when `o₁, o₂` are already coprime to `ℓ₁ * ℓ₂`:
if `o₁ ≠ o₂`, then NO finite order `m` can satisfy `m = ℓ₁^a₁ * o₁ = ℓ₂^a₂ * o₂`. -/
theorem two_prime_coprime_orders_incompatible
    {ℓ₁ ℓ₂ o₁ o₂ : ℕ}
    (ho₁ : Nat.Coprime o₁ (ℓ₁ * ℓ₂)) (ho₂ : Nat.Coprime o₂ (ℓ₁ * ℓ₂))
    (hne : o₁ ≠ o₂) :
    ¬ ∃ (m a₁ a₂ : ℕ), m = ℓ₁ ^ a₁ * o₁ ∧ m = ℓ₂ ^ a₂ * o₂ := by
  rintro ⟨m, a₁, a₂, hm₁, hm₂⟩
  exact hne (two_prime_order_incompatibility (b₁ := 0) (b₂ := 0) (d₁ := 0) (d₂ := 0)
    hm₁ hm₂ (by simp) (by simp) ho₁ ho₂)

/-! ## 2. Universal Mod-`q` Irreducibility Criteria over `ℚ` -/

/-- **THEOREM (Quadratic Mod-`q` Irreducibility Criterion):**
If `q` is prime, `¬ (q : ℤ) ∣ a`, and `a r^2 + b r + c ≢ 0 (mod q)` for all `r ∈ Fin q`,
then `a x^2 + b x + c = 0` has no rational solution `x ∈ ℚ` (hence `f` is irreducible over `ℚ`). -/
theorem quad_no_rational_root_of_mod_prime {q : ℕ} (hq : Nat.Prime q)
    (a b c : ℤ) (ha : ¬ ((q : ℤ) ∣ a))
    (hno : ∀ r : Fin q, (a * (r.1 : ℤ) ^ 2 + b * (r.1 : ℤ) + c) % (q : ℤ) ≠ 0) :
    ∀ x : ℚ, (a : ℚ) * x ^ 2 + (b : ℚ) * x + (c : ℚ) ≠ 0 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  intro x hx
  set p : ℤ := x.num
  set s : ℕ := x.den
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hxs : x = (p : ℚ) / (s : ℚ) := (Rat.num_div_den x).symm
  have hint_q : ((a * p ^ 2 + b * p * (s : ℤ) + c * (s : ℤ) ^ 2 : ℤ) : ℚ) = 0 := by
    have hmul : ((a : ℚ) * x ^ 2 + (b : ℚ) * x + (c : ℚ)) * (s : ℚ) ^ 2 = 0 := by
      rw [hx, zero_mul]
    rw [hxs] at hmul
    push_cast
    field_simp [hs0] at hmul
    linarith
  have hint : a * p ^ 2 + b * p * (s : ℤ) + c * (s : ℤ) ^ 2 = 0 := Int.cast_eq_zero.mp hint_q
  have hzmod : ((a * p ^ 2 + b * p * (s : ℤ) + c * (s : ℤ) ^ 2 : ℤ) : ZMod q) = 0 := by
    rw [hint]; simp
  push_cast at hzmod
  have ha_ne : (a : ZMod q) ≠ 0 := by
    intro hza
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp hza)
  have hs_ne : (s : ZMod q) ≠ 0 := by
    intro hzs
    rw [hzs] at hzmod
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at hzmod
    have hp2 : (p : ZMod q) ^ 2 = 0 := (mul_eq_zero.mp hzmod).resolve_left ha_ne
    have hp0 : (p : ZMod q) = 0 := eq_zero_of_pow_eq_zero hp2
    have hqp : (q : ℤ) ∣ p := (ZMod.intCast_zmod_eq_zero_iff_dvd p q).mp hp0
    have hq_nat_p : q ∣ p.natAbs := Int.natCast_dvd.mp hqp
    have hq_nat_s : q ∣ s := (ZMod.natCast_eq_zero_iff s q).mp hzs
    have hq1 : q ∣ Nat.gcd p.natAbs s := Nat.dvd_gcd hq_nat_p hq_nat_s
    rw [x.reduced] at hq1
    exact hq.not_dvd_one hq1
  set r : ZMod q := (p : ZMod q) / (s : ZMod q)
  have hr_eq : (p : ZMod q) = r * (s : ZMod q) := (div_mul_cancel₀ _ hs_ne).symm
  have hroot : (a : ZMod q) * r ^ 2 + (b : ZMod q) * r + (c : ZMod q) = 0 := by
    have hfac : ((a : ZMod q) * r ^ 2 + (b : ZMod q) * r + (c : ZMod q)) * (s : ZMod q) ^ 2 = 0 := by
      calc ((a : ZMod q) * r ^ 2 + (b : ZMod q) * r + (c : ZMod q)) * (s : ZMod q) ^ 2
          = (a : ZMod q) * (r * (s : ZMod q)) ^ 2 +
            (b : ZMod q) * (r * (s : ZMod q)) * (s : ZMod q) +
            (c : ZMod q) * (s : ZMod q) ^ 2 := by ring
        _ = (a : ZMod q) * (p : ZMod q) ^ 2 +
            (b : ZMod q) * (p : ZMod q) * (s : ZMod q) +
            (c : ZMod q) * (s : ZMod q) ^ 2 := by rw [← hr_eq]
        _ = 0 := hzmod
    exact (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 2 hs_ne)
  have hr_fin : r.val < q := ZMod.val_lt r
  have hr_cast : ((r.val : ℤ) : ZMod q) = r := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hval0 : ((a * (r.val : ℤ) ^ 2 + b * (r.val : ℤ) + c : ℤ) : ZMod q) = 0 := by
    push_cast [hr_cast]
    exact hroot
  have hdvd : (q : ℤ) ∣ (a * (r.val : ℤ) ^ 2 + b * (r.val : ℤ) + c) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hval0
  exact hno ⟨r.val, hr_fin⟩ (Int.emod_eq_zero_of_dvd hdvd)

/-- **THEOREM (Cubic Mod-`q` Irreducibility Criterion):**
If `q` is prime, `¬ (q : ℤ) ∣ a`, and `a r^3 + b r^2 + c r + d ≢ 0 (mod q)` for all `r ∈ Fin q`,
then `a x^3 + b x^2 + c x + d = 0` has no rational solution `x ∈ ℚ` (hence `f` is irreducible over `ℚ`). -/
theorem cubic_no_rational_root_of_mod_prime {q : ℕ} (hq : Nat.Prime q)
    (a b c d : ℤ) (ha : ¬ ((q : ℤ) ∣ a))
    (hno : ∀ r : Fin q, (a * (r.1 : ℤ) ^ 3 + b * (r.1 : ℤ) ^ 2 + c * (r.1 : ℤ) + d) % (q : ℤ) ≠ 0) :
    ∀ x : ℚ, (a : ℚ) * x ^ 3 + (b : ℚ) * x ^ 2 + (c : ℚ) * x + (d : ℚ) ≠ 0 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  intro x hx
  set p : ℤ := x.num
  set s : ℕ := x.den
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hxs : x = (p : ℚ) / (s : ℚ) := (Rat.num_div_den x).symm
  have hint_q : ((a * p ^ 3 + b * p ^ 2 * (s : ℤ) + c * p * (s : ℤ) ^ 2 + d * (s : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
    have hmul : ((a : ℚ) * x ^ 3 + (b : ℚ) * x ^ 2 + (c : ℚ) * x + (d : ℚ)) * (s : ℚ) ^ 3 = 0 := by
      rw [hx, zero_mul]
    rw [hxs] at hmul
    push_cast
    field_simp [hs0] at hmul
    linarith
  have hint : a * p ^ 3 + b * p ^ 2 * (s : ℤ) + c * p * (s : ℤ) ^ 2 + d * (s : ℤ) ^ 3 = 0 :=
    Int.cast_eq_zero.mp hint_q
  have hzmod : ((a * p ^ 3 + b * p ^ 2 * (s : ℤ) + c * p * (s : ℤ) ^ 2 + d * (s : ℤ) ^ 3 : ℤ) : ZMod q) = 0 := by
    rw [hint]; simp
  push_cast at hzmod
  have ha_ne : (a : ZMod q) ≠ 0 := by
    intro hza
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp hza)
  have hs_ne : (s : ZMod q) ≠ 0 := by
    intro hzs
    rw [hzs] at hzmod
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)] at hzmod
    have hp3 : (p : ZMod q) ^ 3 = 0 := (mul_eq_zero.mp hzmod).resolve_left ha_ne
    have hp0 : (p : ZMod q) = 0 := eq_zero_of_pow_eq_zero hp3
    have hqp : (q : ℤ) ∣ p := (ZMod.intCast_zmod_eq_zero_iff_dvd p q).mp hp0
    have hq_nat_p : q ∣ p.natAbs := Int.natCast_dvd.mp hqp
    have hq_nat_s : q ∣ s := (ZMod.natCast_eq_zero_iff s q).mp hzs
    have hq1 : q ∣ Nat.gcd p.natAbs s := Nat.dvd_gcd hq_nat_p hq_nat_s
    rw [x.reduced] at hq1
    exact hq.not_dvd_one hq1
  set r : ZMod q := (p : ZMod q) / (s : ZMod q)
  have hr_eq : (p : ZMod q) = r * (s : ZMod q) := (div_mul_cancel₀ _ hs_ne).symm
  have hroot : (a : ZMod q) * r ^ 3 + (b : ZMod q) * r ^ 2 + (c : ZMod q) * r + (d : ZMod q) = 0 := by
    have hfac : ((a : ZMod q) * r ^ 3 + (b : ZMod q) * r ^ 2 + (c : ZMod q) * r + (d : ZMod q)) *
        (s : ZMod q) ^ 3 = 0 := by
      calc ((a : ZMod q) * r ^ 3 + (b : ZMod q) * r ^ 2 + (c : ZMod q) * r + (d : ZMod q)) *
              (s : ZMod q) ^ 3
          = (a : ZMod q) * (r * (s : ZMod q)) ^ 3 +
            (b : ZMod q) * (r * (s : ZMod q)) ^ 2 * (s : ZMod q) +
            (c : ZMod q) * (r * (s : ZMod q)) * (s : ZMod q) ^ 2 +
            (d : ZMod q) * (s : ZMod q) ^ 3 := by ring
        _ = (a : ZMod q) * (p : ZMod q) ^ 3 +
            (b : ZMod q) * (p : ZMod q) ^ 2 * (s : ZMod q) +
            (c : ZMod q) * (p : ZMod q) * (s : ZMod q) ^ 2 +
            (d : ZMod q) * (s : ZMod q) ^ 3 := by rw [← hr_eq]
        _ = 0 := hzmod
    exact (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 3 hs_ne)
  have hr_fin : r.val < q := ZMod.val_lt r
  have hr_cast : ((r.val : ℤ) : ZMod q) = r := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hval0 : ((a * (r.val : ℤ) ^ 3 + b * (r.val : ℤ) ^ 2 + c * (r.val : ℤ) + d : ℤ) : ZMod q) = 0 := by
    push_cast [hr_cast]
    exact hroot
  have hdvd : (q : ℤ) ∣ (a * (r.val : ℤ) ^ 3 + b * (r.val : ℤ) ^ 2 + c * (r.val : ℤ) + d) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hval0
  exact hno ⟨r.val, hr_fin⟩ (Int.emod_eq_zero_of_dvd hdvd)

/-! ## 3. Exact `5 × 5` Sylvester Resultant & Universal `D_8` Non-Square Norm Criterion -/

/-- Exact `5 × 5` Sylvester matrix of a quadratic `a x^2 + b x + c` and a cubic
`g3 x^3 + g2 x^2 + g1 x + g0` over `ℤ`. -/
def sylvesterMat23 (a b c g3 g2 g1 g0 : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![a, b, c, 0, 0;
     0, a, b, c, 0;
     0, 0, a, b, c;
     g3, g2, g1, g0, 0;
     0, g3, g2, g1, g0]

/-- Closed-form polynomial formula for `Res(a x^2 + b x + c, g3 x^3 + g2 x^2 + g1 x + g0)`. -/
def sylvester23 (a b c g3 g2 g1 g0 : ℤ) : ℤ :=
  a ^ 3 * g0 ^ 2 - a ^ 2 * b * g0 * g1 + a ^ 2 * c * g1 ^ 2 - 2 * a ^ 2 * c * g0 * g2 +
  a * b ^ 2 * g0 * g2 - a * b * c * g1 * g2 + 3 * a * b * c * g0 * g3 +
  a * c ^ 2 * g2 ^ 2 - 2 * a * c ^ 2 * g1 * g3 - b ^ 3 * g0 * g3 +
  b ^ 2 * c * g1 * g3 - b * c ^ 2 * g2 * g3 + c ^ 3 * g3 ^ 2

/-- **THEOREM (Exact `5 × 5` Sylvester Resultant Identity):**
`Matrix.det (sylvesterMat23 a b c g3 g2 g1 g0) = sylvester23 a b c g3 g2 g1 g0` identically in `ℤ`. -/
theorem sylvester23_eq_det (a b c g3 g2 g1 g0 : ℤ) :
    Matrix.det (sylvesterMat23 a b c g3 g2 g1 g0) = sylvester23 a b c g3 g2 g1 g0 := by
  unfold sylvesterMat23 sylvester23
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_five, Fin.sum_univ_four, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.submatrix_apply, Fin.succAbove]
  ring

/-- **THEOREM (Universal `D_8` Non-Square Norm Criterion):**
If `d2` and `d1 * d2` are non-squares in `ℚ`, then `d2` is not a square in `ℚ[√d1]`
(no `u, v ∈ ℚ` satisfy `u^2 + d1 * v^2 = d2` and `2 u v = 0`).
In particular, a quartic extension `K(√α)/K/ℚ` with `K = ℚ(√d1)` and `Norm_{K/ℚ}(α) = d2 * r^2`
has non-abelian dihedral Galois closure `D_8` with quadratic resolvent `ℚ(√(d1 * d2))`. -/
theorem d8_non_square_norm_criterion {d1 d2 : ℚ}
    (hd2 : ∀ u : ℚ, u ^ 2 ≠ d2)
    (hd12 : ∀ w : ℚ, w ^ 2 ≠ d1 * d2) :
    ¬ ∃ u v : ℚ, u ^ 2 + d1 * v ^ 2 = d2 ∧ 2 * u * v = 0 := by
  rintro ⟨u, v, h1, h2⟩
  have huv : u = 0 ∨ v = 0 := by
    rcases mul_eq_zero.mp h2 with h2u | hv
    · left; linarith
    · right; exact hv
  rcases huv with rfl | rfl
  · simp only [sq, zero_mul, zero_add] at h1
    have hsq : (d1 * v) ^ 2 = d1 * d2 := by
      calc (d1 * v) ^ 2 = d1 * (d1 * (v * v)) := by ring
        _ = d1 * d2 := by rw [h1]
    exact hd12 (d1 * v) hsq
  · simp only [sq, mul_zero, add_zero] at h1
    exact hd2 u (by simpa [sq] using h1)

/-! ## 4. Exact Curve Identities, Discriminants, Collinear Trace-Zero & Galois Certificates (All 17 Points) -/

/-- Completed-square Weierstrass RHS `g_14(x) = (2y + x + 1)^2 = 4x^3 + x^2 + 18x - 23` for `E_14a1`. -/
def g14 (x : ℚ) : ℚ := 4 * x ^ 3 + x ^ 2 + 18 * x - 23

/-- Completed-square Weierstrass RHS `g_11(x) = (2y + 1)^2 = 4x^3 - 4x^2 - 40x - 79` for `E_11a1`. -/
def g11 (x : ℚ) : ℚ := 4 * x ^ 3 - 4 * x ^ 2 - 40 * x - 79

/-- Exact cubic discriminant `b^2 c^2 - 4 a c^3 - 4 b^3 d - 27 a^2 d^2 + 18 a b c d`. -/
def discCubic (a b c d : ℤ) : ℤ :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- Exact quadratic discriminant `b^2 - 4 a c`. -/
def discQuad (a b c : ℤ) : ℤ := b ^ 2 - 4 * a * c

/-- **THEOREM (2 Genus-Field Rational-`x` Stark–Heegner Points on `E_14a1`, `D = 33, 465`):**
Certifies both exact curve equations `g_14(x_0) = sf * h_0^2`. -/
theorem stark_heegner_genus_points_E14a1 :
    g14 (7 / 11) = (-11 : ℚ) * (116 / 121) ^ 2 ∧
    g14 (721 / 845) = (-155 : ℚ) * (9284 / 54925) ^ 2 := by
  unfold g14
  norm_num

/-- **THEOREM (Conditional Weierstrass Equation for Linear Cubic Intersections on `E_11a1`):**
Over any field `K` of characteristic zero, if `sf * (m x + c)^2 - denom^2 * (4x^3 - 4x^2 - 40x - 79) = q0 * fx`
with `fx = 0`, `s^2 = sf`, `denom ≠ 0`, and `(2 y + 1) * denom = (m x + c) * s`, then `(x, y)` satisfies
the Weierstrass equation `y^2 + y = x^3 - x^2 - 10x - 20` of `E_11a1`. (The geometric deduction
`P_1 + P_2 + P_3 = O` in `E_11a1(NB)` from the linear intersection divisor sits on paper.) -/
theorem collinear_cubic_on_E11a1 {K : Type*} [Field K] [CharZero K]
    (x y s sf m c denom q0 fx : K)
    (hs : s ^ 2 = sf)
    (hdenom : denom ≠ 0)
    (hpoly : sf * (m * x + c) ^ 2 - denom ^ 2 * (4 * x ^ 3 - 4 * x ^ 2 - 40 * x - 79) = q0 * fx)
    (hroot : fx = 0)
    (hline : (2 * y + 1) * denom = (m * x + c) * s) :
    y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
  have h1 : (2 * y + 1) ^ 2 * denom ^ 2 = (m * x + c) ^ 2 * sf := by
    calc (2 * y + 1) ^ 2 * denom ^ 2
        = ((2 * y + 1) * denom) ^ 2 := by ring
      _ = ((m * x + c) * s) ^ 2 := by rw [hline]
      _ = (m * x + c) ^ 2 * s ^ 2 := by ring
      _ = (m * x + c) ^ 2 * sf := by rw [hs]
  have h2 : denom ^ 2 * (4 * x ^ 3 - 4 * x ^ 2 - 40 * x - 79) = sf * (m * x + c) ^ 2 := by
    rw [hroot, mul_zero] at hpoly
    linear_combination -hpoly
  have h3 : denom ^ 2 * ((2 * y + 1) ^ 2 - (4 * x ^ 3 - 4 * x ^ 2 - 40 * x - 79)) = 0 := by
    linear_combination h1 - h2
  have h4 : (2 * y + 1) ^ 2 - (4 * x ^ 3 - 4 * x ^ 2 - 40 * x - 79) = 0 :=
    (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hdenom)
  have h5 : (4 : K) * (y ^ 2 + y - (x ^ 3 - x ^ 2 - 10 * x - 20)) = 0 := by
    linear_combination h4
  have h6 : y ^ 2 + y - (x ^ 3 - x ^ 2 - 10 * x - 20) = 0 :=
    (mul_eq_zero.mp h5).resolve_left (by norm_num)
  linear_combination h6

/-- **THEOREM (All 5 `D_12` Cubic Stark–Heegner Curve Polynomial Identities):**
Certifies the exact polynomial identities `sf * H(x)^2 - denom^2 * g(x) = q(x) * f(x)` over `ℚ[x]`
for `E_14a1` (`D = 321`) and the four collinear trace-zero cubics on `E_11a1` (`D = 316, 321, 469, 568`,
using the primitive Pell-unit cubic `4 x^3 + 45 x^2 + 86 x + 2` for `D = 316`). -/
theorem stark_heegner_D12_cubic_identities (x : ℚ) :
    -- E_14a1, D = 321: f = 107 x^3 - 51 x^2 - 156 x + 101
    ((-107 : ℚ) * (8560 * x ^ 2 - 361 * x - 7205) ^ 2 - 9951 ^ 2 * g14 x =
      (-73273600 * x - 32446252) * (107 * x ^ 3 - 51 * x ^ 2 - 156 * x + 101)) ∧
    -- E_11a1, D = 316 (primitive collinear): f = 4 x^3 + 45 x^2 + 86 x + 2
    ((-1 : ℚ) * (7 * x + 9) ^ 2 - 1 ^ 2 * g11 x =
      (-1) * (4 * x ^ 3 + 45 * x ^ 2 + 86 * x + 2)) ∧
    -- E_11a1, D = 321 (collinear): f = 3 x^3 + 13 x^2 - 58 x - 47
    ((-3 : ℚ) * (7 - 8 * x) ^ 2 - 3 ^ 2 * g11 x =
      (-12) * (3 * x ^ 3 + 13 * x ^ 2 - 58 * x - 47)) ∧
    -- E_11a1, D = 469 (collinear): f = 268 x^3 - 259 x^2 - 2968 x - 2989
    ((-67 : ℚ) * (48 - 3 * x) ^ 2 - 67 ^ 2 * g11 x =
      (-67) * (268 * x ^ 3 - 259 * x ^ 2 - 2968 * x - 2989)) ∧
    -- E_11a1, D = 568 (collinear): f = 71 x^3 + 10 x^2 - 35 x + 4
    ((-71 : ℚ) * (18 * x + 75) ^ 2 - 71 ^ 2 * g11 x =
      (-284) * (71 * x ^ 3 + 10 * x ^ 2 - 35 * x + 4)) := by
  unfold g14 g11
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Exact cubic discriminants `disc(f) = sqfree(D) * m^2` for all 5 `D_12` cubics. -/
theorem stark_heegner_D12_discriminants :
    discCubic 107 (-51) (-156) 101 = 321 * 651 ^ 2 ∧
    discCubic 4 45 86 2 = 79 * 242 ^ 2 ∧
    discCubic 3 13 (-58) (-47) = 321 * 121 ^ 2 ∧
    discCubic 268 (-259) (-2968) (-2989) = 469 * 1694 ^ 2 ∧
    discCubic 71 10 (-35) 4 = 142 * 242 ^ 2 := by
  unfold discCubic
  norm_num

/-- **THEOREM (Polynomial Substitution Identities into Monic Cubics of Discriminant `D` for All 5 Cubics):**
Proves `discCubic(P_D) = D` for the four monic cubics `P_D` (`D ∈ {316, 321, 469, 568}`) and the
five exact polynomial identities `den^3 * P_D(U(x) / den) = Q(x) * f(x)` over `ℚ[x]`. (The deduction
`F_3 ≅ ℚ[t]/(P_D)`, `disc(O_{F_3}) = D`, and unramifiedness over `ℚ(√D)` sits on paper.) -/
theorem stark_heegner_D12_monogenic_field_discriminants (x : ℚ) :
    -- Exact discriminants of the 4 monic cubics P_D(t)
    discCubic 1 (-1) (-4) 2 = 316 ∧
    discCubic 1 (-1) (-4) 1 = 321 ∧
    discCubic 1 (-1) (-5) 4 = 469 ∧
    discCubic 1 (-1) (-6) (-2) = 568 ∧
    -- E_14a1, D = 321: t = (3103 x^2 + 233 x - 3071) / 651 -> t^3 - t^2 - 4t + 1 = 0
    ((3103 * x ^ 2 + 233 * x - 3071) ^ 3 - 651 * (3103 * x ^ 2 + 233 * x - 3071) ^ 2
      - 4 * 651 ^ 2 * (3103 * x ^ 2 + 233 * x - 3071) + 651 ^ 3 =
      (279229661 * x ^ 3 + 195991686 * x ^ 2 - 382390839 * x - 293271967) *
      (107 * x ^ 3 - 51 * x ^ 2 - 156 * x + 101)) ∧
    -- E_11a1, D = 316: t = (-28 x^2 - 279 x - 226) / 121 -> t^3 - t^2 - 4t + 2 = 0
    ((-28 * x ^ 2 - 279 * x - 226) ^ 3 - 121 * (-28 * x ^ 2 - 279 * x - 226) ^ 2
      - 4 * 121 ^ 2 * (-28 * x ^ 2 - 279 * x - 226) + 2 * 121 ^ 3 =
      (-5488 * x ^ 3 - 102312 * x ^ 2 - 522263 * x - 472393) *
      (4 * x ^ 3 + 45 * x ^ 2 + 86 * x + 2)) ∧
    -- E_11a1, D = 321: t = (3 x^2 + 61 x + 71) / 121 -> t^3 - t^2 - 4t + 1 = 0
    ((3 * x ^ 2 + 61 * x + 71) ^ 3 - 121 * (3 * x ^ 2 + 61 * x + 71) ^ 2
      - 4 * 121 ^ 2 * (3 * x ^ 2 + 61 * x + 71) + 121 ^ 3 =
      (9 * x ^ 3 + 510 * x ^ 2 + 9403 * x + 56139) *
      (3 * x ^ 3 + 13 * x ^ 2 - 58 * x - 47)) ∧
    -- E_11a1, D = 469: t = (57084 x^2 - 147091 x - 391279) / 1694 -> t^3 - t^2 - 5t + 4 = 0
    ((57084 * x ^ 2 - 147091 * x - 391279) ^ 3 - 1694 * (57084 * x ^ 2 - 147091 * x - 391279) ^ 2
      - 5 * 1694 ^ 2 * (57084 * x ^ 2 - 147091 * x - 391279) + 4 * 1694 ^ 3 =
      (694078190928 * x ^ 3 - 4694621154552 * x ^ 2 + 2681788639509 * x + 20126544088133) *
      (268 * x ^ 3 - 259 * x ^ 2 - 2968 * x - 2989)) ∧
    -- E_11a1, D = 568: t = (568 x^2 + 577 x - 123) / 121 -> t^3 - t^2 - 6t - 2 = 0
    ((568 * x ^ 2 + 577 * x - 123) ^ 3 - 121 * (568 * x ^ 2 + 577 * x - 123) ^ 2
      - 6 * 121 ^ 2 * (568 * x ^ 2 + 577 * x - 123) - 2 * 121 ^ 3 =
      (2580992 * x ^ 3 + 7502144 * x ^ 2 + 5979416 * x + 892615) *
      (71 * x ^ 3 + 10 * x ^ 2 - 35 * x + 4)) := by
  unfold discCubic
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          by ring, by ring, by ring, by ring, by ring⟩

/-- **THEOREM (Irreducibility over `ℚ` of All 5 `D_12` Cubics):**
None of the 5 cubics has a rational root (certified at `q ∈ {2, 3}`), hence all 5 are irreducible
over `ℚ` with splitting-field Galois group `S_3` over `ℚ` (and `D_12 ≅ S_3 × C_2` over `ℚ` after
adjoining the independent imaginary quadratic `ℚ(√d*)`, with Galois group `S_3` over `ℚ(√d*)`). -/
theorem stark_heegner_D12_all_irreducible :
    (∀ x : ℚ, 107 * x ^ 3 + (-51) * x ^ 2 + (-156) * x + 101 ≠ 0) ∧
    (∀ x : ℚ, 4 * x ^ 3 + 45 * x ^ 2 + 86 * x + 2 ≠ 0) ∧
    (∀ x : ℚ, 3 * x ^ 3 + 13 * x ^ 2 + (-58) * x + (-47) ≠ 0) ∧
    (∀ x : ℚ, 268 * x ^ 3 + (-259) * x ^ 2 + (-2968) * x + (-2989) ≠ 0) ∧
    (∀ x : ℚ, 71 * x ^ 3 + 10 * x ^ 2 + (-35) * x + 4 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using cubic_no_rational_root_of_mod_prime (by decide : Nat.Prime 2) 107 (-51) (-156) 101 (by decide) (by decide)
  · simpa using cubic_no_rational_root_of_mod_prime (by decide : Nat.Prime 3) 4 45 86 2 (by decide) (by decide)
  · simpa using cubic_no_rational_root_of_mod_prime (by decide : Nat.Prime 2) 3 13 (-58) (-47) (by decide) (by decide)
  · simpa using cubic_no_rational_root_of_mod_prime (by decide : Nat.Prime 3) 268 (-259) (-2968) (-2989) (by decide) (by decide)
  · simpa using cubic_no_rational_root_of_mod_prime (by decide : Nat.Prime 3) 71 10 (-35) 4 (by decide) (by decide)

/-- **THEOREM (All 10 Non-Abelian `D_8` Quartic Stark–Heegner Discriminant & Resultant Laws):**
For every one of the 10 `D_8` quartic points (3 on `E_14a1`, 7 on `E_11a1`, including the shared
discriminant `D = 545 = 5 · 109` splitting orthogonally into `ℚ(√109)` on `E_14a1` and `ℚ(√5)` on
`E_11a1`), certifies:
(i) `discQuad(f) = disc_sf * m_1^2`,
(ii) `v^2 * Res(f, g) = lc(f)^3 * norm_sf * u^2`, and
(iii) `disc_sf * norm_sf = sqfree(D)`. -/
theorem stark_heegner_D8_discriminants_and_resultants :
    -- E_14a1, D = 377 = 29 * 13: f = 13 x^2 + 55 x + 13
    (discQuad 13 55 13 = 29 * 9 ^ 2 ∧
     169 ^ 2 * sylvester23 13 55 13 4 1 18 (-23) = 13 ^ 3 * 13 * 4473 ^ 2 ∧
     29 * 13 = 377) ∧
    -- E_14a1, D = 545 = 109 * 5: f = 45 x^2 - 73 x + 29
    (discQuad 45 (-73) 29 = 109 * 1 ^ 2 ∧
     675 ^ 2 * sylvester23 45 (-73) 29 4 1 18 (-23) = 45 ^ 3 * 5 * 1337 ^ 2 ∧
     109 * 5 = 545) ∧
    -- E_14a1, D = 745 = 149 * 5: f = 20480 x^2 + 832 x - 7151
    (discQuad 20480 832 (-7151) = 149 * 1984 ^ 2 ∧
     1638400 ^ 2 * sylvester23 20480 832 (-7151) 4 1 18 (-23) = 20480 ^ 3 * 5 * 14701617 ^ 2 ∧
     149 * 5 = 745) ∧
    -- E_11a1, D = 205 = 5 * 41: f = 41 x^2 + 170 x - 995
    (discQuad 41 170 (-995) = 5 * 196 ^ 2 ∧
     1681 ^ 2 * sylvester23 41 170 (-995) 4 (-4) (-40) (-79) = 41 ^ 3 * 41 * 112651 ^ 2 ∧
     5 * 41 = 205) ∧
    -- E_11a1, D = 305 = 5 * 61: f = 61 x^2 - 267 x + 151
    (discQuad 61 (-267) 151 = 5 * 83 ^ 2 ∧
     3721 ^ 2 * sylvester23 61 (-267) 151 4 (-4) (-40) (-79) = 61 ^ 3 * 61 * 43439 ^ 2 ∧
     5 * 61 = 305) ∧
    -- E_11a1, D = 545 = 5 * 109: f = 109 x^2 + 581 x + 431
    (discQuad 109 581 431 = 5 * 173 ^ 2 ∧
     11881 ^ 2 * sylvester23 109 581 431 4 (-4) (-40) (-79) = 109 ^ 3 * 109 * 145321 ^ 2 ∧
     5 * 109 = 545) ∧
    -- E_11a1, D = 776 = 4 * (97 * 2): f = 8 x^2 + 7 x - 147
    (discQuad 8 7 (-147) = 97 * 7 ^ 2 ∧
     16 ^ 2 * sylvester23 8 7 (-147) 4 (-4) (-40) (-79) = 8 ^ 3 * 2 * 1793 ^ 2 ∧
     97 * 2 = 194) ∧
    -- E_11a1, D = 777 = 37 * 21: f = 3 x^2 + 5 x - 1
    (discQuad 3 5 (-1) = 37 * 1 ^ 2 ∧
     9 ^ 2 * sylvester23 3 5 (-1) 4 (-4) (-40) (-79) = 3 ^ 3 * 21 * 121 ^ 2 ∧
     37 * 21 = 777) ∧
    -- E_11a1, D = 876 = 4 * (3 * 73) (primitive): f = x^2 + 2 x - 2
    (discQuad 1 2 (-2) = 3 * 2 ^ 2 ∧
     1 ^ 2 * sylvester23 1 2 (-2) 4 (-4) (-40) (-79) = 1 ^ 3 * 73 * 11 ^ 2 ∧
     3 * 73 = 219) ∧
    -- E_11a1, D = 897 = 69 * 13: f = x^2 + 7 x - 5
    (discQuad 1 7 (-5) = 69 * 1 ^ 2 ∧
     1 ^ 2 * sylvester23 1 7 (-5) 4 (-4) (-40) (-79) = 1 ^ 3 * 13 * 121 ^ 2 ∧
     69 * 13 = 897) := by
  unfold discQuad sylvester23
  norm_num

/-- **THEOREM (Supporting Polynomial, Norm, and Congruence Certificates for All 10 `D_8` Quartics):**
Proves: (1) all 10 exact `ℚ[x]` polynomial identities `c_i * b_i(x) * g(x) - g_i(x)^2 = q_i(x) * f_i(x)`
(where substituting `x = (-b + m_1 √d_1)/(2a)` converts `c_i * b_i(x)` into `s_i^2 * β₀` with rational
multipliers `s_i ∈ {3, 3, 7936, 28, 83, 173, 7, 1, 1, 1}`); (2) all 10 exact norm equations
`u^2 - d_1 v^2 = s_d^2 d_2`; (3) the integer mod-4 divisibilities for the 9 odd-`d_2` cases, and
for `D = 776` (`d_1 = 97`) the exact arithmetic identity `15^2 - 97 = 128` (`= 2^7`, yielding
`√97 ≡ ±15 mod 64` by Hensel lifting on paper) together with `(-69 - 7·15)/2 ≡ 9 (mod 32)` and
`(-69 + 7·15)/2 ≡ 18 (mod 32)`. (Local 2-adic square-class and unramifiedness deductions sit on paper.) -/
theorem stark_heegner_D8_unramified_beta0_certificates (x : ℚ) :
    -- 1. All 10 exact Q[x] square-equivalence identities β₀(x) g(x) - γ(x)^2 = q(x) f(x)
    ((-13 * x - 68) * g14 x - (-31 * x - 50) ^ 2 = (-4 * x ^ 2 - 5 * x - 72) * (13 * x ^ 2 + 55 * x + 13)) ∧
    (9 * (180 * x - 167) * g14 x - (233 - 253 * x) ^ 2 = (144 * x ^ 2 + 136 * x - 680) * (45 * x ^ 2 - 73 * x + 29)) ∧
    (2031616 * (-320 * x - 208) * g14 x - (106176 * x + 35553) ^ 2 =
      (-126976 * x ^ 2 - 109120 * x - 1182385) * (20480 * x ^ 2 + 832 * x - 7151)) ∧
    (4 * (-41 * x - 1359) * g11 x - (1373 - 169 * x) ^ 2 = (-16 * x ^ 2 - 448 * x + 1463) * (41 * x ^ 2 + 170 * x - 995)) ∧
    (83 * (183 * x - 1106) * g11 x - (3227 - 421 * x) ^ 2 = (996 * x ^ 2 - 2656 * x - 20937) * (61 * x ^ 2 - 267 * x + 151)) ∧
    (173 * (-109 * x - 2107) * g11 x - (-3881 * x - 7600) ^ 2 = (-692 * x ^ 2 - 8996 * x - 67201) * (109 * x ^ 2 + 581 * x + 431)) ∧
    (49 * (8 * x - 31) * g11 x - (532 - 135 * x) ^ 2 = (196 * x ^ 2 - 1127 * x + 1109) * (8 * x ^ 2 + 7 * x - 147)) ∧
    ((-12 * x - 23) * g11 x - (20 * x + 43) ^ 2 = (-16 * x ^ 2 + 12 * x + 32) * (3 * x ^ 2 + 5 * x - 1)) ∧
    ((-4 * x - 15) * g11 x - (18 * x + 31) ^ 2 = (-16 * x ^ 2 - 12 * x - 112) * (x ^ 2 + 2 * x - 2)) ∧
    ((-4 * x - 31) * g11 x - (4 * x + 57) ^ 2 = (-16 * x ^ 2 + 4 * x + 160) * (x ^ 2 + 7 * x - 5)) ∧
    -- 2. All 10 exact norms Norm(β₀) = d2 and 2-adic unramifiedness congruences
    (((-9 : ℤ) ^ 2 - 29 * (-1) ^ 2 = 4 * 13) ∧ ((-42 : ℤ) ^ 2 - 109 * 4 ^ 2 = 4 * 5) ∧
     ((-13 : ℤ) ^ 2 - 149 * (-1) ^ 2 = 4 * 5) ∧ ((-13 : ℤ) ^ 2 - 5 * (-1) ^ 2 = 4 * 41) ∧
     ((-17 : ℤ) ^ 2 - 5 * 3 ^ 2 = 4 * 61) ∧ ((-21 : ℤ) ^ 2 - 5 * (-1) ^ 2 = 4 * 109) ∧
     ((-69 : ℤ) ^ 2 - 97 * 7 ^ 2 = 4 * 2) ∧ ((-26 : ℤ) ^ 2 - 37 * (-4) ^ 2 = 4 * 21) ∧
     ((-11 : ℤ) ^ 2 - 3 * (-4) ^ 2 = 73) ∧ ((-34 : ℤ) ^ 2 - 69 * (-4) ^ 2 = 4 * 13)) ∧
    -- 3. Explicit mod-4 square congruences (all 9 odd-d2 cases) and mod-32 dyadic check (D = 776)
    -- For d1 ≡ 1 (mod 4), ω = (1+√d1)/2 satisfies (1+ω)^2 = (1 + (d1-1)/4) + 3ω, so
    -- β₀ = (u-v)/2 + v ω ≡ (1+ω)^2 (mod 4 O_{K_x}) iff 4 ∣ ((u-v)/2 - 1 - (d1-1)/4) and 4 ∣ (v - 3).
    -- And β₀ ≡ 1^2 (mod 4 O_{K_x}) iff 4 ∣ ((u-v)/2 - 1) and 4 ∣ v.
    (((-4 - 1 - 7 : ℤ) % 4 = 0 ∧ (-1 - 3 : ℤ) % 4 = 0) ∧   -- D=377: (-9 - √29)/2 = -4 - ω ≡ (1+ω)^2
     ((-23 - 1 : ℤ) % 4 = 0 ∧ (4 : ℤ) % 4 = 0) ∧            -- D=545(14): (-42 + 4√109)/2 = -23 + 4ω ≡ 1^2
     ((-6 - 1 - 37 : ℤ) % 4 = 0 ∧ (-1 - 3 : ℤ) % 4 = 0) ∧   -- D=745: (-13 - √149)/2 = -6 - ω ≡ (1+ω)^2
     ((-6 - 1 - 1 : ℤ) % 4 = 0 ∧ (-1 - 3 : ℤ) % 4 = 0) ∧    -- D=205: (-13 - √5)/2 = -6 - ω ≡ (1+ω)^2
     ((-10 - 1 - 1 : ℤ) % 4 = 0 ∧ (3 - 3 : ℤ) % 4 = 0) ∧    -- D=305: (-17 + 3√5)/2 = -10 + 3ω ≡ (1+ω)^2
     ((-10 - 1 - 1 : ℤ) % 4 = 0 ∧ (-1 - 3 : ℤ) % 4 = 0) ∧   -- D=545(11): (-21 - √5)/2 = -10 - ω ≡ (1+ω)^2
     ((-11 - 1 : ℤ) % 4 = 0 ∧ (-4 : ℤ) % 4 = 0) ∧           -- D=777: (-26 - 4√37)/2 = -11 - 4ω ≡ 1^2
     ((-11 - 1 : ℤ) % 4 = 0 ∧ (-4 : ℤ) % 4 = 0) ∧           -- D=876: -11 - 4√3 ≡ 1^2
     ((-15 - 1 : ℤ) % 4 = 0 ∧ (-4 : ℤ) % 4 = 0) ∧           -- D=897: (-34 - 4√69)/2 = -15 - 4ω ≡ 1^2
     -- D=776 (d1=97, 15^2 - 97 = 128 = 2^7 => √97 ≡ ±15 mod 64): β₀ = (-69 + 7√97)/2
     ((15 * 15 - 97 : ℤ) = 128 ∧
      ((-69 + 7 * (-15)) / 2 - 9 : ℤ) % 32 = 0 ∧
      ((-69 + 7 * 15) / 2 - 18 : ℤ) % 32 = 0)) := by
  unfold g14 g11
  refine ⟨by ring, by ring, by ring, by ring, by ring,
          by ring, by ring, by ring, by ring, by ring,
          by norm_num, by norm_num⟩

/-- **THEOREM (Irreducibility over `ℚ` of All 10 `D_8` Quadratics):**
Every one of the 10 `D_8` quadratics has no rational root (certified at `q ∈ {2, 3, 5}`). -/
theorem stark_heegner_D8_all_irreducible :
    (∀ x : ℚ, 13 * x ^ 2 + 55 * x + 13 ≠ 0) ∧
    (∀ x : ℚ, 45 * x ^ 2 + (-73) * x + 29 ≠ 0) ∧
    (∀ x : ℚ, 20480 * x ^ 2 + 832 * x + (-7151) ≠ 0) ∧
    (∀ x : ℚ, 41 * x ^ 2 + 170 * x + (-995) ≠ 0) ∧
    (∀ x : ℚ, 61 * x ^ 2 + (-267) * x + 151 ≠ 0) ∧
    (∀ x : ℚ, 109 * x ^ 2 + 581 * x + 431 ≠ 0) ∧
    (∀ x : ℚ, 8 * x ^ 2 + 7 * x + (-147) ≠ 0) ∧
    (∀ x : ℚ, 3 * x ^ 2 + 5 * x + (-1) ≠ 0) ∧
    (∀ x : ℚ, 1 * x ^ 2 + 2 * x + (-2) ≠ 0) ∧
    (∀ x : ℚ, 1 * x ^ 2 + 7 * x + (-5) ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using quad_no_rational_root_of_mod_prime (by decide : Nat.Prime 2) 13 55 13 (by decide) (by decide)
  · simpa using quad_no_rational_root_of_mod_prime (by decide : Nat.Prime 2) 45 (-73) 29 (by decide) (by decide)
  · simpa using quad_no_rational_root_of_mod_prime (by decide : Nat.Prime 3) 20480 832 (-7151) (by decide) (by decide)
  · simpa using quad_no_rational_root_of_mod_prime (by decide : Nat.Prime 3) 41 170 (-995) (by decide) (by decide)
  · simpa using quad_no_rational_root_of_mod_prime (by decide : Nat.Prime 2) 61 (-267) 151 (by decide) (by decide)
  · simpa using quad_no_rational_root_of_mod_prime (by decide : Nat.Prime 2) 109 581 431 (by decide) (by decide)
  · simpa using quad_no_rational_root_of_mod_prime (by decide : Nat.Prime 5) 8 7 (-147) (by decide) (by decide)
  · simpa using quad_no_rational_root_of_mod_prime (by decide : Nat.Prime 2) 3 5 (-1) (by decide) (by decide)
  · simpa using quad_no_rational_root_of_mod_prime (by decide : Nat.Prime 5) 1 2 (-2) (by decide) (by decide)
  · simpa using quad_no_rational_root_of_mod_prime (by decide : Nat.Prime 2) 1 7 (-5) (by decide) (by decide)

/-! ## 5. Pure-Kernel Finite-Field Weierstrass Addition & All 17 Infinite-Order Certificates -/

/-- General Weierstrass model `y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6` over `ℤ`. -/
structure WeierZ where
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a6 : ℤ
  deriving DecidableEq, Repr

/-- Exact minimal Weierstrass models of `E_14a1` (`Δ = -2^6 · 7^3`) and `E_11a1` (`Δ = -11^5`). -/
def E14a1 : WeierZ := ⟨1, 0, 1, 4, -6⟩
def E11a1 : WeierZ := ⟨0, -1, 1, -10, -20⟩

/-- Exact modular reduction to `[0, p - 1]` as an integer. -/
def modPos (a : ℤ) (p : ℕ) : ℕ := ((a % (p : ℤ) + (p : ℤ)) % (p : ℤ)).toNat

/-- Binary modular exponentiation `a^e mod p` with 6-bit fuel (exact for all `e < 64`). -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | fuel + 1, a, e, p =>
    if e == 0 then 1 % p
    else
      let half := powModFuel fuel ((a * a) % p) (e / 2) p
      if e % 2 == 1 then ((a % p) * half) % p else half

/-- Modular inverse `a^(p - 2) mod p` (exact for prime `p < 64` and `a % p ≠ 0`). -/
def modInvPrime (a p : ℕ) : ℕ := powModFuel 6 (a % p) (p - 2) p

/-- Pure-kernel Weierstrass chord-and-tangent addition on `E(𝔽_p)` (`none` = point at infinity `O`). -/
def ecAddMod (E : WeierZ) (p : ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, Q => Q
  | P, none => P
  | some (x1, y1), some (x2, y2) =>
    let x1z : ℤ := x1; let y1z : ℤ := y1
    let x2z : ℤ := x2; let y2z : ℤ := y2
    if x1 == x2 then
      if (y1z + y2z + E.a1 * x1z + E.a3) % (p : ℤ) == 0 then
        none
      else
        let num := modPos (3 * x1z ^ 2 + 2 * E.a2 * x1z + E.a4 - E.a1 * y1z) p
        let den := modPos (2 * y1z + E.a1 * x1z + E.a3) p
        let lam : ℤ := (num * modInvPrime den p) % p
        let x3z : ℤ := modPos (lam ^ 2 + E.a1 * lam - E.a2 - x1z - x2z) p
        let y3z : ℤ := modPos (-(lam * (x3z - x1z) + y1z + E.a1 * x3z + E.a3)) p
        some (x3z.toNat, y3z.toNat)
    else
      let num := modPos (y2z - y1z) p
      let den := modPos (x2z - x1z) p
      let lam : ℤ := (num * modInvPrime den p) % p
      let x3z : ℤ := modPos (lam ^ 2 + E.a1 * lam - E.a2 - x1z - x2z) p
      let y3z : ℤ := modPos (-(lam * (x3z - x1z) + y1z + E.a1 * x3z + E.a3)) p
      some (x3z.toNat, y3z.toNat)

/-- Binary double-and-add scalar multiplication `[k] P` in `E(𝔽_p)` (exact for `k < 64`). -/
def ecMulFuel (E : WeierZ) (p : ℕ) : ℕ → ℕ → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, k, P =>
    if k == 0 then none
    else
      let dbl := ecMulFuel E p fuel (k / 2) (ecAddMod E p P P)
      if k % 2 == 1 then ecAddMod E p P dbl else dbl

def ecMulMod (E : WeierZ) (p k : ℕ) (P : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  ecMulFuel E p 6 k P

/-- Check `P = (rx, ry)` lies on `E(𝔽_p)` and is a non-2-torsion (unramified `y`) point (`2y + a1 x + a3 ≢ 0`). -/
def ecOnCurveUnramY (E : WeierZ) (p rx ry : ℕ) : Bool :=
  let x : ℤ := rx; let y : ℤ := ry
  let lhs := (y ^ 2 + E.a1 * x * y + E.a3 * y) % (p : ℤ)
  let rhs := (x ^ 3 + E.a2 * x ^ 2 + E.a4 * x + E.a6) % (p : ℤ)
  let dy := (2 * y + E.a1 * x + E.a3) % (p : ℤ)
  ((lhs - rhs) % (p : ℤ) == 0) && (dy != 0)

/-- Evaluate integer polynomial `f` (descending coefficients) and its formal derivative `f'` at `rx mod p`. -/
def evalPolyMod (f : List ℤ) (rx : ℕ) (p : ℕ) : ℤ :=
  f.foldl (fun acc c => (acc * (rx : ℤ) + c) % (p : ℤ)) 0

def evalDerivMod (f : List ℤ) (rx : ℕ) (p : ℕ) : ℤ :=
  let deg := f.length - 1
  let pairs := f.zipIdx.take deg
  pairs.foldl (fun acc (c, i) => (acc * (rx : ℤ) + ((deg - i : ℕ) : ℤ) * c) % (p : ℤ)) 0

/-- Certified good-reduction witness primes `< 64` (all proved prime and having exact `modInvPrime`). -/
def witnessPrimeList : List ℕ := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59]

/-- Complete single-prime unramified Hensel-lift + exact order certificate for `(f, E)` at prime `ℓ`,
enforcing all bounded-fuel (`ℓ, ord < 64`) and canonical-coordinate preconditions internally:
1. `ℓ ∈ witnessPrimeList` (certified prime, `ℓ ∈ [13, 59] < 64`, good reduction for `E_14a1`/`E_11a1`,
   and `modInvPrime · ℓ` certified exact for all nonzero residues mod `ℓ`);
2. `rx < ℓ` and `ry < ℓ` (canonical coordinates in `[0, ℓ - 1]`);
3. `lc(f) ≢ 0 (mod ℓ)`, `f(rx) ≡ 0 (mod ℓ)`, `f'(rx) ≢ 0 (mod ℓ)` (simple root mod `ℓ`);
4. `(rx, ry) ∈ E(𝔽_ℓ)` with `2 ry + a1 rx + a3 ≢ 0 (mod ℓ)` (unramified `y`-derivative);
5. `1 ≤ ord < 64` (strictly within the exact 6-bit fuel domain of `ecMulFuel 6`),
   `[ord] (rx, ry) = O`, and `[d] (rx, ry) ≠ O` for every proper divisor `1 ≤ d < ord` of `ord`. -/
def singlePrimeWitnessOK (E : WeierZ) (f : List ℤ) (ℓ rx ry ord : ℕ) : Bool :=
  let lc := f.headD 0
  witnessPrimeList.contains ℓ &&
  (rx < ℓ) && (ry < ℓ) &&
  (lc % (ℓ : ℤ) != 0) &&
  (evalPolyMod f rx ℓ == 0) &&
  (evalDerivMod f rx ℓ != 0) &&
  ecOnCurveUnramY E ℓ rx ry &&
  (1 ≤ ord) && (ord < 64) &&
  (ecMulMod E ℓ ord (some (rx, ry)) == none) &&
  ((List.range ord).all fun d =>
    if d == 0 || ord % d != 0 then true
    else (ecMulMod E ℓ d (some (rx, ry)) != none))

/-- Regression certificate: bounded-fuel overflow `ord = 64` is rejected by `singlePrimeWitnessOK`. -/
theorem false_order_64_rejected :
    singlePrimeWitnessOK E14a1 [11, -7] 37 4 0 64 = false := by
  decide

/-- Complete two-prime order-incompatibility witness record for an algebraic point. -/
structure InfiniteOrderWitness where
  E : WeierZ
  D : ℕ
  f : List ℤ
  ℓ₁ : ℕ
  rx₁ : ℕ
  ry₁ : ℕ
  o₁ : ℕ
  ℓ₂ : ℕ
  rx₂ : ℕ
  ry₂ : ℕ
  o₂ : ℕ

/-- The complete catalog of all **17** certified algebraic points (6 on `E_14a1`, 11 on `E_11a1`,
using the exact fundamental-Pell primitive polynomials for `D = 316` and `D = 876`) together with
their exact unramified simple-root two-prime reduction witnesses. -/
def all17Witnesses : List InfiniteOrderWitness := [
  -- E_14a1 (p = 7, 6 points: 2 genus, 1 D_12 cubic, 3 D_8 quartics)
  ⟨E14a1, 33,  [11, -7],                 23, 9,  0,  6,  37, 4,  0,  3⟩,
  ⟨E14a1, 321, [107, -51, -156, 101],    23, 10, 20, 12, 41, 34, 4,  18⟩,
  ⟨E14a1, 377, [13, 55, 13],             23, 7,  13, 12, 59, 20, 55, 33⟩,
  ⟨E14a1, 465, [845, -721],              17, 2,  2,  3,  23, 14, 6,  4⟩,
  ⟨E14a1, 545, [45, -73, 29],            29, 0,  18, 18, 31, 8,  27, 3⟩,
  ⟨E14a1, 745, [20480, 832, -7151],      17, 9,  6,  6,  19, 7,  16, 3⟩,
  -- E_11a1 (p = 11, 11 points: 4 collinear D_12 cubics, 7 D_8 quartics)
  ⟨E11a1, 205, [41, 170, -995],          29, 7,  5,  15, 59, 30, 7,  55⟩,
  ⟨E11a1, 305, [61, -267, 151],          19, 8,  2,  10, 29, 18, 5,  3⟩,
  ⟨E11a1, 316, [4, 45, 86, 2],           17, 5,  11, 5,  29, 9,  17, 10⟩,
  ⟨E11a1, 321, [3, 13, -58, -47],        31, 20, 1,  5,  43, 20, 30, 25⟩,
  ⟨E11a1, 469, [268, -259, -2968, -2989], 17, 4, 9,  20, 19, 5,  13, 5⟩,
  ⟨E11a1, 545, [109, 581, 431],          19, 5,  13, 5,  59, 57, 40, 55⟩,
  ⟨E11a1, 568, [71, 10, -35, 4],         29, 9,  17, 10, 37, 5,  5,  5⟩,
  ⟨E11a1, 776, [8, 7, -147],             31, 14, 18, 5,  43, 28, 7,  25⟩,
  ⟨E11a1, 777, [3, 5, -1],               41, 3,  29, 10, 47, 28, 0,  4⟩,
  ⟨E11a1, 876, [1, 2, -2],               13, 3,  8,  5,  37, 14, 4,  35⟩,
  ⟨E11a1, 897, [1, 7, -5],               17, 13, 10, 4,  31, 17, 18, 5⟩
]

/-- Every witness prime occurring in `witnessPrimeList` is genuinely prime (`{13,17,19,23,29,31,37,41,43,47,59}`),
and `modInvPrime` computes the exact multiplicative inverse for EVERY nonzero residue mod `p`. -/
theorem all_witness_primes_prime :
    Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 23 ∧
    Nat.Prime 29 ∧ Nat.Prime 31 ∧ Nat.Prime 37 ∧ Nat.Prime 41 ∧
    Nat.Prime 43 ∧ Nat.Prime 47 ∧ Nat.Prime 59 := by
  decide

theorem all_witness_primes_modInv_exact :
    witnessPrimeList.all (fun p =>
      (List.range (p - 1)).all fun k =>
        let a := k + 1
        (a * modInvPrime a p) % p == 1) = true ∧
    all17Witnesses.all (fun w =>
      witnessPrimeList.contains w.ℓ₁ && witnessPrimeList.contains w.ℓ₂) = true := by
  decide

/-- **THEOREM (All 34 Unramified Simple-Root Finite-Field Reductions Certified):**
For every one of the 17 Stark–Heegner points in `all17Witnesses`, both witness primes `ℓ₁ ≠ ℓ₂`
pass the full unramified simple-root Hensel-lift and exact finite-field order certificate, and
their exact orders `o₁ ≠ o₂` are both coprime to `ℓ₁ * ℓ₂`. -/
theorem all_17_stark_heegner_two_prime_witnesses_valid :
    all17Witnesses.length = 17 ∧
    all17Witnesses.all (fun w =>
      (w.ℓ₁ != w.ℓ₂) &&
      singlePrimeWitnessOK w.E w.f w.ℓ₁ w.rx₁ w.ry₁ w.o₁ &&
      singlePrimeWitnessOK w.E w.f w.ℓ₂ w.rx₂ w.ry₂ w.o₂ &&
      (Nat.gcd w.o₁ (w.ℓ₁ * w.ℓ₂) == 1) &&
      (Nat.gcd w.o₂ (w.ℓ₁ * w.ℓ₂) == 1) &&
      (w.o₁ != w.o₂)) = true := by
  decide

/-- **THEOREM (Universal Infinite-Order Impossibility Across All 17 Stark–Heegner Points):**
Combining `all_17_stark_heegner_two_prime_witnesses_valid` with `two_prime_coprime_orders_incompatible`,
NO witness `w ∈ all17Witnesses` admits any common finite torsion order `m = ℓ₁^a₁ * o₁ = ℓ₂^a₂ * o₂`. -/
theorem all_17_stark_heegner_no_finite_order :
    ∀ w ∈ all17Witnesses,
      ¬ ∃ (m a₁ a₂ : ℕ), m = w.ℓ₁ ^ a₁ * w.o₁ ∧ m = w.ℓ₂ ^ a₂ * w.o₂ := by
  have hall := all_17_stark_heegner_two_prime_witnesses_valid.2
  rw [List.all_eq_true] at hall
  intro w hw
  have hcheck := hall w hw
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hg1⟩, hg2⟩, hne⟩
  exact two_prime_coprime_orders_incompatible hg1 hg2 hne

end Paper8
