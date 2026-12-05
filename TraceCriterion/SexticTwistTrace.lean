import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-! Elliptic traces of the curves `y² = x³ + d` over a prime field. -/

namespace TraceCriterion.SexticTwist

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- The projective point count, with one point at infinity. -/
noncomputable def points (d : ZMod p) : ℤ :=
  1 + ∑ x : ZMod p, (({y : ZMod p | y ^ 2 = x ^ 3 + d}.toFinset.card : ℕ) : ℤ)

/-- The integer Frobenius trace of the short model when `d ≠ 0` and `p > 3`. -/
noncomputable def trace (d : ZMod p) : ℤ := p + 1 - points d

/-- Fiberwise quadratic-character expression for the trace. -/
theorem trace_eq_char_sum (hp : 7 < p) (d : ZMod p) :
    trace d = -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + d) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  simp only [trace, points, quadraticChar_card_sqrts hchar, sum_add_distrib, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, mul_one]
  ring

/-- In a prime field of order `2 mod 3`, cubing permutes the field including zero. -/
theorem cube_bijective (hi : p % 3 = 2) : Function.Bijective (fun x : ZMod p => x ^ 3) := by
  have hcop : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card, Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  apply Finite.surjective_iff_bijective.mp
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨u, hu⟩ := hcop.pow_left_bijective.surjective (Units.mk0 x hx)
  exact ⟨u, congrArg Units.val hu⟩

theorem trace_inert (hp : 7 < p) (hi : p % 3 = 2) (d : ZMod p) : trace d = 0 := by
  rw [trace_eq_char_sum hp, neg_eq_zero]
  let cube := Equiv.ofBijective (fun x : ZMod p => x ^ 3) (cube_bijective hi)
  calc
    _ = ∑ x : ZMod p, quadraticChar (ZMod p) (x + d) :=
      cube.sum_comp (fun x => quadraticChar (ZMod p) (x + d))
    _ = ∑ x : ZMod p, quadraticChar (ZMod p) x := Equiv.sum_comp (Equiv.addRight d) _
    _ = 0 := quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)

theorem sum_pow_pos {j : ℕ} (hj : 0 < j) :
    ∑ x : ZMod p, x ^ j = if p - 1 ∣ j then -1 else 0 := by
  let : Fintype (WithZero (ZMod p)ˣ) := inferInstanceAs (Fintype (Option (ZMod p)ˣ))
  have h := (WithZero.withZeroUnitsEquiv (G := ZMod p)).toEquiv.sum_comp (fun x => x ^ j)
  change (∑ x : Option (ZMod p)ˣ, _) = _ at h
  rw [← h, Fintype.sum_option]
  change (0 : ZMod p) ^ j + ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ j = _
  rw [zero_pow hj.ne', zero_add, FiniteField.sum_pow_units, ZMod.card]

private theorem cube_moment {k i : ℕ} (hp : p = 6 * k + 1) (hk : 0 < k) (hi : i ≤ 3 * k) :
    (∑ x : ZMod p, x ^ (3 * i)) = if i = 2 * k then -1 else 0 := by
  by_cases hi0 : i = 0
  · simp [hi0, Nat.ne_of_gt hk]
  rw [sum_pow_pos (by omega : 0 < 3 * i)]
  congr 1
  apply propext
  constructor
  · rintro ⟨j, hj⟩
    have hp' : p - 1 = 6 * k := by omega
    rw [hp'] at hj
    by_cases hj0 : j = 0
    · simp [hj0] at hj; omega
    by_cases hj1 : j = 1
    · simp [hj1] at hj; omega
    have bound := Nat.mul_le_mul_left (6 * k) (show 2 ≤ j by omega)
    omega
  · rintro rfl
    exact ⟨1, by omega⟩

/-- The coefficient of `X^(p-1)` surviving the Euler-criterion sum for `p = 6k+1`. -/
theorem trace_mod_six_mul_add_one {k : ℕ} (hp : 7 < p) (hpk : p = 6 * k + 1) (d : ZMod p) :
    (trace d : ZMod p) = (Nat.choose (3 * k) (2 * k) : ZMod p) * d ^ k := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hh : Fintype.card (ZMod p) / 2 = 3 * k := by rw [ZMod.card]; omega
  rw [trace_eq_char_sum hp, Int.cast_neg, Int.cast_sum]
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hchar, hh, add_pow, ← pow_mul]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single (2 * k)]
  · rw [cube_moment hpk (by omega) (by omega), ite_eq_left rfl, show 3 * k - 2 * k = k by omega]
    ring
  · intro j hj hjk
    rw [mem_range] at hj
    simp [cube_moment hpk (by omega) (by omega : j ≤ 3 * k), hjk]
  · intro h
    simp only [mem_range] at h
    omega

theorem choose_ne_zero {k : ℕ} (hk : p = 6 * k + 1) :
    (Nat.choose (3 * k) (2 * k) : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff _ _).1 h
  have hfac : p ∣ (3 * k).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 3 * k by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  have := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).1 hfac
  omega

/-- Over the split primes, the coefficient congruence determines the sixth-power class. -/
theorem sixth_power_of_pow_eq_one {k : ℕ} (hp : p = 6 * k + 1) (hk : 0 < k)
    {a : ZMod p} (ha : a ≠ 0) (h : a ^ k = 1) : ∃ t : ZMod p, t ^ 6 = a := by
  let u := Units.mk0 a ha
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨n, hn⟩ : u ∈ Submonoid.powers g := by rw [mem_powers_iff_mem_zpowers]; exact hg u
  change g ^ n = u at hn
  have he : (g ^ n) ^ k = 1 := by
    rw [hn]; exact Units.ext h
  have horder := orderOf_dvd_of_pow_eq_one (by rwa [← pow_mul] at he : g ^ (n * k) = 1)
  have ho : orderOf g = 6 * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
    omega
  rw [ho] at horder
  obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_right hk horder
  refine ⟨(g ^ m : (ZMod p)ˣ), ?_⟩
  change (((g ^ m) ^ 6 : (ZMod p)ˣ) : ZMod p) = (u : ZMod p)
  rw [← pow_mul, mul_comm m, ← hm, hn]

/-- A sixth-power change of coefficient preserves the integer point count. -/
theorem trace_mul_sixth (hp : 7 < p) (d t : ZMod p) (ht : t ≠ 0) :
    trace (t ^ 6 * d) = trace d := by
  rw [trace_eq_char_sum hp, trace_eq_char_sum hp]
  congr 1
  let e := Equiv.mulLeft₀ (t ^ 2) (pow_ne_zero _ ht)
  rw [← Equiv.sum_comp e (fun x => quadraticChar (ZMod p) (x ^ 3 + t ^ 6 * d))]
  apply sum_congr rfl
  intro x _
  change quadraticChar _ ((t ^ 2 * x) ^ 3 + t ^ 6 * d) = _
  rw [show (t ^ 2 * x) ^ 3 + t ^ 6 * d = (t ^ 3) ^ 2 * (x ^ 3 + d) by ring,
    map_mul, quadraticChar_sq_one' (pow_ne_zero _ ht), one_mul]

/-- At split primes greater than seven, two nonzero coefficients have equal integer traces
exactly when their ratio is a sixth power. -/
theorem trace_eq_iff_sixth_power (hp : 7 < p) (hs : p % 3 = 1)
    {d d' : ZMod p} (hd : d ≠ 0) (hd' : d' ≠ 0) :
    trace d' = trace d ↔ ∃ t : ZMod p, t ^ 6 = d' / d := by
  let k := (p - 1) / 6
  obtain ⟨l, hl⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  have hk : p = 6 * k + 1 := by dsimp [k]; omega
  constructor
  · intro h
    have hc := congrArg (fun z : ℤ => (z : ZMod p)) h
    simp only [trace_mod_six_mul_add_one hp hk] at hc
    have hpows := mul_left_cancel₀ (choose_ne_zero hk) hc
    apply sixth_power_of_pow_eq_one hk (by omega) (div_ne_zero hd' hd)
    rw [div_pow, hpows, div_self (pow_ne_zero _ hd)]
  · rintro ⟨t, ht⟩
    have hm := (eq_div_iff hd).1 ht
    have ht0 : t ≠ 0 := by rintro rfl; simp [zero_pow] at hm; exact hd' hm.symm
    rw [← hm, trace_mul_sixth hp _ _ ht0]

/-- The arithmetic ratio of the two elliptic coefficients is a sixth power exactly at
fields in which the paper's two explicit residue tests hold. -/
theorem ratio_sixth_power_iff (hp : 7 < p) :
    (∃ t : ZMod p, t ^ 6 = -(4 / 5)) ↔
    (∃ a : ZMod p, a ^ 3 = 5 / 4) ∧ IsSquare (-5 : ZMod p) := by
  have hsmall (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hn hnp) ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have h₂ : (2 : ZMod p) ≠ 0 := hsmall 2 (by decide) (by omega)
  have h₄ : (4 : ZMod p) ≠ 0 := hsmall 4 (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := hsmall 5 (by decide) (by omega)
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact (neg_ne_zero.mpr (div_ne_zero h₄ h₅)) (by simpa using ht.symm)
    have ht' : t ^ 6 * 5 = -4 := (eq_div_iff h₅).1 (by rwa [neg_div])
    constructor
    · refine ⟨-(t ^ 2)⁻¹, ?_⟩
      field_simp
      linear_combination -ht'
    · refine ⟨2 / t ^ 3, ?_⟩
      field_simp
      linear_combination -ht'
  · rintro ⟨⟨a, ha⟩, ⟨s, hs⟩⟩
    have ha' := (eq_div_iff h₄).1 ha
    have hs0 : s ≠ 0 := by rintro rfl; exact h₅ (by simpa using hs)
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha'; exact h₅ ha'.symm
    -- With r=-4/5, (-1/a)^3=r and (2/s)^2=r. Their quotient is a sixth root.
    refine ⟨(2 / s) / (-(a⁻¹)), ?_⟩
    have hcube : (-(a⁻¹)) ^ 3 = -(4 / 5) := by
      field_simp
      linear_combination ha'
    have hsq : (2 / s) ^ 2 = -(4 / 5) := by
      field_simp
      linear_combination -4 * hs
    have hr : -(4 / 5 : ZMod p) ≠ 0 := neg_ne_zero.mpr (div_ne_zero h₄ h₅)
    rw [div_pow, show (2 / s) ^ 6 = ((2 / s) ^ 2) ^ 3 by ring,
      show (-(a⁻¹)) ^ 6 = ((-(a⁻¹)) ^ 3) ^ 2 by ring, hcube, hsq]
    field_simp

/-- The trace of a cubic change of coefficient, including the opposite-trace quadratic twists. -/
theorem trace_mul_cube (hp : 7 < p) (d t : ZMod p) (ht : t ≠ 0) :
    trace (t ^ 3 * d) = quadraticChar (ZMod p) t * trace d := by
  rw [trace_eq_char_sum hp, trace_eq_char_sum hp, mul_neg, Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => quadraticChar (ZMod p) (x ^ 3 + t ^ 3 * d))]
  apply sum_congr rfl
  intro x _
  change quadraticChar _ ((t * x) ^ 3 + t ^ 3 * d) = _
  rw [show (t * x) ^ 3 + t ^ 3 * d = t ^ 2 * t * (x ^ 3 + d) by ring,
    map_mul, map_mul, quadraticChar_sq_one' ht, one_mul]

/-- The two differing elliptic factors in the collision theorem, at every prime above seven. -/
theorem collision_elliptic_traces_iff (hp : 7 < p) :
    trace (4 * (7 : ZMod p) ^ 4 / 5) = trace (-(7 : ZMod p) ^ 4) ↔
      p % 3 = 2 ∨ (p % 3 = 1 ∧ (∃ a : ZMod p, a ^ 3 = 5 / 4) ∧ IsSquare (-5 : ZMod p)) := by
  by_cases hi : p % 3 = 2
  · simp [trace_inert hp hi, hi]
  have hmod : p % 3 ≠ 0 := by
    intro h
    have hdiv := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hdiv with h | h <;> omega
  have hs : p % 3 = 1 := by omega
  have hsmall (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hn hnp) ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have h₄ : (4 : ZMod p) ≠ 0 := hsmall 4 (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := hsmall 5 (by decide) (by omega)
  have h₇ : (7 : ZMod p) ≠ 0 := hsmall 7 (by decide) hp
  have hratio : (4 * (7 : ZMod p) ^ 4 / 5) / -(7 : ZMod p) ^ 4 = -(4 / 5) := by field_simp
  rw [trace_eq_iff_sixth_power hp hs (neg_ne_zero.mpr (pow_ne_zero _ h₇))
    (div_ne_zero (mul_ne_zero h₄ (pow_ne_zero _ h₇)) h₅), hratio, ratio_sixth_power_iff hp]
  simp [hs]

end TraceCriterion.SexticTwist
