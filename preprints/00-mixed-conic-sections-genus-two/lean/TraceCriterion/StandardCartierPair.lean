import TraceCriterion.TraceEvaluations

/-! The two diagonal Cartier coefficients of the marked sextic in its original chart. -/

namespace TraceCriterion.StandardCartierPair

open Polynomial ScaleCoverCoefficients SexticTraceCoefficients MarkedScales

variable {p k : ℕ} [Fact p.Prime]

/-- The coefficients in degrees `p-1` and `2(p-1)`, in that order. -/
noncomputable def coeffPair (b c : ZMod p) : ZMod p × ZMod p :=
  let F := sextic b c ^ (p / 2)
  (F.coeff (p - 1), F.coeff (2 * (p - 1)))

private theorem pair_sum (hp : 2 < p) (b c : ZMod p) :
    (coeffPair b c).1 + (coeffPair b c).2 = (sexticTrace b c : ZMod p) :=
  (sexticTrace_eq_coefficients hp b c).symm

private theorem upper_from_chart (hp : 7 < p) (hk : p = 6 * k + 1) {b c : ZMod p}
    (chart : ClearedChart (firstSextic c b) (b^2)) :
    (coeffPair b c).2 = (SexticTwist.trace (b^2) : ZMod p) := by
  change (firstSextic c b ^ (p / 2)).coeff (2 * (p-1)) = _
  rw [show p / 2 = 3*k by omega, show 2*(p-1) = 12*k by omega,
    SexticTwist.trace_mod_six_mul_add_one hp hk]
  exact CartierCoefficient.high_coeff hk chart

private theorem small_ne_zero (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  intro h
  exact (Nat.not_dvd_of_pos_of_lt hn hnp) ((ZMod.natCast_eq_zero_iff _ _).1 h)

/-- The upper coefficient is the trace residue of the same elliptic curve at both scales. -/
theorem upper_coefficient (hp : 7 < p) (hk : p = 6 * k + 1) {b c : ZMod p}
    (hb : b ≠ 0) (hc : c = -1 ∨ c = 5/4) :
    (coeffPair b c).2 = (SexticTwist.trace (b^2) : ZMod p) := by
  rcases hc with rfl | rfl
  · exact upper_from_chart hp hk (minusOneFirst b)
  · exact upper_from_chart hp hk (fiveFourthsFirst hb (small_ne_zero 2 (by decide) (by omega))
      (small_ne_zero 5 (by decide) (by omega)))

/-- A sixth power for the ratio of the varying elliptic coefficients gives equality
of both ordered Cartier coefficients at a good split prime. -/
theorem coeffPair_collision (hp : 7 < p) (hk : p = 6*k+1) {b : ZMod p} (hb : b ≠ 0)
    (hroot : ∃ t : ZMod p, t^6 = -(4 / 5)) :
    coeffPair b (-1) = coeffPair b (5/4) := by
  have hu := (upper_coefficient hp hk hb (Or.inl rfl)).trans
    (upper_coefficient hp hk hb (Or.inr rfl)).symm
  refine Prod.ext ?_ hu
  apply add_right_cancel (b := (coeffPair b (5/4)).2)
  rw [← hu, pair_sum (by omega), hu, pair_sum (by omega)]
  exact StandardCollision.trace_residue_collision hp hk hb hroot

/-- Equality of the traces of the squares of the two diagonal Cartier matrices. -/
theorem sum_squares_collision (hp : 7 < p) (hk : p = 6*k+1) {b : ZMod p} (hb : b ≠ 0)
    (hroot : ∃ t : ZMod p, t^6 = -(4 / 5)) :
    (coeffPair b (-1)).1^2 + (coeffPair b (-1)).2^2 =
      (coeffPair b (5/4)).1^2 + (coeffPair b (5/4)).2^2 := by
  rw [coeffPair_collision hp hk hb hroot]

/-- The nonzero lower coefficients differ by the sextic character of the twist ratio. -/
theorem lower_coefficient_ratio (hp : 7 < p) (hk : p = 6*k+1) {b : ZMod p} (hb : b ≠ 0) :
    (coeffPair b (5/4)).1 = (-(4/5 : ZMod p))^k * (coeffPair b (-1)).1 ∧
      (coeffPair b (-1)).1 ≠ 0 := by
  let B : ZMod p := (3*k).choose (2*k)
  have lower (c d : ZMod p) (hc : c = -1 ∨ c = 5/4)
      (hs : (sexticTrace b c : ZMod p) = B * ((b^2)^k + d^k)) :
      (coeffPair b c).1 = B * d^k := by
    have h := pair_sum (by omega) b c
    rw [upper_coefficient hp hk hb hc, SexticTwist.trace_mod_six_mul_add_one hp hk, hs] at h
    dsimp only [B] at *
    linear_combination h
  obtain ⟨hl, hr⟩ := StandardCollision.reduced_trace_formulas hp hk hb
  have hd : 4*b^4/5 = -(4/5 : ZMod p) * (-b^4) := by ring
  rw [lower _ _ (Or.inl rfl) hl, lower _ _ (Or.inr rfl) hr, hd, mul_pow]
  exact ⟨by ring, mul_ne_zero (SexticTwist.choose_ne_zero hk) (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hb)))⟩

private theorem lower_square_ratio (hp : 7 < p) (hk : p = 6*k+1) {b : ZMod p} (hb : b ≠ 0) :
    (coeffPair b (-1)).1^2 = ((5/4 : ZMod p)^2)^k * (coeffPair b (5/4)).1^2 ∧
      (coeffPair b (5/4)).1 ≠ 0 := by
  have h₄ : (4 : ZMod p) ≠ 0 := small_ne_zero 4 (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := small_ne_zero 5 (by decide) (by omega)
  obtain ⟨hr, hn⟩ := lower_coefficient_ratio hp hk hb
  have inv : -(5/4 : ZMod p) * -(4/5) = 1 := by field_simp
  have he : ((-(5/4 : ZMod p))^k)^2 = ((5/4 : ZMod p)^2)^k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul, neg_sq]
  constructor
  · rw [← he, hr, ← mul_pow, ← mul_assoc, ← mul_pow, inv, one_pow, one_mul]
  · rw [hr]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero h₄ h₅))) hn

/-- The diagonal-square sums on the two sextics agree at a good split prime exactly when
`5/4` is a cube in the prime field. -/
theorem sum_squares_collision_iff_cube (hp : 7 < p) (hk : p = 6*k+1) {b : ZMod p} (hb : b ≠ 0) :
    (coeffPair b (-1)).1^2 + (coeffPair b (-1)).2^2 =
      (coeffPair b (5/4)).1^2 + (coeffPair b (5/4)).2^2 ↔ ∃ z : ZMod p, z^3 = 5/4 := by
  let a := (5/4 : ZMod p)
  have ha : a ≠ 0 := div_ne_zero (small_ne_zero 5 (by decide) (by omega))
    (small_ne_zero 4 (by decide) (by omega))
  obtain ⟨hl, hn⟩ := lower_square_ratio hp hk hb
  have hu := (upper_coefficient hp hk hb (Or.inl rfl)).trans
    (upper_coefficient hp hk hb (Or.inr rfl)).symm
  rw [hl, hu, add_left_inj]
  constructor
  · intro h
    have hpow : (a^2)^k = 1 :=
      mul_right_cancel₀ (pow_ne_zero 2 hn) (h.trans (one_mul _).symm)
    obtain ⟨t, ht⟩ := SexticTwist.sixth_power_of_pow_eq_one hk (by omega) (pow_ne_zero _ ha) hpow
    refine ⟨a/t^2, ?_⟩
    change (a/t^2)^3 = a
    rw [div_pow, ← pow_mul, show 2*3=6 by decide, ht]
    field_simp
  · rintro ⟨z, hz⟩
    have hz₀ : z ≠ 0 := by rintro rfl; exact ha (by simpa only [zero_pow (by decide : 3 ≠ 0)] using hz.symm)
    have hpow : ((5/4 : ZMod p)^2)^k = 1 := by
      rw [← hz, ← pow_mul, ← pow_mul, show 3*(2*k) = p-1 by omega, ZMod.pow_card_sub_one_eq_one hz₀]
    rw [hpow, one_mul]

/-- Cubic residuosity therefore suffices even at primes with unequal ground-field counts. -/
theorem sum_squares_collision_of_cube (hp : 7 < p) (hk : p = 6*k+1) {b : ZMod p} (hb : b ≠ 0)
    (hcube : ∃ z : ZMod p, z^3 = 5/4) :
    (coeffPair b (-1)).1^2 + (coeffPair b (-1)).2^2 =
      (coeffPair b (5/4)).1^2 + (coeffPair b (5/4)).2^2 :=
  (sum_squares_collision_iff_cube hp hk hb).2 hcube

open Secp256k1 in
/-- On secp256k1 the lower coefficient is the trace of the curve with parameter 7,
and the upper one is the trace of the curve with parameter 49, at either scale. -/
theorem standard_coefficients {c : F} (hc : c = -1 ∨ c = 5/4) :
    coeffPair (7 : F) c =
      (432420386565659656852420866390673177327, -238911465918039986966665730306072050093) := by
  have h₇ : (7 : F) ≠ 0 := by decide
  have hu := upper_coefficient (p := Secp256k1.p) (k := (Secp256k1.p-1)/6)
    (by decide) (by decide) h₇ hc
  rw [show (7 : F)^2 = 49 by decide, TraceEvaluations.standard_elliptic_traces.2] at hu
  have hs := pair_sum (p := Secp256k1.p) (by decide) 7 c
  have ht : sexticTrace (7 : F) c = 193508920647619669885755136084601127234 := by
    rcases hc with rfl | rfl
    · exact StandardCount.exact_sextic_traces.1
    · exact StandardCount.exact_sextic_traces.2
  rw [hu, ht] at hs
  refine Prod.ext ?_ (by simpa only [Int.cast_neg, Int.cast_ofNat] using hu)
  apply add_right_cancel (b := ((-238911465918039986966665730306072050093 : ℤ) : F))
  exact hs.trans (by decide)

end TraceCriterion.StandardCartierPair
