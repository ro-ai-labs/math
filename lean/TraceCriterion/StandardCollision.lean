import TraceCriterion.Secp256k1Field
import TraceCriterion.SexticTraceCoefficients
import TraceCriterion.CartierCoefficient

/-! From the coefficient certificates for elliptic covers to equality of actual marked counts. -/

namespace TraceCriterion.StandardCollision

open Polynomial MarkedScales ScaleCoverCoefficients SexticTraceCoefficients

variable {p : ℕ} [Fact p.Prime]

private theorem reflect_first (c b : ZMod p) :
    reflect 6 (firstSextic c b) = reciprocalSextic c b := by
  unfold firstSextic reciprocalSextic
  rw [show 6 = 3 + 3 by decide, reflect_mul _ _ (by compute_degree) (by compute_degree)]
  simp only [reflect_add, reflect_C, reflect_C_mul, reflect_monomial, revAt_le (le_refl 3),
    Nat.sub_self, pow_zero, mul_one]
  ring

private theorem first_as_reciprocal {k : ℕ} (hp : 7 < p) (hpk : p = 6 * k + 1) (c b : ZMod p) :
    (firstSextic c b ^ (3*k)).coeff (6*k) = (reciprocalSextic c b ^ (3*k)).coeff (12*k) := by
  have hd : (reciprocalSextic c b).natDegree ≤ 6 := by unfold reciprocalSextic; compute_degree
  have he := second_coefficient_eq_reflected_first (by omega : 2 < p) _ hd
  rw [← reflect_first, reflect_reflect] at he
  rw [show p / 2 = 3*k by omega, show p-1 = 6*k by omega,
    show 2*(6*k) = 12*k by omega, reflect_first] at he
  exact he.symm

/-- Trace in the base field from the two cleared charts, one on each end of the sextic. -/
theorem trace_of_charts {k : ℕ} (hp : 7 < p) (hpk : p = 6*k+1) (c b D E : ZMod p)
    (hfirst : (firstSextic c b ^ (3*k)).coeff (12*k) = ((3*k).choose (2*k) : ZMod p) * D^k)
    (hsecond : (reciprocalSextic c b ^ (3*k)).coeff (12*k) = ((3*k).choose (2*k) : ZMod p) * E^k) :
    (sexticTrace b c : ZMod p) = ((3*k).choose (2*k) : ZMod p) * (D^k + E^k) := by
  rw [sexticTrace_eq_coefficients (by omega)]
  change (firstSextic c b ^ (p/2)).coeff (p-1) + (firstSextic c b ^ (p/2)).coeff (2*(p-1)) = _
  rw [show p/2 = 3*k by omega, show p-1 = 6*k by omega, show 2*(6*k) = 12*k by omega,
    first_as_reciprocal hp hpk, hfirst, hsecond]
  ring

private theorem small_ne_zero (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  intro h
  exact (Nat.not_dvd_of_pos_of_lt hn hnp) ((ZMod.natCast_eq_zero_iff _ _).1 h)

/-- The two trace residues, computed individually, before comparing the varying factors. -/
theorem reduced_trace_formulas {k : ℕ} (hp : 7 < p) (hpk : p = 6*k+1) {b : ZMod p} (hb : b ≠ 0) :
    (sexticTrace b (-1) : ZMod p) = ((3*k).choose (2*k) : ZMod p) * ((b^2)^k + (-b^4)^k) ∧
    (sexticTrace b (5 / 4) : ZMod p) = ((3*k).choose (2*k) : ZMod p) * ((b^2)^k + (4*b^4/5)^k) := by
  have h₂ : (2 : ZMod p) ≠ 0 := small_ne_zero 2 (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := small_ne_zero 5 (by decide) (by omega)
  exact ⟨trace_of_charts hp hpk _ _ _ _ (CartierCoefficient.high_coeff hpk (minusOneFirst b))
    (CartierCoefficient.high_coeff hpk (minusOneSecond hb)),
    trace_of_charts hp hpk _ _ _ _ (CartierCoefficient.high_coeff hpk (fiveFourthsFirst hb h₂ h₅))
    (CartierCoefficient.high_coeff hpk (fiveFourthsSecond hb h₂ h₅))⟩

/-- The two trace residues agree whenever the ratio of the varying elliptic coefficients
is a sixth power. No Hasse bound is required for this congruence. -/
theorem trace_residue_collision {k : ℕ} (hp : 7 < p) (hpk : p = 6*k+1)
    {b : ZMod p} (hb : b ≠ 0) (hroot : ∃ t : ZMod p, t^6 = -(4 / 5))
    :
    (sexticTrace b (-1) : ZMod p) = (sexticTrace b (5 / 4) : ZMod p) := by
  have h₂ : (2 : ZMod p) ≠ 0 := small_ne_zero 2 (by decide) (by omega)
  have h₄ : (4 : ZMod p) ≠ 0 := small_ne_zero 4 (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := small_ne_zero 5 (by decide) (by omega)
  obtain ⟨t, ht⟩ := hroot
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (neg_ne_zero.mpr (div_ne_zero h₄ h₅)) (by simpa using ht.symm)
  have he : (t ^ 6) ^ k = 1 := by
    rw [← pow_mul, show 6*k = p-1 by omega, ZMod.pow_card_sub_one_eq_one ht0]
  have hratio : 4*b^4/5 = t^6 * (-b^4) := by rw [ht]; ring
  rw [(reduced_trace_formulas hp hpk hb).1, (reduced_trace_formulas hp hpk hb).2, hratio, mul_pow, he, one_mul]

/-- A marked count lies below the characteristic, so its residue determines the integer. -/
theorem marked_lt_prime (b : ZMod p) (c : CubeOrbit (ZMod p)) (h₃ : 3 ∣ p-1) :
    marked b c < p := by
  classical
  have h : marked b c ≤ Nat.card (CubeOrbit (ZMod p)) := by
    unfold marked
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  rw [orbit_card (by simpa using h₃)] at h
  simp only [ZMod.card] at h
  have := (Fact.out : p.Prime).pos
  omega

/-- Two nonbranch scales of the same quadratic character and congruent trace have equal
marked counts and equal integer traces. -/
theorem marked_and_trace_eq_of_congruence (hp : 7 < p) (h₃ : 3 ∣ p-1) {b : ZMod p} (hb : b ≠ 0)
    (hn : ∀ u : CubeOrbit (ZMod p), b + (u.val : ZMod p) ≠ 0) (u v : CubeOrbit (ZMod p))
    (hc : quadraticChar (ZMod p) (u.val : ZMod p) = quadraticChar (ZMod p) (v.val : ZMod p))
    (ht : (sexticTrace b (u.val : ZMod p) : ZMod p) = (sexticTrace b (v.val : ZMod p) : ZMod p)) :
    marked b u = marked b v ∧ sexticTrace b (u.val : ZMod p) = sexticTrace b (v.val : ZMod p) := by
  have h₂ : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h₃' : 3 ∣ Fintype.card (ZMod p) - 1 := by simpa using h₃
  have hu := six_mul_marked b u h₂ h₃' hb hn
  have hv := six_mul_marked b v h₂ h₃' hb hn
  have hred (w : CubeOrbit (ZMod p)) := congrArg (Int.cast (R := ZMod p)) (six_mul_marked b w h₂ h₃' hb hn)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add] at hred
  have he : (6 : ZMod p) * (marked b u : ZMod p) = 6 * marked b v := by rw [hred, hred, hc, ht]
  have h₆ : (6 : ZMod p) ≠ 0 := small_ne_zero 6 (by decide) (by omega)
  have hm := ((ZMod.natCast_eq_natCast_iff _ _ _).1 (mul_left_cancel₀ h₆ he)).eq_of_lt_of_lt
    (marked_lt_prime b u h₃) (marked_lt_prime b v h₃)
  exact ⟨hm, by rw [hm, hc] at hu; omega⟩

/-- The nonbranch split-prime collision holds for marked counts, integer traces, and thus
for the literal rational point counts including the fibers at infinity. -/
theorem marked_collision {k : ℕ} (hp : 7 < p) (hpk : p = 6*k+1) {b : ZMod p} (hb : b ≠ 0)
    (hn : ∀ u : CubeOrbit (ZMod p), b + (u.val : ZMod p) ≠ 0)
    (u v : CubeOrbit (ZMod p)) (hu : (u.val : ZMod p) = -1) (hv : (v.val : ZMod p) = 5/4)
    (hroot : ∃ t : ZMod p, t ^ 6 = -(4 / 5))
    :
    marked b u = marked b v ∧ sexticPoints b (-1) = sexticPoints b (5 / 4) := by
  have h₄ : (4 : ZMod p) ≠ 0 := small_ne_zero 4 (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := small_ne_zero 5 (by decide) (by omega)
  have hchar : quadraticChar (ZMod p) (u.val : ZMod p) = quadraticChar (ZMod p) (v.val : ZMod p) := by
    obtain ⟨t, ht⟩ := hroot
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact (neg_ne_zero.mpr (div_ne_zero h₄ h₅)) (by simpa using ht.symm)
    have he : (u.val : ZMod p) = (t^3)^2 * (v.val : ZMod p) := by
      rw [hu, hv, ← pow_mul, show 3*2=6 by decide, ht]
      field_simp
    rw [he, map_mul, quadraticChar_sq_one' (pow_ne_zero _ ht0), one_mul]
  have ht := trace_residue_collision hp hpk hb hroot
  rw [← hu, ← hv] at ht
  obtain ⟨hm, he⟩ := marked_and_trace_eq_of_congruence hp (by omega) hb hn u v hchar ht
  rw [hu, hv, sexticTrace, sexticTrace] at he
  exact ⟨hm, by omega⟩

/-- The cubed scale, as a member of the subgroup of cubes, from an explicit root. -/
noncomputable def cubeScale {F : Type*} [Field F] (t : F) (ht : t ≠ 0) : CubeOrbit F :=
  (powMonoidHom 3 : Fˣ →* Fˣ).rangeRestrict (Units.mk0 t ht)

private theorem cubeScale_val {F : Type*} [Field F] (t : F) (ht : t ≠ 0) :
    ((cubeScale t ht).val : F) = t ^ 3 := rfl

/-- The abscissa scale with cube `-1`, represented by the root `-1`. -/
noncomputable def minusOne : CubeOrbit Secp256k1.F := cubeScale (-1) (by decide)

/-- The certified standard-field rotation scale with cube `5/4`. -/
noncomputable def fiveFourths : CubeOrbit Secp256k1.F :=
  cubeScale 81433895374200100755312669945475182214432483993474157140115293688589346920794 (by decide)

theorem minusOne_val : (minusOne.val : Secp256k1.F) = -1 := by decide +kernel

theorem fiveFourths_val : (fiveFourths.val : Secp256k1.F) = 5 / 4 := by
  apply (eq_div_iff (by decide : (4 : Secp256k1.F) ≠ 0)).2
  decide +kernel

/-- Equality of the actual mixed starting-orbit counts and point counts of the two
sextics on the full secp256k1 base field. -/
theorem standard_collision :
    marked 7 minusOne = marked 7 fiveFourths ∧
      sexticPoints (7 : Secp256k1.F) (-1) = sexticPoints (7 : Secp256k1.F) (5 / 4) := by
  refine marked_collision (p := Secp256k1.p) (b := 7) (k := (Secp256k1.p-1)/6)
    (by decide) (by decide) (by decide) ?_
    minusOne fiveFourths minusOne_val fiveFourths_val Secp256k1.neg_four_fifths_sixth_power
  intro u
  obtain ⟨z, hz⟩ := u.property
  change z ^ 3 = u.val at hz
  rw [← hz, Units.val_pow_eq_pow_val]
  intro h
  apply Secp256k1.seven_noncube (-(z : Secp256k1.F))
  linear_combination -h

end TraceCriterion.StandardCollision
