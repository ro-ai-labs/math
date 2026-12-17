import TraceCriterion.StandardCollision

/-! Exact integer lifting of marked counts from two coefficients of a sextic.
The lift uses the size of the starting set and does not require a trace bound. -/
namespace TraceCriterion.MarkedCoefficient

open MarkedScales SexticTraceCoefficients

variable {p : ℕ} [Fact p.Prime]

/-- The residue representing a marked count. -/
noncomputable def countResidue (b c : ZMod p) : ZMod p :=
  let f := sextic b c ^ (p/2)
  ((quadraticChar (ZMod p) c : ZMod p) + f.coeff (p-1) + f.coeff (2*(p-1)))/6

/-- At every cubed scale, the least nonnegative representative is the integer
count of mixed starting orbits, provided no starting orbit is a branch orbit. -/
theorem marked_eq_val (hp : 7 < p) (h₃ : 3 ∣ p-1) {b : ZMod p} (hb : b ≠ 0)
    (hn : ∀ u : CubeOrbit (ZMod p), b + (u.val : ZMod p) ≠ 0) (c : CubeOrbit (ZMod p)) :
    marked b c = (countResidue b (c.val : ZMod p)).val := by
  have two : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have six : (6 : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) (by omega : 6 < p)
      ((ZMod.natCast_eq_zero_iff 6 p).mp h)
  have h := congrArg (Int.cast (R := ZMod p)) (six_mul_marked b c two (by simpa using h₃) hb hn)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, ZMod.card,
    ZMod.natCast_self, zero_add, sexticTrace_eq_coefficients (by omega : 2 < p)] at h
  have e : (marked b c : ZMod p) = countResidue b (c.val : ZMod p) := by
    apply (eq_div_iff six).mpr
    rw [mul_comm, h, add_assoc]
  have lift := congrArg ZMod.val e
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (StandardCollision.marked_lt_prime b c h₃)] using lift

/-- The signed integer trace follows from the same representative. -/
theorem trace_eq_val (hp : 7 < p) (h₃ : 3 ∣ p-1) {b : ZMod p} (hb : b ≠ 0)
    (hn : ∀ u : CubeOrbit (ZMod p), b + (u.val : ZMod p) ≠ 0) (c : CubeOrbit (ZMod p)) :
    sexticTrace b (c.val : ZMod p) =
      6 * ((countResidue b (c.val : ZMod p)).val : ℤ) - p - quadraticChar (ZMod p) (c.val : ZMod p) := by
  have h := six_mul_marked b c (by rw [ZMod.ringChar_zmod_n]; omega) (by simpa using h₃) hb hn
  rw [marked_eq_val hp h₃ hb hn, ZMod.card] at h
  omega

end TraceCriterion.MarkedCoefficient
