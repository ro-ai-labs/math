import TraceCriterion.StandardCollision
import TraceCriterion.Secp256k1Order

/-! Exact evaluation of the two secp256k1 marked counts from the elliptic group cardinality. -/

namespace TraceCriterion.StandardCount

open StandardCollision MarkedScales Secp256k1

/-- The fiberwise elliptic point count agrees with the cardinality of mathlib's point group. -/
theorem points_seven_eq_card {q : ℕ} [Fact q.Prime] (hq : 7 < q) :
    SexticTwist.points (7 : ZMod q) = Nat.card (Results.shortWeierstrassSeven (ZMod q)).toAffine.Point := by
  let E := (Results.shortWeierstrassSeven (ZMod q)).toAffine
  have hΔ := Results.shortWeierstrassSeven_discriminant_ne_zero q Fact.out (by omega) (by omega)
  let e : E.Point ≃ Option (Σ x : ZMod q, {y : ZMod q // y ^ 2 = x ^ 3 + 7}) := {
    toFun := fun P => match P with
      | .zero => none
      | .some x y h => some ⟨x, y, by simpa [WeierstrassCurve.Affine.equation_iff, E,
          Results.shortWeierstrassSeven] using h.1⟩
    invFun := fun P => match P with
      | none => .zero
      | some ⟨x, y, h⟩ => .some x y (Results.short_curve_nonsingular hΔ h)
    left_inv := by rintro (_ | ⟨x,y,h⟩) <;> rfl
    right_inv := by rintro (_ | ⟨x,y,h⟩) <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
  simp [SexticTwist.points, Fintype.card_subtype, add_comm]

private theorem minus_trace_from_seven {q k : ℕ} [Fact q.Prime] (hq : 7 < q) (hk : q = 6 * k + 1)
    {b : ZMod q} (hb : b ≠ 0) :
    (sexticTrace b (-1) : ZMod q) = (SexticTwist.trace b : ZMod q) * (b ^ k + (-b ^ 3) ^ k) := by
  rw [(reduced_trace_formulas hq hk hb).1, SexticTwist.trace_mod_six_mul_add_one hq hk]
  have he : -b^4 = b * (-b^3) := by ring
  rw [he, mul_pow, show b^2 = b*b by ring, mul_pow]
  ring

private abbrev k : ℕ := (p - 1) / 6

private theorem seven_sextic_character : (7 : F)^k =
    55594575648329892869085402983802832744385952214688224221778511981742606582255 := by
  have h : Mathlib.Tactic.Primality.powMod 7 k p =
      55594575648329892869085402983802832744385952214688224221778511981742606582255 := by decide +kernel
  rw [Mathlib.Tactic.Primality.powMod_def] at h
  simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun a : ℕ => (a : F)) h

private theorem neg_seven_cube_character : (-(7 : F)^3)^k = 1 := by
  have hs : IsSquare (-7 : F) := by
    have hl := quadratic_characters.2.2.2.1
    have hh := (legendreSym.eq_one_iff (p := p) (a := -7) (by decide)).1 hl
    simpa using hh
  obtain ⟨a, ha⟩ := hs
  have h : -(7 : F)^3 = a^6 := by calc
    _ = (-7 : F)^3 := by ring
    _ = (a*a)^3 := by rw [ha]
    _ = _ := by ring
  have ha0 : a ≠ 0 := by rintro rfl; exact (by decide : (-7 : F) ≠ 0) (by simpa using ha)
  rw [h, ← pow_mul, show 6*k = p-1 by decide, ZMod.pow_card_sub_one_eq_one ha0]

/-- Number of mixed starting orbits at either of the paper's two colliding cubed scales. -/
abbrev commonMarkedCount : ℕ :=
  19298681539552699237261830834781317975577248931048030618223889857332239299816

private theorem minus_character : quadraticChar F (minusOne.val : F) = -1 := by
  have hl := quadratic_characters.2.2.2.2.2.2.1
  simpa only [minusOne_val, legendreSym, Int.cast_neg, Int.cast_one] using hl

private theorem minus_nonbranch (u : CubeOrbit F) : 7 + (u.val : F) ≠ 0 := by
  obtain ⟨z, hz⟩ := u.property
  change z ^ 3 = u.val at hz
  rw [← hz, Units.val_pow_eq_pow_val]
  intro h
  apply seven_noncube (-(z : F))
  linear_combination -h

/-- The standardized base-group cardinality by itself determines both full-field counts. -/
theorem counts_of_group_order
    (horder : Nat.card (Results.shortWeierstrassSeven F).toAffine.Point =
      115792089237316195423570985008687907852837564279074904382605163141518161494337) :
    marked 7 minusOne = commonMarkedCount ∧ marked 7 fiveFourths = commonMarkedCount := by
  have htr : SexticTwist.trace (7 : F) = 432420386565659656852420866390673177327 := by
    rw [SexticTwist.trace, points_seven_eq_card (by decide), horder]
    decide
  have hres := minus_trace_from_seven (q := p) (k := k) (b := 7) (by decide) (by decide) (by decide)
  rw [htr, seven_sextic_character, neg_seven_cube_character] at hres
  have hc : (sexticTrace (7 : F) (-1) : F) = 193508920647619669885755136084601127234 :=
    hres.trans (by decide)
  have h₃ : 3 ∣ p-1 := ⟨(p-1)/3, by decide⟩
  have hcount := six_mul_marked (7 : F) minusOne (by rw [ZMod.ringChar_zmod_n]; decide)
    (by simpa using h₃) (by decide) minus_nonbranch
  have hred := congrArg (Int.cast (R := F)) hcount
  rw [minus_character, minusOne_val] at hred
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, ZMod.card, ZMod.natCast_self,
    zero_add, Int.cast_neg, Int.cast_one, hc] at hred
  have hfield : (6 : F) * (marked 7 minusOne : F) = 6 * (commonMarkedCount : F) :=
    hred.trans (by decide)
  have hu := ((ZMod.natCast_eq_natCast_iff _ _ _).1 (mul_left_cancel₀ (by decide : (6 : F) ≠ 0)
    hfield)).eq_of_lt_of_lt (marked_lt_prime 7 minusOne h₃) (by decide)
  exact ⟨hu, standard_collision.1.symm.trans hu⟩

/-- The equal marked counts, unconditionally on the certified SEC 2 field and group. -/
theorem exact_marked_counts : marked 7 minusOne = commonMarkedCount ∧
    marked 7 fiveFourths = commonMarkedCount := counts_of_group_order curve_order

/-- The corresponding integer genus-two traces, including the contribution at infinity. -/
theorem exact_sextic_traces : sexticTrace (7 : F) (-1) = 193508920647619669885755136084601127234 ∧
    sexticTrace (7 : F) (5 / 4) = 193508920647619669885755136084601127234 := by
  have h₃ : 3 ∣ p-1 := ⟨(p-1)/3, by decide⟩
  have he := six_mul_marked (7 : F) minusOne (by rw [ZMod.ringChar_zmod_n]; decide)
    (by simpa using h₃) (by decide) minus_nonbranch
  rw [minus_character, minusOne_val, exact_marked_counts.1, ZMod.card] at he
  have ht : sexticTrace (7 : F) (-1) = 193508920647619669885755136084601127234 := by
    change 6 * (19298681539552699237261830834781317975577248931048030618223889857332239299816 : ℤ) =
      115792089237316195423570985008687907853269984665640564039457584007908834671663 + -1 + _ at he
    omega
  refine ⟨ht, ?_⟩
  rwa [sexticTrace, ← standard_collision.2]

end TraceCriterion.StandardCount
