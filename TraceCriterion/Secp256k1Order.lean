import TraceCriterion.Secp256k1Field
import TraceCriterion.RelationSoundness
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # The standard secp256k1 group order

The public SEC 2 generator has prime order `n` under mathlib's affine group
law. A sign bit and an abscissa encode each affine point, and the absence of
rational two-torsion eliminates the only other possible group order.
-/

namespace TraceCriterion.Secp256k1

open TraceCriterion.Results

abbrev curve := (shortWeierstrassSeven F).toAffine
abbrev n : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- Primality of the SEC 2 subgroup order, with recursive Lucas witnesses. -/
theorem order_prime : Nat.Prime n := by
  unfold n
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 149, 631, 107361793816595537, 174723607534414371449, 341948486974166000522343609283189] },
    .lucas { root := 3, primeFactors := [2, 16699, 85831, 4681609] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 23] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 2861] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 13] },
    .lucas { root := 23, primeFactors := [2, 3, 97, 2011] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 67] },
    .lucas { root := 3, primeFactors := [2, 17, 59, 4051, 120233, 44706919] },
    .lucas { root := 10, primeFactors := [2, 3, 5] },
    .lucas { root := 3, primeFactors := [2, 7, 19, 113] },
    .lucas { root := 6, primeFactors := [2, 3, 797, 9349] },
    .lucas { root := 2, primeFactors := [2, 3, 19, 41] },
    .lucas { root := 2, primeFactors := [2, 3, 109, 29047611873442575647497758179] },
    .lucas { root := 2, primeFactors := [2, 293, 305873, 545358713, 297159362677] },
    .lucas { root := 3, primeFactors := [2, 7, 2731] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] },
    .lucas { root := 5, primeFactors := [2, 41, 59, 28181] },
    .lucas { root := 2, primeFactors := [2, 5, 1409] },
    .lucas { root := 3, primeFactors := [2, 11] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 461, 1627771] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 29, 1871] },
    .lucas { root := 14, primeFactors := [2, 5, 11, 17] }])

private abbrev gx : F := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
private abbrev gy : F := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

/-- The standard generator as a nonsingular point. -/
def generator : curve.Point := .some gx gy (short_curve_nonsingular
  (shortWeierstrassSeven_discriminant_ne_zero p prime (by decide) (by decide)) (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
/-- Kernel reduction of mathlib's binary scalar multiplication on the given generator. -/
theorem generator_nsmul : n • generator = 0 := by decide +kernel

/-- The exact order of the public generator. -/
theorem generator_order : addOrderOf generator = n := by
  have : Fact n.Prime := ⟨order_prime⟩
  exact addOrderOf_eq_prime generator_nsmul (WeierstrassCurve.Affine.Point.some_ne_zero _)

/-- An affine ordinate is identified by its sign and its abscissa. -/
private def encode : curve.Point → Option (F × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem short_eq {x y : F} (h : curve.Nonsingular x y) : y^2 = x^3+7 := by
  simpa [WeierstrassCurve.Affine.equation_iff, shortWeierstrassSeven] using h.1

private theorem encode_injective : Function.Injective encode := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) he <;> try rfl
  · contradiction
  · contradiction
  · have e : x = u ∧ decide (y.val ≤ (-y).val) = decide (v.val ≤ (-v).val) := by
      simpa only [encode, Option.some.injEq, Prod.mk.injEq] using he
    obtain ⟨rfl, hsgn⟩ := e
    have hy := (sq_eq_sq_iff_eq_or_eq_neg).mp ((short_eq h).trans (short_eq k).symm)
    rcases hy with rfl | rfl
    · rfl
    · have hval : (-v).val = v.val := by
        simp only [neg_neg, decide_eq_decide] at hsgn
        omega
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨rfl, ZMod.val_injective p hval⟩

private instance pointsFinite : Finite curve.Point := Finite.of_injective encode encode_injective

private theorem encoding_bound {A B : Type*} [Fintype B] (f : A → Option (B × Bool))
    (hf : Function.Injective f) : Nat.card A ≤ 2 * Fintype.card B + 1 := by
  calc
    Nat.card A ≤ Nat.card (Option (B × Bool)) := Nat.card_le_card_of_injective f hf
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
        Fintype.card_bool, Nat.mul_comm]

/-- Each of the `p` abscissae admits at most two ordinates; infinity contributes one. -/
theorem cardinality_bound : Nat.card curve.Point ≤ 2*p + 1 := by
  exact (encoding_bound encode encode_injective).trans_eq (congrArg (fun t => 2*t+1) (ZMod.card p))

/-- No nonidentity rational point is annihilated by 2. -/
theorem rational_two_torsion {P : curve.Point} (hP : 2 • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    have he := eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using hP)
    have hy : y = -y := by
      simpa [shortWeierstrassSeven] using (WeierstrassCurve.Affine.Point.some.inj he).2
    have hy0 : y = 0 := by
      have hh : (2 : F) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp hh).resolve_left (by decide)
    apply False.elim
    apply seven_noncube (-x)
    have hh := short_eq h
    rw [hy0, zero_pow (by decide : 2 ≠ 0)] at hh
    linear_combination hh

/-- The secp256k1 group has the stated SEC 2 cardinality. -/
theorem curve_order : Nat.card curve.Point = n := by
  classical
  let := Fintype.ofFinite curve.Point
  have hdiv : n ∣ Nat.card curve.Point := generator_order ▸ addOrderOf_dvd_natCard generator
  have not_even : ¬2 ∣ Nat.card curve.Point := by
    intro he
    rw [Nat.card_eq_fintype_card] at he
    obtain ⟨P,hP⟩ := exists_prime_addOrderOf_dvd_card 2 he
    have hz : P = 0 := rational_two_torsion ((addOrderOf_eq_prime_iff.mp hP).1)
    simp [hz] at hP
  obtain ⟨k,hk⟩ := hdiv
  have hpos : 0 < Nat.card curve.Point := Nat.card_pos
  have hbound := cardinality_bound
  have hlt : 2*p+1 < 3*n := by decide
  have hmaximum : k < 3 := by
    by_contra! h
    have h' := Nat.mul_le_mul_left n h
    omega
  have hk2 : k ≠ 2 := by
    rintro rfl
    exact not_even ⟨n, by rw [hk, Nat.mul_comm]⟩
  have hk1 : k = 1 := by
    by_cases hz : k = 0
    · simp [hz] at hk
    · omega
  rw [hk, hk1, Nat.mul_one]

end TraceCriterion.Secp256k1
