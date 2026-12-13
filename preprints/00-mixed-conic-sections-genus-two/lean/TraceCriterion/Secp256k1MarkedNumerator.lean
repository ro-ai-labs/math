import TraceCriterion.Secp256k1MarkedReconstruction

/-! Reconstruction of a marked secp256k1 scale's reciprocal quartic from its signed ground trace. -/

namespace TraceCriterion.Secp256k1MarkedNumerator

open Secp256k1 MarkedScales Polynomial

/-- The measured first trace of the sextic at cubed scale `l³`. -/
noncomputable abbrev ground (l : F) := sexticTrace (7:F) (l^3)

/-- The marked count recovers the signed first trace, including the infinity character. -/
theorem ground_eq_marked (l : F) (hl : l ≠ 0) :
    ground l = 6*(marked 7 (StandardCollision.cubeScale l hl) : ℤ) - p - quadraticChar F l := by
  have hn (u : CubeOrbit F) : 7+(u.val:F) ≠ 0 := by
    obtain ⟨z,hz⟩ := u.property
    change z^3 = u.val at hz
    rw [← hz, Units.val_pow_eq_pow_val]
    intro h
    apply seven_noncube (-(z:F))
    linear_combination -h
  have h3 : 3 ∣ p-1 := ⟨(p-1)/3, by decide⟩
  have H := six_mul_marked (7:F) (StandardCollision.cubeScale l hl)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by simpa only [ZMod.card] using h3) (by decide) hn
  change 6*(marked 7 (StandardCollision.cubeScale l hl) : ℤ) =
    Fintype.card F + quadraticChar F (l^3) + ground l at H
  rw [ZMod.card, show l^3=l^2*l by ring, map_mul, quadraticChar_sq_one' hl, one_mul] at H
  exact (show ∀ a b c d : ℤ, a = b+c+d → d = a-b-c by omega) _ _ _ _ H

/-- Divisibility of the signed trace detects the nonsquare scales. -/
theorem three_dvd_ground_iff (l : F) (hl : l ≠ 0) : 3 ∣ ground l ↔ ¬ IsSquare l := by
  classical
  have hp : (p:ℤ) = 6*((p:ℤ)/6)+1 := by decide
  rw [ground_eq_marked l hl]
  by_cases hs : IsSquare l
  · simp only [(quadraticChar_one_iff_isSquare hl).mpr hs, hs, not_true_eq_false, iff_false]
    omega
  · simp only [quadraticChar_neg_one_iff_not_isSquare.mpr hs, hs, not_false_eq_true, iff_true]
    omega

/-- Second trace expressed in terms of the first. -/
def second (s : ℤ) : ℤ := if 3 ∣ s then s^2/3 - 2*p else 2*p - s^2

/-- Middle coefficient of the reciprocal quartic. -/
def middle (s : ℤ) : ℤ := if 3 ∣ s then p + s^2/3 else s^2 - p

/-- The reciprocal quartic specified by the signed ground trace. -/
noncomputable def numerator (s : ℤ) : ℤ[X] :=
  1 - C s*X + C (middle s)*X^2 - C ((p:ℤ)*s)*X^3 + C ((p:ℤ)^2)*X^4

/-- Newton's first two identities give the displayed middle coefficient in both cases. -/
theorem newton_eq (s : ℤ) : QuadraticTraceLift.newtonNumerator p s (second s) = numerator s := by
  have hm : (s^2-second s)/2 = middle s := by
    by_cases hd : 3 ∣ s
    · have hsq : 3 ∣ s^2 := by rw [sq]; exact dvd_mul_of_dvd_left hd s
      simp only [second, middle, ite_eq_left hd]
      omega
    · simp only [second, middle, ite_eq_right hd]
      omega
  simp only [QuadraticTraceLift.newtonNumerator, numerator, hm]

/-- Equality of ground point counts is equivalent to equality of the recovered quartics. -/
theorem ground_points_eq_iff (l m : F) :
    sexticPoints (7:F) (l^3) = sexticPoints (7:F) (m^3) ↔
      numerator (ground l) = numerator (ground m) := by
  have coeff_one (s : ℤ) : (numerator s).coeff 1 = -s := by
    simp only [numerator, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_C_mul, coeff_X,
      coeff_X_pow, Polynomial.coeff_one]
    norm_num
  constructor
  · intro h
    simp only [ground, sexticTrace, h]
  · intro h
    have H := congrArg (fun P : ℤ[X] => P.coeff 1) h
    simp only [coeff_one, neg_inj, ground, sexticTrace] at H
    omega

private theorem recover_square {s t : ℤ} (hs : s % 6 = 4)
    (ht12 : t ≡ 10 [ZMOD 12]) (htp : (t:F) = -(s:F)^2)
    (ht : |t| ≤ 4*(p:ℤ)) (hb : s^2 ≤ 4*(p:ℤ)) : t = second s := by
  rw [second, ite_eq_right (by omega : ¬3 ∣ s)]
  refine QuadraticTraceLift.unique_in_weil_interval (p:=p) (by decide) (by decide +kernel) ?_ ?_ ht ?_
  · apply ht12.trans
    have hmod : s%12 = 4 ∨ s%12 = 10 := by omega
    have hsq : s^2 ≡ 4 [ZMOD 12] := by
      rcases hmod with h | h
      · exact ((show s ≡ 4 [ZMOD 12] from h).pow 2).trans (by decide)
      · exact ((show s ≡ 10 [ZMOD 12] from h).pow 2).trans (by decide)
    exact (by decide : (10 : ℤ) ≡ 2-4 [ZMOD 12]).trans
      (((by decide : 2*(p:ℤ) ≡ 2 [ZMOD 12]).sub hsq).symm)
  · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, zero_sub, Int.cast_pow] using htp
  · rw [abs_le]
    constructor <;> linarith [sq_nonneg s, show (0:ℤ) ≤ p by positivity]

private theorem recover_nonsquare {s t : ℤ} (hs : 6 ∣ s)
    (ht12 : t ≡ 10 [ZMOD 12]) (htp : 3*(t:F) = (s:F)^2)
    (ht : |t| ≤ 4*(p:ℤ)) (hb : s^2 ≤ 12*(p:ℤ)) : t = second s := by
  rw [second, ite_eq_left (by omega : 3 ∣ s)]
  obtain ⟨k, hk⟩ := hs
  have hdiv : s^2/3 = 12*k^2 := by
    have h : s^2 = 3*(12*k^2) := by rw [hk]; ring
    omega
  have he : s^2 = 3*(s^2/3) := by rw [hdiv, hk]; ring
  refine QuadraticTraceLift.unique_in_weil_interval (p:=p) (by decide) (by decide +kernel) ?_ ?_ ht ?_
  · apply ht12.trans
    change 10%12 = (s^2/3-2*(p:ℤ))%12
    rw [hdiv, Int.sub_emod, show (2*(p:ℤ))%12 = 2 by decide]
    omega
  · apply mul_left_cancel₀ (by decide : (3:F) ≠ 0)
    have H := congrArg (Int.cast (R := F)) he
    simp only [Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at H
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_self, mul_zero, sub_zero, htp, H]
  · rw [abs_le]
    constructor <;> linarith [sq_nonneg s, show (0:ℤ) ≤ p by positivity]

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K]

/-- The measured second trace over the quadratic field. -/
noncomputable abbrev quadratic (l : F) :=
  sexticTrace (algebraMap F K (7:F)) (algebraMap F K (l^3))

/-- The quadratic Weil bound and the respective elliptic quotient bounds lift the
Cartier residues to a formula requiring only the measured ground trace. -/
theorem quadratic_eq (hK : Fintype.card K = p^2) {l : F} (hl : l ≠ 0) (hc1 : l^3 ≠ 1)
    (ht : |quadratic K l| ≤ 4*(p:ℤ))
    (hb : (ground l)^2 ≤ if quadraticChar F l = 1 then 4*(p:ℤ) else 12*p) :
    quadratic K l = second (ground l) := by
  obtain ⟨hm, hp, hn⟩ := Secp256k1MarkedReconstruction.residues K hK
    (pow_ne_zero 3 hl) hc1 ⟨l,rfl⟩
  have he : (l^3)^(p/6) = (quadraticChar F l : F) := by
    apply (Secp256k1MarkedReconstruction.sign_of_cube l).trans
    simpa only [ZMod.card] using (quadraticChar_eq_pow_of_char_ne_two'
      (by rw [ZMod.ringChar_zmod_n]; decide) l).symm
  have hprime : (p:ℤ) = 6*((p:ℤ)/6)+1 := by decide
  have hg := ground_eq_marked l hl
  have hchar := quadraticChar_dichotomy hl
  rcases hchar with h | h
  · rw [h, Int.cast_one] at he
    rw [h, ite_eq_left rfl] at hb
    rw [h] at hg
    apply recover_square (s:=ground l) (t:=quadratic K l) (by omega) hm (hp he) ht hb
  · rw [h, Int.cast_neg, Int.cast_one] at he
    rw [h, ite_eq_right (by decide : (-1:ℤ) ≠ 1)] at hb
    rw [h] at hg
    apply recover_nonsquare (s:=ground l) (t:=quadratic K l) (by omega) hm (hn he) ht hb

/-- Substitution of the actual mixed count determines the reciprocal Newton numerator. -/
theorem numerator_eq_marked (hK : Fintype.card K = p^2) {l : F} (hl : l ≠ 0) (hc1 : l^3 ≠ 1)
    (ht : |quadratic K l| ≤ 4*(p:ℤ))
    (hb : (ground l)^2 ≤ if quadraticChar F l = 1 then 4*(p:ℤ) else 12*p) :
    QuadraticTraceLift.newtonNumerator p (ground l) (quadratic K l) =
      numerator (6*(marked 7 (StandardCollision.cubeScale l hl) : ℤ) - p - quadraticChar F l) := by
  rw [quadratic_eq K hK hl hc1 ht hb, newton_eq, ground_eq_marked l hl]

end TraceCriterion.Secp256k1MarkedNumerator
