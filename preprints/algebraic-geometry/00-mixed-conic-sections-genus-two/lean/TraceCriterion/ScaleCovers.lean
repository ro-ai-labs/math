import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-! The explicit maps between the sextics and elliptic curves of §4.4.
All coordinate identities hold over arbitrary fields with the indicated
constants invertible. The field may itself be a function field. -/

namespace TraceCriterion.ScaleCovers

variable {K : Type*} [Field K]

/-- The right hand side of the sextic family. -/
def sextic (c b x : K) : K := (b + x ^ 3) * (b + c * x ^ 3)

def coverR (t : K) : K := (4*t + 5)/(5*t + 4)
def coverS (t : K) : K := 2*(8*t^2 + 11*t + 8)/(5*t + 4)^2
def coverF (t : K) : K := (1+t)*(1+5*t/4)
def reciprocalParameter (t : K) : K := 4/(5*t)

theorem minus_one_first {b x v : K} (hv : v^2 = sextic (-1) b x) :
    v^2 = (-x^2)^3 + b^2 := by rw [hv, sextic]; ring

theorem minus_one_second {b x v : K} (hx : x ≠ 0) (hv : v^2 = sextic (-1) b x) :
    (b^2*v/x^3)^2 = (b^2/x^2)^3 - b^4 := by
  rw [div_pow, mul_pow, hv, sextic]
  field_simp
  ring

theorem niitsuma_model_change {b x v : K} (hx : x ≠ 0) (hb : b ≠ 0) :
    v^2 = sextic (-1) b x ↔ (b^2*v/x^3)^2 = (b/x)^6 - b^4 := by
  unfold sextic
  field_simp
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

private theorem four_ne (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  simpa only [show (4 : K) = 2*2 by norm_num] using mul_ne_zero h2 h2

/-- Vidunas–He identity used in both degree-five maps. -/
theorem cover_identity (t : K) (h2 : (2 : K) ≠ 0) (h : 5*t + 4 ≠ 0) :
    coverF t * coverS t ^ 2 = 1 + t^2 * coverR t ^ 3 := by
  unfold coverF coverR coverS
  generalize he : 5*t+4 = u at h ⊢
  field_simp [four_ne h2, h]
  rw [← he]
  ring

theorem reciprocal_identity {t : K} (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (ht : t ≠ 0) :
    coverF (reciprocalParameter t) = 4*coverF t/(5*t^2) := by
  unfold coverF reciprocalParameter
  field_simp [four_ne h2, h5, ht]
  ring

theorem sextic_scale {b x : K} (hb : b ≠ 0) (h2 : (2 : K) ≠ 0) :
    sextic (5/4) b x = b^2 * coverF (x^3/b) := by
  unfold sextic coverF
  field_simp [hb, four_ne h2]

theorem five_fourths_first {b x v : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0)
    (hv : v^2 = sextic (5/4) b x) (h : 5*(x^3/b) + 4 ≠ 0) :
    (v*coverS (x^3/b))^2 = (x^2*coverR (x^3/b))^3 + b^2 := by
  rw [mul_pow, hv, sextic_scale hb h2, mul_assoc, cover_identity _ h2 h]
  field_simp [hb]
  ring

theorem five_fourths_second {b x v : K} (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (hx : x ≠ 0) (hb : b ≠ 0) (hv : v^2 = sextic (5/4) b x)
    (h : 5*reciprocalParameter (x^3/b) + 4 ≠ 0) :
    let T := reciprocalParameter (x^3/b)
    let d := 4*b^2/5
    (d*v/x^3 * coverS T)^2 = (d/x^2 * coverR T)^3 + 4*b^4/5 := by
  dsimp only
  let t := x^3/b
  let T := reciprocalParameter t
  have ht : t ≠ 0 := div_ne_zero (pow_ne_zero _ hx) hb
  have hid := cover_identity T h2 h
  rw [reciprocal_identity h2 h5 ht] at hid
  change _ * coverS T ^ 2 = 1 + T^2 * coverR T ^ 3 at hid
  rw [mul_pow, div_pow, mul_pow, hv, sextic_scale hb h2]
  change ((4*b^2/5)^2*(b^2*coverF t)/(x^3)^2)*coverS T^2 =
    (4*b^2/5/x^2*coverR T)^3 + 4*b^4/5
  have hT : T = 4*b/(5*x^3) := by
    dsimp [T, reciprocalParameter, t]
    field_simp
  rw [hT] at hid ⊢
  dsimp only [t] at hid ⊢
  field_simp [hx,hb,h5] at hid ⊢
  linear_combination 4 * hid

/-- Change from the conic family to Koshelev's sextic, in both directions. -/
theorem koshelev_model_change {b x v a r : K} (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (hb : b ≠ 0) (ha : a^3 = -25/(2*b)) (hr : r^2 = 2) :
    v^2 = sextic (5/4) b x ↔ (25*r*v/b)^2 = 5*(2*(a*x)^6-45*(a*x)^3+250) := by
  have h25 : (25 : K) ≠ 0 := by convert mul_ne_zero h5 h5 using 1; norm_num
  have hscale : (25*r/b)^2 ≠ 0 := by
    have hr0 : r ≠ 0 := by rintro rfl; simp_all
    exact pow_ne_zero _ (div_ne_zero (mul_ne_zero h25 hr0) hb)
  have heq : 5*(2*(a*x)^6-45*(a*x)^3+250) = (25*r/b)^2 * sextic (5/4) b x := by
    simp only [mul_pow, show a^6 = (a^3)^2 by ring, ha, div_pow, hr, sextic]
    field_simp [h2, four_ne h2, hb]
    ring
  rw [heq, show 25*r*v/b = (25*r/b)*v by ring, mul_pow]
  exact (mul_right_inj' hscale).symm


/-- The two pairs of target rescalings in Koshelev's coordinates.  The
equations are cross-multiplied and the Koshelev ordinates have been divided
by the common square root of two, as in the ancillary comparison. -/
theorem koshelev_target_scalings {b x v a : K} (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (hx : x ≠ 0) (hb : b ≠ 0) (ha : a^3 = -25/(2*b))
    (h₁ : 5*(x^3/b)+4 ≠ 0) (h₂ : 5*reciprocalParameter (x^3/b)+4 ≠ 0) :
    let z := a*x
    let t := x^3/b
    let T := reciprocalParameter t
    let d := 4*b^2/5
    let X₁ := x^2 * coverR t
    let Y₁ := v * coverS t
    let X₂ := d/x^2 * coverR T
    let Y₂ := d*v/x^3 * coverS T
    5*z^2*(8*z^3-125) = 2*a^2*X₁*(25*(z^3-10)) ∧
    (25*v/b)*(16*z^6-275*z^3+2500) = (Y₁/b)*(625*(z^3-10)^2) ∧
    (2*a^2*b^2)*25*(z^3-8) = 25*X₂*(z^2*(2*z^3-25)) ∧
    (2*b^2)*(25*v/b)*(4*z^6-55*z^3+400) = (-5*Y₂)*(z^3*(2*z^3-25)^2) := by
  let t := x^3/b
  let T := reciprocalParameter t
  let q := -25*t/2
  have ht : t ≠ 0 := div_ne_zero (pow_ne_zero _ hx) hb
  have hq : (a*x)^3 = q := by dsimp [t,q]; rw [mul_pow,ha]; ring
  have hq6 : (a*x)^6 = q^2 := by rw [← hq]; ring
  have hR : 5*(8*q-125) = 50*(q-10)*coverR t ∧
      25*(16*q^2-275*q+2500) = coverS t*625*(q-10)^2 := by
    change 5*t+4 ≠ 0 at h₁
    unfold coverR coverS
    generalize he : 5*t+4 = u at h₁ ⊢
    constructor <;> dsimp only [q] <;> field_simp [h2,h₁] <;> rw [← he] <;> ring
  have hT : 5*(q-8) = 2*(2*q-25)*coverR T ∧
      25*t*(4*q^2-55*q+400) = -2*coverS T*q*(2*q-25)^2 := by
    change 5*T+4 ≠ 0 at h₂
    unfold coverR coverS
    generalize he : 5*T+4 = u at h₂ ⊢
    constructor <;> field_simp [h₂] <;> rw [← he] <;>
      dsimp only [q,T,reciprocalParameter] <;> field_simp [h2,h5,ht] <;> ring
  dsimp only
  rw [hq6,hq, mul_pow]
  change _ ∧ _ ∧ _ = 25*(4*b^2/5/x^2*coverR T)*(a^2*x^2*(2*q-25)) ∧
    _ = (-5)*((4*b^2/5)*v/x^3*coverS T)*(q*(2*q-25)^2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination a^2*x^2*hR.1
  · linear_combination (v/b)*hR.2
  · linear_combination (norm := (field_simp [hx,h5]; ring)) (10*a^2*b^2)*hT.1
  · have H := hT.2
    change 25*(x^3/b)*_ = _ at H
    linear_combination (norm := (field_simp [hx,hb,h5]; ring)) (2*b^2*v/x^3)*H

section Differentials

variable {k : Type*} [Field k] [Algebra k K] (D : Derivation k K K)

private theorem deriv_four : D 4 = 0 := D.map_natCast 4
private theorem deriv_five : D 5 = 0 := D.map_natCast 5

theorem coverR_derivation (t : K) :
    D (coverR t) = (-9)/(5*t+4)^2 * D t := by
  rw [coverR, D.leibniz_div]
  simp [D.leibniz, smul_eq_mul, deriv_four D, deriv_five D, div_eq_mul_inv, inv_pow]
  ring

theorem cover_differential_identity (t : K) (h2 : (2 : K) ≠ 0) (h : 5*t+4 ≠ 0) :
    2*coverR t + 3*t*((-9)/(5*t+4)^2) = (5/2)*coverS t := by
  unfold coverR coverS
  generalize he : 5*t+4 = u at h ⊢
  field_simp [h2, h]
  rw [← he]
  ring

/-- The numerators of the two pulled-back differentials on the minus-one
model, with the factor multiplying the original ordinate on the right. -/
theorem minus_one_differentials {b x : K} (hx : x ≠ 0) (dx : D x = 1) (db : D b = 0) :
    D (-x^2) = -2*x ∧ D (b^2/x^2) = (-2)*(b^2/x^3) := by
  simp [D.leibniz_div, D.leibniz_pow, smul_eq_mul, dx, db]
  field_simp

theorem five_fourths_first_differential {b x : K} (h2 : (2 : K) ≠ 0)
    (dx : D x = 1) (db : D b = 0) (h : 5*(x^3/b)+4 ≠ 0) :
    D (x^2 * coverR (x^3/b)) = (5/2)*x*coverS (x^3/b) := by
  have H := cover_differential_identity _ h2 h
  rw [D.leibniz, coverR_derivation, D.leibniz_div_const _ _ db]
  simp [D.leibniz_pow, smul_eq_mul, dx]
  linear_combination x*H

theorem five_fourths_second_differential {b x : K} (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (hx : x ≠ 0) (hb : b ≠ 0) (dx : D x = 1) (db : D b = 0)
    (h : 5*reciprocalParameter (x^3/b)+4 ≠ 0) :
    let T := reciprocalParameter (x^3/b)
    let d := 4*b^2/5
    D (d/x^2 * coverR T) = (-5/2)*(d/x^3 * coverS T) := by
  let T := reciprocalParameter (x^3/b)
  let d := 4*b^2/5
  change D (d/x^2 * coverR T) = (-5/2)*(d/x^3 * coverS T)
  have Hd : D d = 0 := by simp [d, D.leibniz_div, D.leibniz, D.leibniz_pow, db, deriv_four D, deriv_five D]
  have HT : D T = -3*T/x := by
    have he : T = 4*b/(5*x^3) := by dsimp [T,reciprocalParameter]; field_simp
    rw [he]
    simp [D.leibniz_div, D.leibniz, D.leibniz_pow, dx, db, smul_eq_mul, deriv_four D, deriv_five D]
    field_simp [hx,h5]
  have H := cover_differential_identity T h2 h
  rw [D.leibniz, coverR_derivation, HT, D.leibniz_div]
  simp [smul_eq_mul, D.leibniz_pow, Hd, dx]
  linear_combination (norm := (field_simp [hx]; ring)) (-d/x^3)*H

/-- The two differential coefficients are independent over the constant
field, after dividing out their shared nonzero scalar. -/
theorem pullback_coefficients_independent {x : K} (dx : D x = 1) (a b : k)
    (h : algebraMap k K a * x + algebraMap k K b = 0) : a = 0 ∧ b = 0 := by
  have ha := congrArg D h
  simp [D.leibniz, smul_eq_mul, dx] at ha
  exact ⟨ha, by simpa [ha] using h⟩

end Differentials


section AbscissaDegree

open Polynomial IntermediateField

private noncomputable def cubic (a c : K) : K[X] := C a * X^3 + C c

private theorem cubic_degree {a : K} (ha : a ≠ 0) (c : K) : (cubic a c).natDegree = 3 := by
  rw [cubic, natDegree_add_C, natDegree_C_mul_X_pow _ _ ha]

private theorem cubic_ne_zero {a : K} (ha : a ≠ 0) (c : K) : cubic a c ≠ 0 := by
  intro h
  have H := cubic_degree ha c
  simp [h] at H

private theorem X_coprime_cubic (a c : K) (hc : c ≠ 0) : IsCoprime X (cubic a c) := by
  refine ⟨C c⁻¹*(-C a * X^2), C c⁻¹, ?_⟩
  calc
    _ = C c⁻¹ * C c := by unfold cubic; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]

private theorem coprime_cubics (a c e f : K) (h : e*c-a*f ≠ 0) :
    IsCoprime (cubic a c) (cubic e f) := by
  let k := (e*c-a*f)⁻¹
  refine ⟨C k * C e, -C k * C a, ?_⟩
  calc
    _ = C k * C (e*c-a*f) := by simp only [cubic, map_sub, map_mul]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h, map_one]

private noncomputable def polyFraction (p q : K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q

private theorem reduced_degree (p q : K[X]) (hq : q ≠ 0) (h : IsCoprime p q) :
    Module.finrank K⟮polyFraction p q⟯ (RatFunc K) = max p.natDegree q.natDegree := by
  classical
  have hg : GCDMonoid.gcd p q = 1 := by
    rw [← normalize_gcd, normalize_eq_one]
    exact h.isUnit_of_dvd' (gcd_dvd_left p q) (gcd_dvd_right p q)
  rw [RatFunc.finrank_eq_max_natDegree, polyFraction, RatFunc.num_div, RatFunc.denom_div _ hq, hg]
  simp [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))]

/-- The reduced fraction for the abscissa on the first degree-five map. -/
noncomputable def firstAbscissa (b : K) : RatFunc K :=
  polyFraction (X^2 * cubic 4 (5*b)) (cubic 5 (4*b))

/-- The reduced fraction for the abscissa on the second degree-five map. -/
noncomputable def secondAbscissa (b : K) : RatFunc K :=
  polyFraction (C (b^2/25) * cubic 25 (16*b)) (X^2 * cubic 1 b)

private theorem first_abscissa_fraction {b : K} (hb : b ≠ 0) (x : K) :
    x^2 * coverR (x^3/b) = x^2 * (4*x^3+5*b)/(5*x^3+4*b) := by
  unfold coverR
  rw [show 4*(x^3/b)+5 = (4*x^3+5*b)/b by field_simp,
      show 5*(x^3/b)+4 = (5*x^3+4*b)/b by field_simp, div_div_div_cancel_right₀ hb, mul_div_assoc]

private theorem second_abscissa_fraction {b x : K} (hb : b ≠ 0) (hx : x ≠ 0) (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) :
    (4*b^2/5)/x^2 * coverR (reciprocalParameter (x^3/b)) =
    (b^2/25)*(25*x^3+16*b)/(x^2*(x^3+b)) := by
  have ht : reciprocalParameter (x^3/b) = 4*b/(5*x^3) := by unfold reciprocalParameter; field_simp
  have h4 : 4*(4*b/(5*x^3))+5 = (25*x^3+16*b)/(5*x^3) := by field_simp; ring
  have hh : 5*(4*b/(5*x^3))+4 = (20*(x^3+b))/(5*x^3) := by field_simp; ring
  rw [ht, coverR, h4, hh, div_div_div_cancel_right₀ (mul_ne_zero h5 (pow_ne_zero _ hx))]
  have h20 : (20 : K) ≠ 0 := by convert mul_ne_zero (four_ne h2) h5 using 1; norm_num
  have h25 : (25 : K) ≠ 0 := by convert mul_ne_zero h5 h5 using 1; norm_num
  by_cases hxb : x^3+b = 0
  · simp [hxb]
  · field_simp [hx,h20,h25,hxb,h5]
    ring

theorem firstAbscissa_eq {b : K} (hb : b ≠ 0) :
    firstAbscissa b = RatFunc.X^2 * coverR (RatFunc.X^3/RatFunc.C b) := by
  rw [first_abscissa_fraction ((_root_.map_ne_zero RatFunc.C).mpr hb)]
  simp [firstAbscissa, polyFraction, cubic, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_ofNat]

theorem secondAbscissa_eq {b : K} (hb : b ≠ 0) (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) :
    secondAbscissa b = (4*(RatFunc.C b)^2/5)/RatFunc.X^2 *
      coverR (reciprocalParameter (RatFunc.X^3/RatFunc.C b)) := by
  rw [second_abscissa_fraction ((_root_.map_ne_zero RatFunc.C).mpr hb) RatFunc.X_ne_zero
    (by simpa only [map_ofNat] using (_root_.map_ne_zero (RatFunc.C (K := K))).mpr h2)
    (by simpa only [map_ofNat] using (_root_.map_ne_zero (RatFunc.C (K := K))).mpr h5)]
  simp [secondAbscissa, polyFraction, cubic, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_ofNat]

theorem firstAbscissa_degree {b : K} (hb : b ≠ 0) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) :
    Module.finrank K⟮firstAbscissa b⟯ (RatFunc K) = 5 := by
  have h4 := four_ne h2
  have hc : IsCoprime (cubic 4 (5*b)) (cubic 5 (4*b)) := by
    apply coprime_cubics
    replace h3 := mul_ne_zero (mul_ne_zero h3 h3) hb
    convert h3 using 1; ring
  rw [firstAbscissa, reduced_degree _ _ (cubic_ne_zero h5 _)
    ((X_coprime_cubic 5 (4*b) (mul_ne_zero h4 hb)).pow_left.mul_left hc),
    natDegree_mul (pow_ne_zero _ X_ne_zero) (cubic_ne_zero h4 _)]
  simp [cubic_degree h4, cubic_degree h5]

theorem secondAbscissa_degree {b : K} (hb : b ≠ 0) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) :
    Module.finrank K⟮secondAbscissa b⟯ (RatFunc K) = 5 := by
  have h25 : (25 : K) ≠ 0 := by convert mul_ne_zero h5 h5 using 1; norm_num
  have h16 : (16 : K) ≠ 0 := by convert mul_ne_zero (four_ne h2) (four_ne h2) using 1; norm_num
  have hs : b^2/25 ≠ 0 := div_ne_zero (pow_ne_zero _ hb) h25
  have hc : IsCoprime (cubic 25 (16*b)) (cubic 1 b) := by
    apply coprime_cubics
    convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h3 h3) hb) using 1; ring
  have hn := (X_coprime_cubic 25 (16*b) (mul_ne_zero h16 hb)).symm.pow_right (n := 2)
  have hd := mul_ne_zero (pow_ne_zero 2 (X_ne_zero (R := K))) (cubic_ne_zero one_ne_zero b)
  rw [secondAbscissa, reduced_degree _ _ hd
      ((isCoprime_mul_unit_left_left (hs.isUnit.map C) _ _).mpr (hn.mul_right hc)),
    natDegree_C_mul hs, cubic_degree h25,
    natDegree_mul (pow_ne_zero 2 X_ne_zero) (cubic_ne_zero one_ne_zero b)]
  simp [cubic_degree one_ne_zero]

/-- The two abscissae of the minus-one maps have function-field degree two. -/
theorem minus_one_abscissa_degrees {b : K} (hb : b ≠ 0) :
    Module.finrank K⟮-(RatFunc.X : RatFunc K)^2⟯ (RatFunc K) = 2 ∧
    Module.finrank K⟮(RatFunc.C b)^2/RatFunc.X^2⟯ (RatFunc K) = 2 := by
  constructor
  · have H := reduced_degree (-(X : K[X])^2) 1 one_ne_zero isCoprime_one_right
    have he : polyFraction (-(X : K[X])^2) 1 = -(RatFunc.X : RatFunc K)^2 := by
      simp [polyFraction,RatFunc.algebraMap_X]
    rw [← he]
    simpa using H
  · have H := reduced_degree (C (b^2)) (X^2) (pow_ne_zero 2 X_ne_zero)
        (isCoprime_one_left.of_isCoprime_of_dvd_left ((pow_ne_zero 2 hb).isUnit.map C).dvd)
    have he : polyFraction (C (b^2)) (X^2) = RatFunc.C b ^ 2 / RatFunc.X ^ 2 := by
      simp [polyFraction,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
    rw [← he]
    simpa using H

/-- Applying the tower law to both abscissa projections of degree two
identifies the degree of the field extension of the cover with the degree
of its rational abscissa. -/
theorem cover_degree_of_quadratic_projections (A B E L : Type*) [Field A] [Field B]
    [Field E] [Field L] [Algebra A B] [Algebra B L] [Algebra A L] [IsScalarTower A B L]
    [Algebra A E] [Algebra E L] [IsScalarTower A E L]
    (hs : Module.finrank B L = 2) (ht : Module.finrank A E = 2) :
    Module.finrank E L = Module.finrank A B := by
  have H := (Module.finrank_mul_finrank A B L).trans (Module.finrank_mul_finrank A E L).symm
  rw [hs,ht] at H
  omega

end AbscissaDegree

end TraceCriterion.ScaleCovers
