import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic

/-! Polynomial chart certificates for the four elliptic covers.
These identities can be used in finite characteristic without division by
any nonconstant polynomial. -/

namespace TraceCriterion.ScaleCoverCoefficients

open Polynomial

variable {K : Type*} [Field K]

/-- At the origin, the abscissa and ordinate of the map are
`X² A/V` and `y N/V²`. The two series units and their first
coefficients are recorded for coefficient extraction. -/
structure ClearedChart (f : K[X]) (D : K) where
  A : K[X]
  V : K[X]
  N : K[X]
  L : K
  a : K
  n : K
  v : K[X]
  w : K[X]
  curve : f * N^2 = (X^2*A)^3 * V + C D * V^4
  deriv : derivative (X^2*A) * V - X^2*A * derivative V = C L * X * N
  V_eq : V = 1 + X^3*v
  N_eq : N = C n + X^3*w
  A_coeff : A.coeff 0 = a
  leading : L*n = 2*a
  a_ne : a ≠ 0

noncomputable def firstSextic (c b : K) : K[X] := (C b + X^3) * (C b + C c * X^3)

noncomputable def reciprocalSextic (c b : K) : K[X] := (1 + C b * X^3) * (C c + C b * X^3)

noncomputable def minusOneFirst (b : K) : ClearedChart (firstSextic (-1) b) (b^2) where
  A := -1
  V := 1
  N := 1
  L := -2
  a := -1
  n := 1
  v := 0
  w := 0
  curve := by simp [firstSextic]; ring
  deriv := by simp [derivative_pow, map_ofNat]
  V_eq := by simp
  N_eq := by simp
  A_coeff := by simp
  leading := by ring
  a_ne := neg_ne_zero.mpr one_ne_zero

noncomputable def minusOneSecond {b : K} (hb : b ≠ 0) :
    ClearedChart (reciprocalSextic (-1) b) (-b^4) where
  A := C (b^2)
  V := 1
  N := C (b^2)
  L := 2
  a := b^2
  n := b^2
  v := 0
  w := 0
  curve := by simp [reciprocalSextic]; ring
  deriv := by simp [derivative_pow, map_ofNat]
  V_eq := by simp
  N_eq := by simp
  A_coeff := coeff_C_zero
  leading := rfl
  a_ne := pow_ne_zero _ hb


private noncomputable def standardSextic (k m : K) : K[X] :=
  C m * (1 + C k * X^3) * (1 + C (5*k/4) * X^3)

private noncomputable def fiveChart (k m s : K) (hs : s = m*k^2) (hs₀ : s ≠ 0)
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) :
    ClearedChart (standardSextic k m) (m*s^2) := by
  let A : K[X] := C (5*s/4) + C (s*k) * X^3
  let V : K[X] := 1 + C (5*k/4) * X^3
  let w : K[X] := C (11*s*k/8) + C (s*k^2) * X^3
  let N := C s + X^3*w
  have h4 : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; norm_num
  have h2' : (2 : RatFunc K) ≠ 0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (RatFunc.C (K := K))).mpr h2
  have h4' : (4 : RatFunc K) ≠ 0 := by convert mul_ne_zero h2' h2' using 1; norm_num
  have h8' : (8 : RatFunc K) ≠ 0 := by convert mul_ne_zero h4' h2' using 1; norm_num
  refine ⟨A,V,N,5/2,5*s/4,s,C (5*k/4),w,?_,?_,?_,rfl,?_,?_,div_ne_zero (mul_ne_zero h5 hs₀) h4⟩
  · apply RatFunc.algebraMap_injective K
    simp [A,V,N,w,standardSextic,hs,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_ofNat]
    field_simp [h4',h8']
    ring
  · apply RatFunc.algebraMap_injective K
    simp [A,V,N,w,RatFunc.algebraMap_X,RatFunc.algebraMap_C,derivative_pow,map_ofNat]
    field_simp [h2',h4',h8']
    ring
  · dsimp [V]
    ring
  · simp [A]
  · field_simp [h2,h4]
    ring

noncomputable def fiveFourthsFirst {b : K} (hb : b ≠ 0) (h2 : (2 : K) ≠ 0)
    (h5 : (5 : K) ≠ 0) : ClearedChart (firstSextic (5/4) b) (b^2) := by
  have hs : (1 : K) = b^2 * b⁻¹^2 := by field_simp
  have he : firstSextic (5/4) b = standardSextic b⁻¹ (b^2) := by
    apply RatFunc.algebraMap_injective K
    have hb' := (_root_.map_ne_zero (RatFunc.C (K := K))).mpr hb
    simp [firstSextic,standardSextic,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_ofNat]
    field_simp [hb']
  rw [he]
  simpa only [one_pow,mul_one] using fiveChart b⁻¹ (b^2) 1 hs one_ne_zero h2 h5

noncomputable def fiveFourthsSecond {b : K} (hb : b ≠ 0) (h2 : (2 : K) ≠ 0)
    (h5 : (5 : K) ≠ 0) : ClearedChart (reciprocalSextic (5/4) b) (4*b^4/5) := by
  let k := 4*b/5
  let s := 4*b^2/5
  have h4 : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; norm_num
  have hs : s = (5/4)*k^2 := by dsimp [s,k]; field_simp [h4,h5]
  have hs₀ : s ≠ 0 := div_ne_zero (mul_ne_zero h4 (pow_ne_zero _ hb)) h5
  have he : reciprocalSextic (5/4) b = standardSextic k (5/4) := by
    apply RatFunc.algebraMap_injective K
    have h5' : (5 : RatFunc K) ≠ 0 := by
      simpa only [map_ofNat] using (_root_.map_ne_zero (RatFunc.C (K := K))).mpr h5
    have h4' : (4 : RatFunc K) ≠ 0 := by
      simpa only [map_ofNat] using (_root_.map_ne_zero (RatFunc.C (K := K))).mpr h4
    simp [reciprocalSextic,standardSextic,k,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_ofNat]
    field_simp [h5',h4']
  have hd : 4*b^4/5 = (5/4)*s^2 := by dsimp [s]; field_simp [h4,h5]
  rw [he,hd]
  exact fiveChart k (5/4) s hs hs₀ h2 h5

end TraceCriterion.ScaleCoverCoefficients
