import TraceCriterion.ScaleCovers

/-! The involution and the elliptic quotient used for a general relative scale. -/
namespace TraceCriterion.RelativeQuotient

variable {K : Type*} [Field K]

def parameter (r : K) := r^3+(r^3)⁻¹
def normalized (A z : K) := z^6+A*z^3+1
def elliptic (A X : K) := X^3+9*X^2-6*(A-2)*X+(A-2)^2

/-- Coordinate normalization after adjoining a cube root of b and a square root of the scale. -/
theorem normalize_scale {b c r g x v : K} (hb : b≠0) (hr : r≠0)
    (hg : g^3=b) (hc : r^6=c) (hv : v^2 = ScaleCovers.sextic c b x) :
    (v/b)^2 = normalized (parameter r) (r*x/g) := by
  have g0 : g≠0 := by intro h; exact hb (by simp [← hg,h])
  subst b; subst c
  rw [div_pow,hv]
  unfold ScaleCovers.sextic normalized parameter
  field_simp [g0,hr]
  ring

/-- The excluded scale is exactly the one at which A reaches 2 or -2. -/
theorem parameter_nondegenerate {r : K} (hr : r≠0) (hc : r^6≠1) :
    parameter r ≠ 2 ∧ parameter r ≠ -2 := by
  have n : r^3≠0 := pow_ne_zero _ hr
  constructor <;> intro e <;> unfold parameter at e <;> field_simp [n] at e
  · have h : (r^3-1)^2=0 := by linear_combination e
    have := sub_eq_zero.mp (by simpa only [sq_eq_zero_iff] using h)
    exact hc (by rw [show r^6=(r^3)^2 by ring,this]; ring)
  · have h : (r^3+1)^2=0 := by linear_combination e
    have h' : r^3= -1 := eq_neg_of_add_eq_zero_left (by simpa only [sq_eq_zero_iff] using h)
    exact hc (by rw [show r^6=(r^3)^2 by ring,h']; ring)

def quotientX (z : K) := z+z⁻¹
def quotientY (z y : K) := (z+1)*y/z^2

/-- The reciprocal involution preserves the normalized curve and fixes both quotient coordinates. -/
theorem reciprocal_involution {A z y : K} (hz : z≠0) (hy : y^2=normalized A z) :
    (y/z^3)^2=normalized A z⁻¹ ∧ quotientX z⁻¹ = quotientX z ∧
    quotientY z⁻¹ (y/z^3) = quotientY z y := by
  refine ⟨?_,?_,?_⟩
  · rw [div_pow,hy]; unfold normalized; field_simp; ring
  · simp [quotientX,add_comm]
  · unfold quotientY; field_simp; ring

/-- The two invariant functions satisfy the quartic equation of the quotient. -/
theorem invariant_quartic {A z y : K} (hz : z≠0) (hy : y^2=normalized A z) :
    (quotientY z y)^2 = (quotientX z+2)*(quotientX z^3-3*quotientX z+A) := by
  unfold quotientY quotientX
  rw [div_pow,mul_pow,hy]
  unfold normalized
  field_simp; ring

/-- Direct elliptic-coordinate formula from the general normalized sextic. -/
theorem elliptic_quotient {A z y : K} (hz : z≠0) (hy : y^2=normalized A z) (hu : quotientX z+2 ≠ 0) :
    ((A-2)*quotientY z y/(quotientX z+2)^2)^2 =
       elliptic A ((A-2)/(quotientX z+2)) := by
  have h := invariant_quartic hz hy
  rw [div_pow,mul_pow,h]
  unfold elliptic
  field_simp [hu]
  ring

/-- The two radicals transform under a power q=6k+1 by explicit multipliers. -/
theorem radical_powers {q k : ℕ} (hq : q=6*k+1) (r g : K) :
    r^q = (r^2)^(3*k)*r ∧ g^q = (g^3)^(2*k)*g := by
  simp only [hq, pow_succ r (6*k), pow_succ g (6*k), ← pow_mul,
    show 2*(3*k)=6*k by omega, show 3*(2*k)=6*k by omega, and_self]

end TraceCriterion.RelativeQuotient
