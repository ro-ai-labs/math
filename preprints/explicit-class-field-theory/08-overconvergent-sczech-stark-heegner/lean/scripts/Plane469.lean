import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Paper 08. The plane cubic at discriminant 469

These are polynomial identities and finite local certificates. The three
roots satisfy Vieta's relations. For the slope computations we work on
the open set of ordinary chords and use the doubled ordinate to avoid
denominators. The descent of the curve and the local-to-global arguments
are in the manuscript.
-/

namespace Plane469

section Roots

variable {R : Type*} [CommRing R]

def quad (a b c t : R) : R := a*t^2 + b*t + c
def xAt (t : R) : R := quad (-33) 11 163 t
def zAt (U V t : R) : R := quad V (3*U+V) (-U-4*V) t

theorem centered (U V t : R) :
    zAt U V t = U*(3*t-1) + V*(t^2+t-4) := by
  unfold zAt quad
  ring

theorem lift_curve (t : R) (ht : t^3 - t^2 - 5*t + 4 = 0) :
    (-24*xAt t - 147)^2 =
      4*((xAt t)^3 + 7*(xAt t)^2 - 490*xAt t + 6762) + 49 := by
  unfold xAt quad
  linear_combination (-4 * (-35937*t^3 + 191664*t + 81191)) * ht

structure Roots (r s t : R) : Prop where
  sum : r+s+t = 1
  pair : r*s + s*t + t*r = -5
  prod : r*s*t = -4

variable {r s t : R}

/-- Norm of a quadratic expression, calculated from its three conjugates. -/
theorem Roots.norm (h : Roots r s t) (a b c : R) :
    quad a b c r * quad a b c s * quad a b c t =
      16*a^3 + 20*a^2*b + 33*a^2*c + 7*a*b*c + 11*a*c^2 +
      b*c^2 + c^3 - 4*a*b^2 - 5*b^2*c - 4*b^3 := by
  calc
    _ = a^3*(r*s*t)^2 + a^2*b*(r*s+s*t+t*r)*(r*s*t) +
        a^2*c*(r*s+s*t+t*r)^2 + a*b*c*(r+s+t)*(r*s+s*t+t*r) +
        a*c^2*(r+s+t)^2 + b*c^2*(r+s+t) + c^3 +
        (r+s+t)*(r*s*t)*(-2*a^2*c+a*b^2) +
        (r*s+s*t+t*r)*(-2*a*c^2+b^2*c) + (r*s*t)*(-3*a*b*c+b^3) := by
      unfold quad
      ring
    _ = _ := by rw [h.sum, h.pair, h.prod]; ring

theorem Roots.trace (h : Roots r s t) (a b c : R) :
    quad a b c r + quad a b c s + quad a b c t = 11*a+b+3*c := by
  calc
    _ = a*((r+s+t)^2-2*(r*s+s*t+t*r)) + b*(r+s+t) + 3*c := by
      unfold quad
      ring
    _ = _ := by rw [h.sum, h.pair]; ring

theorem Roots.trace_mul (h : Roots r s t) (a b c d e f : R) :
    quad a b c r * quad d e f r + quad a b c s * quad d e f s +
      quad a b c t * quad d e f t =
      55*a*d + 4*(a*e+b*d) + 11*(a*f+b*e+c*d) + (b*f+c*e) + 3*c*f := by
  have p₂ : r^2+s^2+t^2 = 11 := by
    simpa only [quad, one_mul, zero_mul, add_zero, mul_one, mul_zero] using
      h.trace 1 0 0
  have p₃ : r^3+s^3+t^3 = 4 := by
    calc
      _ = (r+s+t)^3-3*(r+s+t)*(r*s+s*t+t*r)+3*(r*s*t) := by ring
      _ = _ := by rw [h.sum, h.pair, h.prod]; ring
  have p₄ : r^4+s^4+t^4 = 55 := by
    calc
      _ = (r^2+s^2+t^2)^2 - 2*(r*s+s*t+t*r)^2 + 4*(r+s+t)*(r*s*t) := by ring
      _ = _ := by rw [p₂, h.pair, h.sum, h.prod]; ring
  unfold quad
  linear_combination a*d*p₄ + (a*e+b*d)*p₃ + (a*f+b*e+c*d)*p₂ + (b*f+c*e)*h.sum

theorem Roots.x_sum (h : Roots r s t) :
    xAt r + xAt s + xAt t = 137 := by
  unfold xAt
  rw [h.trace]
  ring

theorem Roots.x_factor (h : Roots r s t) (X : R) :
    (X-xAt r)*(X-xAt s)*(X-xAt t) = X^3-137*X^2-2254*X+1372 := by
  have aux (y : R) : X-xAt y = quad 33 (-11) (X-163) y := by
    unfold xAt quad
    ring
  rw [aux, aux, aux, h.norm]
  ring

def normZ (U V : R) : R := -61*U^3+69*U^2*V+97*U*V^2+16*V^3
def traceZZ (U V : R) : R := 96*U^2 + 66*U*V + 26*V^2
def traceZX (U V : R) : R := 319*U - 374*V
def form (U V W : R) : R :=
  normZ U V + 4*traceZZ U V*W - traceZX U V*W^2 + 731*W^3

theorem Roots.norm_trace (h : Roots r s t) (U V : R) :
    zAt U V r + zAt U V s + zAt U V t = 0 ∧
    zAt U V r * zAt U V s * zAt U V t = normZ U V ∧
    (zAt U V r)^2 + (zAt U V s)^2 + (zAt U V t)^2 = traceZZ U V ∧
    zAt U V r*xAt r + zAt U V s*xAt s + zAt U V t*xAt t = traceZX U V := by
  unfold zAt xAt normZ traceZZ traceZX
  rw [h.trace, h.norm, sq (quad _ _ _ r), sq (quad _ _ _ s), sq (quad _ _ _ t),
      h.trace_mul, h.trace_mul]
  exact ⟨by ring, by ring, by ring, by ring⟩

end Roots

section Chords

variable {K : Type*} [Field K] [CharZero K]

/-- The two secants through P give its abscissa without using the slope sum. -/
theorem chord_product (X Y x₁ x₂ x₃ b₂ b₃ : K)
    (h₂ : X ≠ x₂) (h₃ : X ≠ x₃)
    (hY : 4*Y^2 = 4*(X^3+7*X^2-490*X+6762)+49)
    (hf : (X-x₁)*(X-x₂)*(X-x₃) = X^3-137*X^2-2254*X+1372)
    (l₂ : 2*b₂*(X-x₂) = -24*x₂-147-2*Y)
    (l₃ : 2*b₃*(X-x₃) = 2*Y-24*x₃-147) :
    (b₂-12)*(b₃-12) = x₁-X := by
  have a : 2*b₂*(X-x₂)-24*(X-x₂) = -2*Y-24*X-147 := by linear_combination l₂
  have b : 2*b₃*(X-x₃)-24*(X-x₃) = 2*Y-24*X-147 := by linear_combination l₃
  apply mul_left_cancel₀ (show 4*(X-x₂)*(X-x₃) ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h₂)) (sub_ne_zero.mpr h₃))
  calc
    _ = (2*b₂*(X-x₂)-24*(X-x₂)) * (2*b₃*(X-x₃)-24*(X-x₃)) := by ring
    _ = _ := by rw [a,b]; linear_combination 4*hf - hY

/-- At the third secant use X₂ = X(P − R₃) and the chord formula for its
ordinate. The pole exclusion is needed only for this direct affine proof. -/
theorem slope_sum (X Y X₂ x₁ x₂ x₃ b₁ b₂ b₃ : K)
    (hx : x₁+x₂+x₃=137) (hne : X₂ ≠ x₁)
    (hp : (b₂-12)*(b₃-12) = x₁-X)
    (hX : X₂ = b₃^2-7-X-x₃)
    (l₁ : 2*b₁*(X₂-x₁) = -2*Y-2*b₃*(X₂-X)-24*x₁-147)
    (l₂ : 2*b₂*(X-x₂) = -24*x₂-147-2*Y) :
    b₁+b₂+b₃ = 12 := by
  apply mul_left_cancel₀ (show 2*(X₂-x₁) ≠ 0 from
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
  linear_combination l₁ - l₂ + 2*(b₂-12)*hX - 2*(b₂-12)*hx + 2*(b₃+12)*hp

theorem abscissa (X X₂ X₃ x₁ x₂ x₃ b₁ b₂ b₃ : K)
    (hx : x₁+x₂+x₃=137) (hb : b₁+b₂+b₃=12)
    (h₁ : b₁^2 = 7+x₁+X₂+X₃)
    (h₂ : b₂^2 = 7+x₂+X₃+X)
    (h₃ : b₃^2 = 7+x₃+X+X₂) :
    X = x₁-b₂*b₃-12*b₁ := by
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  linear_combination h₁ - h₂ - h₃ + (b₂+b₃-b₁+12)*hb - hx

end Chords

section Plane

variable {R : Type*} [CommRing R]

/-- Substitution in the linear equation for the two secants. -/
theorem slope_elimination (X x₁ x₂ x₃ z₁ z₂ z₃ : R)
    (hx : x₁+x₂+x₃=137) (hz : z₁+z₂+z₃=0)
    (hX : X = x₁-(4+z₂)*(4+z₃)-12*(4+z₁)) :
    ((4+z₂)+(4+z₃))*X - (4+z₂)*x₂ - (4+z₃)*x₃ + 12*(x₂+x₃) + 147 =
      z₁*z₂*z₃ + 4*(z₁^2+z₂^2+z₃^2) - (z₁*x₁+z₂*x₂+z₃*x₃) + 731 := by
  have ax : x₁ = 137-x₂-x₃ := by linear_combination hx
  have az : z₁ = -z₂-z₃ := by linear_combination hz
  rw [hX, ax, az]
  ring

theorem Roots.eliminate {r s t : R} (h : Roots r s t) (U V X : R)
    (hX : X = xAt r - (4+zAt U V s)*(4+zAt U V t) - 12*(4+zAt U V r))
    (hline : ((4+zAt U V s)+(4+zAt U V t))*X =
      (4+zAt U V s)*xAt s + (4+zAt U V t)*xAt t - 12*(xAt s+xAt t) - 147) :
    form U V 1 = 0 := by
  obtain ⟨hz, hn, hzz, hzx⟩ := h.norm_trace U V
  have eq := slope_elimination X _ _ _ _ _ _ h.x_sum hz hX
  rw [hn, hzz, hzx, hline] at eq
  unfold form
  linear_combination -eq

/-- In the centered coordinates the two secants already imply the
affine cubic. No division by a sum of slopes is needed. -/
theorem Roots.from_secants {K : Type*} [Field K] [CharZero K]
    {r s t : K} (h : Roots r s t) (U V X Y : K)
    (h₂ : X ≠ xAt s) (h₃ : X ≠ xAt t)
    (hY : 4*Y^2 = 4*(X^3+7*X^2-490*X+6762)+49)
    (l₂ : 2*(4+zAt U V s)*(X-xAt s) = -24*xAt s-147-2*Y)
    (l₃ : 2*(4+zAt U V t)*(X-xAt t) = 2*Y-24*xAt t-147) :
    form U V 1 = 0 := by
  have hp := chord_product X Y _ _ _ _ _ h₂ h₃ hY (h.x_factor X) l₂ l₃
  apply h.eliminate U V X
  · have hz := (h.norm_trace U V).1
    linear_combination hp + 12*hz
  · apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
    linear_combination l₂ + l₃

def G (u v w : R) : R :=
  v^3+(3*w-14*u)*v^2+(12*u^2+8*u*w+12*w^2)*v-5*u^3-u^2*w+24*u*w^2-5*w^3

theorem coordinate_change (u v w : R) :
    form (-u-v-2*w) (6*u+v+w) (-2*u-w) = 49*G u v w := by
  unfold form normZ traceZZ traceZX G
  ring

theorem homogenize (U V W : R) :
    form (U*W) (V*W) W = W^3 * form U V 1 := by
  unfold form normZ traceZZ traceZX
  ring

/-- In the chart [U : V : 1], the two secants give a point on G. -/
theorem Roots.to_plane {K : Type*} [Field K] [CharZero K]
    {r s t : K} (h : Roots r s t) (U V X Y u v w : K)
    (h₂ : X ≠ xAt s) (h₃ : X ≠ xAt t)
    (hY : 4*Y^2 = 4*(X^3+7*X^2-490*X+6762)+49)
    (l₂ : 2*(4+zAt U V s)*(X-xAt s) = -24*xAt s-147-2*Y)
    (l₃ : 2*(4+zAt U V t)*(X-xAt t) = 2*Y-24*xAt t-147)
    (hU : -u-v-2*w = U*(-2*u-w)) (hV : 6*u+v+w = V*(-2*u-w)) :
    G u v w = 0 := by
  have eq := coordinate_change u v w
  rw [hU, hV, homogenize, h.from_secants U V X Y h₂ h₃ hY l₂ l₃, mul_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (by norm_num)

/-- The adjugate clears the inverse with denominator seven. -/
theorem inverse_change (u v w : R) :
    let U := -u-v-2*w
    let V := 6*u+v+w
    let W := -2*u-w
    U+V-W = 7*u ∧ -4*U+3*V+11*W = 7*v ∧ -2*U-2*V-5*W = 7*w := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

theorem splitting_point (t : R) (ht : t^3-t^2-5*t+4=0) :
    G 1 (3*t^2+2*t-5) (-2) = 0 := by
  unfold G
  linear_combination (27*t^3+81*t^2-63*t-178)*ht

/-- Coefficients of Fisher's second ternary cubic in the table for 49379 b 2. -/
def fisher (u v w : R) : R :=
  u^3+5*v^3+9*w^3-6*u^2*v-9*u^2*w-v^2*u-19*v^2*w-12*w^2*u+28*w^2*v-14*u*v*w

theorem fisher_change (u v w : R) :
    G (63*u-44*v+222*w) (85*u+131*v+73*w) (-59*u+21*v+92*w) =
    3308393*fisher u v w := by
  unfold G fisher
  ring

theorem fisher_inverse (u v w : R) :
    let a := 63*u-44*v+222*w
    let b := 85*u+131*v+73*w
    let c := -59*u+21*v+92*w
    10519*a+8710*b-32294*c = 3308393*u ∧
    -12127*a+18894*b+14271*c = 3308393*v ∧
    9514*a+1273*b+11993*c = 3308393*w := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

def det₃ (a b c d e f g h i : ℤ) : ℤ :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

theorem change_determinants :
    det₃ (-1) (-1) (-2) 6 1 1 (-2) 0 (-1) = -7 ∧
    det₃ 63 (-44) 222 85 131 73 (-59) 21 92 = 3308393 := by
  decide

theorem twist_translation (t : R) :
    4*((t-22)^3 + 67*(t-22)^2 - 10*67^2*(t-22)) + 79*67^3-1 =
    4*(t^3+t^2-46386*t+6949429) := by
  ring

def disc (a b c : R) : R :=
  a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c

def dDisc (a b c da db dc : R) : R :=
  2*a*da*b^2 + 2*a^2*b*db - 12*b^2*db - 12*a^2*da*c - 4*a^3*dc -
  54*c*dc + 18*(da*b*c + a*db*c + a*b*dc)

theorem repeated_root (v a b c : R)
    (hv : v^3+a*v^2+b*v+c=0) (hd : 3*v^2+2*a*v+b=0) :
    disc a b c = 0 := by
  have hc : c = 2*v^3+a*v^2 := by linear_combination hv - v*hd
  have hb : b = -3*v^2-2*a*v := by linear_combination hd
  unfold disc
  rw [hc,hb]
  ring

theorem repeated_root_deriv (v a b c da db dc : R)
    (hv : v^3+a*v^2+b*v+c=0) (hd : 3*v^2+2*a*v+b=0)
    (hu : da*v^2+db*v+dc=0) : dDisc a b c da db dc = 0 := by
  have hc : c = 2*v^3+a*v^2 := by linear_combination hv - v*hd
  have hb : b = -3*v^2-2*a*v := by linear_combination hd
  have hdc : dc = -da*v^2-db*v := by linear_combination hu
  unfold dDisc
  rw [hc,hb,hdc]
  ring

def D (u : R) : R :=
  -19123*u^6+45610*u^5+235333*u^4-263514*u^3-14850*u^2+648*u-8991

def D' (u : R) : R :=
  -114738*u^5+228050*u^4+941332*u^3-790542*u^2-29700*u+648

theorem disc_affine (u : R) :
    disc (3-14*u) (12*u^2+8*u+12) (-5*u^3-u^2+24*u-5) = D u ∧
    dDisc (3-14*u) (12*u^2+8*u+12) (-5*u^3-u^2+24*u-5)
      (-14) (24*u+8) (-15*u^2-2*u+24) = D' u := by
  unfold disc dDisc D D'
  exact ⟨by ring, by ring⟩

/-- A Bézout identity suffices to exclude repeated affine discriminant roots
without computing the second discriminant. -/
theorem bezout (u : R) :
    (-466714346669407341804*u^4 + 531045009417597807694*u^3 +
      4705497392599614620186*u^2 - 82885840012669973028*u - 3637134288906856169040)
      * D u +
    (77785724444901223634*u^5 - 119428442251256494679*u^4 -
      1129608462724892514314*u^3 + 284465783304152435937*u^2 +
      1165812714181418178789*u - 28827939153810373407) * D' u =
    2^3*3^7*11^3*67^5*1013^3 := by
  unfold D D'
  ring

theorem affine_singular (u v : R) (h : G u v 1 = 0)
    (hu : -14*v^2+(24*u+8)*v-15*u^2-2*u+24=0)
    (hv : 3*v^2+2*(3-14*u)*v+(12*u^2+8*u+12)=0) :
    (2^3*3^7*11^3*67^5*1013^3 : R) = 0 := by
  have he : v^3+(3-14*u)*v^2+(12*u^2+8*u+12)*v+(-5*u^3-u^2+24*u-5)=0 := by
    unfold G at h
    linear_combination h
  have h₁ := repeated_root _ _ _ _ he hv
  have h₂ := repeated_root_deriv _ _ _ _ (-14) (24*u+8) (-15*u^2-2*u+24) he hv
    (by linear_combination hu)
  rw [(disc_affine u).1] at h₁
  rw [(disc_affine u).2] at h₂
  rw [← bezout u, h₁, h₂, mul_zero, mul_zero, zero_add]

theorem affine_expansion (u v h : R) :
    G (u+h) v 1 = G u v 1 + (-14*v^2+(24*u+8)*v-15*u^2-2*u+24)*h +
      (12*v-15*u-1)*h^2 - 5*h^3 ∧
    G u (v+h) 1 = G u v 1 + (3*v^2+2*(3-14*u)*v+(12*u^2+8*u+12))*h +
      (3*v+3-14*u)*h^2 + h^3 := by
  unfold G
  exact ⟨by ring, by ring⟩

theorem infinity_singular (v : R) (h : G 1 v 0 = 0)
    (hv : 3*v^2-28*v+12=0) : (13*1471 : R) = 0 := by
  unfold G at h
  have hd := repeated_root v (-14) 12 (-5) (by linear_combination h)
    (by linear_combination hv)
  unfold disc at hd
  linear_combination -hd

/-- The two linear coefficients at (1 : v : 0). -/
theorem infinity_expansion (v h : R) :
    G 1 (v+h) 0 = G 1 v 0 + (3*v^2-28*v+12)*h + (3*v-14)*h^2 + h^3 ∧
    G 1 v h = G 1 v 0 + (3*v^2+8*v-1)*h + (12*v+24)*h^2 - 5*h^3 := by
  unfold G
  exact ⟨by ring, by ring⟩

def lift67 (s : R) : R := -335*s^3-268*s^2-93*s-19

theorem substitution67 (s : R) :
    G (33+67*s) 19 1 = 67^2*lift67 s ∧
    lift67 s = -26*s-19 + 67*(-5*s^3-4*s^2-s) := by
  unfold G lift67
  exact ⟨by ring, by ring⟩

end Plane

abbrev GoodPoint (q v : ℤ) : Prop :=
  G 1 v 0 % q = 0 ∧ ((3*v^2-28*v+12) % q ≠ 0 ∨ (3*v^2+8*v-1) % q ≠ 0)

theorem simple_roots :
    GoodPoint 2 1 ∧ GoodPoint 3 1 ∧ GoodPoint 11 7 ∧
    GoodPoint 13 4 ∧ GoodPoint 1013 467 ∧ GoodPoint 1471 860 := by
  decide

theorem simple_root67 : lift67 (7:ℤ) % 67 = 0 ∧ (-26:ℤ) % 67 ≠ 0 := by
  decide

#print axioms centered
#print axioms lift_curve
#print axioms Roots.norm
#print axioms Roots.trace
#print axioms Roots.trace_mul
#print axioms Roots.x_sum
#print axioms Roots.x_factor
#print axioms Roots.norm_trace
#print axioms chord_product
#print axioms slope_sum
#print axioms abscissa
#print axioms slope_elimination
#print axioms Roots.eliminate
#print axioms Roots.from_secants
#print axioms coordinate_change
#print axioms homogenize
#print axioms Roots.to_plane
#print axioms inverse_change
#print axioms splitting_point
#print axioms fisher_change
#print axioms fisher_inverse
#print axioms change_determinants
#print axioms twist_translation
#print axioms repeated_root
#print axioms repeated_root_deriv
#print axioms disc_affine
#print axioms bezout
#print axioms affine_singular
#print axioms affine_expansion
#print axioms infinity_singular
#print axioms infinity_expansion
#print axioms substitution67
#print axioms simple_roots
#print axioms simple_root67

end Plane469
