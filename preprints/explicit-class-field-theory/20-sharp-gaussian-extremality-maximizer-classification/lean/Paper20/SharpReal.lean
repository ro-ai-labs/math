import Paper20.ClosedFormsAndClassification

/-!
The generic splitting bound when the product of the two lengths is at
least four. On each interval the sum of the lengths has an affine upper
bound. After clearing the positive denominator it suffices to check the
two endpoints of that interval.
-/

namespace Paper20

/-- Cutoffs in the squared modulus for the eleven small envelope values.
Below each cutoff a comparison of the two remainder bounds suffices.
At and above it the proof checks the reduced columns directly. -/
def gridCut (m : ℤ) : ℤ :=
  [0,18,32,85,85,324,386,722,1090,1250,1682,2026].getD m.toNat 0

private lemma split_endpoints (t a b p q s u v : ℝ)
    (ht : 0 < t) (ha : a ≤ t) (hb : t ≤ b)
    (hp : 0 ≤ p) (hs : s ≤ p * t + q)
    (hl : (p * a + q) * a + u < v * a)
    (hr : (p * b + q) * b + u < v * b) :
    s + u / t < v := by
  have chord : t^2 ≤ (a + b) * t - a * b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ ht]
  have h1 := mul_le_mul_of_nonneg_right hs ht.le
  have h2 := mul_le_mul_of_nonneg_left chord hp
  rcases le_total (p * (a + b) + q) v with h | h
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)]
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb)]

/-- Bound the contribution of the two remainders and the translation
term in the generic split. The lengths and the modulus are unsquared. -/
theorem sharp_real (x y B : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hb : 49 ≤ B)
    (hlo : 4 ≤ x*y) (hhi : (x^2 + y^2)^2 ≤ 2*B^2) :
    3/4*(x+y) + B/(2*(x*y)) < (B+3)/5 := by
  rw [show B/(2*(x*y)) = (B/2)/(x*y) by ring]
  have ht : 0 < x*y := by linarith
  by_cases h : x*y ≤ 8
  · -- (x−1)(y−1) ≥ 0 gives the affine bound x+y ≤ xy+1.
    apply split_endpoints (x*y) 4 8 (3/4) (3/4) _ (B/2) _ ht hlo h
    · norm_num
    · nlinarith
    · linarith
    · linarith
  · -- A tangent at x+y = 10 gives a bound valid up to the largest possible product.
    have hsq : x^2 + y^2 ≤ 71/50*B := by
      nlinarith [sq_nonneg (x^2 + y^2 - 71/50*B)]
    have htop : x*y ≤ 71/100*B := by nlinarith [sq_nonneg (x-y)]
    apply split_endpoints (x*y) 8 (71/100*B) (3/40) (3/80*(71/50*B+100))
      _ (B/2) _ ht (by linarith) htop
    · norm_num
    · nlinarith [sq_nonneg (x+y-10)]
    · linarith
    · nlinarith [sq_nonneg (B-49)]

end Paper20
