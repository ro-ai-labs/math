import TraceCriterion.SexticTraceCoefficients

/-! A single coefficient determines both complementary Cartier entries of the marked sextic. -/

namespace TraceCriterion.SingleCartierCoefficient

open Polynomial SexticTraceCoefficients

variable {F : Type*} [Field F]

/-- The branch polynomial in the variable `U = x³`. -/
noncomputable def quadratic (b c : F) : F[X] := (C b + X) * (C b + C c * X)

/-- The coefficient of `Uʲ` in the normalized power `((1+U)(1+cU))ʰ`. -/
noncomputable def H (c : F) (h j : ℕ) : F := (quadratic 1 c ^ h).coeff j

private theorem scale_coeff {f g : F[X]} {a : F} (ha : a ≠ 0) {n h j : ℕ}
    (hj : j ≤ n*h) (hs : f.comp (C a * X) = C (a^n) * g) :
    (f^h).coeff j = a^(n*h-j) * (g^h).coeff j := by
  apply mul_right_cancel₀ (pow_ne_zero j ha)
  calc
    (f^h).coeff j*a^j = ((f^h).comp (C a * X)).coeff j := comp_C_mul_X_coeff.symm
    _ = a^(n*h)*(g^h).coeff j := by
      rw [pow_comp, hs, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul]
    _ = a^(n*h-j)*(g^h).coeff j*a^j := by
      rw [mul_right_comm _ _ (a^j), ← pow_add, Nat.sub_add_cancel hj]

/-- Scaling the parameter multiplies each coefficient by its complementary power of `b`. -/
theorem quadratic_coeff {h j : ℕ} {b : F} (c : F) (hb : b ≠ 0) (hj : j ≤ 2*h) :
    (quadratic b c ^ h).coeff j = b^(2*h-j) * H c h j := by
  apply scale_coeff hb hj
  simp [quadratic]
  ring

private theorem reflect_scaled (c : F) :
    (reflect 2 (quadratic 1 c)).comp (C c * X) = C (c^1) * quadratic 1 c := by
  unfold quadratic
  rw [show 2 = 1+1 by decide, reflect_mul _ _ (by compute_degree) (by compute_degree)]
  simp [reflect_add]
  ring

/-- Reflection exchanges the normalized entries and contributes a power of the scale. -/
theorem complementary_H (c : F) {h j : ℕ} (hc : c ≠ 0) (hj : j ≤ h) :
    H c h (2*h-j) = c^(h-j) * H c h j := by
  have hd : (quadratic (1 : F) c).natDegree ≤ 2 := by unfold quadratic; compute_degree
  have he : (reflect 2 (quadratic 1 c) ^ h).coeff j = H c h (2*h-j) := by
    rw [← reflect_pow _ hd, coeff_reflect, revAt_le (by omega), mul_comm h 2]
    rfl
  rw [← he]
  simpa only [one_mul, H] using
    (scale_coeff (h := h) hc (by simpa only [one_mul] using hj : j ≤ 1*h) (reflect_scaled c))

/-- Both coefficients of the branch polynomial are scalar multiples of the same normalized entry. -/
theorem quadratic_entries {h j : ℕ} {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) (hj : j ≤ h) :
    (quadratic b c ^ h).coeff j = b^(2*h-j) * H c h j ∧
    (quadratic b c ^ h).coeff (2*h-j) = b^j * c^(h-j) * H c h j := by
  refine ⟨quadratic_coeff c hb (by omega), ?_⟩
  rw [quadratic_coeff c hb (Nat.sub_le _ _), show 2*h-(2*h-j) = j by omega,
    complementary_H c hc hj, mul_assoc]

/-- Substitution of `x³` transfers the complementary coefficients to the sextic.
The index and the power may be chosen independently, subject to `j ≤ h`. -/
theorem entries {p h j : ℕ} [Fact p.Prime] {b c : ZMod p}
    (hb : b ≠ 0) (hc : c ≠ 0) (hj : j ≤ h) :
    (sextic b c ^ h).coeff (3*j) = b^(2*h-j) * H c h j ∧
    (sextic b c ^ h).coeff (3*(2*h-j)) = b^j * c^(h-j) * H c h j := by
  have he : expand (ZMod p) 3 (quadratic b c ^ h) = sextic b c ^ h := by
    simp [quadratic, sextic]
  simp only [← he, coeff_expand_mul' (by decide : 0 < 3)]
  exact quadratic_entries hb hc hj

end TraceCriterion.SingleCartierCoefficient
