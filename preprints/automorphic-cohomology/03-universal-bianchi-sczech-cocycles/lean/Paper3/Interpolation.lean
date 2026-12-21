import Paper3.RatioDefs

/-! Quadratic interpolation at the three roots of the Weierstrass cubic.
The same weights give the reciprocal expansion and the endpoint cancellation. -/
namespace Paper3
noncomputable section

/-- Distinct roots of x³ − A x − B. -/
structure CubicRoots (A B : ℂ) (e : Fin 3 → ℂ) : Prop where
  inj : Function.Injective e
  root : ∀ i, e i ^ 3 - A * e i - B = 0

def lagrange (A : ℂ) (e : Fin 3 → ℂ) (u : ℂ) (j : Fin 3) : ℂ :=
  (e j - u) / (3 * e j ^ 2 - A)

namespace CubicRoots
variable {A B : ℂ} {e : Fin 3 → ℂ} (h : CubicRoots A B e)
include h

private theorem secant (i j : Fin 3) (hne : i ≠ j) :
    e i ^ 2 + e i * e j + e j ^ 2 - A = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (h.inj.ne hne))
  linear_combination h.root i - h.root j

theorem root_sum : e 0 + e 1 + e 2 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (h.inj.ne (show (1 : Fin 3) ≠ 2 by decide)))
  linear_combination h.secant 0 1 (by decide) - h.secant 0 2 (by decide)

private theorem basis (x : ℂ) :
    (x^2 + x*e 0 + e 0^2 - A = (x-e 1)*(x-e 2)) ∧
    (x^2 + x*e 1 + e 1^2 - A = (x-e 0)*(x-e 2)) ∧
    (x^2 + x*e 2 + e 2^2 - A = (x-e 0)*(x-e 1)) := by
  refine ⟨?_,?_,?_⟩
  · linear_combination (x-e 1)*h.root_sum + h.secant 0 1 (by decide)
  · linear_combination (x-e 0)*h.root_sum + h.secant 1 0 (by decide)
  · linear_combination (x-e 0)*h.root_sum + h.secant 2 0 (by decide)

private theorem denominators :
    (3*e 0^2 - A = (e 0-e 1)*(e 0-e 2)) ∧
    (3*e 1^2 - A = (e 1-e 0)*(e 1-e 2)) ∧
    (3*e 2^2 - A = (e 2-e 0)*(e 2-e 1)) := by
  refine ⟨?_,?_,?_⟩
  · linear_combination (h.basis (e 0)).1
  · linear_combination (h.basis (e 1)).2.1
  · linear_combination (h.basis (e 2)).2.2

theorem simple (i : Fin 3) : 3 * e i ^ 2 - A ≠ 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := h.denominators
  fin_cases i <;> simp only [Fin.isValue,Fin.reduceFinMk,h₀,h₁,h₂] <;>
    exact mul_ne_zero (sub_ne_zero.mpr (h.inj.ne (by decide)))
      (sub_ne_zero.mpr (h.inj.ne (by decide)))

theorem factor (x : ℂ) : x^3 - A*x - B = (x-e 0)*(x-e 1)*(x-e 2) := by
  linear_combination h.root 0 + (x-e 0)*(h.basis x).1

/-- Interpolate the linear polynomial x − u in the quadratic Lagrange basis. -/
theorem interpolate (u x : ℂ) :
    ∑ i, lagrange A e u i * (x^2+x*e i+e i^2-A) = x-u := by
  obtain ⟨h₀,h₁,h₂⟩ := h.denominators
  obtain ⟨q₀,q₁,q₂⟩ := h.basis x
  have h01 : e 0 - e 1 ≠ 0 := sub_ne_zero.mpr (h.inj.ne (by decide))
  have h02 : e 0 - e 2 ≠ 0 := sub_ne_zero.mpr (h.inj.ne (by decide))
  have h12 : e 1 - e 2 ≠ 0 := sub_ne_zero.mpr (h.inj.ne (by decide))
  rw [Fin.sum_univ_three,q₀,q₁,q₂]
  simp only [lagrange,h₀,h₁,h₂,← neg_sub (e 0) (e 1),← neg_sub (e 0) (e 2),
    ← neg_sub (e 1) (e 2)]
  field_simp
  ring

theorem moments (u : ℂ) :
    (∑ i, lagrange A e u i) = 0 ∧ (∑ i, lagrange A e u i * e i) = 1 := by
  have expand (x : ℂ) :
      (∑ i, lagrange A e u i) * x^2 + x * (∑ i, lagrange A e u i * e i) +
        (∑ i, lagrange A e u i * (e i^2 - A)) = x-u := by
    rw [← h.interpolate u x,Finset.sum_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · linear_combination (expand 1 + expand (-1))/2 - expand 0
  · linear_combination (expand 1 - expand (-1))/2

/-- Partial fractions on the Weierstrass cubic, even at x = u. -/
theorem reciprocal (u x y z : ℂ) (hc : y^2 = 4*x^3 - 4*A*x - 4*B)
    (hx : ∀ i, x ≠ e i) :
    (∑ i, lagrange A e u i * (z + y/(2*(x-e i)))) = (y/(2*(x-u)))⁻¹ := by
  have hy : y ≠ 0 := by
    intro he
    have hz : x^3-A*x-B = 0 := by rw [he] at hc; linear_combination -hc/4
    rw [h.factor] at hz
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hx 0)) (sub_ne_zero.mpr (hx 1)))
      (sub_ne_zero.mpr (hx 2)) hz
  have he (i : Fin 3) : y/(2*(x-e i)) * y = 2*(x^2+x*e i+e i^2-A) := by
    rw [div_mul_eq_mul_div,div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hx i)))]
    linear_combination hc + 4 * h.root i
  rw [inv_div,eq_div_iff hy,Finset.sum_mul]
  simp only [mul_assoc,add_mul,he,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,(h.moments u).1,zero_mul,zero_add,← h.interpolate u x,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end CubicRoots
end
end Paper3
