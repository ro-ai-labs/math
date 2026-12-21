import Paper3.Triple
import Paper3.Symbol

namespace Paper3.Kernel
variable {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]

/-- The determinant identities turn the three contributions of the common
sum into the two initial terms, two middle terms and two terminal terms. -/
theorem nondegenerate (k : Kernel R E) (a b c d e f g h : R)
    (hp : a*d-b*c=1) (hq : e*h-f*g=1) (hc : c ≠ 0) (hg : g ≠ 0) (hC : c*e+d*g ≠ 0)
    (x y : E) :
    k.phi (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) x y =
      k.phi a b c d x y + k.phi e f g h (a • x + c • y) (b • x + d • y) := by
  let A := a*e+b*g
  let C := c*e+d*g
  let D := c*f+d*h
  have t := k.triple a b c d e f g h hp hq hc hg hC x y
  have q₀ : k.ι g / (k.ι c * k.ι C) = k.ι a / k.ι c - k.ι A / k.ι C := by
    rw [div_sub_div _ _ (k.nz c hc) (k.nz C hC),← map_mul,← map_mul,← map_mul,← map_sub]
    congr 2
    dsimp only [A,C]
    linear_combination -g*hp
  have q₁ : k.ι C / (k.ι c * k.ι g) = k.ι d / k.ι c + k.ι e / k.ι g := by
    rw [div_add_div _ _ (k.nz c hc) (k.nz g hg),← map_mul,← map_mul,← map_mul,← map_add]
    simp only [C,add_comm]
  have q₂ : k.ι c / (k.ι g * k.ι C) = k.ι h / k.ι g - k.ι D / k.ι C := by
    rw [div_sub_div _ _ (k.nz g hg) (k.nz C hC),← map_mul,← map_mul,← map_mul,← map_sub]
    congr 2
    dsimp only [D,C]
    linear_combination -c*hq
  dsimp only at t
  rw [q₀,q₁,q₂,K_sub,K_add,K_sub] at t
  dsimp only [A,C,D] at t
  simp only [phi,ite_eq_right hc,ite_eq_right hg,ite_eq_right hC]
  rw [show e • (a • x + c • y) + g • (b • x + d • y) =
      (a*e+b*g) • x + (c*e+d*g) • y by module,
    show f • (a • x + c • y) + h • (b • x + d • y) =
      (a*f+b*h) • x + (c*f+d*h) • y by module]
  linear_combination -t

end Paper3.Kernel
