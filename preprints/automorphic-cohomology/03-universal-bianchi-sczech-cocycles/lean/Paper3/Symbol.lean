import Paper3.Kernel

namespace Paper3.Kernel
open scoped Classical ComplexConjugate
noncomputable section

variable {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]

/-- The shifted symbol. Arguments a,b,c,d are in row-major order. -/
def phi (k : Kernel R E) (a b c d : R) (x y : E) : ℂ :=
  if c = 0 then -k.K (k.ι a * k.ι b) x y
  else k.H a c x y - k.K (k.ι a / k.ι c) x y -
    k.K (k.ι d / k.ι c) (a • x + c • y) (b • x + d • y)

theorem K_add (k : Kernel R E) (q r : ℂ) (x y : E) :
    k.K (q+r) x y = k.K q x y + k.K r x y := by
  simp only [K,map_add]
  ring

theorem K_sub (k : Kernel R E) (q r : ℂ) (x y : E) :
    k.K (q-r) x y = k.K q x y - k.K r x y := by
  simp only [K,map_sub]
  ring

end
end Paper3.Kernel
