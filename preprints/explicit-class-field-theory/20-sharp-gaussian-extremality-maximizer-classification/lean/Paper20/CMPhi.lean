import Paper20.CMTraceBasic

namespace Paper20
open Paper7 Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

/-- Both the regular term and its origin correction, in one expression. -/
def cmCost (L : PeriodPair) (q x y : ℂ) : ℂ :=
  conj q * cmFStar L x + q * cmDelta L x * ℘[L] y

/-- The finite product sum over all solutions of c t = x on the torus. -/
def cmProd (L : PeriodPair) (a c x y : ℂ) : ℂ :=
  (∑ p ∈ cmKer L c, cmZStar L (x/c+p) * cmZStar L (a*(x/c+p)+y)) / c

/-- Paper 03's shifted symbol, specialized to a square lattice. -/
def cmPhi (L : PeriodPair) (a b c d x y : ℂ) : ℂ :=
  if c = 0 then -cmCost L (a*b) x y
  else cmProd L a c x y - cmCost L (a/c) x y - cmCost L (d/c) (a*x+c*y) (b*x+d*y)

theorem cm_cost_neg (L : PeriodPair) (q x y : ℂ) :
    cmCost L (-q) x y = -cmCost L q x y := by
  rw [cmCost,cmCost,map_neg]
  ring

theorem cm_cost_even (L : PeriodPair) (q x y : ℂ) :
    cmCost L q (-x) y = cmCost L q x y := by
  simp [cmCost,cmFStar,cmDelta,cm_zstar_neg,L.weierstrassP_neg]

theorem cm_cost_even_right (L : PeriodPair) (q x y : ℂ) :
    cmCost L q x (-y) = cmCost L q x y := by
  rw [cmCost,cmCost,L.weierstrassP_neg]

theorem cm_cost_add (L : PeriodPair) (q r x y : ℂ) :
    cmCost L (q+r) x y = cmCost L q x y + cmCost L r x y := by
  simp only [cmCost,map_add]
  ring

end
end Paper20
