import Paper3.CMAddition
import Paper20.CMCoordinates
import Paper20.CMAdditionAnalytic

/-! The completed functions on any complex torus. The real-linear
correction cancels in the three-term zeta difference. -/
namespace Paper20
open scoped PeriodPair

/-- The chord correction to additivity of the completed zeta function. -/
theorem cm_z_add_all (L : PeriodPair)
    (x y : ℂ) (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) (hne : ℘[L] x ≠ ℘[L] y) :
    cmZStar L (x+y) = cmZStar L x + cmZStar L y +
      (℘'[L] x - ℘'[L] y)/(2*(℘[L] x - ℘[L] y)) := by
  have hxy : x+y ∉ L.lattice :=
    fun h => hne ((cm_wp_fiber_all L x y hx hy).mpr (.inr h))
  rw [← sub_eq_iff_eq_add',eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)),
    ← neg_sub,← cm_chord_zeta L x y hx hy hxy]
  simp only [cmZStar,cmCompleted,hx,hy,hxy,ite_false,map_add]
  ring

end Paper20
