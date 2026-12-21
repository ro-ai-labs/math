import Paper3.CMAddition
import Paper3.Distribution
import Paper3.FTrace
import Paper3.TorusBasic

/-! The functions on E, including their assigned values on the zero class. -/
namespace Paper3
open Paper20
open scoped PeriodPair Classical ComplexConjugate
noncomputable section

variable (L : PeriodPair)

/-- An arbitrary lift can be used to evaluate a periodic function. -/
private def liftPoint (x : Torus L) : ℂ := (proj_surjective L x).choose

private lemma lift_sub (z : ℂ) : liftPoint L (proj L z) - z ∈ L.lattice :=
  (proj_eq L _ _).mp (proj_surjective L _).choose_spec

def Z (x : Torus L) : ℂ := cmZStar L (liftPoint L x)
def wpStar (x : Torus L) : ℂ := ℘[L] (liftPoint L x)
def F₂ (x : Torus L) : ℂ := ((Z L x)^2 - wpStar L x)/2
def torusX (x : Torus L) : ℂ := wpStar L x - G L
def F (x : Torus L) : ℂ := F₂ L x + G L * delta x

theorem Z_proj (z : ℂ) : Z L (proj L z) = cmZStar L z :=
  cm_zstar_period L _ _ (lift_sub L z)

theorem wpStar_proj (z : ℂ) : wpStar L (proj L z) = ℘[L] z :=
  cm_x_period L _ _ (lift_sub L z)

theorem F₂_proj (z : ℂ) : F₂ L (proj L z) = cmFStar L z := by
  rw [F₂,Z_proj,wpStar_proj,cmFStar]

theorem torusX_proj (z : ℂ) : torusX L (proj L z) = X L z := by
  rw [torusX,wpStar_proj,X]

theorem delta_proj (z : ℂ) : delta (proj L z) = cmDelta L z := by
  simp [delta,cmDelta]

@[simp] theorem Z_zero : Z L 0 = 0 := by
  simpa [cmZStar] using Z_proj L 0

@[simp] theorem wpStar_zero : wpStar L 0 = 0 := by
  simpa using wpStar_proj L 0

@[simp] theorem F₂_zero : F₂ L 0 = 0 := by simp [F₂]

theorem Z_neg (x : Torus L) : Z L (-x) = -Z L x := by
  obtain ⟨z,rfl⟩ := proj_surjective L x
  rw [← map_neg,Z_proj,Z_proj,cm_zstar_neg]

theorem torusX_neg (x : Torus L) : torusX L (-x) = torusX L x := by
  obtain ⟨z,rfl⟩ := proj_surjective L x
  rw [← map_neg,torusX,torusX,wpStar_proj,wpStar_proj,L.weierstrassP_neg]

/-- Every new Gδ term cancels against exactly one shifted ℘ term. -/
theorem addition (t s : Torus L) :
    (Z L t + Z L s) * Z L (t+s) - Z L t * Z L s =
    F L t + F L s + F L (t+s) + delta t * torusX L s +
      delta s * torusX L t + delta (t+s) * torusX L t := by
  obtain ⟨u,rfl⟩ := proj_surjective L t
  obtain ⟨v,rfl⟩ := proj_surjective L s
  rw [← map_add]
  simp only [F,torusX,F₂_proj,Z_proj,wpStar_proj,delta_proj]
  have h := cm_frob_corrected L u v
  rw [add_comm v u] at h
  linear_combination h

end
end Paper3
