module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-! A primitive of −X satisfies the tangent duplication identity on
the square curve. The identity has no free additive constant because
its defect is both odd and locally constant on a connected open set. -/
namespace Paper20
open Complex

private lemma curve_deriv (D : Set ℂ) (X Y : ℂ → ℂ) (hopen : IsOpen D)
    (he : ∀ z ∈ D, (Y z)^2 = 4*(X z)^3-4*X z)
    (z : ℂ) (hz : z ∈ D) (hx : HasDerivAt X (Y z) z)
    (hy : DifferentiableAt ℂ Y z) (hne : Y z ≠ 0) :
    HasDerivAt Y (6*(X z)^2-2) z := by
  have ha := hy.hasDerivAt.fun_pow 2
  have hb := ((hx.fun_pow 3).const_mul 4).sub (hx.const_mul 4)
  have hc := ha.unique (hb.congr_of_eventuallyEq ((hopen.eventually_mem hz).mono he))
  norm_num at hc
  apply hy.hasDerivAt.congr_deriv
  apply mul_left_cancel₀ hne
  linear_combination hc / 2

/-- The tangent term in the duplication formula for an odd primitive of −X. -/
public theorem cm_zeta_dup (D : Set ℂ) (X Y F : ℂ → ℂ)
    (hopen : IsOpen D) (hcount : Dᶜ.Countable) (hneg : ∀ z ∈ D, -z ∈ D)
    (hX : ∀ z ∈ D, X (-z) = X z) (hY : ∀ z ∈ D, Y (-z) = -Y z)
    (hF : ∀ z, F (-z) = -F z)
    (hX' : ∀ z ∈ D, HasDerivAt X (Y z) z)
    (hY' : ∀ z ∈ D, DifferentiableAt ℂ Y z)
    (hne : ∀ z ∈ D, Y z ≠ 0)
    (he : ∀ z ∈ D, (Y z)^2 = 4*(X z)^3-4*X z)
    (hF' : ∀ z ∈ D, HasDerivAt F (-X z) z)
    (hF2 : ∀ z ∈ D, HasDerivAt F (-X (2*z)) (2*z))
    (hd : ∀ z ∈ D, X (2*z) = ((3*(X z)^2-1)/(Y z))^2-2*X z)
    (z : ℂ) (hz : z ∈ D) : F (2*z)-2*F z = (3*(X z)^2-1)/(Y z) := by
  let G (t : ℂ) := F (2*t) - 2*F t - (3*(X t)^2-1)/(Y t)
  have hg (t : ℂ) (ht : t ∈ D) : HasDerivAt G 0 t := by
    have hy := curve_deriv D X Y hopen he t ht (hX' t ht) (hY' t ht) (hne t ht)
    have hm := ((((hX' t ht).fun_pow 2).const_mul 3).sub_const 1).fun_div hy (hne t ht)
    have hu := (hF2 t ht).comp t ((hasDerivAt_id' t).const_mul 2)
    apply ((hu.sub ((hF' t ht).const_mul 2)).sub hm).congr_deriv
    rw [hd t ht]
    norm_num
    field_simp [hne t ht]
    ring
  have hconn : IsPreconnected D := by
    have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    simpa using (hcount.isConnected_compl_of_one_lt_rank hr).isPreconnected
  have hconst := hopen.is_const_of_deriv_eq_zero hconn
    (show DifferentiableOn ℂ G D from fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t ht).deriv) hz (hneg z hz)
  dsimp only [G] at hconst
  rw [mul_neg,hF,hF,hX z hz,hY z hz,div_neg] at hconst
  linear_combination hconst / 2

end Paper20
