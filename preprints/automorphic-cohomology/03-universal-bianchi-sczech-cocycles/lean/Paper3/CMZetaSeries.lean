module
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! The ordinary Weierstrass zeta series and its derivative.
The term indexed by 0 is 1/z under the convention 0⁻¹ = 0.
All statements about the analytic derivative exclude lattice points. -/

@[expose] public section
noncomputable section
namespace Paper20
open PeriodPair Filter


/-- The two correction terms remove the constant and linear terms
in the expansion at zero of every nonzero lattice summand. -/
def cmZeta (L : PeriodPair) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, (1/(z-l) + 1/(l:ℂ) + z/(l:ℂ)^2)

private lemma cmZeta_bound (r : ℝ) (hr : 0 < r) (z l : ℂ)
    (hz : ‖z‖ < r) (hl : 2*r ≤ ‖l‖) :
    ‖1/(z-l) + 1/l + z/l^2‖ ≤ 2*r^2 * ‖l‖^(-3:ℝ) := by
  have hp : 0 < ‖l‖ := by linarith
  have h₀ : l ≠ 0 := norm_pos_iff.mp hp
  have h₁ : z - l ≠ 0 := sub_ne_zero.mpr (by rintro rfl; linarith)
  have he : 1/(z-l) + 1/l + z/l^2 = z^2 / ((z-l)*l^2) := by
    field_simp
    ring
  have hd : ‖l‖/2 ≤ ‖z-l‖ := by
    rw [norm_sub_rev]
    exact le_trans (by linarith) (norm_sub_norm_le l z)
  rw [he,norm_div,norm_mul,norm_pow,norm_pow]
  calc
    _ ≤ r^2 / ((‖l‖/2)*‖l‖^2) := by gcongr
    _ = 2*r^2 / ‖l‖^3 := by field
    _ = _ := by norm_cast

theorem cmZeta_hasSumLocallyUniformly (L : PeriodPair) :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) =>
      1/(z-l) + 1/(l:ℂ) + z/(l:ℂ)^2) (cmZeta L) := by
  refine L.hasSumLocallyUniformly_aux _ (fun r l => 2*r^2 * ‖l‖^(-3:ℝ))
    (fun _ _ => (ZLattice.summable_norm_rpow L.lattice _ (by simp; norm_num)).mul_left _)
    fun r hr => eventually_atTop.mpr ⟨2*r,?_⟩
  rintro _ h z hz l rfl
  exact cmZeta_bound r hr z l hz h

theorem cmZeta_hasSum (L : PeriodPair) (z : ℂ) :
    HasSum (fun l : L.lattice => 1/(z-l) + 1/(l:ℂ) + z/(l:ℂ)^2) (cmZeta L z) :=
  (cmZeta_hasSumLocallyUniformly L).hasSum

theorem cmZeta_neg (L : PeriodPair) (z : ℂ) : cmZeta L (-z) = -cmZeta L z := by
  unfold cmZeta
  rw [← (Equiv.neg L.lattice).tsum_eq, ← tsum_neg]
  congr with l
  simp only [Equiv.neg_apply,NegMemClass.coe_neg,neg_sub_neg,neg_sq,div_neg,neg_div]
  rw [← neg_sub z (l:ℂ),div_neg]
  ring

private lemma cmZeta_term (L : PeriodPair) (l : L.lattice) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (fun w : ℂ => 1/(w-l) + 1/(l:ℂ) + w/(l:ℂ)^2)
      (-(1/(z-l)^2 - 1/(l:ℂ)^2)) z := by
  have hn : z - l ≠ 0 := sub_ne_zero.mpr (fun h => hz (h.symm ▸ l.2))
  have hd := ((((hasDerivAt_id' z).sub_const (l:ℂ)).inv hn).add_const (1/(l:ℂ))).add
    ((hasDerivAt_id' z).div_const ((l:ℂ)^2))
  rw [neg_sub,sub_eq_neg_add]
  simpa only [one_div,neg_div,Pi.inv_apply,Pi.add_def] using hd

theorem cmZeta_hasDerivAt (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (cmZeta L) (-(℘[L] z)) z := by
  let f (s : Finset L.lattice) (w : ℂ) :=
    ∑ l ∈ s, (1/(w-l) + 1/(l:ℂ) + w/(l:ℂ)^2)
  have h (s : Finset L.lattice) (w : ℂ) (hw : w ∉ L.lattice) :
      HasDerivAt (f s) (-(∑ l ∈ s, (1/(w-l)^2 - 1/(l:ℂ)^2))) w := by
    rw [← Finset.sum_neg_distrib]
    exact HasDerivAt.fun_sum fun l _ => cmZeta_term L l w hw
  have hd : ∀ᶠ s in atTop, DifferentiableOn ℂ (f s) L.latticeᶜ :=
    .of_forall fun s w hw => (h s w hw).differentiableAt.differentiableWithinAt
  have hu : TendstoLocallyUniformlyOn f (cmZeta L) atTop L.latticeᶜ :=
    (cmZeta_hasSumLocallyUniformly L).tendstoLocallyUniformlyOn
  have ho := L.isClosed_lattice.isOpen_compl
  have he : Set.EqOn (deriv (cmZeta L)) (-℘[L]) L.latticeᶜ := by
    refine (hu.deriv hd ho).unique ?_
    refine L.hasSumLocallyUniformly_weierstrassP.tendstoLocallyUniformlyOn.neg.congr ?_
    exact fun s w hw => (h s w hw).deriv.symm
  rw [show -(℘[L] z) = deriv (cmZeta L) z from (he hz).symm]
  exact ((hu.differentiableOn hd ho).differentiableAt (ho.mem_nhds hz)).hasDerivAt

end Paper20
