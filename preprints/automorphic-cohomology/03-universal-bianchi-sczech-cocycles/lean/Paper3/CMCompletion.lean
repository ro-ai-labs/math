module
public import Paper3.CMZetaSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-! Completion of the Weierstrass zeta series. The quasi-period at l is
the constant value of ζ(z+l) − ζ(z) away from the lattice. Its unique
real-linear extension cancels precisely this difference. -/

@[expose] public section
noncomputable section
namespace Paper20
open PeriodPair Filter


private lemma translate_away (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice)
    (l : L.lattice) : z + l ∉ L.lattice := by
  intro h
  exact hz (by simpa using sub_mem h l.2)

private lemma same_difference (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice)
    (l : L.lattice) :
    cmZeta L (z+l) - cmZeta L z =
      cmZeta L (L.ω₁/2+l) - cmZeta L (L.ω₁/2) := by
  let f (w : ℂ) := cmZeta L (w+l) - cmZeta L w
  have hd (w : ℂ) (hw : w ∉ L.lattice) : HasDerivAt f 0 w := by
    have hh := (cmZeta_hasDerivAt L _ (translate_away L w hw l)).comp_add_const w (l:ℂ)
    simpa [f,Pi.sub_def,L.weierstrassP_add_coe] using hh.sub (cmZeta_hasDerivAt L w hw)
  have hc : IsPreconnected ((L.lattice : Set ℂ)ᶜ) := by
    refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
    exact countable_of_Lindelof_of_discrete (X := L.lattice)
  exact L.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero (f := f) hc
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz L.ω₁_div_two_notMem_lattice

private def quasiPeriod (L : PeriodPair) : L.lattice →+ ℂ where
  toFun l := cmZeta L (L.ω₁/2+l) - cmZeta L (L.ω₁/2)
  map_zero' := by simp
  map_add' l m := by
    have hh := same_difference L _ (translate_away L _ L.ω₁_div_two_notMem_lattice l) m
    rw [Submodule.coe_add,← add_assoc,← hh]
    abel

/-- Interpolate the two quasi-periods on the real basis of the period pair. -/
def cmCorrection (L : PeriodPair) : ℂ →ₗ[ℝ] ℂ :=
  L.basis.constr ℝ fun i => cmZeta L (L.ω₁/2+L.basis i) - cmZeta L (L.ω₁/2)

/-- The real-linear correction is the quasi-period at every lattice vector. -/
theorem cmZeta_add (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) (l : L.lattice) :
    cmZeta L (z+l) = cmZeta L z + cmCorrection L l := by
  let f := ((cmCorrection L).restrictScalars ℤ).comp L.lattice.subtype
  have he : f = (quasiPeriod L).toIntLinearMap := by
    refine L.latticeBasis.ext fun i => ?_
    have hi : (L.latticeBasis i : ℂ) = L.basis i := by fin_cases i <;> simp
    change cmCorrection L (L.latticeBasis i) =
      cmZeta L (L.ω₁/2+(L.latticeBasis i : ℂ)) - cmZeta L (L.ω₁/2)
    rw [hi]
    exact L.basis.constr_basis ℝ _ i
  rw [add_comm (cmZeta L z),← sub_eq_iff_eq_add,same_difference L z hz l]
  exact (DFunLike.congr_fun he l).symm

/-- Any real-linear correction producing a periodic function agrees with
the interpolant, since their restrictions to the real basis coincide. -/
theorem cmCorrection_unique (L : PeriodPair) (f : ℂ →ₗ[ℝ] ℂ)
    (hf : ∀ z : ℂ, z ∉ L.lattice → ∀ l : L.lattice,
      cmZeta L (z+l) - f (z+l) = cmZeta L z - f z) : f = cmCorrection L := by
  refine L.basis.ext fun i => ?_
  have hi : L.basis i ∈ L.lattice := by
    fin_cases i
    · simpa using L.ω₁_mem_lattice
    · simpa using L.ω₂_mem_lattice
  let l : L.lattice := ⟨L.basis i,hi⟩
  have hh := hf _ L.ω₁_div_two_notMem_lattice l
  rw [cmZeta_add L _ L.ω₁_div_two_notMem_lattice l,map_add] at hh
  change f l = cmCorrection L l
  linear_combination -hh

/-- The periodic completion of ζ off the lattice, with value zero at the origin. -/
def cmCompleted (L : PeriodPair) (z : ℂ) : ℂ := cmZeta L z - cmCorrection L z

theorem cmCompleted_neg (L : PeriodPair) (z : ℂ) :
    cmCompleted L (-z) = -cmCompleted L z := by
  rw [cmCompleted,cmCompleted,cmZeta_neg,map_neg]
  abel

theorem cmCompleted_zero (L : PeriodPair) : cmCompleted L 0 = 0 := by
  simpa [CharZero.eq_neg_self_iff] using cmCompleted_neg L 0

theorem cmCompleted_add (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) (l : L.lattice) :
    cmCompleted L (z+l) = cmCompleted L z := by
  rw [cmCompleted,cmCompleted,cmZeta_add L _ hz l,map_add]
  abel

theorem cmCompleted_double (L : PeriodPair) (z : ℂ) :
    cmCompleted L (2*z) - 2*cmCompleted L z = cmZeta L (2*z) - 2*cmZeta L z := by
  rw [cmCompleted,cmCompleted,two_mul z,map_add]
  ring

end Paper20
