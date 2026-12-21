module

public import Paper3.CMCompletion
public import Paper3.CMDuplication
import Paper3.CMSurjective
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-! The Frobenius–Stickelberger identity follows by cancelling the
two poles on the torus. Differentiating in each variable gives the
chord formula with the denominator cleared, even at a ramified point. -/

namespace Paper20
open PeriodPair Complex Filter Topology
noncomputable section

/-- Subtracting the principal part leaves a germ with no linear term. -/
public theorem cm_zeta_regular (L : PeriodPair) :
    HasDerivAt (fun z : ℂ => cmZeta L z - 1/z) 0 0 := by
  classical
  let S := ((L.lattice : Set ℂ) \ {0})ᶜ
  let term (l : L.lattice) (z : ℂ) := 1/(z-l) + 1/(l:ℂ) + z/(l:ℂ)^2
  let p (s : Finset L.lattice) (z : ℂ) := (∑ l ∈ s, term l z) - 1/z
  let f (z : ℂ) := cmZeta L z - 1/z
  have hc : TendstoLocallyUniformlyOn (fun (_ : Finset L.lattice) (z : ℂ) => 1/z)
      (fun z : ℂ => 1/z) atTop S :=
    TendstoUniformlyOn.tendstoLocallyUniformlyOn fun _ hu =>
      .of_forall fun _ _ _ => refl_mem_uniformity hu
  have hu : TendstoLocallyUniformlyOn p f atTop S :=
    (cmZeta_hasSumLocallyUniformly L).tendstoLocallyUniformlyOn.sub hc
  have hp (s : Finset L.lattice) (hs : 0 ∈ s) (z : ℂ) (hz : z ∈ S) :
      HasDerivAt (p s) (∑ l ∈ s.erase 0, -(1/(z-l)^2 - 1/(l:ℂ)^2)) z := by
    have h : p s = fun w => ∑ l ∈ s.erase 0, term l w := by
      funext w
      rw [Finset.sum_erase_eq_sub hs]
      simp [p,term]
    rw [h]
    apply HasDerivAt.fun_sum
    intro l hl
    have hn : z - l ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      exact hz ⟨l.2,fun e => (Finset.mem_erase.mp hl).1 (Subtype.ext e)⟩
    have hd := ((((hasDerivAt_id' z).sub_const (l:ℂ)).inv hn).add_const (1/(l:ℂ))).add
      ((hasDerivAt_id' z).div_const ((l:ℂ)^2))
    rw [neg_sub,sub_eq_neg_add]
    simpa only [term,one_div,neg_div,Pi.inv_apply,Pi.add_def] using hd
  have h0 : ∀ᶠ s : Finset L.lattice in atTop, 0 ∈ s :=
    eventually_atTop.mpr ⟨{0}, fun _ hs => hs (by simp)⟩
  have hd : ∀ᶠ s in atTop, DifferentiableOn ℂ (p s) S :=
    h0.mono fun s hs z hz => (hp s hs z hz).differentiableAt.differentiableWithinAt
  have ho : IsOpen S := L.isOpen_compl_lattice_sdiff
  have hz : (0 : ℂ) ∈ S := by simp [S]
  have he : deriv f 0 = 0 := by
    refine tendsto_nhds_unique ((hu.deriv hd ho).tendsto_at hz)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [h0] with s hs
    simp [(hp s hs 0 hz).deriv]
  nth_rw 1 [← he]
  exact ((hu.differentiableOn hd ho).differentiableAt (ho.mem_nhds hz)).hasDerivAt

private def fsValue (L : PeriodPair) (y z : ℂ) : ℂ :=
  (cmZeta L z + cmZeta L y - cmZeta L (z+y))^2 - (℘[L] z + ℘[L] y + ℘[L] (z+y))

open scoped Classical in
private def fs (L : PeriodPair) (y z : ℂ) : ℂ :=
  if z ∉ L.lattice ∧ z+y ∉ L.lattice then fsValue L y z else 0

private lemma away (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hxy : x+y ∉ L.lattice) :
    ∀ᶠ z in 𝓝 x, z ∉ L.lattice ∧ z+y ∉ L.lattice :=
  Eventually.and (L.isClosed_lattice.isOpen_compl.mem_nhds hx)
    ((continuousAt_id.add_const y).tendsto (L.isClosed_lattice.isOpen_compl.mem_nhds hxy))

private lemma fs_diff (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hxy : x+y ∉ L.lattice) : DifferentiableAt ℂ (fs L y) x := by
  have ha := ((cmZeta_hasDerivAt L x hx).add_const (cmZeta L y)).fun_sub
    ((cmZeta_hasDerivAt L _ hxy).comp_add_const x y)
  have hb := ((cm_wp_deriv L x hx).add_const (℘[L] y)).fun_add
    ((cm_wp_deriv L _ hxy).comp_add_const x y)
  apply (((ha.fun_pow 2).fun_sub hb).differentiableAt).congr_of_eventuallyEq
  filter_upwards [away L x y hx hxy] with z hz
  exact ite_eq_left hz

private lemma fs_diff_zero (L : PeriodPair) (y : ℂ) (hy : y ∉ L.lattice) :
    DifferentiableAt ℂ (fs L y) 0 := by
  have hy0 : 0+y ∉ L.lattice := by simpa
  have hv : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice ∧ z+y ∉ L.lattice := by
    have h : ∀ᶠ z in 𝓝 (0 : ℂ), z+y ∉ L.lattice :=
      (continuousAt_id.add_const y).tendsto (L.isClosed_lattice.isOpen_compl.mem_nhds hy0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with z h1 h2 h3
    exact ⟨fun hz => h1 ⟨hz,h2⟩,h3⟩
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (hv.mono (fun z hz => fs_diff L z y hz.1 hz.2)) ?_).differentiableAt
  let A (z : ℂ) := cmZeta L z - 1/z + cmZeta L y - cmZeta L (z+y)
  have hz0 : cmZeta L 0 = 0 := by simpa [cmCompleted] using cmCompleted_zero L
  have hA0 : A 0 = 0 := by simp [A,hz0]
  have hA : HasDerivAt A (℘[L] y) 0 := by
    have h := ((cm_zeta_regular L).add_const (cmZeta L y)).fun_sub
      ((cmZeta_hasDerivAt L _ hy0).comp_add_const 0 y)
    simpa only [zero_add,zero_sub,neg_neg] using h
  have hD : Tendsto (fun z => z⁻¹*A z) (𝓝[≠] 0) (𝓝 (℘[L] y)) := by
    simpa only [zero_add,hA0,sub_zero,smul_eq_mul] using hA.tendsto_slope_zero
  have hWp := (L.analyticAt_weierstrassPExcept 0).continuousAt.tendsto
  have hWy := ((cm_wp_deriv L _ hy0).comp_add_const 0 y).continuousAt.tendsto
  have h := (((hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).pow 2).add
    (hD.const_mul 2)).sub (((hWp.add_const (℘[L] y)).add hWy).mono_left nhdsWithin_le_nhds)
  have he : A 0 ^ 2 + 2*℘[L] y - (L.weierstrassPExcept 0 0 + ℘[L] y + ℘[L] (0+y)) = fs L y 0 := by
    simp [fs,hA0,two_mul]
  rw [he] at h
  apply continuousAt_iff_punctured_nhds.mpr (h.congr' ?_)
  filter_upwards [hv] with z hz
  rw [fs,ite_eq_left hz,fsValue,← L.weierstrassPExcept_add 0 z]
  simp only [A,ZeroMemClass.coe_zero,sub_zero,one_div]
  ring

private lemma fs_period (L : PeriodPair) (y z w : ℂ) (hw : w ∈ L.lattice) :
    fs L y (z+w) = fs L y z := by
  have hm (t : ℂ) : t+w ∈ L.lattice ↔ t ∈ L.lattice :=
    L.lattice.toAddSubgroup.add_mem_cancel_right (y := t) hw
  unfold fs fsValue
  split_ifs with g h h
  · rw [add_right_comm z w y,cmZeta_add L _ h.1 ⟨w,hw⟩,cmZeta_add L _ h.2 ⟨w,hw⟩,
      L.weierstrassP_add_coe z ⟨w,hw⟩,L.weierstrassP_add_coe (z+y) ⟨w,hw⟩]
    ring
  · simp only [add_right_comm z w y,hm] at g
    exact (h g).elim
  · simp only [add_right_comm z w y,hm] at g
    exact (g h).elim
  · rfl

private lemma fs_reflect (L : PeriodPair) (y z : ℂ) : fs L y (-(z+y)) = fs L y z := by
  unfold fs fsValue
  split_ifs with g h h
  · rw [show -(z+y)+y = -z by abel,L.weierstrassP_neg,L.weierstrassP_neg,
      cmZeta_neg,cmZeta_neg]
    ring
  · simp only [show -(z+y)+y = -z by abel,L.lattice.neg_mem_iff] at g
    exact (h g.symm).elim
  · simp only [show -(z+y)+y = -z by abel,L.lattice.neg_mem_iff] at g
    exact (g h.symm).elim
  · rfl

private lemma fs_entire (L : PeriodPair) (y : ℂ) (hy : y ∉ L.lattice) :
    Differentiable ℂ (fs L y) := by
  have h (z : ℂ) (hz : z ∈ L.lattice) : DifferentiableAt ℂ (fs L y) z := by
    have h0 : DifferentiableAt ℂ (fs L y) (z-z) := by
      rw [sub_self]
      exact fs_diff_zero L y hy
    have hs : DifferentiableAt ℂ (fun t => t-z) z := by fun_prop
    refine (h0.comp (f := fun t => t-z) z hs).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    simpa using fs_period L y (t-z) z hz
  intro z
  by_cases hz : z ∈ L.lattice
  · exact h z hz
  by_cases hzy : z+y ∈ L.lattice
  · have hm : DifferentiableAt ℂ (fun t => -(t+y)) z := by fun_prop
    apply ((h _ (neg_mem hzy)).comp z hm).congr_of_eventuallyEq
    exact .of_forall fun t => (fs_reflect L y t).symm
  exact fs_diff L z y hz hzy

public theorem cm_frob_zeta (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hy : y ∉ L.lattice) (hxy : x+y ∉ L.lattice) :
    (cmZeta L x + cmZeta L y - cmZeta L (x+y))^2 = ℘[L] x + ℘[L] y + ℘[L] (x+y) := by
  have hd := fs_entire L y hy
  have hb := (IsZLattice.isCompact_range_of_periodic L.lattice (fs L y)
    hd.continuous (fs_period L y)).isBounded
  have h := hd.apply_eq_apply_of_bounded hb x 0
  simpa [fs,hx,hxy,fsValue,sub_eq_zero] using h

private lemma fs_first (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hy : y ∉ L.lattice) (hxy : x+y ∉ L.lattice) :
    2 * (cmZeta L x + cmZeta L y - cmZeta L (x+y)) * (-℘[L] x - -℘[L] (x+y)) =
      ℘'[L] x + ℘'[L] (x+y) := by
  have ha := ((cmZeta_hasDerivAt L x hx).add_const (cmZeta L y)).fun_sub
    ((cmZeta_hasDerivAt L _ hxy).comp_add_const x y)
  have hb := ((cm_wp_deriv L x hx).add_const (℘[L] y)).fun_add
    ((cm_wp_deriv L _ hxy).comp_add_const x y)
  have h := (ha.fun_pow 2).unique (hb.congr_of_eventuallyEq
    ((away L x y hx hxy).mono fun z hz => cm_frob_zeta L z y hz.1 hy hz.2))
  simpa using h

/-- The cleared chord identity, which still applies when the abscissae coincide. -/
public theorem cm_chord_zeta (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hy : y ∉ L.lattice) (hxy : x+y ∉ L.lattice) :
    2*(cmZeta L (x+y) - (cmZeta L x + cmZeta L y))*(℘[L] x - ℘[L] y) =
      ℘'[L] x - ℘'[L] y := by
  have hb := fs_first L y x hy hx (by rwa [add_comm])
  rw [add_comm y x] at hb
  linear_combination fs_first L x y hx hy hxy - hb

private lemma wp_nonconstant (L : PeriodPair) (x : ℂ) (hx : x ∉ L.lattice) :
    analyticOrderAt (fun z => ℘[L] z - ℘[L] x) x ≠ ⊤ := by
  intro h
  have he : ℘[L] =ᶠ[𝓝 x] fun _ => ℘[L] x :=
    (analyticOrderAt_eq_top.mp h).mono fun _ hz => sub_eq_zero.mp hz
  have hc : IsPreconnected ((L.lattice : Set ℂ)ᶜ) := by
    refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
    exact countable_of_Lindelof_of_discrete (X := L.lattice)
  obtain ⟨z,hz,hval⟩ := cm_wp_surjective L (℘[L] x+1)
  have heq : ℘[L] z = ℘[L] x := L.analyticOnNhd_weierstrassP.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc hx he hz
  simp [heq] at hval

/-- A zero of ℘(z) − ℘(x) cannot divide its own derivative as an analytic germ.
At a supposed third point in the fiber, the two cleared chord equations force
exactly this divisibility. -/
private lemma wp_distinct (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hy : y ∉ L.lattice) (hxy : x+y ∉ L.lattice) (hxy' : x-y ∉ L.lattice) :
    ℘[L] x ≠ ℘[L] y := by
  intro h
  have h₁ := cm_chord_zeta L x y hx hy hxy
  have h₂ := cm_chord_zeta L x (-y) hx (by simpa) (by rwa [← sub_eq_add_neg])
  rw [L.weierstrassP_neg,L.derivWeierstrassP_neg] at h₂
  rw [h,sub_self,mul_zero] at h₁ h₂
  have hy0 : ℘'[L] y = 0 := by linear_combination (h₁ - h₂)/2
  let g (z : ℂ) := 2*(cmZeta L (z+y) - (cmZeta L z + cmZeta L y))
  have hg : AnalyticAt ℂ g x := by
    apply analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [away L x y hx hxy] with z hz
    exact ((((cmZeta_hasDerivAt L _ hz.2).comp_add_const z y).fun_sub
      ((cmZeta_hasDerivAt L _ hz.1).add_const (cmZeta L y))).const_mul 2).differentiableAt
  have he : g * (fun z => ℘[L] z - ℘[L] x) =ᶠ[𝓝 x] ℘'[L] := by
    filter_upwards [away L x y hx hxy] with z hz
    simpa only [Pi.mul_apply,g,h,hy0,sub_zero] using cm_chord_zeta L z y hz.1 hy hz.2
  have ha := L.analyticOnNhd_weierstrassP x hx
  have ht := analyticOrderAt_congr he
  rw [analyticOrderAt_mul hg (ha.fun_sub analyticAt_const)] at ht
  have ho := ha.analyticOrderAt_deriv_add_one
  rw [L.deriv_weierstrassP] at ho
  have hn : analyticOrderAt ℘'[L] x ≠ ⊤ := by
    intro he'
    exact wp_nonconstant L x hx (by rw [← ho,he',top_add])
  have hl := (ENat.lt_add_one_iff hn).mpr le_rfl
  rw [ho] at hl
  exact hl.not_ge (ht ▸ le_add_self)

/-- The non-pole fibers of the abscissa are precisely the orbits of negation
modulo the lattice. This argument works for an arbitrary period pair. -/
public theorem cm_wp_fiber_all (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hy : y ∉ L.lattice) :
    ℘[L] x = ℘[L] y ↔ x-y ∈ L.lattice ∨ x+y ∈ L.lattice := by
  constructor
  · intro h
    by_contra! hne
    exact wp_distinct L x y hx hy hne.2 hne.1 h
  · rintro (h|h)
    · simpa using L.weierstrassP_add_coe y ⟨x-y,h⟩
    · have h' := L.weierstrassP_add_coe (-y) ⟨x+y,h⟩
      change ℘[L] (-y+(x+y)) = ℘[L] (-y) at h'
      rwa [show -y+(x+y) = x by abel,L.weierstrassP_neg] at h'

end
end Paper20
