module

public import Paper20.CMDuplication
import Paper20.CMGerm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-! Complex multiplication by 1+i on the lemniscatic curve.
Writing u(z) = z²℘(z), the functions u((1+i)z) and u(z)−z⁴/u(z)
both satisfy the regularized equation with coefficient 16. -/
namespace Paper20
open Filter Topology Set Complex
open scoped PeriodPair
noncomputable section

private lemma regular_ode (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (z : ℂ) (hz : z ∉ L.lattice) :
    (z * deriv (cmRegular L) z - 2*cmRegular L z)^2 =
      4*(cmRegular L z)^3 - 4*z^4*cmRegular L z := by
  have hn : z ≠ 0 := fun h => hz (h ▸ L.lattice.zero_mem)
  have he : cmRegular L =ᶠ[𝓝 z] (fun w => w^2 * ℘[L] w) :=
    (eventually_ne_nhds hn).mono (cm_regular_eq L)
  rw [he.deriv_eq,((hasDerivAt_pow 2 z).fun_mul (cm_wp_deriv L z hz)).deriv,
    cm_regular_eq L z hn]
  norm_num
  linear_combination z^6 * cm_curve L h2 h3 z hz

private lemma transform (u : ℂ → ℂ) (z : ℂ) (hu : DifferentiableAt ℂ u z)
    (hn : u z ≠ 0) (h : (z * deriv u z - 2*u z)^2 = 4*(u z)^3 - 4*z^4*u z) :
    let B := fun w => u w - w^4/u w
    (z * deriv B z - 2*B z)^2 = 4*B z^3 + 16*z^4*B z := by
  intro B
  have hd := hu.hasDerivAt.fun_sub ((hasDerivAt_pow 4 z).fun_div hu.hasDerivAt hn)
  have he : z * deriv B z - 2*B z = (1+z^4/(u z)^2)*(z*deriv u z - 2*u z) := by
    unfold B
    rw [hd.deriv]
    norm_num
    field_simp
    ring
  rw [he,mul_pow,h]
  unfold B
  field_simp
  ring

private lemma gaussian_ne : (1:ℂ)+I ≠ 0 := by norm_num [Complex.ext_iff]

private lemma off_lattice (L : PeriodPair) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice ∧ (1+I)*z ∉ L.lattice := by
  have h := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have ht : Tendsto (fun z : ℂ => (1+I)*z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using ((continuousAt_id (x := (0:ℂ))).const_mul (1+I)).tendsto
  filter_upwards [mem_nhdsWithin_of_mem_nhds h,
    mem_nhdsWithin_of_mem_nhds (ht h),self_mem_nhdsWithin] with z h1 h2 hz
  have hn : z ≠ 0 := hz
  exact ⟨fun h => h1 ⟨h,hn⟩,fun h => h2 ⟨h,mul_ne_zero gaussian_ne hn⟩⟩

private lemma gaussian_local (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (2*I) * ℘[L] z * ℘[L] ((1+I)*z) = ℘[L] z ^ 2 - 1 := by
  let u := cmRegular L
  let A (z : ℂ) := u ((1+I)*z)
  let B (z : ℂ) := u z - z^4/u z
  have hu : AnalyticAt ℂ u 0 := cm_regular_analytic L
  have hn : u 0 ≠ 0 := by simp [u,cmRegular]
  have ha : AnalyticAt ℂ A 0 := by
    have hm : AnalyticAt ℂ (fun z : ℂ => (1+I)*z) 0 := analyticAt_const.fun_mul analyticAt_id
    exact (show AnalyticAt ℂ u ((1+I)*0) by simpa using hu).comp hm
  have hb : AnalyticAt ℂ B 0 := hu.fun_sub ((analyticAt_id.fun_pow 4).div hu hn)
  have h0 : A 0 = 1 := by simp [A,u,cmRegular]
  have h1 : B 0 = 1 := by simp [B,u,cmRegular]
  have hden := (hu.continuousAt.eventually_ne hn).filter_mono
    (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  have he : A =ᶠ[𝓝 (0:ℂ)] B := by
    apply cm_germ_general 16 A B ha hb h0 h1
    · have ht : Tendsto (fun z : ℂ => (1+I)*z) (𝓝 0) (𝓝 0) := by
        simpa only [mul_zero,id_eq] using ((continuousAt_id (x := (0:ℂ))).const_mul (1+I)).tendsto
      filter_upwards [off_lattice L,(ht.eventually hu.eventually_analyticAt).filter_mono
        nhdsWithin_le_nhds] with z hz hd
      have hm : HasDerivAt (fun z : ℂ => (1+I)*z) (1+I) z := by
        simpa using (hasDerivAt_id' z).const_mul (1+I)
      have hd' : HasDerivAt A (deriv u ((1+I)*z)*(1+I)) z :=
        hd.differentiableAt.hasDerivAt.comp z hm
      rw [hd'.deriv,show z * (deriv u ((1+I)*z) * (1+I)) =
        ((1+I)*z) * deriv u ((1+I)*z) by ring]
      unfold A u
      rw [regular_ode L h2 h3 _ hz.2,mul_pow,
        show (1+I)^4 = -4 by norm_num [Complex.ext_iff,pow_succ]]
      ring
    · filter_upwards [off_lattice L,hden,hu.eventually_analyticAt.filter_mono
        nhdsWithin_le_nhds] with z hz hd hy
      exact transform u z hy.differentiableAt hd (regular_ode L h2 h3 z hz.1)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hden,self_mem_nhdsWithin] with z he' hd hz
  have h : u z * u ((1+I)*z) = (u z)^2 - z^4 := by
    change u ((1+I)*z) = u z - z^4/u z at he'
    rw [he',mul_sub,mul_div_cancel₀ _ hd,sq]
  unfold u at h
  rw [cm_regular_eq L z hz,cm_regular_eq L _ (mul_ne_zero gaussian_ne hz),mul_pow,
    show (1+I)^2 = 2*I by norm_num [Complex.ext_iff,pow_two]] at h
  apply mul_left_cancel₀ (pow_ne_zero 4 (show z ≠ 0 from hz))
  linear_combination h

/-- Gaussian multiplication by 1+i, without denominators or a choice
of square root of the cubic. -/
public theorem cm_wp_gaussian (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (z : ℂ) (hz : z ∉ L.lattice) (hz2 : (1+I)*z ∉ L.lattice) :
    (2*I) * ℘[L] z * ℘[L] ((1+I)*z) = ℘[L] z ^ 2 - 1 := by
  let D := {w : ℂ | w ∉ L.lattice ∧ (1+I)*w ∉ L.lattice}
  have hc : IsPreconnected D := by
    have h : (L.lattice : Set ℂ).Countable := Set.countable_coe_iff.mp
      (Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.symm.toEquiv)
    have h' := h.preimage (mul_right_injective₀ gaussian_ne)
    have he : D = ((L.lattice : Set ℂ) ∪ ((1+I) * ·) ⁻¹' (L.lattice : Set ℂ))ᶜ := by
      ext w; simp [D]
    rw [he]
    exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) (h.union h')).2
  have ha : AnalyticOnNhd ℂ (fun w => (2*I) * ℘[L] w * ℘[L] ((1+I)*w)) D := by
    intro w hw
    have hm : AnalyticAt ℂ (fun z : ℂ => (1+I)*z) w := analyticAt_const.fun_mul analyticAt_id
    exact (analyticAt_const.fun_mul (L.analyticOnNhd_weierstrassP w hw.1)).fun_mul
      ((L.analyticOnNhd_weierstrassP _ hw.2).comp hm)
  have hb : AnalyticOnNhd ℂ (fun w => ℘[L] w ^ 2 - 1) D :=
    fun w hw => ((L.analyticOnNhd_weierstrassP w hw.1).fun_pow 2).fun_sub analyticAt_const
  obtain ⟨w,hw,he⟩ := ((off_lattice L).and
    (eventually_eventually_nhdsWithin.mpr (gaussian_local L h2 h3))).exists
  have hn : w ≠ 0 := fun h => hw.1 (h ▸ L.lattice.zero_mem)
  rw [show 𝓝[{(0:ℂ)}ᶜ] w = 𝓝 w from nhdsWithin_eq_nhds.mpr (eventually_ne_nhds hn)] at he
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb hc (show w ∈ D from hw) he
    (show z ∈ D from ⟨hz,hz2⟩)

end
end Paper20
