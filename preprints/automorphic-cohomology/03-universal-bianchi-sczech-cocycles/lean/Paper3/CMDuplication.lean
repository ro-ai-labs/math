module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Paper3.CMGerm

/-! Duplication from the lemniscatic differential equation.
After multiplication by 4z², both candidate functions have constant term
one. The differential equation determines this germ uniquely. -/
namespace Paper20
open Filter Topology Set
open scoped PeriodPair
noncomputable section

@[expose] public def cmRegular (L : PeriodPair) (z : ℂ) := 1 + z^2 * L.weierstrassPExcept 0 z

public theorem cm_regular_eq (L : PeriodPair) (z : ℂ) (hz : z ≠ 0) :
    cmRegular L z = z^2 * ℘[L] z := by
  rw [← L.weierstrassPExcept_add 0]
  simp [cmRegular,hz,mul_add,add_comm]

public theorem cm_regular_analytic (L : PeriodPair) : AnalyticAt ℂ (cmRegular L) 0 :=
  analyticAt_const.fun_add ((analyticAt_id.fun_pow 2).fun_mul (L.analyticAt_weierstrassPExcept 0))

private def rational (x : ℂ) := (x^2+1)^2/(4*(x^3-x))

private lemma rational_ode (X : ℂ → ℂ) (z y : ℂ) (hx : HasDerivAt X y z)
    (hy : y^2 = 4*(X z)^3-4*X z) (hne : (X z)^3-X z ≠ 0) :
    ∃ t : ℂ, HasDerivAt (fun w => rational (X w)) t z ∧
      t^2 = 16*((rational (X z))^3-rational (X z)) := by
  have hn := ((hx.fun_pow 2).add_const 1).fun_pow 2
  have hd := ((hx.fun_pow 3).fun_sub hx).const_mul 4
  have h := hn.fun_div hd (by exact mul_ne_zero (by norm_num) hne)
  refine ⟨_,h,?_⟩
  generalize X z = x at *
  norm_num [rational]
  have hh : x * (x^2-1) ≠ 0 := by convert hne using 1; ring
  obtain ⟨hx',hx''⟩ := mul_ne_zero_iff.mp hh
  field_simp [hx',hx'']
  rw [hy]
  ring

private lemma scaled (A F : ℂ → ℂ) (z t : ℂ)
    (h : A =ᶠ[𝓝 z] fun w => 4*w^2*F w) (hf : HasDerivAt F t z)
    (ht : t^2 = 16*((F z)^3-F z)) :
    (z * deriv A z - 2*A z)^2 = 4*A z^3 - 64*z^4*A z := by
  have ha := (((hasDerivAt_pow 2 z).const_mul 4).fun_mul hf).congr_of_eventuallyEq h
  rw [ha.deriv,h.eq_of_nhds]
  norm_num
  linear_combination 16*z^6*ht

public theorem cm_wp_deriv (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  simpa only [L.deriv_weierstrassP] using
    (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt

public theorem cm_curve (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (z : ℂ) (hz : z ∉ L.lattice) : (℘'[L] z)^2 = 4*(℘[L] z)^3-4*℘[L] z := by
  simpa only [h2,h3,sub_zero] using L.derivWeierstrassP_sq z hz

private lemma near_zero (L : PeriodPair) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice ∧ 2*z ∉ L.lattice := by
  have h := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have h2 : Tendsto (fun z : ℂ => 2*z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using ((continuousAt_id (x := (0:ℂ))).const_mul (2:ℂ)).tendsto
  filter_upwards [mem_nhdsWithin_of_mem_nhds h,
    mem_nhdsWithin_of_mem_nhds (h2 h),self_mem_nhdsWithin] with z h1 h2 hz
  have hn : z ≠ 0 := hz
  exact ⟨fun h => h1 ⟨h,hn⟩,fun h => h2 ⟨h,mul_ne_zero (by norm_num) hn⟩⟩

private lemma wp_local (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), (℘'[L] z)^2 * ℘[L] (2*z) = (℘[L] z ^ 2 + 1)^2 := by
  let A (z : ℂ) := cmRegular L (2*z)
  let d (z : ℂ) := (cmRegular L z)^3-z^4*cmRegular L z
  let B (z : ℂ) := ((cmRegular L z)^2+z^4)^2 / d z
  have hu := cm_regular_analytic L
  have h0 : A 0 = 1 := by simp [A,cmRegular]
  have h1 : B 0 = 1 := by simp [B,d,cmRegular]
  have ha : AnalyticAt ℂ A 0 := by
    have hm : AnalyticAt ℂ (fun z : ℂ => 2*z) 0 := analyticAt_const.fun_mul analyticAt_id
    exact (show AnalyticAt ℂ (cmRegular L) (2*0) by simpa using hu).comp hm
  have hd : AnalyticAt ℂ d 0 :=
    (hu.fun_pow 3).fun_sub ((analyticAt_id.fun_pow 4).fun_mul hu)
  have hn : d 0 ≠ 0 := by simp [d,cmRegular]
  have hb : AnalyticAt ℂ B 0 :=
    (((hu.fun_pow 2).fun_add (analyticAt_id.fun_pow 4)).fun_pow 2).div hd hn
  have hden : ∀ᶠ z in 𝓝[≠] (0:ℂ), (℘[L] z)^3-℘[L] z ≠ 0 := by
    filter_upwards [(hd.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz h
    intro he
    apply hz
    unfold d
    rw [cm_regular_eq L z h]
    linear_combination z^6 * he
  have hA (z : ℂ) (hz : z ≠ 0) : A z = 4*z^2*℘[L] (2*z) := by
    unfold A
    rw [cm_regular_eq _ _ (mul_ne_zero (by norm_num) hz)]
    ring
  have hB (z : ℂ) (hz : z ≠ 0) : B z = 4*z^2*rational (℘[L] z) := by
    unfold B d rational
    rw [cm_regular_eq L z hz,show (z^2*℘[L] z)^3-z^4*(z^2*℘[L] z) =
      z^6*((℘[L] z)^3-℘[L] z) by ring]
    by_cases hn' : (℘[L] z)^3 - ℘[L] z = 0
    · simp [hn']
    field_simp
  have he : A =ᶠ[𝓝 (0:ℂ)] B := by
    apply cm_germ A B ha hb h0 h1
    · filter_upwards [near_zero L,self_mem_nhdsWithin] with z h hz
      have hm : HasDerivAt (fun z : ℂ => 2*z) 2 z := by
        simpa using (hasDerivAt_id' z).const_mul (2:ℂ)
      apply scaled A (fun w => ℘[L] (2*w)) z _ _ ((cm_wp_deriv L _ h.2).comp z hm)
      · rw [mul_pow,cm_curve L h2 h3 _ h.2]
        ring
      · exact (eventually_ne_nhds (show z ≠ 0 from hz)).mono hA
    · filter_upwards [near_zero L,hden,self_mem_nhdsWithin] with z h hd' hz
      obtain ⟨t,ht,ht'⟩ := rational_ode _ _ _ (cm_wp_deriv L _ h.1) (cm_curve L h2 h3 _ h.1) hd'
      exact scaled B (fun w => rational (℘[L] w)) z t
        ((eventually_ne_nhds (show z ≠ 0 from hz)).mono hB) ht ht'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hden,near_zero L,self_mem_nhdsWithin]
    with z he' hn' h hz
  rw [hA z hz,hB z hz] at he'
  have ht := mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0)
    (pow_ne_zero 2 (show z ≠ 0 from hz))) he'
  rw [ht,cm_curve L h2 h3 _ h.1,← mul_sub]
  exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hn')

/-- Weierstrass duplication on any lattice with g₂ = 4 and g₃ = 0.
No elliptic addition or complex uniformization theorem is assumed. -/
public theorem cm_wp_double (L : PeriodPair) (h2 : L.g₂ = 4) (h3 : L.g₃ = 0)
    (z : ℂ) (hz : z ∉ L.lattice) (hz2 : 2*z ∉ L.lattice) :
    (℘'[L] z)^2 * ℘[L] (2*z) = (℘[L] z ^ 2 + 1)^2 := by
  let D := {w : ℂ | w ∉ L.lattice ∧ 2*w ∉ L.lattice}
  have hc : IsPreconnected D := by
    have h : (L.lattice : Set ℂ).Countable := Set.countable_coe_iff.mp
      (Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.symm.toEquiv)
    have h' := h.preimage (mul_right_injective₀ (by norm_num : (2:ℂ) ≠ 0))
    have he : D = ((L.lattice : Set ℂ) ∪ ((2:ℂ) * ·) ⁻¹' (L.lattice : Set ℂ))ᶜ := by
      ext w; simp [D]
    rw [he]
    exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) (h.union h')).2
  have ha : AnalyticOnNhd ℂ (fun w => (℘'[L] w)^2 * ℘[L] (2*w)) D := by
    intro w hw
    have hm : AnalyticAt ℂ (fun z : ℂ => 2*z) w := analyticAt_const.fun_mul analyticAt_id
    exact ((L.analyticOnNhd_derivWeierstrassP w hw.1).fun_pow 2).fun_mul
      ((L.analyticOnNhd_weierstrassP _ hw.2).comp hm)
  have hb : AnalyticOnNhd ℂ (fun w => (℘[L] w ^ 2 + 1)^2) D := by
    intro w hw
    exact (((L.analyticOnNhd_weierstrassP w hw.1).fun_pow 2).fun_add analyticAt_const).fun_pow 2
  obtain ⟨w,hw,he⟩ := ((near_zero L).and
    (eventually_eventually_nhdsWithin.mpr (wp_local L h2 h3))).exists
  have hn : w ≠ 0 := fun h => hw.1 (h ▸ L.lattice.zero_mem)
  rw [show 𝓝[{(0:ℂ)}ᶜ] w = 𝓝 w from nhdsWithin_eq_nhds.mpr (eventually_ne_nhds hn)] at he
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb hc (show w ∈ D from hw) he
    (show z ∈ D from ⟨hz,hz2⟩)

end
end Paper20
