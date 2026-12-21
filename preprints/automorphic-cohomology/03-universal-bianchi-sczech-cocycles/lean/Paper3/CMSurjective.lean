module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-! If a complex value were omitted off the lattice, the reciprocal
of the shifted ℘-function would extend by zero to an entire periodic
function. Thus every affine point of the Weierstrass equation has a
lift. The orders of ℘ and ℘' also rule out simultaneous vanishing of
the two invariants. -/
namespace Paper20
open Filter Topology
open scoped PeriodPair
noncomputable section

/-- The non-pole values of ℘ cover the complex plane. -/
public theorem cm_wp_surjective (L : PeriodPair) (x : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x := by
  classical
  by_contra! h
  let f (z : ℂ) := if z ∈ L.lattice then 0 else (℘[L] z - x)⁻¹
  have hp (z w : ℂ) (hw : w ∈ L.lattice) : f (z+w) = f z := by
    have hmem : z+w ∈ L.lattice ↔ z ∈ L.lattice :=
      L.lattice.toAddSubgroup.add_mem_cancel_right (y := z) hw
    simp only [f,hmem,L.weierstrassP_add_coe z ⟨w,hw⟩]
  have hA (t : ℂ) : AnalyticAt ℂ f t := by
    by_cases ht : t ∈ L.lattice
    · let g (z : ℂ) := (z-t)^2 * (℘[L - t] z - 1/t^2 - x) + 1
      have hw := L.analyticAt_weierstrassPExcept t
      have hg : AnalyticAt ℂ g t := by unfold g; fun_prop
      have hn : g t ≠ 0 := by simp [g]
      have hnum : AnalyticAt ℂ (fun z => (z-t)^2) t := by fun_prop
      apply (hnum.fun_div hg hn).congr
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds t] with z hz
      by_cases he : z = t
      · simp [he,f,ht]
      have hz' : z ∉ L.lattice := fun hmem => hz ⟨hmem,he⟩
      have hδ : z-t ≠ 0 := sub_ne_zero.mpr he
      have hg' : g z = (z-t)^2 * (℘[L] z - x) := by
        have h₁ := L.weierstrassPExcept_def ⟨t,ht⟩ z
        change ℘[L - t] z = ℘[L] z + (1/t^2 - 1/(z-t)^2) at h₁
        unfold g
        rw [h₁]
        field_simp
        ring
      rw [hg']
      simp [f,hz',div_mul_eq_div_div, pow_ne_zero 2 hδ]
    · have hwp := L.analyticOnNhd_weierstrassP t ht
      apply ((hwp.fun_sub (analyticAt_const (v := x))).fun_inv (sub_ne_zero.mpr (h t ht))).congr
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds ht] with z hz
      exact (ite_eq_right hz).symm
  have hd : Differentiable ℂ f := fun t => (hA t).differentiableAt
  have hb := (IsZLattice.isCompact_range_of_periodic L.lattice f hd.continuous hp).isBounded
  have h0 := hd.apply_eq_apply_of_bounded hb (L.ω₁/2) 0
  have hh := L.ω₁_div_two_notMem_lattice
  simp [f,hh,sub_eq_zero,h _ hh] at h0

/-- Either lift of X gives both signs of Y by negating the argument. -/
public theorem cm_wp_lift (L : PeriodPair) (x y : ℂ) (he : y^2 = 4*x^3-L.g₂*x-L.g₃) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  obtain ⟨z,hz,hx⟩ := cm_wp_surjective L x
  have hy : (℘'[L] z)^2 = y^2 := by rw [he,L.derivWeierstrassP_sq z hz,hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
  · exact ⟨z,hz,hx,h⟩
  · exact ⟨-z,by simpa using hz,by rw [L.weierstrassP_neg,hx],
      by rw [L.derivWeierstrassP_neg,h,neg_neg]⟩

/-- In the square case a zero of ℘ of order n would force
2(n−1) = 3n if g₂ also vanished. -/
public theorem cm_g2_ne (L : PeriodPair) (h3 : L.g₃ = 0) : L.g₂ ≠ 0 := by
  intro h2
  obtain ⟨z,hz,h0⟩ := cm_wp_surjective L 0
  obtain ⟨w,hw,h1⟩ := cm_wp_surjective L 1
  have hc : IsPreconnected ((L.lattice : Set ℂ)ᶜ) := by
    refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
    exact countable_of_Lindelof_of_discrete (X := L.lattice)
  have hn : analyticOrderAt ℘[L] z ≠ ⊤ := by
    apply L.analyticOnNhd_weierstrassP.analyticOrderAt_ne_top_of_isPreconnected hc hw hz
    rw [analyticOrderAt_eq_zero.mpr (.inr (by rw [h1]; norm_num))]
    simp
  have ha := L.analyticOnNhd_weierstrassP z hz
  have hy := L.analyticOnNhd_derivWeierstrassP z hz
  have horder := ha.analyticOrderAt_deriv_add_one
  simp only [L.deriv_weierstrassP,h0,sub_zero] at horder
  have he : ℘'[L]^2 =ᶠ[𝓝 z] ((fun _ : ℂ => (4:ℂ)) * (℘[L]^3)) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with t ht
    simp only [Pi.pow_apply,Pi.mul_apply,L.derivWeierstrassP_sq t ht,h2,h3,zero_mul,sub_zero]
  have ht := analyticOrderAt_congr he
  rw [analyticOrderAt_pow hy,analyticOrderAt_const_mul (ha.pow 3),analyticOrderAt_pow ha,
      ite_eq_right (by norm_num : (4 : ℂ) ≠ 0)] at ht
  have hm : analyticOrderAt ℘'[L] z ≠ ⊤ := by
    intro hm
    exact hn (by rw [← horder,hm,top_add])
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hm
  rw [← horder,← hm] at ht
  simp only [nsmul_eq_mul] at ht
  have hu : 2*m = 3*(m+1) := by exact_mod_cast ht
  omega

end
end Paper20
