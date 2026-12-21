import Paper3.RatioAnalytic
import Paper3.CMSurjective

/-! The second derivative of ℘ determines the residue of the reciprocal
logarithmic derivative at each nonzero half-period. -/
namespace Paper3
open Paper20 Filter Complex
open scoped PeriodPair Topology Classical
noncomputable section

variable {L : PeriodPair}

private lemma wp_prime_nonzero_near (t : ℂ) (ht : t ∉ L.lattice) :
    ∀ᶠ z in 𝓝[≠] t, ℘'[L] z ≠ 0 := by
  refine (L.analyticOnNhd_derivWeierstrassP t ht).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  have h₀ := (L.analyticOnNhd_weierstrassP t ht).analyticOrderAt_deriv_add_one
  rw [L.deriv_weierstrassP,analyticOrderAt_eq_top.mpr h,top_add] at h₀
  have he : ℘[L] =ᶠ[𝓝 t] fun _ => ℘[L] t :=
    (analyticOrderAt_eq_top.mp h₀.symm).mono fun _ hz => sub_eq_zero.mp hz
  have hc : IsPreconnected ((L.lattice : Set ℂ)ᶜ) := by
    refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
    exact countable_of_Lindelof_of_discrete (X := L.lattice)
  obtain ⟨z,hz,hval⟩ := cm_wp_surjective L (℘[L] t+1)
  have heq : ℘[L] z = ℘[L] t := L.analyticOnNhd_weierstrassP.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc ht he hz
  simp [heq] at hval

private lemma wp_second_regular (t : ℂ) (ht : t ∉ L.lattice) (hp : ℘'[L] t ≠ 0) :
    deriv ℘'[L] t = 2*(3*(℘[L] t)^2-L.g₂/4) := by
  have hd := cm_wp_deriv L t ht
  have hy := (L.analyticOnNhd_derivWeierstrassP t ht).differentiableAt.hasDerivAt
  have hr := ((((hd.fun_pow 3).const_mul 4).fun_sub (hd.const_mul L.g₂)).sub_const L.g₃)
  have h := (hy.fun_pow 2).unique (hr.congr_of_eventuallyEq
    (show (fun z => ℘'[L] z ^ 2) =ᶠ[𝓝 t] fun z => 4*℘[L] z ^ 3 - L.g₂*℘[L] z - L.g₃ from by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds ht] with z hz
      exact L.derivWeierstrassP_sq z hz))
  norm_num at h
  apply mul_left_cancel₀ hp
  linear_combination h/2

/-- Differentiate the cubic away from its branch points, then continue
across a half-period by continuity of the second derivative. -/
theorem wp_second (t : ℂ) (ht : t ∉ L.lattice) :
    HasDerivAt ℘'[L] (2*(3*(℘[L] t)^2-L.g₂/4)) t := by
  have hd := L.analyticOnNhd_derivWeierstrassP t ht
  have hx := (L.analyticOnNhd_weierstrassP t ht).continuousAt
  have hh : ContinuousAt (fun z => 2*(3*(℘[L] z)^2-L.g₂/4)) t := by fun_prop
  have he : deriv ℘'[L] t = 2*(3*(℘[L] t)^2-L.g₂/4) := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (hd.deriv.continuousAt.tendsto.mono_left (show 𝓝[≠] t ≤ 𝓝 t from nhdsWithin_le_nhds))
      (hh.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [wp_prime_nonzero_near t ht,
      mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds ht)]
      with z hp hz
    exact wp_second_regular z hz hp
  rw [← he]
  exact hd.differentiableAt.hasDerivAt

/-- The coefficient called a residue is the limit after multiplying the
reciprocal by its local parameter. The value also holds when the pole
is removable and the limit vanishes. -/
theorem residue_limit (T : Fin 3 → Torus L) (U : Torus L) (j : Fin 3) (t : ℂ)
    (ht : HalfPeriods T) (hp : proj L t = T j)
    (hden : 3 * wpStar L (T j)^2 - L.g₂/4 ≠ 0) :
    Tendsto (fun z : ℂ => (z-t) * (logDerivative U (proj L z))⁻¹)
      (𝓝[≠] t) (𝓝 (residue T U j)) := by
  have hn : t ∉ L.lattice := (proj_eq_zero L t).not.mp (hp.symm ▸ (ht.2 j).1)
  have he : ℘'[L] t = 0 := by
    rw [← wpPrime_proj,hp,wpPrime_half _ (ht.2 j).2]
  have hx : wpStar L (T j) = ℘[L] t := hp ▸ wpStar_proj L t
  rw [hx] at hden
  have hd := hasDerivAt_iff_tendsto_slope.mp (wp_second t hn)
  have hu := ((((cm_wp_deriv L t hn).continuousAt.tendsto).sub_const
    (wpStar L U)).const_mul 2).mono_left (show 𝓝[≠] t ≤ 𝓝 t from nhdsWithin_le_nhds)
  have hh := hu.div hd (mul_ne_zero (by norm_num) hden)
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)] at hh
  rw [residue,hx]
  refine hh.congr' (.of_forall fun z => ?_)
  rw [Pi.div_apply,slope_def_field,he,sub_zero]
  dsimp only
  rw [logDerivative,wpPrime_proj,wpStar_proj,inv_div,div_div_eq_mul_div]
  ring

end
end Paper3
