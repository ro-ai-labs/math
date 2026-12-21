module

public import Paper20.DiskValue
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-!
Regularity of the angular law. Split the maximizing absolute value by
the sign of the form and of its derivative. On each resulting part the
positive form separates distinct angles at least quadratically.
-/

namespace Paper20
open Real MeasureTheory
open scoped ENNReal

public theorem diskValue_continuous (L : Finset (ℝ × ℝ)) : Continuous (diskValue L) := by
  classical
  exact Continuous.finset_sup'_apply (s := insert (0,0) L)
    (f := fun v θ => |v.1*cos θ + v.2*sin θ|) (Finset.insert_nonempty _ _)
    (fun _ _ => by fun_prop)

private noncomputable def wave (v : ℝ × ℝ) (x : ℝ) : ℝ := v.1*cos x + v.2*sin x
private noncomputable def waveD (v : ℝ × ℝ) (x : ℝ) : ℝ := v.2*cos x - v.1*sin x

private def arc (v : ℝ × ℝ) (up : Bool) : Set ℝ :=
  {x | x ∈ Set.Icc 0 (π/2) ∧ 2/25 ≤ wave v x ∧
    if up then 0 ≤ waveD v x else waveD v x ≤ 0}

private lemma rotate_wave (v : ℝ × ℝ) (x t : ℝ) :
    wave v (x+t) = cos t * wave v x + sin t * waveD v x := by
  simp only [wave, waveD, Real.sin_add, Real.cos_add]
  ring

private lemma loss (t a b : ℝ) (ht : |t| ≤ π) (ha : 2/25 ≤ a)
    (hb : b ≤ cos t * a) : t^2 ≤ 100 * |a-b| := by
  have hc := Real.cos_le_one_sub_mul_cos_sq ht
  have h8 : 1/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hcos : t^2/8 ≤ 1 - cos t := by
    linarith [mul_le_mul_of_nonneg_right h8 (sq_nonneg t)]
  have he := mul_le_mul hcos ha (by norm_num) (sub_nonneg.mpr (Real.cos_le_one t))
  linarith [le_abs_self (a-b)]

private lemma arc_spread (v : ℝ × ℝ) (up : Bool) {x y : ℝ}
    (hx : x ∈ arc v up) (hy : y ∈ arc v up) :
    (x-y)^2 ≤ 100 * |wave v x - wave v y| := by
  wlog h : x ≤ y generalizing x y
  · rw [sub_sq_comm, abs_sub_comm]
    exact this hy hx (le_of_not_ge h)
  obtain ⟨⟨hx0,hx1⟩,hp,hx⟩ := hx
  obtain ⟨⟨hy0,hy1⟩,hq,hy⟩ := hy
  have ht : |y-x| ≤ π := by rw [abs_of_nonneg (by linarith : 0 ≤ y-x)]; linarith [Real.pi_pos]
  have hs : 0 ≤ sin (y-x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  rw [sub_sq_comm]
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx
    apply loss _ _ _ ht hp
    have he := rotate_wave v x (y-x)
    rw [add_sub_cancel] at he
    linarith [mul_nonpos_of_nonneg_of_nonpos hs hx]
  · simp only [↓reduceIte] at hy
    rw [abs_sub_comm]
    apply loss _ _ _ ht hq
    have he := rotate_wave v y (-(y-x))
    rw [show y + -(y-x) = x by ring, Real.cos_neg, Real.sin_neg] at he
    linarith [mul_nonneg hs hy]

private abbrev Branch (L : Finset (ℝ × ℝ)) := ↥L × Bool × Bool

private noncomputable def signed {L : Finset (ℝ × ℝ)} (i : Branch L) : ℝ × ℝ :=
  if i.2.1 then i.1.val else -i.1.val

private lemma choose_branch (L : Finset (ℝ × ℝ)) (x : ℝ) (hx : x ∈ Set.Icc 0 (π/2))
    (h : 2/25 ≤ diskValue L x) :
    ∃ i : Branch L, x ∈ arc (signed i) i.2.2 ∧ diskValue L x = wave (signed i) x := by
  classical
  obtain ⟨v,hv,he⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty (0,0) L)
    (fun w => |wave w x|)
  change diskValue L x = |wave v x| at he
  have hL : v ∈ L := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp [wave] at he
      linarith
    · exact hv
  suffices hh : ∃ b : Bool, diskValue L x = wave (if b then v else -v) x by
    obtain ⟨b,hb⟩ := hh
    by_cases hD : 0 ≤ waveD (if b then v else -v) x
    · exact ⟨(⟨v,hL⟩,b,true), ⟨hx,h.trans hb.le,hD⟩,hb⟩
    · exact ⟨(⟨v,hL⟩,b,false), ⟨hx,h.trans hb.le,(lt_of_not_ge hD).le⟩,hb⟩
  rcases le_total 0 (wave v x) with hp | hn
  · exact ⟨true,he.trans (abs_of_nonneg hp)⟩
  · refine ⟨false, ?_⟩
    rw [he, abs_of_nonpos hn]
    simp [wave]
    ring

private noncomputable def band {L : Finset (ℝ × ℝ)} (i : Branch L) (s : Set ℝ) : Set ℝ :=
  arc (signed i) i.2.2 ∩ wave (signed i) ⁻¹' s

private lemma band_cover (L : Finset (ℝ × ℝ))
    (h : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), 2/25 ≤ diskValue L θ) (s : Set ℝ) :
    {θ | θ ∈ Set.Icc 0 (π/2) ∧ diskValue L θ ∈ s} ⊆ ⋃ i : Branch L, band i s := by
  rintro θ ⟨hθ,hs⟩
  obtain ⟨i,hi,he⟩ := choose_branch L θ hθ (h θ hθ)
  rw [he] at hs
  exact Set.mem_iUnion.mpr ⟨i,hi,hs⟩

private lemma band_length {L : Finset (ℝ × ℝ)} (i : Branch L)
    (x y : ℝ) (hxy : x ≤ y) :
    volume.real (band i (Set.Ioc x y)) ≤ 20 * √(y-x) := by
  rcases (band i (Set.Ioc x y)).eq_empty_or_nonempty with h | h
  · rw [h, measureReal_empty]
    positivity
  obtain ⟨t, ht, h1⟩ := h
  change x < wave (signed i) t ∧ wave (signed i) t ≤ y at h1
  let d := 10 * √(y-x)
  have he : band i (Set.Ioc x y) ⊆ Set.Icc (t-d) (t+d) := by
    rintro u ⟨hu,h2⟩
    change x < wave (signed i) u ∧ wave (signed i) u ≤ y at h2
    have hs := arc_spread _ _ hu ht
    have hw : |wave (signed i) u - wave (signed i) t| ≤ y-x :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hd : (u-t)^2 ≤ d^2 := by
      unfold d
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hxy)]
      linarith
    have h := abs_le.mp (abs_le_of_sq_le_sq hd (show 0 ≤ d by unfold d; positivity))
    exact ⟨by linarith, by linarith⟩
  apply (measureReal_mono he isCompact_Icc.measure_lt_top.ne).trans
  rw [Real.volume_real_Icc]
  unfold d
  exact max_le (by linarith) (by positivity)

/-- The angular sublevel length is uniformly Hölder continuous with
exponent one half. No uniqueness of the maximizing form is required. -/
public theorem disk_area_holder (L : Finset (ℝ × ℝ))
    (h : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), 2/25 ≤ diskValue L θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, x ≤ y →
      |diskArea L y - diskArea L x| ≤ K * Real.sqrt (y-x) := by
  classical
  refine ⟨Fintype.card (Branch L) * 20 + 1, by positivity, ?_⟩
  intro x y hxy
  let A := fun u => {θ | θ ∈ Set.Icc 0 (π/2) ∧ diskValue L θ ≤ u}
  have compact (u : ℝ) : IsCompact (A u) :=
    isCompact_Icc.inter_right (isClosed_le (diskValue_continuous L) continuous_const)
  have sub : A x ⊆ A y := fun _ hθ => ⟨hθ.1,hθ.2.trans hxy⟩
  have he : A y \ A x ⊆ ⋃ i : Branch L, band i (Set.Ioc x y) := by
    apply Set.Subset.trans _ (band_cover L h _)
    rintro θ ⟨⟨hθ,hy⟩,hx⟩
    exact ⟨hθ,lt_of_not_ge (fun hx' => hx ⟨hθ,hx'⟩),hy⟩
  have hb : (⋃ i : Branch L, band i (Set.Ioc x y)) ⊆ Set.Icc 0 (π/2) := by
    intro θ hθ
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hθ
    exact hi.1.1
  change |volume.real (A y) - volume.real (A x)| ≤ _
  rw [← measureReal_sdiff sub (compact x).measurableSet (compact y).measure_lt_top.ne,
    abs_of_nonneg measureReal_nonneg]
  calc
    _ ≤ volume.real (⋃ i : Branch L, band i (Set.Ioc x y)) :=
      measureReal_mono he (measure_ne_top_of_subset hb isCompact_Icc.measure_lt_top.ne)
    _ ≤ ∑ i : Branch L, volume.real (band i (Set.Ioc x y)) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Branch L, 20 * √(y-x) := Finset.sum_le_sum (fun i _ => band_length i x y hxy)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      linarith [Real.sqrt_nonneg (y-x)]

private lemma wave_deriv (v : ℝ × ℝ) (x : ℝ) : HasDerivAt (wave v) (waveD v x) x := by
  have h := ((Real.hasDerivAt_cos x).const_mul v.1).add ((Real.hasDerivAt_sin x).const_mul v.2)
  rw [show v.1 * -sin x + v.2 * cos x = waveD v x by unfold waveD; ring] at h
  exact h

private lemma arc_inj (v : ℝ × ℝ) (up : Bool) : Set.InjOn (wave v) (arc v up) := by
  intro x hx y hy he
  have h := arc_spread v up hx hy
  rw [he, sub_self, abs_zero, mul_zero] at h
  nlinarith [sq_nonneg (x-y)]

private lemma critical_unique (v : ℝ × ℝ) (up : Bool) :
    {x | x ∈ arc v up ∧ waveD v x = 0}.Subsingleton := by
  have energy (x : ℝ) : (wave v x)^2 + (waveD v x)^2 = v.1^2 + v.2^2 := by
    unfold wave waveD
    linear_combination (v.1^2 + v.2^2) * Real.sin_sq_add_cos_sq x
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  apply arc_inj v up hx hy
  have h := (energy x).trans (energy y).symm
  rw [hx', hy'] at h
  exact (sq_eq_sq₀ (by linarith [hx.2.1]) (by linarith [hy.2.1])).mp (by linarith)

private lemma arc_null (v : ℝ × ℝ) (up : Bool) (s : Set ℝ)
    (hs : volume s = 0) : volume (arc v up ∩ wave v ⁻¹' s) = 0 := by
  let T := arc v up ∩ wave v ⁻¹' toMeasurable volume s
  have hm : MeasurableSet T := by
    have hc : IsClosed (arc v up) := by
      have h : IsClosed {x | if up then 0 ≤ waveD v x else waveD v x ≤ 0} := by
        cases up <;> simp only [Bool.false_eq_true, ↓reduceIte, waveD] <;>
          apply isClosed_le <;> fun_prop
      exact isClosed_Icc.inter ((isClosed_le continuous_const
        (show Continuous (wave v) by unfold wave; fun_prop)).inter h)
    exact hc.measurableSet.inter ((measurableSet_toMeasurable volume s).preimage
      (show Measurable (wave v) by unfold wave; fun_prop))
  have hi : volume (wave v '' T) = 0 := by
    apply measure_mono_null _ ((measure_toMeasurable s).trans hs)
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  have hder : ∀ x ∈ T, HasDerivWithinAt (wave v) (waveD v x) T x :=
    fun x _ => (wave_deriv v x).hasDerivWithinAt
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul hm hder
    ((arc_inj v up).mono Set.inter_subset_left) (fun _ => 1)
  have he : (∫⁻ x in T, ENNReal.ofReal |waveD v x|) = 0 := by
    simpa [hi] using hj.symm
  have hme : Measurable (fun x => ENNReal.ofReal |waveD v x|) := by
    unfold waveD
    fun_prop
  have hae : ∀ᵐ x ∂volume.restrict T, ENNReal.ofReal |waveD v x| = 0 :=
    (lintegral_eq_zero_iff hme).mp he
  have hn := ae_iff.mp ((ae_restrict_iff' hm).mp hae)
  apply measure_mono_null _ (measure_union_null hn ((critical_unique v up).measure_zero volume))
  rintro x ⟨hx,hxs⟩
  by_cases h : waveD v x = 0
  · exact Or.inr ⟨hx,h⟩
  left
  intro hh
  have hz := ENNReal.ofReal_eq_zero.mp (hh ⟨hx,subset_toMeasurable volume s hxs⟩)
  exact (abs_pos.mpr h).not_ge hz

/-- The angular distribution of the maximum is absolutely continuous
with respect to Lebesgue measure. The target null set need not be Borel. -/
public theorem disk_null (L : Finset (ℝ × ℝ))
    (h : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), 2/25 ≤ diskValue L θ)
    (s : Set ℝ) (hs : volume s = 0) :
    volume {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧ diskValue L θ ∈ s} = 0 := by
  apply measure_mono_null (band_cover L h s)
  exact measure_iUnion_null (fun i => arc_null (signed i) i.2.2 s hs)

end Paper20
