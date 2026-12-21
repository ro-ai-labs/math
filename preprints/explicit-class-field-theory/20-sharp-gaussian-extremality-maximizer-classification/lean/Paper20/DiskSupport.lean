import Paper20.DiskProfiles
import Paper20.DiskRegular

/-!
The finite angular mixture inherits the Hölder bound and absolute
continuity. The profile with all seven divisibility tests satisfied
alone takes every value between the two endpoints of the support.
-/

namespace Paper20
open Real MeasureTheory

private lemma mix_subtract (f g : Fin 128 ⊕ Bool → ℝ) :
    diskMix f - diskMix g = diskMix (fun i => f i - g i) := by
  unfold diskMix
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

set_option maxRecDepth 8192 in
/-- Uniform one-half Hölder bound for the limiting disk CDF. -/
theorem disk_cdf_holder : ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, x ≤ y →
    |diskCDF y - diskCDF x| ≤ K * Real.sqrt (y-x) := by
  classical
  choose K hK husing using fun i => disk_area_holder (diskLines i) (disk_floor i)
  let B := 1 + ∑ i, K i
  have hs : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => (hK i).le
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one hs
  refine ⟨2/π*B, by positivity, ?_⟩
  intro x y hxy
  have hb (i : Fin 128 ⊕ Bool) :
      |diskArea (diskLines i) y - diskArea (diskLines i) x| ≤ B * √(y-x) := by
    have hu : K i ≤ ∑ j, K j :=
      Finset.single_le_sum (fun j _ => (hK j).le) (Finset.mem_univ i)
    exact (husing i x y hxy).trans
      (mul_le_mul_of_nonneg_right (hu.trans (le_add_of_nonneg_left zero_le_one)) (Real.sqrt_nonneg _))
  unfold diskCDF
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2/π), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mix_subtract]
  apply abs_le.mpr
  constructor
  · rw [← disk_mix_const (-(B * √(y-x)))]
    exact disk_mix_mono _ _ fun i => (abs_le.mp (hb i)).1
  · rw [← disk_mix_const (B * √(y-x))]
    exact disk_mix_mono _ _ fun i => (abs_le.mp (hb i)).2

/-- Every Lebesgue-null set has zero mass in the angular mixture. -/
theorem disk_cdf_null (s : Set ℝ) (hs : volume s = 0) :
    diskMix (fun i => volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧
      diskValue (diskLines i) θ ∈ s}) = 0 := by
  have he (i : Fin 128 ⊕ Bool) :
      volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧ diskValue (diskLines i) θ ∈ s} = 0 := by
    rw [Measure.real, disk_null _ (disk_floor i) _ hs, ENNReal.toReal_zero]
  simp only [he, disk_mix_const]

private lemma support_endpoints :
    diskValue (diskLines (.inl 127)) 0 = 2/25 ∧
    diskValue (diskLines (.inl 127)) (π/2) = 1/4 := by
  have he : diskRows (.inl 127) = [⟨4,3,50⟩, ⟨0,1,4⟩] := by decide
  rw [disk_value_eq, disk_value_eq, he]
  norm_num [AngularLine.eval]

private lemma support_value_upper (i : Fin 128 ⊕ Bool) (θ : ℝ) (ht : θ ∈ Set.Icc 0 (π/2)) :
    diskValue (diskLines i) θ ≤ 1/4 := by
  have h : 1/(2*√5) ≤ 1/4 := by
    have hs : 2 ≤ √5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact (disk_tail_iff i θ _ ht h).mpr (by linarith [Real.sin_le_one θ])

private lemma support_pos (x y : ℝ) (hxy : x < y) (hx : x < 1/4) (hy : 2/25 < y) :
    0 < volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧
      x < diskValue (diskLines (.inl 127)) θ ∧ diskValue (diskLines (.inl 127)) θ < y} := by
  let f := diskValue (diskLines (.inl 127))
  have h : max x (2/25) < min y (1/4) :=
    max_lt (lt_min hxy hx) (lt_min hy (by norm_num))
  obtain ⟨z,hlo,hhi⟩ := exists_between h
  obtain ⟨hxz,hz⟩ := max_lt_iff.mp hlo
  obtain ⟨hzy,hz'⟩ := lt_min_iff.mp hhi
  have h0 : f 0 < z := support_endpoints.1.trans_lt hz
  have h1 : z < f (π/2) := hz'.trans_eq support_endpoints.2.symm
  have hc : Continuous f := diskValue_continuous _
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ π/2 by positivity)
    hc.continuousOn (show z ∈ Set.Icc (f 0) (f (π/2)) from ⟨h0.le,h1.le⟩)
  have ht0 : 0 < t := ht.1.lt_of_ne (by intro h; rw [← h] at he; exact h0.ne he)
  have ht1 : t < π/2 := ht.2.lt_of_ne (by intro h; rw [h] at he; exact h1.ne he.symm)
  let A := Set.Ioo 0 (π/2) ∩ f ⁻¹' Set.Ioo x y
  have hop : IsOpen A := isOpen_Ioo.inter (isOpen_Ioo.preimage hc)
  have hp : 0 < volume A := hop.measure_pos volume ⟨t, ⟨ht0,ht1⟩, by
    change x < f t ∧ f t < y
    rw [he]; exact ⟨hxz,hzy⟩⟩
  apply ENNReal.toReal_pos
  · have hs : A ⊆ {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧ x < f θ ∧ f θ < y} :=
      fun _ hw => ⟨⟨hw.1.1.le,hw.1.2.le⟩,hw.2⟩
    exact (hp.trans_le (measure_mono hs)).ne'
  · exact measure_ne_top_of_subset (fun _ hw => hw.1) isCompact_Icc.measure_lt_top.ne

set_option maxRecDepth 8192 in
/-- An open interval has positive mass precisely when it meets the
interior of the support [2/25,1/4]. -/
theorem disk_cdf_support (x y : ℝ) :
    0 < diskMix (fun i => volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧
      x < diskValue (diskLines i) θ ∧ diskValue (diskLines i) θ < y}) ↔
      x < y ∧ x < 1/4 ∧ 2/25 < y := by
  let f (i : Fin 128 ⊕ Bool) := volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧
      x < diskValue (diskLines i) θ ∧ diskValue (diskLines i) θ < y}
  change 0 < diskMix f ↔ _
  constructor
  · intro hm
    by_contra hn
    have hz (i : Fin 128 ⊕ Bool) : f i = 0 := by
      have he : {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧ x < diskValue (diskLines i) θ ∧
          diskValue (diskLines i) θ < y} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro θ ⟨ht,hx,hy⟩
        exact hn ⟨hx.trans hy,hx.trans_le (support_value_upper i θ ht),
          (disk_floor i θ ht).trans_lt hy⟩
      unfold f
      rw [he, measureReal_empty]
    rw [show f = (fun _ => 0) from funext hz, disk_mix_const] at hm
    exact hm.false
  · rintro ⟨hxy,hx,hy⟩
    have hn (i : Fin 128 ⊕ Bool) : 0 ≤ f i := measureReal_nonneg
    have hp : 0 < f (.inl 127) := support_pos x y hxy hx hy
    have hm : 0 < (angularMass 127 : ℝ) := by
      exact_mod_cast (show 0 < angularMass 127 by decide)
    have hs : 0 < ∑ m : Fin 128, (angularMass m : ℝ)*f (.inl m) :=
      (mul_pos hm hp).trans_le (Finset.single_le_sum (f := fun m => (angularMass m : ℝ)*f (.inl m))
        (fun m _ => mul_nonneg (by positivity) (hn _)) (Finset.mem_univ _))
    unfold diskMix
    exact div_pos (add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (by norm_num) (hn _)) (mul_nonneg (by norm_num) (hn _)))
      (div_pos hs (by norm_num))) (by norm_num)

end Paper20
