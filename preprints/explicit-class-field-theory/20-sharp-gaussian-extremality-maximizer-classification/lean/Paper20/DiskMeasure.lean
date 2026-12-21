import Paper20.DiskSupport

/-!
The limiting distribution as a Borel probability measure. Each summand
pushes forward angular length on the first quadrant. The factor 2/π
normalizes that length, and the remaining coefficients are residue densities.
-/

namespace Paper20
open Real MeasureTheory
open scoped ENNReal

/-- Distribution of the angular model under the primary disk sampling law. -/
noncomputable def diskLimit : Measure ℝ :=
  let μ (i : Fin 128 ⊕ Bool) :=
    (volume.restrict (Set.Icc (0:ℝ) (π/2))).map (diskValue (diskLines i))
  (ENNReal.ofReal (2/π) / 25) •
    ((20:ℝ≥0∞) • μ (.inr true) + (4:ℝ≥0∞) • μ (.inr false) +
      (601769961:ℝ≥0∞)⁻¹ • (∑ m : Fin 128, (angularMass m : ℝ≥0∞) • μ (.inl m)))

private lemma diskLimit_apply (s : Set ℝ) (hs : MeasurableSet s) :
    diskLimit s = ENNReal.ofReal (2/π * diskMix (fun i =>
      volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧ diskValue (diskLines i) θ ∈ s})) := by
  let f (i : Fin 128 ⊕ Bool) :=
    volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧ diskValue (diskLines i) θ ∈ s}
  have hf (i) : 0 ≤ f i := measureReal_nonneg
  have he (i : Fin 128 ⊕ Bool) :
      (volume.restrict (Set.Icc (0:ℝ) (π/2))).map (diskValue (diskLines i)) s =
        ENNReal.ofReal (f i) := by
    rw [Measure.map_apply (diskValue_continuous _).measurable hs,
      Measure.restrict_apply' measurableSet_Icc, Set.inter_comm]
    unfold f
    rw [measureReal_def, ENNReal.ofReal_toReal]
    · rfl
    · exact measure_ne_top_of_subset (fun _ hw => hw.1) isCompact_Icc.measure_lt_top.ne
  change diskLimit s = ENNReal.ofReal (2/π * diskMix f)
  have hn (m : Fin 128) : 0 ≤ (angularMass m : ℝ) * f (.inl m) :=
    mul_nonneg (by positivity) (hf _)
  have ha := mul_nonneg (show (0:ℝ) ≤ 20 by norm_num) (hf (.inr true))
  have hb := mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (hf (.inr false))
  have hc := div_nonneg (Finset.sum_nonneg (s := Finset.univ) (fun m _ => hn m))
    (show (0:ℝ) ≤ 601769961 by norm_num)
  rw [diskMix, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 25),
    ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb,
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 601769961), ENNReal.ofReal_sum_of_nonneg (fun m _ => hn m)]
  simp only [diskLimit, smul_apply, add_apply, sum_apply, he,
    smul_eq_mul, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 20),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [mul_comm (601769961:ℝ≥0∞)⁻¹, ← div_eq_mul_inv,
    div_eq_mul_inv _ (25:ℝ≥0∞), mul_assoc, mul_comm (25:ℝ≥0∞)⁻¹, ← div_eq_mul_inv]

theorem disk_probability : IsProbabilityMeasure diskLimit := by
  constructor
  rw [diskLimit_apply _ MeasurableSet.univ]
  simp only [Set.mem_univ, and_true, Set.ofPred_mem_eq, disk_mix_const,
    Real.volume_real_Icc, sub_zero, max_eq_left (by positivity : 0 ≤ π/2)]
  rw [show 2/π * (π/2) = 1 by field_simp, ENNReal.ofReal_one]

theorem disk_abs_continuous : diskLimit ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hn
  rw [diskLimit_apply s hs, disk_cdf_null s hn, mul_zero, ENNReal.ofReal_zero]

theorem disk_cdf (z : ℝ) : diskLimit.real (Set.Iic z) = diskCDF z := by
  rw [measureReal_def, diskLimit_apply _ measurableSet_Iic, ENNReal.toReal_ofReal]
  · rfl
  · apply mul_nonneg (by positivity)
    rw [← disk_mix_const 0]
    exact disk_mix_mono _ _ fun _ => measureReal_nonneg

private lemma disk_interval (x y : ℝ) :
    0 < diskLimit (Set.Ioo x y) ↔ x < y ∧ x < 1/4 ∧ 2/25 < y := by
  rw [diskLimit_apply _ measurableSet_Ioo, ENNReal.ofReal_pos,
    mul_pos_iff_of_pos_left (by positivity : 0 < 2/π)]
  exact disk_cdf_support x y

set_option maxRecDepth 8192 in
theorem disk_support : diskLimit.support = Set.Icc (2/25) (1/4) := by
  ext z
  rw [(nhds_basis_Ioo z).mem_measureSupport]
  constructor
  · intro h
    constructor
    · by_contra! hz
      have h' := (disk_interval _ _).mp (h (z-1,2/25) ⟨sub_lt_self _ zero_lt_one,hz⟩)
      exact h'.2.2.false
    · by_contra! hz
      have h' := (disk_interval _ _).mp (h (1/4,z+1) ⟨hz,lt_add_one _⟩)
      exact h'.2.1.false
  · rintro ⟨hl,hu⟩ ⟨x,y⟩ ⟨hx,hy⟩
    exact (disk_interval x y).mpr ⟨hx.trans hy,hx.trans_le hu,hl.trans_lt hy⟩

end Paper20
