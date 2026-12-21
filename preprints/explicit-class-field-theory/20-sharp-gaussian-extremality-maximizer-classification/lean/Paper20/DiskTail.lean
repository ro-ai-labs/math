import Paper20.DiskProfiles
import Paper20.DiskRegular

/-! Above the longest nonvertical coefficient only the sine term contributes. -/
namespace Paper20
open Real MeasureTheory

theorem disk_cdf_bounds (z : ℝ) : 0 ≤ diskCDF z ∧ diskCDF z ≤ 1 := by
  let f := fun i => diskArea (diskLines i) z
  have hlo := disk_mix_mono (fun _ => 0) f (fun _ => measureReal_nonneg)
  have hhi := disk_mix_mono f (fun _ => π/2) (by
    intro i
    have hu : f i ≤ volume.real (Set.Icc (0:ℝ) (π/2)) :=
      measureReal_mono (fun _ h => h.1) (measure_Icc_lt_top.ne)
    rwa [volume_real_Icc,sub_zero,max_eq_left (by positivity)] at hu)
  rw [disk_mix_const] at hlo hhi
  exact ⟨mul_nonneg (by positivity) hlo, (mul_le_mul_of_nonneg_left hhi
    (by positivity : 0 ≤ 2/π)).trans (by field_simp; norm_num)⟩

theorem disk_tail (z : ℝ) (hz : 1/(2*√5) ≤ z) (hu : z ≤ 1/4) :
    diskCDF z = 2/π*arcsin (4*z) := by
  have hp : 0 ≤ 4*z := mul_nonneg (by norm_num) (le_trans (by positivity) hz)
  have ha := arcsin_nonneg.mpr hp
  have hb := arcsin_le_pi_div_two (4*z)
  have eq (i : Fin 128 ⊕ Bool) : diskArea (diskLines i) z = arcsin (4*z) := by
    have he : {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧ diskValue (diskLines i) θ ≤ z} =
        Set.Icc 0 (arcsin (4*z)) := by
      ext θ
      have hh (h : θ ∈ Set.Icc (0:ℝ) (π/2)) :
          diskValue (diskLines i) θ ≤ z ↔ θ ≤ arcsin (4*z) := by
        rw [disk_tail_iff _ _ _ h hz, ← strictMonoOn_sin.le_iff_le
          (show θ ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [h.1,pi_pos], h.2⟩)
          (show arcsin (4*z) ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hb⟩),
          sin_arcsin (by linarith) (by linarith)]
      constructor
      · rintro ⟨h,hh'⟩; exact ⟨h.1,(hh h).mp hh'⟩
      intro h
      have ht : θ ∈ Set.Icc (0:ℝ) (π/2) := ⟨h.1,h.2.trans hb⟩
      exact ⟨ht,(hh ht).mpr h.2⟩
    rw [diskArea,he,volume_real_Icc,sub_zero,max_eq_left ha]
  simp only [diskCDF,eq,disk_mix_const]

theorem disk_top : diskCDF (1/4) = 1 := by
  have h : 2 ≤ √5 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [disk_tail _ (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    le_rfl,show (4:ℝ)*(1/4)=1 by norm_num,arcsin_one]
  field_simp

end Paper20
