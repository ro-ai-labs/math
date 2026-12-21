import Paper20.DiskFrequency
import Paper20.DiskNormalize
import Paper20.DiskPerturb
import Paper20.DiskTail

/-! The limiting distribution of the normalized second maximum.
The count, regularity and arithmetic inputs are all discharged here. -/
namespace Paper20
open Paper7 Real MeasureTheory Filter

/-- The mask mixture is precisely the two elementary profiles and
the twelve rows of the angular classification, with the printed weights. -/
theorem disk_mixture (z : ℝ) :
    diskCDF z = 2/π*((20*diskArea (diskLines (.inr true)) z +
      4*diskArea (diskLines (.inr false)) z +
      ∑ j : Fin 12, (angularProfileWeight j : ℝ) *
        volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧
          angularProfileValue j (cos θ) (sin θ) ≤ z})/25) := by
  let A (j : Fin 12) := volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π/2) ∧
          angularProfileValue j (cos θ) (sin θ) ≤ z}
  have he (m : Fin 128) : diskArea (diskLines (.inl m)) z = A (angularProfileIndex m) := by
    unfold A diskArea
    congr 1
    ext θ
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right (fun h => by rw [disk_value_profile _ _ h])
  unfold diskCDF diskMix
  simp_rw [he]
  rw [← Finset.sum_fiberwise Finset.univ angularProfileIndex, Finset.sum_div]
  congr 4
  funext j
  change _ = (angularProfileWeight j : ℝ) * A j
  have he' : (∑ m : Fin 128 with angularProfileIndex m = j,
      (angularMass m:ℝ)*A (angularProfileIndex m)) = (angularProfileMass j:ℝ)*A j := by
    rw [← angular_profile_mass, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun m h => by rw [(Finset.mem_filter.mp h).2])
  rw [he', angular_profile_weight]
  push_cast
  ring

/-- Sharp uniform order of the Kolmogorov distance. -/
theorem disk_law :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ R : ℝ in atTop,
      k / √R ≤ (⨆ z : ℝ, |diskEmpirical R z - diskCDF z|) ∧
      (⨆ z : ℝ, |diskEmpirical R z - diskCDF z|) ≤ K / √R :=
  disk_uniform_rate diskCDF disk_top disk_cdf_bounds disk_denominator disk_actual_count

/-- The mass strictly above 1/4 has an explicit leading constant. -/
theorem disk_edge_law :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop,
      |1 - diskEmpirical R (1/4) - 8/(3*π*√R)| ≤ K/(R*√R) :=
  disk_endpoint_rate disk_denominator

end Paper20
