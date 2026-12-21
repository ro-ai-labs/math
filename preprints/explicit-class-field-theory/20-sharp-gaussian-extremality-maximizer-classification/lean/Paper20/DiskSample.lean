import Paper20.DiskMax

/-! Uniform sampling of primary moduli in a disk. -/
namespace Paper20
open Paper7

def diskSample (R : ℝ) : Set GInt :=
  {c : GInt | IsPrimary c ∧ 5 < gnorm c ∧ (gnorm c : ℝ) ≤ R^2}

noncomputable def diskEmpirical (R z : ℝ) : ℝ :=
  ({c ∈ diskSample R | diskMax c / Real.sqrt (gnorm c:ℝ) ≤ z}.ncard : ℝ) /
    (diskSample R).ncard

end Paper20
