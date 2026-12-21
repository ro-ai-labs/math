module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-! The angular envelope of a finite family of linear forms and the
length of its sublevel set in the first quadrant. -/
@[expose] public section

namespace Paper20
open Real MeasureTheory

/-- The extra zero form gives the value zero for an empty family. -/
noncomputable def diskValue (L : Finset (ℝ × ℝ)) (θ : ℝ) : ℝ := by
  classical
  exact (insert (0,0) L).sup' (Finset.insert_nonempty _ _)
    (fun v => |v.1 * cos θ + v.2 * sin θ|)

/-- Angular measure in radians, before normalization by π/2. -/
noncomputable def diskArea (L : Finset (ℝ × ℝ)) (z : ℝ) : ℝ :=
  volume.real {θ : ℝ | θ ∈ Set.Icc 0 (π / 2) ∧ diskValue L θ ≤ z}

end Paper20
