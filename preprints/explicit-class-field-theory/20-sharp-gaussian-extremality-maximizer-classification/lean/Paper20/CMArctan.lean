module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic
namespace Paper20
open Filter Real
open scoped Topology

/-! Compare the two endpoint sums of the decreasing arctangent kernel.
The integral up to A lies between those up to n and n+1. -/

private lemma arctan_bounds (n : ℕ) :
    let A : ℝ := n + 1/2
    let T := 4*(∑ k ∈ Finset.range n, A/(A^2 + ((k:ℝ)+1)^2)) + 2/A
    π - 2/A ≤ T ∧ T ≤ π + 2/A := by
  intro A T
  have hp : 0 < A := by unfold A; positivity
  have h (m : ℕ) :
      AntitoneOn (fun x : ℝ => A/(A^2+x^2)) (Set.Icc (0:ℝ) (0+m)) := by
    intro x hx y _ hxy
    exact div_le_div_of_nonneg_left hp.le (by positivity)
      (add_le_add_right (pow_le_pow_left₀ hx.1 hxy 2) _)
  have hl := (h n).sum_le_integral
  have hu := (h (n+1)).integral_le_sum
  rw [Finset.sum_range_succ'] at hu
  simp only [zero_add,Nat.cast_succ,Nat.cast_zero,integral_div_sq_add_sq,
    zero_div,arctan_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hl hu
  have h0 : A / A^2 = 1/A := by field_simp
  rw [h0] at hu
  have h1 := hl.trans (arctan_strictMono.monotone
    (show (n:ℝ) / A ≤ 1 by rw [div_le_iff₀ hp]; unfold A; linarith))
  have h2 := (arctan_strictMono.monotone
    (show 1 ≤ ((n:ℝ)+1) / A by rw [le_div_iff₀ hp]; unfold A; linarith)).trans hu
  rw [arctan_one] at h1 h2
  have he : 2 / A = 2 * (1/A) := by ring
  unfold T
  rw [he]
  constructor <;> linarith only [h1,h2]

/-- The edge sum in the square partial sums of the Legendre relation. -/
public theorem cm_arctan : Tendsto (fun n : ℕ =>
    let A : ℝ := n + 1/2
    (4*∑ k ∈ Finset.range n, A/(A^2 + ((k:ℝ)+1)^2)) + 2/A) atTop (𝓝 Real.pi) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ) + 1/2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/2))
      tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => 2 / ((n:ℝ)+1/2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have hl := (tendsto_const_nhds (x := π)).sub he
  have hu := (tendsto_const_nhds (x := π)).add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => (arctan_bounds n).1) (fun n => (arctan_bounds n).2)

end Paper20
