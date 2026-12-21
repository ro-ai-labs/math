import Paper20.DirectionalMaximum

/-! The limiting maximum outside S₅ depends only on the direction of the
modulus. Both the centering at 1 and the bounded error in the exact
formula disappear after division by the Euclidean length. -/

namespace Paper20
open Paper7 Filter Topology

/-- Along any sequence of primary moduli coprime to five with lengths
tending to infinity and directions tending to (x,y), the normalized
maximum converges to the support function of the two dominant families. -/
theorem dir_limit (c : ℕ → GInt) (x y : ℝ)
    (hc : ∀ n, IsPrimary (c n)) (hN : ∀ n, 5 < gnorm (c n))
    (h5 : ∀ n, gnorm (c n) % 5 ≠ 0)
    (hC : Tendsto (fun n => Real.sqrt (gnorm (c n) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => ((c n).1 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((c n).2 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => (dirMax (c n) : ℝ) / (20 * Real.sqrt (gnorm (c n) : ℝ)))
      atTop (𝓝 (max (4*|x| + 2*|y|) (5*|y|) / 20)) := by
  let C (n : ℕ) := Real.sqrt (gnorm (c n) : ℝ)
  let L := max (4*|x| + 2*|y|) (5*|y|)
  have hnn (n : ℕ) : 0 ≤ C n := Real.sqrt_nonneg _
  have h1 : Tendsto (fun n => 1 / C n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hC
  have hx' : Tendsto (fun n => (((c n).1 : ℝ) - 1) / C n) atTop (𝓝 x) := by
    simpa only [sub_zero, sub_div] using hx.sub h1
  have hH : Tendsto (fun n => (dirHeight (c n) : ℝ) / C n) atTop (𝓝 L) := by
    refine (((hx'.abs.const_mul 4).add (hy.abs.const_mul 2)).max (hy.abs.const_mul 5)).congr'
      (Eventually.of_forall fun n => ?_)
    change max (4*|(((c n).1 : ℝ) - 1) / C n| + 2*|((c n).2 : ℝ) / C n|)
      (5*|((c n).2 : ℝ) / C n|) = _
    simp only [dirHeight, Int.cast_max, Int.cast_abs, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat, Int.cast_one, abs_div, abs_of_nonneg (hnn n),
      ← mul_div_assoc, ← add_div, max_div_div_right (hnn n)]
  have he : Tendsto (fun n => 16 / C n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hC
  have hb (n : ℕ) : (dirHeight (c n) : ℝ) - 16 ≤ dirMax (c n) ∧
      (dirMax (c n) : ℝ) ≤ dirHeight (c n) + 16 := by
    have hd : |(dirMax (c n) : ℝ) - (dirHeight (c n) : ℝ)| ≤ 16 := by
      exact_mod_cast (dir_exact (c n) (hc n) (hN n) (h5 n)).2
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    constructor <;> linarith
  have hM : Tendsto (fun n => (dirMax (c n) : ℝ) / C n) atTop (𝓝 L) := by
    have hl := hH.sub he
    have hu := hH.add he
    rw [sub_zero] at hl
    rw [add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    · intro n
      simp only [← sub_div]
      exact div_le_div_of_nonneg_right (hb n).1 (hnn n)
    · intro n
      simp only [← add_div]
      exact div_le_div_of_nonneg_right (hb n).2 (hnn n)
  refine (hM.div_const 20).congr' (Eventually.of_forall fun n => ?_)
  rw [div_div, mul_comm (C n)]

end Paper20
