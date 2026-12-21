import Paper20.OneFiveHeight

/-! The offsets of all four rows stay bounded. The estimate below
allows for the two exceptional moduli, so no truncation is needed. -/
namespace Paper20
open Paper7 Filter Topology

/-- After normalization, only the three homogeneous terms survive. -/
theorem one_target_limit (c : ℕ → GInt) (x y : ℝ)
    (hC : Tendsto (fun n => Real.sqrt (gnorm (c n) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => ((c n).1 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((c n).2 : ℝ) / Real.sqrt (gnorm (c n) : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => (oneTarget (c n) : ℝ) / (20 * Real.sqrt (gnorm (c n) : ℝ)))
      atTop (𝓝 (max (max (5*|y|) |4*x-2*y|) |3*x+y| / 20)) := by
  let C (n : ℕ) := Real.sqrt (gnorm (c n) : ℝ)
  let L := max (max (5*|y|) |4*x-2*y|) |3*x+y|
  have hnn (n : ℕ) : 0 ≤ C n := Real.sqrt_nonneg _
  have h1 : Tendsto (fun n => 1 / C n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hC
  have hx' : Tendsto (fun n => (((c n).1 : ℝ) - 1) / C n) atTop (𝓝 x) := by
    simpa only [sub_zero, sub_div] using hx.sub h1
  have hH : Tendsto (fun n => (oneHeight (c n) : ℝ) / C n) atTop (𝓝 L) := by
    refine (((hy.abs.const_mul 5).max ((hx'.const_mul 4).sub (hy.const_mul 2)).abs).max
      ((hx'.const_mul 3).add hy).abs).congr' (Eventually.of_forall fun n => ?_)
    change max (max (5*|((c n).2 : ℝ) / C n|)
      |4*((((c n).1 : ℝ) - 1) / C n) - 2*(((c n).2 : ℝ) / C n)|)
      |3*((((c n).1 : ℝ) - 1) / C n) + ((c n).2 : ℝ) / C n| = _
    simp only [oneHeight, Int.cast_max, Int.cast_abs, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat, Int.cast_one, ← mul_div_assoc, ← add_div, ← sub_div,
      abs_div, abs_of_nonneg (hnn n), max_div_div_right (hnn n)]
  have he : Tendsto (fun n => 36 / C n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hC
  have hb (n : ℕ) : (oneHeight (c n) : ℝ) - 36 ≤ oneTarget (c n) ∧
      (oneTarget (c n) : ℝ) ≤ oneHeight (c n) + 36 := by
    have hd : |(oneTarget (c n) : ℝ) - (oneHeight (c n) : ℝ)| ≤ 36 := by
      have hb := abs_le.mp (one_height (c n))
      have ht : |oneTarget (c n) - oneHeight (c n)| ≤ 36 := by
        unfold oneTarget
        rw [abs_le]
        split <;> omega
      exact_mod_cast ht
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    constructor <;> linarith
  have hM : Tendsto (fun n => (oneTarget (c n) : ℝ) / C n) atTop (𝓝 L) := by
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
