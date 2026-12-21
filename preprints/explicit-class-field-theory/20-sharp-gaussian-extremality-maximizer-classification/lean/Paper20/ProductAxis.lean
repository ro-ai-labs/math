import Paper20.ProductCut
import Paper20.ProductExclusions
import Paper20.ProductWitness
import Paper20.ProductFiveWitness

/-! The real-axis law directly from the cocycle. This argument uses no
finite census of moduli and does not assume the candidate formula. -/
namespace Paper20
open Paper7 Filter Topology

/-- Supremum over primary lifts outside the five classes. -/
noncomputable def axisMax (r : ℤ) : ℝ :=
  sSup {v : ℝ | ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (r,0) ∧
    ¬ InS5 M.a (r,0) ∧ v = |(KPlusMat M : ℝ)|}

private lemma radius : (21:ℝ)/4 ≤ 3/4*(1+Real.sqrt 37) := by
  have : 6 ≤ Real.sqrt 37 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

private lemma axis_upper (r : ℤ) (hc : IsPrimary (r,0)) (hr : 5 ∣ r)
    (hN : 5 < gnorm (r,0)) (M : SL2Zi) (ha : IsPrimary M.a) (he : M.c = (r,0))
    (ho : ¬ InS5 M.a (r,0)) :
    |(KPlusMat M : ℝ)| ≤ axisSlope r * |(r:ℝ)| + 3/4*(1+Real.sqrt 37) := by
  have hn : 5 < gnorm M.c := he.symm ▸ hN
  have hc' : IsPrimary M.c := he.symm ▸ hc
  have hz : M.c ≠ (0,0) := (gnorm_pos_iff M.c).mp (by omega)
  obtain ⟨P, hnz, hs⟩ := exists_short_gaussian_vector M.a M.c hz
  obtain ⟨hu, hd⟩ := short_vector_both_nonzero M P (by omega) hnz hs
  have hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  rw [← hQ] at hd hs
  by_cases h4 : gnorm P.c * gnorm (P.inv * M).c ≤ 4
  · have hh := (dir_small M P ha hc' hn (by rwa [he]) hu hd h4).1
    rw [he, show dirBase (r,0) = 0 by rfl] at hh
    have hu' : |(KPlusMat M : ℝ)| ≤ 1 := by exact_mod_cast (show |KPlusMat M| ≤ 1 by omega)
    have hpos : 0 ≤ axisSlope r := by unfold axisSlope; split_ifs <;> norm_num
    linarith only [hu', radius, mul_nonneg hpos (abs_nonneg (r:ℝ))]
  by_cases h37 : 37 < gnorm P.c * gnorm (P.inv * M).c
  · have hr' : 0 < |r| := abs_pos.mpr (by rintro rfl; exact hz he)
    exact (product_cut M P r ha hc' he hr hr' hu hd h37 hs).trans (add_le_add_right radius _)
  have hlo : 5 ≤ gnorm P.c * gnorm (P.inv * M).c := by omega
  obtain ⟨v,hv,hk⟩ := product_bound M P ha hc' hlo (le_of_not_gt h37)
  have hcap := product_axis_cap M P r he hr hlo (le_of_not_gt h37) v hv
  rw [he] at hk
  simp only [mul_zero, add_zero, Int.cast_mul, abs_mul] at hk
  rw [Int.cast_mul] at hcap
  refine hk.trans (add_le_add_left ?_ _)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hcap (abs_nonneg _)

private lemma axis_lower (r : ℤ) (hc : IsPrimary (r,0)) (hr : 5 ∣ r)
    (hN : 5 < gnorm (r,0)) :
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = (r,0) ∧ ¬ InS5 M.a (r,0) ∧
    axisSlope r * |(r:ℝ)| - 3/4*(1+Real.sqrt 37) ≤ |(KPlusMat M : ℝ)| := by
  by_cases h14 : 196 < gnorm (r,0)
  · obtain ⟨h17,h13,h3,h37⟩ := product_real_witness r hc (by simpa [gnorm] using h14)
    unfold axisSlope
    split
    · rename_i h
      obtain ⟨M, ha, he, _, ho, hu⟩ := h17 h
      exact ⟨M,ha,he,ho,by linarith only [radius, hu]⟩
    split
    · rename_i h
      obtain ⟨M, ha, he, _, ho, hu⟩ := h13 h
      exact ⟨M,ha,he,ho,by linarith only [radius, hu]⟩
    split
    · rename_i h
      obtain ⟨M, ha, he, _, ho, hu⟩ := h3 h
      exact ⟨M,ha,he,ho,by linarith only [radius, hu]⟩
    split
    · rename_i h
      obtain ⟨M, ha, he, _, ho, hu⟩ := h37 h
      exact ⟨M,ha,he,ho,by linarith only [radius, hu]⟩
    exact product_five_witness r hc hr h14
  obtain ⟨M, ha, he, ho, _⟩ := dir_base_attained (r,0) hc hN
  refine ⟨M, ha, he, ho, ?_⟩
  have hb : |(r:ℝ)| ≤ 14 := by
    simp [gnorm] at h14
    exact_mod_cast (show |r| ≤ 14 by nlinarith [sq_abs r])
  have hs : axisSlope r ≤ 2/17 := by unfold axisSlope; split_ifs <;> norm_num
  linarith only [radius, hb, mul_le_mul_of_nonneg_right hs (abs_nonneg (r:ℝ)),
    abs_nonneg (KPlusMat M : ℝ)]

/-- Corollary 7.5, with a uniform effective bound for every admissible r. -/
theorem axis_error (r : ℤ) (hc : IsPrimary (r,0)) (hr : 5 ∣ r) (hN : 5 < gnorm (r,0)) :
    |axisMax r - axisSlope r * (|(r:ℝ)|)| ≤ 3/4*(1+Real.sqrt 37) := by
  obtain ⟨M,ha,he,ho,hv⟩ := axis_lower r hc hr hN
  let S := {v : ℝ | ∃ A : SL2Zi, IsPrimary A.a ∧ A.c = (r,0) ∧
    ¬ InS5 A.a (r,0) ∧ v = |(KPlusMat A : ℝ)|}
  have hmem : |(KPlusMat M : ℝ)| ∈ S := ⟨M,ha,he,ho,rfl⟩
  have hup : ∀ v ∈ S, v ≤ axisSlope r * |(r:ℝ)| + 3/4*(1+Real.sqrt 37) := by
    rintro v ⟨A,hA,hcA,hout,rfl⟩
    exact axis_upper r hc hr hN A hA hcA hout
  have hi : sSup S ≤ _ := csSup_le ⟨_,hmem⟩ hup
  have lo : |(KPlusMat M : ℝ)| ≤ sSup S := le_csSup ⟨_, fun _ h => hup _ h⟩ hmem
  change |sSup S - axisSlope r * (|(r:ℝ)|)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [lo, hi, hv]

/-- Every sequence with the indicated first missing prime has the claimed limit. -/
theorem axis_limit (r : ℕ → ℤ) (α : ℝ) (hc : ∀ n, IsPrimary (r n,0))
    (hr : ∀ n, 5 ∣ r n) (hN : ∀ n, 5 < gnorm (r n,0))
    (hs : ∀ n, axisSlope (r n) = α)
    (hC : Tendsto (fun n => |(r n : ℝ)|) atTop atTop) :
    Tendsto (fun n => axisMax (r n) / |(r n : ℝ)|) atTop (𝓝 α) := by
  have he : Tendsto (fun n => (3/4*(1+Real.sqrt 37)) / |(r n : ℝ)|)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hC
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) he)
  have hn : 0 < |(r n : ℝ)| := by
    have h : r n ≠ 0 := by
      intro hz
      have hh := hN n
      simp [hz, gnorm] at hh
    exact abs_pos.mpr (by exact_mod_cast h)
  have h := axis_error (r n) (hc n) (hr n) (hN n)
  rw [hs] at h
  have hid : axisMax (r n) / |(r n : ℝ)| - α =
      (axisMax (r n) - α * |(r n : ℝ)|) / |(r n : ℝ)| := by
    rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hn)]
  rw [Real.dist_eq, hid, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right h hn.le

end Paper20
