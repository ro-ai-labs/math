import Paper20.DiskProfiles
import Paper20.AngularLaw
import Paper20.DiskPQ

/-!
Comparison of the matrix supremum with the angular model. Dividing by
the length commutes with the finite maximum, including its zero term.
-/

namespace Paper20
open Paper7 Real

private lemma polar_coordinates (x y : ℝ) (hx : 0 < x) :
    cos (arctan (y/x)) = x / √(x^2+y^2) ∧ sin (arctan (y/x)) = y / √(x^2+y^2) := by
  have he : 1 + (y/x)^2 = (x^2+y^2)/x^2 := by field_simp
  rw [cos_arctan, sin_arctan, he, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  constructor <;> field_simp

private lemma scale_rows (rows : List AngularLine) (x y d : ℝ) (hd : 0 ≤ d) :
    rows.foldr (fun l z => max |l.eval (x/d) (y/d)| z) 0 =
      rows.foldr (fun l z => max |l.eval x y| z) 0 / d := by
  induction rows with
  | nil => simp
  | cons l rows ih =>
    have he : l.eval (x/d) (y/d) = l.eval x y / d := by
      unfold AngularLine.eval; ring
    rw [List.foldr_cons, List.foldr_cons, he, abs_div, abs_of_nonneg hd, ih, max_div_div_right hd]

private lemma polar_model (c : GInt) (hc : IsPrimary c) :
    diskModel (angularFold c) =
      (diskRows (diskIndex (angularFold c))).foldr
        (fun l z => max |l.eval |(c.1 : ℝ)| (|(c.2 : ℝ)|)| z) 0 / √(gnorm c : ℝ) := by
  have hx : 0 < |(c.1 : ℝ)| := by
    obtain ⟨hr,hs⟩ := primary_coords c hc
    exact_mod_cast (abs_pos.mpr (by omega : c.1 ≠ 0))
  have hn : |(c.1 : ℝ)|^2 + |(c.2 : ℝ)|^2 = (gnorm c : ℝ) := by
    simp [gnorm, sq]
  have hang : diskAngle (angularFold c) = arctan (|(c.2 : ℝ)| / |(c.1 : ℝ)|) := by
    simp [diskAngle, angularFold]
  obtain ⟨hco,hsi⟩ := polar_coordinates _ |(c.2 : ℝ)| hx
  rw [hn] at hco hsi
  rw [diskModel, disk_value_eq, hang, hco, hsi, scale_rows _ _ _ _ (Real.sqrt_nonneg _)]

private lemma pq_rows (c : GInt) (h5 : ¬ (5 ∣ c.1 ∧ 5 ∣ c.2)) :
    (diskRows (diskIndex (angularFold c))).foldr
      (fun l z => max |l.eval |(c.1 : ℝ)| (|(c.2 : ℝ)|)| z) 0 = diskPQ c := by
  let x := |(c.1 : ℝ)|
  let y := |(c.2 : ℝ)|
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hxy : ¬ (5 ∣ |c.1| ∧ 5 ∣ |c.2|) := by simpa [dvd_abs] using h5
  unfold diskPQ diskIndex angularFold
  dsimp only
  split
  · change max |(⟨4,2,20⟩ : AngularLine).eval x y|
      (max |(⟨0,1,4⟩ : AngularLine).eval x y| 0) = max (4*x+2*y) (5*y)/20
    norm_num [AngularLine.eval, max_eq_left (abs_nonneg (_ : ℝ))]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      show y/4 = 5*y/20 by ring, max_div_div_right (by norm_num)]
  · rw [ite_eq_left (show |c.2|%5 ≠ 0 by omega)]
    change max |(⟨4,-2,20⟩ : AngularLine).eval x y|
      (max |(⟨3,1,20⟩ : AngularLine).eval x y|
        (max |(⟨0,1,4⟩ : AngularLine).eval x y| 0)) = max (max |4*x-2*y| (3*x+y)) (5*y)/20
    norm_num [AngularLine.eval, max_eq_left (abs_nonneg (_ : ℝ)), ← sub_eq_add_neg]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20),
      abs_of_nonneg (by positivity : 0 ≤ (3*x+y)/20), abs_of_nonneg (by positivity : 0 ≤ y/4),
      show y/4 = 5*y/20 by ring, max_div_div_right (by norm_num), max_div_div_right (by norm_num),
      max_assoc]

/-- At each primary modulus of length above fourteen, normalization
makes the discrepancy at most one hundred divided by the length. -/
theorem disk_pointwise (c : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c) :
    |diskMax c / Real.sqrt (gnorm c : ℝ) - diskModel (angularFold c)| ≤
      100 / Real.sqrt (gnorm c : ℝ) := by
  rw [polar_model c hc, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  by_cases h : 5 ∣ c.1 ∧ 5 ∣ c.2
  · have hi : diskIndex (angularFold c) = .inl (angularMask (angularFold c)) := by
      have h1 := (dvd_abs 5 _).mpr h.1
      have h2 := (dvd_abs 5 _).mpr h.2
      unfold diskIndex angularFold
      dsimp only
      split_ifs <;> first | rfl | omega
    rw [hi]
    change |diskMax c - angularSupport c| ≤ 100
    rw [angular_support_profile]
    have h37 : √37 ≤ 7 := Real.sqrt_le_iff.mpr (by norm_num)
    exact (angular_error c hc h.1 h.2 hN).trans (by linarith)
  · rw [pq_rows c h]
    exact disk_pq_error c hc hN h

end Paper20
