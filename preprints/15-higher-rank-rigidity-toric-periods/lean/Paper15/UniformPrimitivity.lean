import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Paper 15: Exact Analytic Inequality for the `q ≥ 78` Sufficient Primitivity Bound

Proves over `ℝ` (with zero floating-point approximation and zero `native_decide`):
1. For every `t ≥ 15/8`, the cleared degree-12 polynomial
   `P(t) = 4(t^6 - 2t^3 - 1)^2 - t^6 - 4t^4(t^2 + 2t + 1)^2`
   satisfies `8^12 * P(u + 15/8) = ∑_{k=0}^{12} c_k u^k` with every `c_k > 0`.
2. Hence for every `t ≥ 15/8` and every integer `m ≥ 3`,
   `4(t^m - 2 - t^{-m})^2 - 1 > 4(t + t^{-1} + 2)^2`.
3. Meanwhile, at `t = 15/8`, `4(15/8 + 8/15 + 2)^2 < 78 < 79`.
4. Packaging contradiction: no proper odd power `m ≥ 3` can occur for any `q ≥ 78`
   (in particular every prime `q ≥ 79`).
-/

namespace Paper15

/-- Exact Taylor expansion of `8^12 * P(u + 15/8)` showing all 13 coefficients are strictly positive. -/
theorem primitivity_poly_shift_eq (u : ℝ) :
    (8 : ℝ) ^ 12 * (4 * ((u + 15 / 8) ^ 6 - 2 * (u + 15 / 8) ^ 3 - 1) ^ 2
      - (u + 15 / 8) ^ 6
      - 4 * (u + 15 / 8) ^ 4 * ((u + 15 / 8) ^ 2 + 2 * (u + 15 / 8) + 1) ^ 2) =
      370555741444
      + 1070226001987200 * u
      + 5360029340336640 * u ^ 2
      + 12281886253981696 * u ^ 3
      + 17011040723910656 * u ^ 4
      + 15827576699224064 * u ^ 5
      + 10384727634608128 * u ^ 6
      + 4900738945777664 * u ^ 7
      + 1662877052174336 * u ^ 8
      + 397527140532224 * u ^ 9
      + 63780264345600 * u ^ 10
      + 6184752906240 * u ^ 11
      + 274877906944 * u ^ 12 := by
  ring

/-- For every real `t ≥ 15/8`, the cleared primitivity polynomial is strictly positive. -/
theorem primitivity_poly_pos {t : ℝ} (ht : (15 : ℝ) / 8 ≤ t) :
    4 * (t ^ 6 - 2 * t ^ 3 - 1) ^ 2 - t ^ 6 - 4 * t ^ 4 * (t ^ 2 + 2 * t + 1) ^ 2 > 0 := by
  set u : ℝ := t - 15 / 8
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  have ht_eq : t = u + 15 / 8 := by ring
  have h8 : (0 : ℝ) < (8 : ℝ) ^ 12 := by positivity
  suffices h : (8 : ℝ) ^ 12 * (4 * (t ^ 6 - 2 * t ^ 3 - 1) ^ 2 - t ^ 6
      - 4 * t ^ 4 * (t ^ 2 + 2 * t + 1) ^ 2) > 0 by
    nlinarith
  rw [ht_eq, primitivity_poly_shift_eq u]
  positivity

/-- For every real `t ≥ 15/8`, `4(t^3 - 2 - t^{-3})^2 - 1 > 4(t + t^{-1} + 2)^2`. -/
theorem primitivity_cube_ineq {t : ℝ} (ht : (15 : ℝ) / 8 ≤ t) :
    4 * (t ^ 3 - 2 - t⁻¹ ^ 3) ^ 2 - 1 > 4 * (t + t⁻¹ + 2) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  have hpoly := primitivity_poly_pos ht
  have ht6 : 0 < t ^ 6 := by positivity
  have hident :
      t ^ 6 * (4 * (t ^ 3 - 2 - t⁻¹ ^ 3) ^ 2 - 1 - 4 * (t + t⁻¹ + 2) ^ 2) =
      4 * (t ^ 6 - 2 * t ^ 3 - 1) ^ 2 - t ^ 6 - 4 * t ^ 4 * (t ^ 2 + 2 * t + 1) ^ 2 := by
    field_simp [htne]
    ring
  have hpos : t ^ 6 * (4 * (t ^ 3 - 2 - t⁻¹ ^ 3) ^ 2 - 1 - 4 * (t + t⁻¹ + 2) ^ 2) > 0 := by
    rw [hident]; exact hpoly
  have hdiff : 4 * (t ^ 3 - 2 - t⁻¹ ^ 3) ^ 2 - 1 - 4 * (t + t⁻¹ + 2) ^ 2 > 0 := by
    nlinarith
  linarith

/-- For every real `t ≥ 15/8` and every `m ≥ 3`, `4(t^m - 2 - t^{-m})^2 - 1 > 4(t + t^{-1} + 2)^2`. -/
theorem primitivity_all_odd_powers_ineq {t : ℝ} (ht : (15 : ℝ) / 8 ≤ t) {m : ℕ} (hm : 3 ≤ m) :
    4 * (t ^ m - 2 - t⁻¹ ^ m) ^ 2 - 1 > 4 * (t + t⁻¹ + 2) ^ 2 := by
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hpow_ge : t ^ 3 ≤ t ^ m := pow_le_pow_right₀ ht1 hm
  have hinv_le : t⁻¹ ^ m ≤ t⁻¹ ^ 3 := by
    have hinv_pos : (0 : ℝ) < t⁻¹ := inv_pos.mpr ht0
    have hinv_le1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    exact pow_le_pow_of_le_one (le_of_lt hinv_pos) hinv_le1 hm
  have h3_pos : (0 : ℝ) ≤ t ^ 3 - 2 - t⁻¹ ^ 3 := by
    have h1 : (t ^ 3 : ℝ) ≥ (15 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
    have h2 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    have h3 : t⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) h2
    linarith [show ((15 / 8 : ℝ) ^ 3) > 3 by norm_num]
  have hmono : t ^ 3 - 2 - t⁻¹ ^ 3 ≤ t ^ m - 2 - t⁻¹ ^ m := by linarith
  have hsq : (t ^ 3 - 2 - t⁻¹ ^ 3) ^ 2 ≤ (t ^ m - 2 - t⁻¹ ^ m) ^ 2 := by
    nlinarith
  have hcube := primitivity_cube_ineq ht
  linarith

/-- Explicit rational upper bound at `t = 15/8`: `4(15/8 + 8/15 + 2)^2 < 78 < 79`. -/
theorem primitivity_upper_lt_78 :
    4 * ((15 : ℝ) / 8 + ((15 : ℝ) / 8)⁻¹ + 2) ^ 2 < 78 := by
  norm_num

/-- Monotonicity of `t + t⁻¹ + 2` on `[1, ∞)`: for `1 < t ≤ 15/8`, `4(t + t⁻¹ + 2)^2 < 78`. -/
theorem primitivity_upper_lt_78_of_le {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 15 / 8) :
    4 * (t + t⁻¹ + 2) ^ 2 < 78 := by
  have ht0 : 0 < t := by linarith
  have hstep : t + t⁻¹ ≤ (15 : ℝ) / 8 + ((15 : ℝ) / 8)⁻¹ := by
    have hdiff : ((15 : ℝ) / 8 + ((15 : ℝ) / 8)⁻¹) - (t + t⁻¹) =
        ((15 : ℝ) / 8 - t) * (1 - (15 / 8 * t)⁻¹) := by
      field_simp [ne_of_gt ht0]
      ring
    have h1 : 0 ≤ (15 : ℝ) / 8 - t := by linarith
    have h2 : 0 ≤ 1 - ((15 : ℝ) / 8 * t)⁻¹ := by
      have hprod : (1 : ℝ) ≤ (15 : ℝ) / 8 * t := by nlinarith
      have hinv : ((15 : ℝ) / 8 * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod
      linarith
    have hprod_nonneg : 0 ≤ ((15 : ℝ) / 8 - t) * (1 - ((15 : ℝ) / 8 * t)⁻¹) :=
      mul_nonneg h1 h2
    linarith
  have hpos : 0 < t + t⁻¹ + 2 := by positivity
  have hsq : (t + t⁻¹ + 2) ^ 2 ≤ ((15 : ℝ) / 8 + ((15 : ℝ) / 8)⁻¹ + 2) ^ 2 := by
    nlinarith
  have h78 := primitivity_upper_lt_78
  linarith

/-- **Complete Analytic Contradiction for Uniform Primitivity (`q ≥ 78`, hence prime `q ≥ 79`):**
    No real `q ≥ 78`, `t > 1`, and integer `m ≥ 3` can simultaneously satisfy
    `q ≤ 4(t + t⁻¹ + 2)^2` and (whenever `t ≥ 15/8`) `q ≥ 4(t^m - 2 - t^{-m})^2 - 1`. -/
theorem uniform_primitivity_contradiction {q t : ℝ} {m : ℕ}
    (hq : 78 ≤ q) (ht : 1 < t) (hm : 3 ≤ m)
    (hupper : q ≤ 4 * (t + t⁻¹ + 2) ^ 2)
    (hlower : (15 : ℝ) / 8 ≤ t → 4 * (t ^ m - 2 - t⁻¹ ^ m) ^ 2 - 1 ≤ q) :
    False := by
  by_cases hcase : (15 : ℝ) / 8 ≤ t
  · have hineq := primitivity_all_odd_powers_ineq hcase hm
    have hlo := hlower hcase
    linarith
  · push Not at hcase
    have hlt := primitivity_upper_lt_78_of_le ht (le_of_lt hcase)
    linarith

/-- For any `q < 78` and `R ≥ 7`, the lower bound `4(R - 2 - R⁻¹)² - 1 ≤ q` is impossible
    (establishing `R = t^m < 7` in the small-conductor classification `q < 78`). -/
theorem primitivity_R_lt_7 {q R : ℝ} (hq : q < 78) (hR : 7 ≤ R)
    (hlower : 4 * (R - 2 - R⁻¹) ^ 2 - 1 ≤ q) : False := by
  have hR0 : 0 < R := by linarith
  have hinv : R⁻¹ ≤ 1 / 7 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hR
  have hdiff : (34 : ℝ) / 7 ≤ R - 2 - R⁻¹ := by linarith
  have hsq : ((34 : ℝ) / 7) ^ 2 ≤ (R - 2 - R⁻¹) ^ 2 := by nlinarith
  linarith [show 4 * ((34 : ℝ) / 7) ^ 2 - 1 > 78 by norm_num]

/-- Exponent cap in the small-conductor classification: `(13/10)^8 > 7`, so `t > 13/10`
    and `t^m < 7` force `m ≤ 7` (leaving only odd `m ∈ {3, 5, 7}`). -/
theorem primitivity_exp_cap_m_le_7 {t : ℝ} {m : ℕ}
    (ht : (13 : ℝ) / 10 < t) (hRm : t ^ m < 7) : m ≤ 7 := by
  by_contra hm
  have hm8 : 8 ≤ m := by omega
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hpow1 : ((13 : ℝ) / 10) ^ 8 ≤ t ^ 8 := pow_le_pow_left₀ (by norm_num) (le_of_lt ht) 8
  have hpow2 : t ^ 8 ≤ t ^ m := pow_le_pow_right₀ ht1 hm8
  linarith [show ((13 : ℝ) / 10) ^ 8 > 7 by norm_num]

end Paper15
