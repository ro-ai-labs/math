import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Separating old and new mass at p

On the old basis (u, Dₚu), Wₚ exchanges the coordinates. We start from
the given Gram matrix and Uₚ action. The normalized moments on either
sign line have a convergent generating series at −δ/p. Its value is
independent of the old eigenvalue a. This script treats the local
calculation over ℝ, including extraction of the new mass from a mixture.
-/

noncomputable section
namespace MixedProjection

variable {p a δ : ℝ}

def gram (p a : ℝ) (v w : ℝ × ℝ) : ℝ :=
  (p + 1) * (v.1 * w.1 + v.2 * w.2) + a * (v.1 * w.2 + v.2 * w.1)

def U (p a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (a * v.1 + p * v.2, -v.1)

def orbit (p a δ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, δ)
  | n + 1 => U p a (orbit p a δ n)

def moment (p a δ : ℝ) (n : ℕ) : ℝ :=
  ((orbit p a δ n).1 + δ * (orbit p a δ n).2) / 2

theorem sign_line (hδ : δ ^ 2 = 1) :
    Prod.swap ((1, δ) : ℝ × ℝ) = δ • ((1, δ) : ℝ × ℝ) := by
  ext <;> simp [← pow_two, hδ]

private theorem line_pos (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) (hδ : δ ^ 2 = 1) :
    0 < p + 1 + δ * a := by
  have h : |a| < p + 1 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by linarith), sq_abs]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hp)]
  rcases sq_eq_one_iff.mp hδ with rfl | rfl <;> linarith [abs_lt.mp h]

theorem normalized_moment (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p)
    (hδ : δ ^ 2 = 1) (n : ℕ) :
    gram p a (orbit p a δ n) (1, δ) / gram p a (1, δ) (1, δ) =
      moment p a δ n := by
  have norm : gram p a (1, δ) (1, δ) = 2 * (p + 1 + δ * a) := by
    simp only [gram]
    linear_combination (p + 1) * hδ
  rw [norm, div_eq_iff (mul_ne_zero two_ne_zero (line_pos hp ha hδ).ne')]
  simp only [gram, moment]
  linear_combination -a * (orbit p a δ n).2 * hδ

theorem moment_zero (hδ : δ ^ 2 = 1) : moment p a δ 0 = 1 := by
  norm_num [moment, orbit, ← pow_two, hδ]

theorem moment_one : moment p a δ 1 = (a + δ * (p - 1)) / 2 := by
  simp [moment, orbit, U]
  ring

theorem moment_rec (n : ℕ) :
    moment p a δ (n + 2) = a * moment p a δ (n + 1) - p * moment p a δ n := by
  simp only [moment, orbit, U]
  ring

/-- The auxiliary quadratic form scales by p under Uₚ. -/
def energy (p a : ℝ) (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + a * v.1 * v.2 + p * v.2 ^ 2

theorem energy_U (p a : ℝ) (v : ℝ × ℝ) :
    energy p a (U p a v) = p * energy p a v := by
  simp only [energy, U]
  ring

theorem energy_orbit (hδ : δ ^ 2 = 1) (n : ℕ) :
    energy p a (orbit p a δ n) = p ^ n * (p + 1 + δ * a) := by
  induction n with
  | zero => simp [orbit, energy, hδ]; ring
  | succ n ih => rw [orbit, energy_U, ih, pow_succ]; ring

/-- A bound uniform in the old eigenvalue, including the double roots.
Writing (xₙ,yₙ) for the orbit, we first bound xₙ + (a/2)yₙ by the
energy. The relation yₙ₊₁ = −xₙ then costs at most a linear factor. -/
theorem orbit_bound (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) (hδ : δ ^ 2 = 1) (n : ℕ) :
    |(orbit p a δ n).1| ≤ (1 + n * (1 + √p)) * (√p) ^ n ∧
    |(orbit p a δ n).2| ≤ (1 + n * (1 + √p)) * (√p) ^ n := by
  have hp0 : 0 < p := by linarith
  have hd : |δ| = 1 := by rcases sq_eq_one_iff.mp hδ with rfl | rfl <;> norm_num
  have hc : |a / 2| ≤ √p := by
    rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hp0.le]
    linarith
  have aux (k : ℕ) : |(orbit p a δ k).1 + a / 2 * (orbit p a δ k).2| ≤
      (1 + √p) * (√p) ^ k := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, pow_right_comm _ k 2,
      Real.sq_sqrt hp0.le, mul_comm ((1 + √p) ^ 2)]
    refine le_trans (b := energy p a (orbit p a δ k)) ?_ ?_
    · unfold energy
      linarith only [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (orbit p a δ k).2)]
    · rw [energy_orbit hδ]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd' := le_abs_self (δ * (a / 2))
      rw [abs_mul, hd, one_mul] at hd'
      linarith [Real.sq_sqrt hp0.le]
  induction n with
  | zero => simp [orbit, hd]
  | succ n ih =>
    let B := (1 + n * (1 + √p)) * (√p) ^ n
    have hy : |(orbit p a δ (n + 1)).2| ≤ B := by
      rw [orbit, U, Prod.snd, abs_neg]
      exact ih.1
    have step : (1 + ((n + 1 : ℕ) : ℝ) * (1 + √p)) * (√p) ^ (n + 1) =
        (1 + √p) * (√p) ^ (n + 1) + √p * B := by
      unfold B
      push_cast
      ring
    rw [step]
    constructor
    · let v := orbit p a δ (n + 1)
      have h := abs_sub (v.1 + a / 2 * v.2) (a / 2 * v.2)
      rw [add_sub_cancel_right, abs_mul] at h
      exact h.trans (add_le_add (aux (n + 1))
        (mul_le_mul hc hy (abs_nonneg _) (Real.sqrt_nonneg _)))
    · exact hy.trans ((le_mul_of_one_le_left (by unfold B; positivity)
        (Real.one_le_sqrt.mpr hp.le)).trans (le_add_of_nonneg_left (by positivity)))

theorem moment_bound (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) (hδ : δ ^ 2 = 1) (n : ℕ) :
    |moment p a δ n| ≤ (1 + n * (1 + √p)) * (√p) ^ n := by
  obtain ⟨hx, hy⟩ := orbit_bound hp ha hδ n
  have hd : |δ| = 1 := by rcases sq_eq_one_iff.mp hδ with rfl | rfl <;> norm_num
  rw [moment, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, hd, one_mul]
  linarith

theorem old_summable (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) (hδ : δ ^ 2 = 1) :
    Summable fun n : ℕ => moment p a δ n * (-δ / p) ^ n := by
  have hp0 : 0 < p := by linarith
  let r := √p * |-δ / p|
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one]
    unfold r
    rw [mul_pow, Real.sq_sqrt hp0.le, sq_abs, div_pow, neg_sq, hδ]
    field_simp
    linarith
  have h₀ := summable_geometric_of_norm_lt_one hr
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (1 + √p)
  refine Summable.of_norm_bounded (h₀.add h₁) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine (mul_le_mul_of_nonneg_right (moment_bound hp ha hδ n)
    (pow_nonneg (abs_nonneg _) n)).trans_eq ?_
  unfold r
  rw [mul_pow]
  ring

/-- The recurrence determines the generating function wherever the
series converges. The identity also holds before dividing by its denominator. -/
theorem generating (hδ : δ ^ 2 = 1) {z S : ℝ}
    (hs : HasSum (fun n : ℕ => moment p a δ n * z ^ n) S) :
    (1 - a * z + p * z ^ 2) * S = 1 + (moment p a δ 1 - a) * z := by
  have h₁ := (hasSum_nat_add_iff' 1).mpr hs
  have h₂ := (hasSum_nat_add_iff' 2).mpr hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    moment_zero hδ, pow_zero, pow_one, one_mul] at h₁ h₂
  have hr := (h₁.mul_left (a * z)).sub (hs.mul_left (p * z ^ 2))
  have he := h₂.unique (hr.congr_fun (g := fun n =>
      moment p a δ (n + 2) * z ^ (n + 2)) (by
    intro n
    rw [moment_rec, pow_add, pow_succ]
    ring))
  linarith only [he]

/-- The value is independent of the old eigenvalue, even at the endpoints. -/
theorem old_sum (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) (hδ : δ ^ 2 = 1) :
    HasSum (fun n : ℕ => moment p a δ n * (-δ / p) ^ n) (1 / 2) := by
  have hp0 : 0 < p := by linarith
  have hs := old_summable hp ha hδ
  rw [hs.hasSum_iff]
  have hg := generating hδ hs.hasSum
  have den : 1 - a * (-δ / p) + p * (-δ / p) ^ 2 = (p + 1 + δ * a) / p := by
    rw [div_pow, neg_sq, hδ]
    field_simp
    ring
  rw [den, moment_one] at hg
  apply mul_left_cancel₀ (div_pos (line_pos hp ha hδ) hp0).ne'
  rw [hg]
  field_simp
  linear_combination -(p - 1) * hδ

/-- On the new line the Uₚ eigenvalue is −δ. -/
theorem new_sum (hp : 1 < p) (hδ : δ ^ 2 = 1) :
    HasSum (fun n : ℕ => (-δ) ^ n * (-δ / p) ^ n) (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have r : -δ * (-δ / p) = p⁻¹ := by
    rw [← mul_div_assoc, neg_mul_neg, ← sq, hδ, one_div]
  have hval : (1 - p⁻¹)⁻¹ = p / (p - 1) := by
    have h : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    field_simp
  rw [← hval]
  refine (hasSum_geometric_of_lt_one (inv_nonneg.mpr hp0.le)
    (inv_lt_one_of_one_lt₀ hp)).congr_fun ?_
  intro n
  rw [← mul_pow, r]

/-- The predicted total corresponds to the constant sequence of moments. -/
theorem constant_sum (hp : 1 < p) (hδ : δ ^ 2 = 1) :
    HasSum (fun n : ℕ => (-δ / p) ^ n) (p / (p + δ)) := by
  have hp0 : 0 < p := by linarith
  have hr : ‖-δ / p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hp0, div_lt_one hp0]
    rcases sq_eq_one_iff.mp hδ with rfl | rfl <;> simpa using hp
  have hval : (1 - (-δ / p))⁻¹ = p / (p + δ) := by
    rw [← div_self hp0.ne', ← sub_div, sub_neg_eq_add, inv_div]
  rw [← hval]
  exact hasSum_geometric_of_norm_lt_one hr

def fraction (p δ : ℝ) : ℝ := (p - δ) * (p - 1) / ((p + δ) * (p + 1))

/-- The same affine extraction works on each entry of a matrix of
pairings, including signed entries. The scalar e allows for an error
in the measured resolvent. -/
theorem extract_new (hp : 1 < p) (hδ : δ ^ 2 = 1) {total old newMass e : ℝ}
    (hm : total = old + newMass)
    (hr : old * (1 / 2) + newMass * (p / (p - 1)) = total * (p / (p + δ)) + e) :
    newMass = total * fraction p δ + (2 * (p - 1) / (p + 1)) * e := by
  have h₁ : 0 < p - 1 := by linarith
  have h₂ : 0 < p + 1 := by linarith
  have h₃ : 0 < p + δ := by rcases sq_eq_one_iff.mp hδ with rfl | rfl <;> linarith
  subst total
  unfold fraction
  field_simp at hr ⊢
  linarith only [hr]

/-- Apply the extraction to a finite family of old systems. The input
uses the original Gram pairings, and the error may be of either sign. -/
theorem mixed_projection {ι : Type*} [Fintype ι] (A w : ι → ℝ)
    (hp : 1 < p) (hδ : δ ^ 2 = 1) (ha : ∀ i, A i ^ 2 ≤ 4 * p)
    {total newMass e : ℝ} (hm : total = (∑ i, w i) + newMass)
    (hr : HasSum (fun n : ℕ =>
      ((∑ i, w i * (gram p (A i) (orbit p (A i) δ n) (1, δ) /
        gram p (A i) (1, δ) (1, δ))) + newMass * (-δ) ^ n) * (-δ / p) ^ n)
      (total * (p / (p + δ)) + e)) :
    newMass = total * fraction p δ + (2 * (p - 1) / (p + 1)) * e := by
  have ho : HasSum (fun n : ℕ => ∑ i, w i * (moment p (A i) δ n * (-δ / p) ^ n))
      (∑ i, w i * (1 / 2)) :=
    hasSum_sum fun i _ => (old_sum hp (ha i) hδ).mul_left (w i)
  rw [← Finset.sum_mul] at ho
  apply extract_new hp hδ hm
  refine HasSum.unique ?_ hr
  refine (ho.add ((new_sum hp hδ).mul_left newMass)).congr_fun ?_
  intro n
  simp only [add_mul, Finset.sum_mul, mul_assoc, normalized_moment hp (ha _) hδ]

theorem fraction_bounds (hp : 1 < p) (hδ : δ ^ 2 = 1) :
    0 < fraction p δ ∧ fraction p δ ≤ 1 := by
  unfold fraction
  have h₁ : 0 < p - 1 := by linarith
  have h₂ : 0 < p + 1 := by linarith
  have h₃ : 0 < p + δ := by rcases sq_eq_one_iff.mp hδ with rfl | rfl <;> linarith
  have h₄ : 0 < p - δ := by rcases sq_eq_one_iff.mp hδ with rfl | rfl <;> linarith
  refine ⟨by positivity, (div_le_one (mul_pos h₃ h₂)).mpr ?_⟩
  rcases sq_eq_one_iff.mp hδ with rfl | rfl <;> nlinarith

#print axioms MixedProjection.sign_line
#print axioms MixedProjection.normalized_moment
#print axioms MixedProjection.moment_zero
#print axioms MixedProjection.moment_one
#print axioms MixedProjection.moment_rec
#print axioms MixedProjection.energy_U
#print axioms MixedProjection.energy_orbit
#print axioms MixedProjection.orbit_bound
#print axioms MixedProjection.moment_bound
#print axioms MixedProjection.old_summable
#print axioms MixedProjection.generating
#print axioms MixedProjection.old_sum
#print axioms MixedProjection.new_sum
#print axioms MixedProjection.constant_sum
#print axioms MixedProjection.extract_new
#print axioms MixedProjection.mixed_projection
#print axioms MixedProjection.fraction_bounds

end MixedProjection
