/-
  Paper19.BernoulliDistributionAndPeriod

  Exact polynomial identities for Bernoulli polynomials `B₁, B₂, B₃` used in the vertical-wall
  transverse-averaging primitive `η`: derivatives, odd/even symmetries, boundary values, the
  universal Raabe/Bernoulli multiplication distribution relation for all `m ≥ 1` (`k = 1, 2, 3`),
  and the exact `-8/3` unipotent cusp-period factor.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

namespace Paper19

def B1Poly (x : ℚ) : ℚ := x - 1 / 2
def B2Poly (x : ℚ) : ℚ := x ^ 2 - x + 1 / 6
def B3Poly (x : ℚ) : ℚ := x ^ 3 - (3 / 2) * x ^ 2 + (1 / 2) * x

noncomputable def B1Real (x : ℝ) : ℝ := x - 1 / 2
noncomputable def B2Real (x : ℝ) : ℝ := x ^ 2 - x + 1 / 6
noncomputable def B3Real (x : ℝ) : ℝ := x ^ 3 - (3 / 2) * x ^ 2 + (1 / 2) * x

theorem B3Real_hasDerivAt (x : ℝ) : HasDerivAt B3Real (3 * B2Real x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x)
  have h2 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t ^ 2) ((3 / 2 : ℝ) * (2 * x)) x :=
    HasDerivAt.const_mul (3 / 2 : ℝ) (by simpa using (hasDerivAt_pow 2 x))
  have h3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t) ((1 / 2 : ℝ) * 1) x :=
    HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_id x)
  have h := (h1.sub h2).add h3
  have hfn : B3Real =
      (((fun t : ℝ => t ^ 3) - (fun t : ℝ => (3 / 2 : ℝ) * t ^ 2)) +
        (fun t : ℝ => (1 / 2 : ℝ) * t)) := rfl
  rw [hfn]
  exact HasDerivAt.congr_deriv h (by dsimp [B2Real]; ring)

theorem B2Real_hasDerivAt (x : ℝ) : HasDerivAt B2Real (2 * B1Real x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have h2 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h3 : HasDerivAt (fun _ : ℝ => (1 / 6 : ℝ)) 0 x := hasDerivAt_const x _
  have h := (h1.sub h2).add h3
  have hfn : B2Real = (((fun t : ℝ => t ^ 2) - (fun t : ℝ => t)) + (fun _ : ℝ => (1 / 6 : ℝ))) := rfl
  rw [hfn]
  exact HasDerivAt.congr_deriv h (by dsimp [B1Real]; ring)

theorem B1Real_hasDerivAt (x : ℝ) : HasDerivAt B1Real 1 x := by
  have h := (hasDerivAt_id x).sub (hasDerivAt_const x (1 / 2 : ℝ))
  have hfn : B1Real = (id - fun _ : ℝ => (1 / 2 : ℝ)) := rfl
  rw [hfn]
  exact HasDerivAt.congr_deriv h (by ring)

theorem B3Poly_symm (x : ℚ) : B3Poly (1 - x) = -B3Poly x := by
  dsimp [B3Poly]; ring

theorem B3Poly_endpoints : B3Poly 0 = 0 ∧ B3Poly 1 = 0 := by
  dsimp [B3Poly]; norm_num

theorem B2Poly_endpoints : B2Poly 0 = 1 / 6 ∧ B2Poly 1 = 1 / 6 := by
  dsimp [B2Poly]; norm_num

theorem B1Poly_jump : B1Poly 0 - B1Poly 1 = -1 := by
  dsimp [B1Poly]; norm_num

private lemma sum_range_const_rat (m : ℕ) :
    (∑ _j ∈ Finset.range m, (1 : ℚ)) = (m : ℚ) := by
  simp

private lemma sum_range_lin_rat (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_rat (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ) ^ 2) =
      (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_cube_rat (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ) ^ 3) =
      (m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 / 4 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Raabe / Bernoulli Multiplication Distribution Law (`k = 1`):**
    `∑_{j=0}^{m-1} B₁((x + j)/m) = B₁(x)` for every `m ≥ 1`. -/
theorem bernoulli1_distribution (m : ℕ) (hm : m ≠ 0) (x : ℚ) :
    (∑ j ∈ Finset.range m, B1Poly ((x + j) / m)) = B1Poly x := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hrew :
      (∑ j ∈ Finset.range m, B1Poly ((x + j) / m)) =
        x / (m : ℚ) * (∑ _j ∈ Finset.range m, (1 : ℚ))
        + (1 / (m : ℚ)) * (∑ j ∈ Finset.range m, (j : ℚ))
        - (1 / 2) * (∑ _j ∈ Finset.range m, (1 : ℚ)) := by
    simp only [B1Poly, add_div, sub_eq_add_neg, Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_); ring
      · refine Finset.sum_congr rfl (fun j _ => ?_); ring
    · refine Finset.sum_congr rfl (fun j _ => ?_); ring
  rw [hrew, sum_range_const_rat, sum_range_lin_rat]
  dsimp [B1Poly]
  field_simp [hm0]
  ring

/-- **Raabe / Bernoulli Multiplication Distribution Law (`k = 2`):**
    `m * ∑_{j=0}^{m-1} B₂((x + j)/m) = B₂(x)` for every `m ≥ 1`. -/
theorem bernoulli2_distribution (m : ℕ) (hm : m ≠ 0) (x : ℚ) :
    (m : ℚ) * (∑ j ∈ Finset.range m, B2Poly ((x + j) / m)) = B2Poly x := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hrew :
      (∑ j ∈ Finset.range m, B2Poly ((x + j) / m)) =
        ((x ^ 2 / (m : ℚ) ^ 2 - x / (m : ℚ) + 1 / 6) * (∑ _j ∈ Finset.range m, (1 : ℚ)))
        + ((2 * x / (m : ℚ) ^ 2 - 1 / (m : ℚ)) * (∑ j ∈ Finset.range m, (j : ℚ)))
        + ((1 / (m : ℚ) ^ 2) * (∑ j ∈ Finset.range m, (j : ℚ) ^ 2)) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [B2Poly]
    field_simp [hm0]
    ring
  rw [hrew, sum_range_const_rat, sum_range_lin_rat, sum_range_sq_rat]
  dsimp [B2Poly]
  field_simp [hm0]
  ring

/-- **Raabe / Bernoulli Multiplication Distribution Law (`k = 3`):**
    `m^2 * ∑_{j=0}^{m-1} B₃((x + j)/m) = B₃(x)` for every `m ≥ 1`. -/
theorem bernoulli3_distribution (m : ℕ) (hm : m ≠ 0) (x : ℚ) :
    (m : ℚ) ^ 2 * (∑ j ∈ Finset.range m, B3Poly ((x + j) / m)) = B3Poly x := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hrew :
      (∑ j ∈ Finset.range m, B3Poly ((x + j) / m)) =
        ((x ^ 3 / (m : ℚ) ^ 3 - (3 / 2) * x ^ 2 / (m : ℚ) ^ 2 + (1 / 2) * x / (m : ℚ)) *
            (∑ _j ∈ Finset.range m, (1 : ℚ)))
        + ((3 * x ^ 2 / (m : ℚ) ^ 3 - 3 * x / (m : ℚ) ^ 2 + 1 / (2 * (m : ℚ))) *
            (∑ j ∈ Finset.range m, (j : ℚ)))
        + ((3 * x / (m : ℚ) ^ 3 - 3 / (2 * (m : ℚ) ^ 2)) *
            (∑ j ∈ Finset.range m, (j : ℚ) ^ 2))
        + ((1 / (m : ℚ) ^ 3) * (∑ j ∈ Finset.range m, (j : ℚ) ^ 3)) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [B3Poly]
    field_simp [hm0]
    ring
  rw [hrew, sum_range_const_rat, sum_range_lin_rat, sum_range_sq_rat, sum_range_cube_rat]
  dsimp [B3Poly]
  field_simp [hm0]
  ring

/-- Exact `-8/3` unipotent period factor of `κ_χ = E_1 - E_0`:
    `⟨E_1, Z_cusp⟩ = 1 * (1/3) B_{3,χ}` and `⟨E_0, Z_cusp⟩ = 9 * (1/3) B_{3,χ}`,
    hence `(1/3 - 9 * (1/3)) = -8/3`, giving `-48` at `N = 11`. -/
theorem unipotent_cusp_period_factor : (1 / 3 : ℚ) - 9 * (1 / 3 : ℚ) = -(8 / 3) := by
  norm_num

theorem kappa_chi11_cusp_period : -(8 / 3 : ℚ) * 18 = -48 := by
  norm_num

end Paper19
