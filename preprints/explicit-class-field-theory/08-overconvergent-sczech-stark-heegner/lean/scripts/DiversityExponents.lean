import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Numerical inequalities for the exceptional-parameter bounds in Paper 08.
All powers and comparisons here are rational. The arithmetic reduction,
intersection numbers and determinant estimates are inputs to these bounds.
-/

namespace DiversityExponents

/-- Average lower bound for the exponent assigned to a determinant column. -/
def saving (u : ℚ) : ℚ := u * (5/24 - 1/200)

/-- The contribution of the first mixed intersection number at exponent two. -/
def mixedDegree (d h : ℕ) (u : ℚ) : ℚ :=
  h * u * (1 - u) ^ (h - 1) * 2 ^ (d - 2)

/-- Numerator of the threshold after the filtration. -/
def filteredCost (d h : ℕ) (u : ℚ) : ℚ :=
  (1 + 1 / (h : ℚ)) * 1.002 * (((d : ℚ) - 1)/2 * u + (1 - u) - d * saving u)

def degreeCap (d : ℕ) : ℚ := if d = 5 then 0.946 else if d = 6 then 0.898 else 0.863

/-- The fifteen comparisons in degrees five through seven, with the displayed sharper bounds.
The inequalities are raised to the h-th power to avoid extracting roots. -/
theorem filtered_bound (d h : ℕ) (hd : 5 ≤ d) (hd' : d ≤ 7)
    (hh : 2 ≤ h) (hh' : h ≤ d) :
    let u : ℚ := 1 / h
    let D := mixedDegree d h u
    0 < D ∧ 0 < filteredCost d h u ∧
    filteredCost d h u ^ h < degreeCap d ^ h * D ∧
    degreeCap d ^ h * D < (0.95 : ℚ) ^ h * D := by
  interval_cases d <;> interval_cases h <;>
    norm_num [mixedDegree, filteredCost, degreeCap, saving]

/-- A common induction for the unfiltered estimates. -/
private theorem grow (r b : ℚ) (t : ℕ → ℚ) (m : ℕ)
    (hr : 0 < r) (hb : 0 < b) (hm : 2 ≤ m)
    (hbase : (11/4 : ℚ)^2 * r^m * t m < b^(m - 2))
    (hstep : ∀ j ≥ m, r * t (j+1) ≤ t j * b)
    (d : ℕ) (hd : m ≤ d) :
    (11/4 : ℚ)^2 * r^d * t d < b^(d - 2) := by
  induction d, hd using Nat.le_induction with
  | base => exact hbase
  | succ j hj ih =>
    rw [show j + 1 - 2 = (j - 2) + 1 by omega, pow_succ r, pow_succ b]
    calc
      _ = (11/4 : ℚ)^2 * r^j * (r * t (j+1)) := by ring
      _ ≤ (11/4 : ℚ)^2 * r^j * (t j * b) :=
        mul_le_mul_of_nonneg_left (hstep j hj) (by positivity)
      _ = (11/4 : ℚ)^2 * r^j * t j * b := by ring
      _ < _ := mul_lt_mul_of_pos_right ih hb

/-- Pair parameters, all powers at least two. -/
theorem pairs (d e : ℕ) (hd : 6 ≤ d) (he : 2 ≤ e) :
    (11/4 : ℚ)^2 * (2.02/1.8)^d * (((d : ℚ) - 2)/4) < (e : ℚ)^(d - 2) := by
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2)
    (by exact_mod_cast he) (d - 2))
  refine grow (2.02/1.8) 2 (fun n => ((n : ℚ) - 2)/4) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ d hd
  intro j hj
  have hj' : (6 : ℚ) ≤ j := by exact_mod_cast hj
  push_cast
  norm_num
  linarith

/-- Integer parameters, squares from degree eight onward. -/
theorem integer_squares (d : ℕ) (hd : 8 ≤ d) :
    (11/4 : ℚ)^2 * (1.002/0.95)^d * (((d : ℚ) - 1)/2) < (2 : ℚ)^(d - 2) := by
  refine grow (1.002/0.95) 2 (fun n => ((n : ℚ) - 1)/2) 8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ d hd
  intro j hj
  have hj' : (8 : ℚ) ≤ j := by exact_mod_cast hj
  push_cast
  norm_num
  linarith

/-- Integer parameters, all powers at least three. -/
theorem integer_higher (d e : ℕ) (hd : 5 ≤ d) (he : 3 ≤ e) :
    (11/4 : ℚ)^2 * (1.002/0.95)^d * (((d : ℚ) - 1)/3) < (e : ℚ)^(d - 2) := by
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 3)
    (by exact_mod_cast he) (d - 2))
  refine grow (1.002/0.95) 3 (fun n => ((n : ℚ) - 1)/3) 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ d hd
  intro j hj
  have hj' : (5 : ℚ) ≤ j := by exact_mod_cast hj
  push_cast
  norm_num
  linarith


/-- The rank fraction at step j, at weights u = 1/h and v = 1 - u. -/
def rankFraction (h j : ℕ) : ℚ :=
  let u := 1 / (h : ℚ)
  let lam := j * u / 200
  (1 - 2 * lam / u) * (1 - lam / (1 - u)) ^ (h - 1)

private def lowerRank (j : ℕ) : ℚ := (1 - (j : ℚ)/100) * (1 - (j : ℚ)/200)

private theorem lower_rank (h j : ℕ) (hh : 2 ≤ h) (hj : j ≤ 100) :
    lowerRank j ≤ rankFraction h j := by
  have hh' : (2 : ℚ) ≤ h := by exact_mod_cast hh
  have hj' : (j : ℚ) ≤ 100 := by exact_mod_cast hj
  have h₀ : (0 : ℚ) < h := by linarith
  have hm : 0 < (h : ℚ) - 1 := by linarith
  let a : ℚ := -(j : ℚ) / (200 * ((h : ℚ) - 1))
  have ha : -2 ≤ a := by
    unfold a
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have h₁ : 2 * ((j : ℚ) * (1 / (h : ℚ)) / 200) / (1 / (h : ℚ)) = j / 100 := by
    field_simp
    ring
  have h₂ : 1 - ((j : ℚ) * (1 / (h : ℚ)) / 200) / (1 - 1 / (h : ℚ)) = 1 + a := by
    unfold a
    rw [show 1 - 1 / (h : ℚ) = ((h : ℚ) - 1) / h by field_simp]
    field_simp
    ring
  have h₃ : 1 - (j : ℚ)/200 = 1 + ((h - 1 : ℕ) : ℚ) * a := by
    unfold a
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
    field_simp
    ring
  unfold lowerRank rankFraction
  dsimp only
  rw [h₁, h₂, h₃]
  exact mul_le_mul_of_nonneg_left (one_add_mul_le_pow ha (h-1)) (by linarith)

private theorem sum_lower_rank (n : ℕ) :
    ∑ i ∈ Finset.range n, lowerRank (i+1) =
      let x : ℚ := n
      x - 3/200 * x*(x+1)/2 + x*(x+1)*(2*x+1)/120000 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold lowerRank
    push_cast
    ring

/-- The rational average estimate, directly by Bernoulli and finite summation. -/
theorem filtered_average (h : ℕ) (hh : 2 ≤ h) :
    let u : ℚ := 1 / h
    saving u ≤ u / 200 * ∑ i ∈ Finset.range 100, rankFraction h (i+1) := by
  have bound : 200 * (5/24 - 1/200 : ℚ) ≤
      ∑ i ∈ Finset.range 100, rankFraction h (i+1) := by
    apply le_trans _ (Finset.sum_le_sum (s := Finset.range 100)
      (f := fun i => lowerRank (i+1)) (g := fun i => rankFraction h (i+1))
      (fun i hi => lower_rank h (i+1) hh (Finset.mem_range.mp hi)))
    rw [sum_lower_rank]
    norm_num
  dsimp only [saving]
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (1 / (h : ℚ)) / 200))
  exact le_of_eq (by ring)

/-- Normalize the two threshold sums by the ambient degree. -/
theorem threshold_sums (d : ℕ) (hd : 5 ≤ d) :
    2 * 1.065 + ((d : ℚ) - 2) * 0.95 ≤ (249/250) * d ∧
    (6 ≤ d → 2 * 2.2 + ((d : ℚ) - 2) * 1.8 ≤ (29/15) * d) := by
  constructor
  · have hd' : (5 : ℚ) ≤ d := by exact_mod_cast hd
    norm_num
    linarith
  · intro hd₆
    have hd' : (6 : ℚ) ≤ d := by exact_mod_cast hd₆
    norm_num
    linarith

/-- Boole's rule as a rational identity for the integrated coefficients.
Each small-degree mixed volume is a polynomial of degree at most four. -/
def boole (r : ℚ) (f : ℚ → ℚ) : ℚ :=
  r/90 * (7*f 0 + 32*f (r/4) + 12*f (r/2) + 32*f (3*r/4) + 7*f r)

theorem boole_quartic (r a b c d e : ℚ) :
    boole r (fun x => a + b*x + c*x^2 + d*x^3 + e*x^4) =
    a*r + b*r^2/2 + c*r^3/3 + d*r^4/4 + e*r^5/5 := by
  unfold boole
  ring

/-- The table uses an exact coefficient integral, with one mesh width
deducted from the mean. The geometric lower bounds on D are inputs. -/
def smallRow (d h : ℕ) (u I cap : ℚ) (D : ℚ → ℚ → ℚ) : Prop :=
  let v := 1 - u
  let cost := (1 + 1 / (h : ℚ)) * 1.002 *
    (((d : ℚ) - 1)/2 * u + v - d * (I - u/2000))
  0 < D u v ∧ u/2 ≤ v ∧
  boole (u/2) (fun s => D (u-2*s) (v-s)) = I * D u v ∧
  0 < cost ∧ cost^h < cap^h * D u v

theorem cubic_table :
    smallRow 3 1 (2/3) (1/6) 1.005 (fun u v => v + u) ∧
    smallRow 3 1 (2/3) (1/6) 0.965 (fun u _ => 2*u) ∧
    smallRow 3 2 (1/3) (1/9) 0.965 (fun u v => 2*v^2 + 2*u*v) ∧
    smallRow 3 2 (1/2) (1/10) 0.965 (fun u v => 4*u*v + u^2) ∧
    smallRow 3 3 (1/2) (1/12) 0.965 (fun u v => 6*u*v^2 + 3*u^2*v) ∧
    (1.005 + 2*0.965 : ℚ) < 3 * (249/250) := by
  norm_num [smallRow, boole]

theorem quartic_table :
    smallRow 4 1 (1/2) (5/32) 1.255 (fun u v => v + u) ∧
    smallRow 4 2 (1/4) (3/32) 0.922 (fun u v => 2*v^2 + 2*u*v) ∧
    smallRow 4 2 (1/2) (5/48) 0.922 (fun u v => 8*u*v) ∧
    smallRow 4 3 (1/2) (2/25) 0.903 (fun u v => 12*u*v^2 + 12*u^2*v + u^3) ∧
    smallRow 4 4 (1/3) (5/87) 0.903
      (fun u v => 16*u*v^3 + 24*u^2*v^2 + 4*u^3*v) ∧
    (1.255 + 0.922 + 2*0.903 : ℚ) < 4 * (249/250) := by
  norm_num [smallRow, boole]

/-- Repeated prime contributions to the small norm in Theorem 16.
An odd multiple of an odd e may be absent from the ramification set. -/
theorem valuation_budget (j e : ℕ) (he : 2 ≤ e) :
    j ≤ 3*(j/2) + (if e ∣ j then 0 else 1) := by
  by_cases hj : j = 1
  · have hn : ¬ e ∣ 1 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 1) h
      omega
    simp [hj, hn]
  · split <;> omega

/-- The factor 3 is needed if the only other allowance is the indicator. -/
theorem odd_multiple :
    ¬ ((3 : ℕ) ≤ 2*(3/2) + (if (3 : ℕ) ∣ 3 then 0 else 1)) := by
  decide

/-- Budgets after the exceptional-square removal and the union over
residual factors, with epsilon equal to one fourth of xi. -/
theorem exceptional_budgets :
    let ξ : ℚ := 1/10000
    let ε := ξ/4
    3*(2*ξ/3) = 2*ξ ∧ 2*ξ/3 - ε > 1/100000 ∧
    249/250 + 4*ξ + ε < 1 - 1/100000 ∧
    29/15 + 4*ξ + ε < 2 - 1/100000 := by
  norm_num

/-- Account for the floor in e = floor (d / a).
The inputs give a <= d/e < a(1+1/e), with e large enough. -/
theorem rounded_ratio (q d e : ℚ) (hq : 1 ≤ q)
    (hlarge : 256 * (q + 1/128) ≤ e)
    (h₁ : (q + 1/128)*e ≤ d)
    (h₂ : d < (q + 1/128)*(e+1)) :
    1/128 ≤ d/e-q ∧ d/e-q ≤ 3/256 ∧ d ≤ e^2 := by
  have he : 0 < e := by linarith
  have h₃ : d/e ≤ q + 3/256 := by
    apply (div_le_iff₀ he).mpr
    linarith
  have h₄ : q + 1/128 ≤ d/e := (le_div_iff₀ he).mpr h₁
  refine ⟨by linarith, by linarith, ?_⟩
  have he' : q + 3/256 ≤ e := by linarith
  rw [sq]
  exact (div_le_iff₀ he).mp (h₃.trans he')

/-- Passing from two-sided simultaneous approximation to a representative
of the fractional part in [0,1). Here m is the approximating integer. -/
theorem shifted_error (x q b : ℚ) (m : ℤ)
    (hx : 0 ≤ x) (hx' : x ≤ 2)
    (ha : -(x/256) ≤ q*x - m) (ha' : q*x - m ≤ x/256)
    (hs : 1/128 ≤ b-q) (hs' : b-q ≤ 3/256) :
    0 ≤ b*x - m ∧ b*x - m ≤ x/64 ∧ b*x - m < 1 := by
  have lo := mul_le_mul_of_nonneg_right hs hx
  have hi := mul_le_mul_of_nonneg_right hs' hx
  constructor
  · linarith
  constructor <;> linarith

/-- Total normalized remainder from the small primes, retained coordinates
and tail. The retained mass estimate allows a factor of two. -/
theorem remainder_budget (small retained tail : ℚ)
    (hs : small ≤ 1/128) (hr : retained ≤ 2/64) (ht : tail ≤ 1/128) :
    small + retained + tail < 1/16 := by
  linarith

end DiversityExponents
