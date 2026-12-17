import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Uniform estimates for the scalar configuration counts in Corollary 3.2.
The input for four points is the five scalar group-ring coefficients in the
paper. The order and torsion assumptions are stated explicitly. -/

noncomputable section

namespace TraceCriterion.SectionAsymptotics

open Finset Filter
open scoped Topology

def pair (h d i₂ : ℝ) : ℝ := (h-d-d*i₂)/2

def triple (h d u t : ℝ) : ℝ := ((h-d)*(h-2*d)-3*(h-u)+2*(t-1))/6

def four (h d u t i₂ i₄ : ℝ) : ℝ :=
  ((h^3-4*h^2*d+6*h*d^2-3*d^3) -
   6*((h-2*d)*(2*h-2*d)+d*(u+h-2*d)) +
   3*d*(3*h-4*d)*i₂ + 8*(4*h-3*d-d*t) - 6*(u*i₄+4*d*i₂))/24

private theorem absBoundAdd {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x+y| ≤ a+b := (abs_add_le ..).trans (add_le_add hx hy)
private theorem absBoundSub {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x-y| ≤ a+b := (abs_sub ..).trans (add_le_add hx hy)
private theorem absBoundMul {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
private theorem absBoundPow {x a : ℝ} (n : ℕ) (hx : |x| ≤ a) :
    |x^n| ≤ a^n := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx _
private theorem absBoundDiv {x a : ℝ} (c : ℝ) (hx : |x| ≤ a) :
    |x/c| ≤ a/|c| := by rw [abs_div]; gcongr

/-- Assemble the absolute-value bound for a polynomial from bounds on its variables. -/
local macro "term_bounds" : tactic =>
  `(tactic| repeat' first | assumption | exact le_rfl | (solve | norm_num) |
      (with_reducible apply absBoundDiv) | (with_reducible apply absBoundSub) |
      (with_reducible apply absBoundAdd) | (with_reducible apply absBoundPow) |
      (with_reducible apply absBoundMul))

private theorem local_errors {q h d u t i j : ℝ} (hq : 1 ≤ q) (hh : |h| ≤ 4*q)
    (hd : |d| ≤ 4) (hu : |u| ≤ 16) (ht : |t| ≤ 9) (hi : |i| ≤ 1) (hj : |j| ≤ 1) :
    |pair h d i-h/2| ≤ 4 ∧ |triple h d u t-h^2/6| ≤ 40*q ∧
    |four h d u t i j-h^3/24| ≤ 200*q^2 := by
  have hq2 : q ≤ q^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q by linarith)]
  refine ⟨?_,?_,?_⟩
  · rw [show pair h d i-h/2 = (-1)*(d+d*i)/2 by unfold pair; ring]
    refine le_trans (b := |(-1:ℝ)| * (4+4*1)/ |2|) ?_ ?_
    · term_bounds
    · norm_num
  · rw [show triple h d u t-h^2/6 = (2*d^2+3*u+2*t-2-(3*d+3)*h)/6 by unfold triple; ring]
    refine le_trans (b := (2*4^2+3*16+2*9+2+(3*4+3)*(4*q))/ |6|) ?_ ?_
    · term_bounds
    · norm_num; linarith
  · rw [show four h d u t i j-h^3/24 =
      ((6*d^2+9*d*i+30*d+32)*h-(4*d+12)*h^2-
      (3*d^3+12*d^2*i+12*d^2+24*d*i+8*d*t+6*d*u+24*d+6*u*j))/24 by unfold four; ring]
    refine le_trans (b := ((6*4^2+9*4*1+30*4+32)*(4*q)+(4*4+12)*(4*q)^2+
        (3*4^3+12*4^2*1+12*4^2+24*4*1+8*4*9+6*4*16+24*4+6*16*1))/ |24|) ?_ ?_
    · term_bounds
    · norm_num; nlinarith

private theorem product_error {x y a b M N P Q : ℝ}
    (hx : |x-a| ≤ M) (hy : |y-b| ≤ N) (ha : |a| ≤ P) (hb : |b| ≤ Q) :
    |x*y-a*b| ≤ M*N+M*Q+P*N := by
  rw [show x*y-a*b = (x-a)*(y-b)+(x-a)*b+a*(y-b) by ring]
  exact absBoundAdd (absBoundAdd (absBoundMul hx hy) (absBoundMul hx hb)) (absBoundMul ha hy)

/-- Nonzero subtotals may have different divisibility indicators at the two
groups. The interval bounds include both possible values of each indicator. -/
structure Side (n : ℕ) where
  u : ℝ
  t : ℝ
  i₂ : Fin n → ℝ
  i₄ : Fin n → ℝ
  u_bound : |u| ≤ 16
  t_bound : |t| ≤ 9
  i₂_bound : ∀ i, |i₂ i| ≤ 1
  i₄_bound : ∀ i, |i₄ i| ≤ 1

def reducible {n : ℕ} (x y : ℝ) (s z : Side n) : ℝ :=
  triple x (n+1) s.u s.t * triple y (n+1) z.u z.t

def irreducible {n : ℕ} (x y : ℝ) (s z : Side n) : ℝ :=
  ∑ j : Fin n, (pair x (n+1) (s.i₂ j) * four y (n+1) z.u z.t (z.i₂ j) (z.i₄ j) +
    triple x (n+1) s.u s.t * triple y (n+1) z.u z.t +
    four x (n+1) s.u s.t (s.i₂ j) (s.i₄ j) * pair y (n+1) (z.i₂ j))


/-- Uniform, explicit versions of both O(q³) remainders. There are n=d−1
nonzero subtotals. The squared Hasse bound suffices, so no sign choice for
the elliptic trace is required. -/
theorem count_errors {n : ℕ} (hn : n ≤ 3) (s z : Side n) {q a : ℝ} (hq : 1 ≤ q)
    (ha : a^2 ≤ 4*q) :
    let x := q+1-a
    let y := q+1+a
    |reducible x y s z-q^4/36| ≤ 2000*q^3 ∧
    |irreducible x y s z-5*n*q^4/72| ≤ n*(5000*q^3) := by
  let x := q+1-a
  let y := q+1+a
  change |reducible x y s z-q^4/36| ≤ _ ∧ |irreducible x y s z-5*n*q^4/72| ≤ _
  have hq0 : 0 ≤ q := by linarith
  have hq2 : q ≤ q^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hq0]
  have hq3 : q^2 ≤ q^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg q)]
  have ha' : |a| ≤ 2*q := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self (show 0 ≤ 2*q by linarith) h,sq_abs a]
  have hx : |x| ≤ 4*q := by
    dsimp [x]
    calc
      _ ≤ |q+1|+|a| := abs_sub ..
      _ ≤ _ := by rw [abs_of_nonneg (by linarith)]; linarith
  have hy : |y| ≤ 4*q := by
    dsimp [y]
    calc
      _ ≤ |q+1|+|a| := abs_add_le ..
      _ ≤ _ := by rw [abs_of_nonneg (by linarith)]; linarith
  have hd : |(n:ℝ)+1| ≤ 4 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show n+1 ≤ 4 by omega)
  have ex (i j : ℝ) (hi : |i| ≤ 1) (hj : |j| ≤ 1) :=
    local_errors hq hx hd s.u_bound s.t_bound hi hj
  have ey (i j : ℝ) (hi : |i| ≤ 1) (hj : |j| ≤ 1) :=
    local_errors hq hy hd z.u_bound z.t_bound hi hj
  have zero_bound : |(0:ℝ)| ≤ 1 := by norm_num
  have red := product_error (ex 0 0 zero_bound zero_bound).2.1 (ey 0 0 zero_bound zero_bound).2.1
    (absBoundDiv 6 (absBoundPow 2 hx)) (absBoundDiv 6 (absBoundPow 2 hy))
  change |reducible x y s z-(x^2/6)*(y^2/6)| ≤ _ at red
  have hred : |reducible x y s z-(x*y)^2/36| ≤ 1900*q^3 := by
    rw [show (x*y)^2/36=(x^2/6)*(y^2/6) by ring]
    apply red.trans
    norm_num
    nlinarith
  have hP : |x*y-q^2| ≤ 7*q := by
    rw [show x*y-q^2 = 2*q+1-a^2 by dsimp [x,y];ring]
    calc
      _ ≤ |2*q+1|+|a^2| := abs_sub ..
      _ ≤ _ := by rw [abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg _)]; linarith
  have hS : |(x^2+y^2)-2*q^2| ≤ 14*q := by
    rw [show (x^2+y^2)-2*q^2 = 4*q+2+2*a^2 by dsimp [x,y];ring, abs_of_nonneg (by positivity)]
    linarith
  have pr := product_error hP hP (le_of_eq (abs_of_nonneg (sq_nonneg q))) (le_of_eq (abs_of_nonneg (sq_nonneg q)))
  have hPP : |(x*y)^2/36-q^4/36| ≤ 3*q^3 := by
    rw [show (x*y)^2/36-q^4/36 = ((x*y)*(x*y)-q^2*q^2)/36 by ring]
    apply (absBoundDiv 36 pr).trans
    norm_num
    nlinarith
  have ps := product_error hP hS (le_of_eq (abs_of_nonneg (sq_nonneg q)))
    (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ 2*q^2)))
  have hPS : |x*y*(x^2+y^2)/48-2*q^4/48| ≤ 4*q^3 := by
    rw [show x*y*(x^2+y^2)/48-2*q^4/48 = ((x*y)*(x^2+y^2)-q^2*(2*q^2))/48 by ring]
    apply (absBoundDiv 48 ps).trans
    norm_num
    nlinarith
  have hR : |reducible x y s z-q^4/36| ≤ 2000*q^3 := by
    rw [show reducible x y s z-q^4/36 = (reducible x y s z-(x*y)^2/36)+((x*y)^2/36-q^4/36) by ring]
    exact (absBoundAdd hred hPP).trans (by nlinarith [pow_nonneg hq0 3])
  refine ⟨hR,?_⟩
  let term (j : Fin n) := pair x (n+1) (s.i₂ j) * four y (n+1) z.u z.t (z.i₂ j) (z.i₄ j) +
    reducible x y s z + four x (n+1) s.u s.t (s.i₂ j) (s.i₄ j) * pair y (n+1) (z.i₂ j)
  have bound_term (j : Fin n) : |term j-5*q^4/72| ≤ 5000*q^3 := by
    have sx := ex _ _ (s.i₂_bound j) (s.i₄_bound j)
    have zy := ey _ _ (z.i₂_bound j) (z.i₄_bound j)
    have ac := product_error sx.1 zy.2.2 (absBoundDiv 2 hx) (absBoundDiv 24 (absBoundPow 3 hy))
    have ca := product_error sx.2.2 zy.1 (absBoundDiv 24 (absBoundPow 3 hx)) (absBoundDiv 2 hy)
    let eAC := pair x (n+1) (s.i₂ j)*four y (n+1) z.u z.t (z.i₂ j) (z.i₄ j) - (x/2)*(y^3/24)
    let eCA := four x (n+1) s.u s.t (s.i₂ j) (s.i₄ j)*pair y (n+1) (z.i₂ j) - (x^3/24)*(y/2)
    have heq : term j-5*q^4/72 = eAC+eCA+(reducible x y s z-q^4/36)+
        (x*y*(x^2+y^2)/48-2*q^4/48) := by unfold term eAC eCA; ring
    rw [heq]
    apply (absBoundAdd (absBoundAdd (absBoundAdd ac ca) hR) hPS).trans
    norm_num
    nlinarith
  change |∑ j, term j - _| ≤ _
  rw [show 5*(n:ℝ)*q^4/72 = ∑ _j : Fin n, 5*q^4/72 by simp;ring, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin n, |term j-5*q^4/72| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j : Fin n, 5000*q^3 := sum_le_sum fun j _ => bound_term j
    _ = _ := by simp


private theorem fraction_estimate {q n R I : ℝ} (hq : 2000000 ≤ q) (hn₀ : 0 ≤ n) (hn : n ≤ 3)
    (hr : |R-q^4/36| ≤ 2000*q^3) (hi : |I-5*n*q^4/72| ≤ n*(5000*q^3)) :
    |R/(R+I)-2/(5*n+2)| ≤ 1368000/q := by
  let C := (5*n+2)*q^4/72
  let v := 2/(5*n+2)
  have hq₀ : 0 < q := by linarith
  have hn' : 0 < 5*n+2 := by linarith
  have hv : |v| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ v by dsimp [v]; positivity)]
    apply (div_le_iff₀ hn').mpr
    linarith
  have hC : |R+I-C| ≤ 17000*q^3 := by
    rw [show R+I-C = (R-q^4/36)+(I-5*n*q^4/72) by dsimp [C]; ring]
    apply (absBoundAdd hr hi).trans
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ 5000*q^3 by positivity)]
  have hlarge : 17000*q^3 ≤ q^4/72 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q^3 by positivity), pow_pos hq₀ 3]
  have hden : q^4/72 ≤ R+I := by
    have H := (abs_le.mp hC).1
    dsimp [C] at H
    linarith only [H,hlarge,mul_nonneg hn₀ (show 0 ≤ q^4 by positivity)]
  have hden' : 0 < R+I := lt_of_lt_of_le (by positivity) hden
  have hvC : v*C=q^4/36 := by dsimp [v,C]; field_simp; ring
  have he : |R-v*(R+I)| ≤ 19000*q^3 := by
    rw [show R-v*(R+I) = (R-q^4/36)-v*(R+I-C) by linear_combination -hvC]
    exact (absBoundSub hr (absBoundMul hv hC)).trans (by ring_nf; rfl)
  calc
    |R/(R+I)-v| = |R-v*(R+I)|/(R+I) := by
      rw [show R/(R+I)-v = (R-v*(R+I))/(R+I) by field_simp, abs_div, abs_of_pos hden']
    _ ≤ (19000*q^3)/(q^4/72) := by gcongr
    _ = 1368000/q := by field_simp; ring

def fraction {n : ℕ} (q a : ℝ) (s z : Side n) : ℝ :=
  let x := q+1-a
  let y := q+1+a
  reducible x y s z / (reducible x y s z + irreducible x y s z)

/-- The rate is uniform in the trace and both torsion profiles. -/
theorem fraction_error {n : ℕ} (hn : n ≤ 3) (s z : Side n) {q a : ℝ} (hq : 2000000 ≤ q)
    (ha : a^2 ≤ 4*q) : |fraction q a s z - 2/(5*n+2)| ≤ 1368000/q := by
  have H := count_errors hn s z (by linarith : 1 ≤ q) ha
  exact fraction_estimate hq (by positivity) (by exact_mod_cast hn) H.1 H.2

/-- Along any family of field sizes tending to infinity with fixed d=n+1,
the reducible fraction tends to 2/(5d−3). -/
theorem fraction_tendsto {α : Type*} {l : Filter α} {n : ℕ} (hn : n ≤ 3)
    (q : α → ℕ) (hq : Tendsto q l atTop) (a : α → ℝ) (s z : α → Side n)
    (ha : ∀ i, (a i)^2 ≤ 4*(q i)) :
    Tendsto (fun i => fraction (q i) (a i) (s i) (z i)) l (𝓝 (2/(5*n+2))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ ((tendsto_const_div_atTop_nhds_zero_nat (1368000 : ℝ)).comp hq)
  filter_upwards [hq.eventually_ge_atTop 2000000] with i hi
  exact fraction_error hn (s i) (z i) (by exact_mod_cast hi) (ha i)

/-- The three limits for two-torsion group orders 1, 2 and 4, respectively. -/
theorem limiting_constants :
    (2/(5*0+2) : ℝ) = 1 ∧ (2/(5*1+2) : ℝ) = 2/7 ∧ (2/(5*3+2) : ℝ) = 2/17 := by norm_num

theorem fraction_odd {q a : ℝ} (s z : Side 0)
    (h : reducible (q+1-a) (q+1+a) s z ≠ 0) : fraction q a s z = 1 := by
  simp [fraction,irreducible,h]

end TraceCriterion.SectionAsymptotics
