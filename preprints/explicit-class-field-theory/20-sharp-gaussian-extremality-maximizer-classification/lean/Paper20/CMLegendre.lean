module
public import Paper20.CMCorrection
import Paper20.CMArctan
import Mathlib.Tactic

/-! The quasi-period constant on a square lattice.

Take the absolutely convergent difference between the two zeta series
at opposite half-periods. Within each finite square, rotation cancels
the inverse squares and each horizontal row telescopes. The surviving
edge sum converges by comparison with the arctangent integral. -/

namespace Paper20
open PeriodPair Complex Real Filter
open scoped Topology
noncomputable section


private def side (n : ℕ) := Finset.Icc (-(n:ℤ)) (n:ℤ)

private lemma squares_cofinal :
    Tendsto (fun n => side n ×ˢ side n) atTop atTop := by
  refine tendsto_atTop.mpr fun s => ?_
  change ∀ᶠ n in atTop, ∀ p ∈ s, p ∈ side n ×ˢ side n
  refine (eventually_all_finset s).mpr fun p _ => ?_
  filter_upwards [eventually_ge_atTop (p.1.natAbs + p.2.natAbs)] with n hn
  simp only [Finset.mem_product,side,Finset.mem_Icc]
  omega

private lemma ends (n : ℕ) (f : ℤ → ℂ) :
    ∑ k ∈ side (n+1), f k = f (-(n:ℤ)-1) + (f ((n:ℤ)+1) + ∑ k ∈ side n, f k) := by
  have he : side (n+1) = insert (-(n:ℤ)-1) (insert ((n:ℤ)+1) (side n)) := by
    ext x; simp only [side,Finset.mem_Icc,Finset.mem_insert]; omega
  rw [he,Finset.sum_insert,Finset.sum_insert] <;> simp only [side,Finset.mem_Icc,Finset.mem_insert] <;> omega

private lemma collapse (n : ℕ) (f : ℤ → ℂ) :
    ∑ k ∈ side n, (f k - f (k+1)) = f (-(n:ℤ)) - f ((n:ℤ)+1) := by
  induction n with
  | zero => simp [side]
  | succ n ih =>
    rw [ends,ih,Int.natCast_succ,neg_add,← sub_eq_add_neg,sub_add_cancel]
    abel

private lemma even_sum (n : ℕ) (f : ℤ → ℂ) (h : ∀ k, f (-k) = f k) :
    ∑ k ∈ side n, f k = (2 * ∑ k ∈ Finset.range n, f ((k:ℤ)+1)) + f 0 := by
  induction n with
  | zero => simp [side]
  | succ n ih =>
    rw [ends,ih,Finset.sum_range_succ,show -(n:ℤ)-1 = -((n:ℤ)+1) by ring,h]
    ring

private def coord (p : ℤ × ℤ) : ℂ := p.1 + (p.2:ℂ)*I

private lemma vanish (n : ℕ) : ∑ p ∈ side n ×ˢ side n, 1/(coord p)^2 = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij' (fun p _ => (-p.2,p.1)) (fun p _ => (p.2,-p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_product,side,Finset.mem_Icc] at *; omega
  · intro p hp; simp only [Finset.mem_product,side,Finset.mem_Icc] at *; omega
  · intro p _; simp
  · intro p _; simp
  intro p _
  have he : coord (-p.2,p.1) = I * coord p := by
    simp only [coord,Int.cast_neg]
    rw [mul_add,mul_left_comm I (p.2:ℂ),I_mul_I]
    ring
  rw [he,mul_pow,I_sq,neg_one_mul,div_neg,neg_neg]

private def diff (x : ℂ) := 1/(1/2-x)-1/(-1/2-x)

private lemma normalize (ω x : ℂ) (h : ω ≠ 0) :
    ω * ((1/(ω/2 - ω*x) + 1/(ω*x) + (ω/2)/(ω*x)^2) -
      (1/(-(ω/2) - ω*x) + 1/(ω*x) + (-(ω/2))/(ω*x)^2)) = diff x + 1/x^2 := by
  calc
    _ = ω/(ω*(1/2-x)) - ω/(ω*(-1/2-x)) + ω^2/(ω^2*x^2) := by
      rw [show ω*(1/2-x) = ω/2 - ω*x by ring,
        show ω*(-1/2-x) = -(ω/2)-ω*x by ring, mul_pow]
      ring
    _ = _ := by
      rw [div_mul_cancel_left₀ h,div_mul_cancel_left₀ h,div_mul_cancel_left₀ (pow_ne_zero _ h)]
      simp [diff]

private lemma row_end (a k : ℝ) (ha : 0 < a) :
    1/((a:ℂ)-k*I) - 1/(-(a:ℂ)-k*I) = Complex.ofReal (2*a/(a^2+k^2)) := by
  have h1 : (a:ℂ)-k*I ≠ 0 := fun h => ha.ne' (by simpa using congrArg re h)
  have h2 : -(a:ℂ)-k*I ≠ 0 := fun h => ha.ne' (by simpa using congrArg re h)
  have h3 : (a:ℂ)^2+(k:ℂ)^2 ≠ 0 := by exact_mod_cast (show a^2+k^2 ≠ 0 by positivity)
  push_cast
  field_simp
  linear_combination -2*(a:ℂ)*(k:ℂ)^2 * I_sq

private lemma row (n : ℕ) (k : ℤ) :
    ∑ m ∈ side n, diff (coord (m,k)) =
      Complex.ofReal (2*((n:ℝ)+1/2)/(((n:ℝ)+1/2)^2+(k:ℝ)^2)) := by
  let f (m : ℤ) := 1/((1:ℂ)/2-coord (m,k))
  have hs (m : ℤ) : diff (coord (m,k)) = f m - f (m+1) := by
    unfold diff f coord
    push_cast
    ring
  simp_rw [hs]
  rw [collapse,← row_end _ _ (by positivity)]
  unfold f coord
  push_cast
  ring

private lemma square_sum (n : ℕ) :
    ∑ p ∈ side n ×ˢ side n, (diff (coord p) + 1/(coord p)^2) =
      let A : ℝ := n+1/2
      Complex.ofReal ((4*∑ k ∈ Finset.range n, A/(A^2 + ((k:ℝ)+1)^2)) + 2/A) := by
  rw [Finset.sum_add_distrib,vanish,add_zero,Finset.sum_product_right]
  simp_rw [row]
  rw [even_sum _ _ (by intro k; simp)]
  have hn : (n:ℝ)+1/2 ≠ 0 := by positivity
  norm_cast
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum]
  field_simp
  ring

private lemma eta_series (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) :
    HasSum (fun p : ℤ × ℤ => diff (coord p) + 1/(coord p)^2)
      (L.ω₁ * cmCorrection L L.ω₁) := by
  have hn : L.ω₁ ≠ 0 := by
    intro h
    apply L.ω₁_div_two_notMem_lattice
    rw [h,zero_div]; exact L.lattice.zero_mem
  have ht : -(L.ω₁/2) ∉ L.lattice := fun h =>
    L.ω₁_div_two_notMem_lattice (by simpa using neg_mem h)
  have he := cmZeta_add L _ ht ⟨L.ω₁,L.ω₁_mem_lattice⟩
  change cmZeta L (-(L.ω₁/2)+L.ω₁) = cmZeta L (-(L.ω₁/2)) + cmCorrection L L.ω₁ at he
  rw [show -(L.ω₁/2)+L.ω₁ = L.ω₁/2 by ring,add_comm,← sub_eq_iff_eq_add] at he
  rw [← he]
  have h := ((cmZeta_hasSum L (L.ω₁/2)).sub (cmZeta_hasSum L (-(L.ω₁/2)))).mul_left L.ω₁
  refine (L.latticeEquivProd.symm.toEquiv.hasSum_iff.mpr h).congr_fun fun p => ?_
  have hp : (L.latticeEquivProd.symm p : ℂ) = L.ω₁ * coord p := by
    rw [L.latticeEquiv_symm_apply,hs,coord]; ring
  simp only [Function.comp_apply,LinearEquiv.coe_toEquiv,hp]
  exact (normalize L.ω₁ (coord p) hn).symm

/-- Legendre's constant for a square lattice, computed directly by finite squares. -/
public theorem cm_eta_pi (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) :
    L.ω₁ * cmCorrection L L.ω₁ = (Real.pi : ℂ) := by
  have h : Tendsto (fun s : Finset (ℤ × ℤ) =>
      ∑ p ∈ s, (diff (coord p) + 1/(coord p)^2)) atTop (𝓝 (L.ω₁ * cmCorrection L L.ω₁)) :=
    eta_series L hs
  refine tendsto_nhds_unique (h.comp squares_cofinal) ?_
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp cm_arctan).congr' ?_
  exact Eventually.of_forall fun n => (square_sum n).symm

/-- The correction for a square lattice in arbitrary scale and orientation. -/
public theorem cm_correction_square (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    cmCorrection L z = (Real.pi : ℂ) * (star z) / (‖L.ω₁‖:ℂ)^2 :=
  cm_correction L hs (cm_eta_pi L hs) z

/-- In coordinates with periods 1 and i, the correction is precisely
−πz + 2πi Im z in the completed zeta function. -/
public theorem cm_completed_scaled (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    L.ω₁ * cmCompleted L (L.ω₁*z) = L.ω₁ * cmZeta L (L.ω₁*z) -
      (Real.pi:ℂ)*z + 2*(Real.pi:ℂ)*I*z.im := by
  have hw : L.ω₁ ≠ 0 := by
    intro he
    exact L.ω₁_div_two_notMem_lattice (by simp [he])
  have h : L.ω₁ * cmCorrection L (L.ω₁*z) = (Real.pi:ℂ) * (star z) := by
    have hcw : starRingEnd ℂ L.ω₁ ≠ 0 := by simpa using hw
    rw [cm_correction_square L hs,star_def,map_mul,← mul_conj']
    field_simp
  rw [cmCompleted,mul_sub,h,star_def]
  have hc := Complex.sub_conj z
  push_cast at hc
  linear_combination ↑Real.pi * hc

end
end Paper20
