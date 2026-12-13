import TraceCriterion.CartierCoefficient
import TraceCriterion.SexticTraceCoefficients

/-! An off-diagonal Cartier coefficient on the two elliptic-cover charts at inert primes. -/

namespace TraceCriterion.InertCartier

open Polynomial Finset CartierCoefficient ScaleCoverCoefficients

variable {p k : ℕ} [Fact p.Prime]

/-- In characteristic `p=6k+5`, the derivative expansion from a cleared chart has
no surviving term in degree `p-1`. Its source coefficient in degree `p-2` vanishes. -/
theorem coeff_vanish (hk : p = 6*k+5) {f : (ZMod p)[X]} {D : ZMod p}
    (chart : ClearedChart f D) : (f^(p/2)).coeff (p-2) = 0 := by
  let m := p/2
  have hm : p = 2*m+1 := by dsimp [m]; omega
  have hd : p-2+1 < 3*p := by omega
  let q := (X^2*chart.A)*chart.V^(2*m)
  have h := target_expansion m (p-2+1) hd q chart.v D
  dsimp only at h
  rw [← chart.V_eq] at h
  have hsource := chart_source_coeff hm hd chart
  change ((q^3+C D*(chart.V^p)^3)^m*q.derivative).coeff (p-2+1) = _ at hsource
  rw [hsource] at h
  have hz : chart.L*chart.n*(f^m).coeff (p-2) = 0 := by
    rw [h]
    apply sum_eq_zero
    intro j hj
    apply mul_eq_zero_of_left
    apply derivative_term_zero (show p ∣ p-2+1+1 by rw [show p-2+1+1 = p by omega]) _ q
    intro hdvd
    have hj' := mem_range.mp hj
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega : 3*j+1 ≠ 0) hdvd (by omega)
    omega
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rw [chart.leading] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ chart.a_ne)

/-- Both marked sextics have zero coefficient in degree `p-2` on their original charts. -/
theorem standard_scale_coeff_vanish (hp : 7 < p) (hk : p = 6*k+5) {b c : ZMod p}
    (hb : b ≠ 0) (hc : c = -1 ∨ c = 5/4) :
    (SexticTraceCoefficients.sextic b c ^ (p/2)).coeff (p-2) = 0 := by
  rcases hc with rfl | rfl
  · exact coeff_vanish hk (minusOneFirst b)
  · have small (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
      intro h
      exact (Nat.not_dvd_of_pos_of_lt hn hnp) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    exact coeff_vanish hk (fiveFourthsFirst hb (small 2 (by decide) (by omega))
      (small 5 (by decide) (by omega)))

end TraceCriterion.InertCartier
