import Paper3.CMFiber

/-! The completed addition formula, including every intersection of the pole divisors.
This shared interface retains the names used in Paper 20's signature audit. -/
namespace Paper20
open Complex
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

private theorem zeta_diff (L : PeriodPair) (x y : ℂ) (hx : x ∉ L.lattice)
    (hy : y ∉ L.lattice) (hxy : x+y ∉ L.lattice) :
    cmZStar L x + cmZStar L y - cmZStar L (x+y) =
      cmZeta L x + cmZeta L y - cmZeta L (x+y) := by
  simp only [cmZStar,cmCompleted,hx,hy,hxy,ite_false,map_add]
  abel

/-- Frobenius–Stickelberger, including the case of equal abscissae. -/
theorem cm_frob_all (L : PeriodPair)
    (x y : ℂ) (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) (hxy : x+y ∉ L.lattice) :
    (cmZStar L x + cmZStar L y - cmZStar L (x+y))^2 = ℘[L] x + ℘[L] y + ℘[L] (x+y) := by
  rw [zeta_diff L x y hx hy hxy]
  exact cm_frob_zeta L x y hx hy hxy

def cmFStar (L : PeriodPair) (z : ℂ) : ℂ := ((cmZStar L z)^2 - ℘[L] z)/2

def cmDelta (L : PeriodPair) (z : ℂ) : ℂ := if z ∈ L.lattice then 1 else 0

theorem cm_f_period (L : PeriodPair) (x y : ℂ) (h : x-y ∈ L.lattice) :
    cmFStar L x = cmFStar L y := by
  rw [cmFStar,cmFStar,cm_zstar_period L x y h,cm_x_period L x y h]

theorem cm_delta_period (L : PeriodPair) (x y : ℂ) (h : x-y ∈ L.lattice) :
    cmDelta L x = cmDelta L y := by
  have he : x ∈ L.lattice ↔ y ∈ L.lattice :=
    ⟨fun hx => by simpa using sub_mem hx h, fun hy => by simpa using add_mem h hy⟩
  simp [cmDelta,he]

/-- Frobenius--Stickelberger with all three corrections, including their
common intersection. The assigned values of Z and ℘ at a pole are zero. -/
theorem cm_frob_corrected (L : PeriodPair) (t s : ℂ) :
    cmZStar L t * cmZStar L (t+s) + cmZStar L s * cmZStar L (s+t) =
      cmZStar L t * cmZStar L s +
      (cmFStar L t + cmDelta L t * ℘[L] s) +
      (cmFStar L s + cmDelta L s * ℘[L] t) +
      (cmFStar L (t+s) + cmDelta L (t+s) * ℘[L] t) := by
  rw [add_comm s t]
  have zeros (x : ℂ) (hx : x ∈ L.lattice) :
      cmZStar L x = 0 ∧ ℘[L] x = 0 := ⟨by simp [cmZStar,hx],L.weierstrassP_coe ⟨x,hx⟩⟩
  unfold cmFStar cmDelta
  by_cases ht : t ∈ L.lattice
  · rw [cm_zstar_period L (t+s) s (by simpa using ht),cm_x_period L (t+s) s (by simpa using ht),
      (zeros t ht).1,(zeros t ht).2,ite_eq_left ht]
    ring
  by_cases hs : s ∈ L.lattice
  · have hn : t+s ∉ L.lattice := fun h => ht (by simpa using sub_mem h hs)
    rw [cm_zstar_period L (t+s) t (by simpa using hs),cm_x_period L (t+s) t (by simpa using hs),
      (zeros s hs).1,(zeros s hs).2,ite_eq_left hs,ite_eq_right ht,ite_eq_right hn]
    ring
  rw [ite_eq_right ht,ite_eq_right hs]
  by_cases h : t+s ∈ L.lattice
  · have he : s - -t ∈ L.lattice := by simpa [add_comm] using h
    rw [ite_eq_left h,(zeros _ h).1,(zeros _ h).2,cm_zstar_period L s (-t) he,
      cm_x_period L s (-t) he,cm_zstar_neg,L.weierstrassP_neg]
    ring
  rw [ite_eq_right h]
  linear_combination -cm_frob_all L t s ht hs h / 2

end
end Paper20
