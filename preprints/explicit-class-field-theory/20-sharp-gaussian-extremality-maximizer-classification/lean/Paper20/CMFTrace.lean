import Paper20.CMTraceBasic
import Paper20.CMAddition

/-! The distribution of F₂ on a square torus. Averaging the
Frobenius–Stickelberger identity over two kernel translates computes
the sum of three traces. Splitting z as x + i x eliminates two of them. -/

namespace Paper20
open Complex
open scoped PeriodPair
noncomputable section

variable (L : PeriodPair) (hs : L.ω₂ = I*L.ω₁) (c : ℂ) (hc : cmGood L c)

private lemma f_frobenius (x y : ℂ) (hx : x ∉ L.lattice) (hy : y ∉ L.lattice)
    (hxy : x+y ∉ L.lattice) :
    (cmZStar L x + cmZStar L y) * cmZStar L (x+y) =
      cmZStar L x * cmZStar L y + cmFStar L x + cmFStar L y + cmFStar L (x+y) := by
  unfold cmFStar
  linear_combination - (cm_frob_all L x y hx hy hxy) / 2

include hs hc in
private lemma trace_rotation (x : ℂ) :
    (∑ p ∈ cmKer L c, cmFStar L (I*x+p)) = -(∑ p ∈ cmKer L c, cmFStar L (x+p)) := by
  have he := cm_ker_map L c hc (fun p => I*p)
    (fun p hp => by
      rw [mul_left_comm]
      exact (cm_lattice_i L hs _).mpr (cm_ker_mem L c hc p hp))
    (fun p q h => (cm_lattice_i L hs _).mp (by rwa [mul_sub]))
    (fun p => cmFStar L (I*x+p)) (fun a b h => cm_f_period L _ _ (by simpa using h))
  simpa only [← mul_add,cm_f_i L hs,Finset.sum_neg_distrib] using he.symm

include hc in
private lemma trace_product (f g : ℂ → ℂ) (hg : ∀ a b, a-b ∈ L.lattice → g a = g b)
    (x y : ℂ) :
    (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L c, f (x+p) * g (x+p+(y+q))) =
      (∑ p ∈ cmKer L c, f (x+p)) * ∑ q ∈ cmKer L c, g (x+y+q) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mul_sum]
  have he (q : ℂ) : x+p+(y+q) = x+y+p+q := by abel
  simp_rw [he]
  rw [cm_ker_shift L c hc (x+y+p) (x+y) (by simpa using cm_ker_mem L c hc p hp) g hg]

include hc in
private lemma trace_frobenius (x y : ℂ)
    (hx : c*x ∉ L.lattice) (hy : c*y ∉ L.lattice) (hxy : c*(x+y) ∉ L.lattice) :
    ((∑ p ∈ cmKer L c, cmZStar L (x+p)) + (∑ p ∈ cmKer L c, cmZStar L (y+p))) *
        (∑ p ∈ cmKer L c, cmZStar L (x+y+p)) =
      (∑ p ∈ cmKer L c, cmZStar L (x+p)) * (∑ p ∈ cmKer L c, cmZStar L (y+p)) +
      (cmKer L c).card * ((∑ p ∈ cmKer L c, cmFStar L (x+p)) +
        (∑ p ∈ cmKer L c, cmFStar L (y+p)) + (∑ p ∈ cmKer L c, cmFStar L (x+y+p))) := by
  have avoid (a b : ℂ) (ha : c*a ∉ L.lattice) (hb : c*b ∈ L.lattice) :
      a+b ∉ L.lattice := by
    intro h
    exact ha (by simpa [mul_add] using sub_mem (hc.2.1 _ h) hb)
  have he (p : ℂ) (hp : p ∈ cmKer L c) (q : ℂ) (hq : q ∈ cmKer L c) :=
    f_frobenius L (x+p) (y+q)
      (avoid _ _ hx (cm_ker_mem L c hc _ hp)) (avoid _ _ hy (cm_ker_mem L c hc _ hq))
      (by rw [add_add_add_comm]; exact avoid _ _ hxy (by
            rw [mul_add]; exact add_mem (cm_ker_mem L c hc p hp) (cm_ker_mem L c hc q hq)))
  have ht := Finset.sum_congr (rfl : cmKer L c = _) fun p hp =>
    Finset.sum_congr rfl (he p hp)
  have hfst := trace_product L c hc (cmZStar L) _ (cm_zstar_period L) x y
  have hsnd : (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L c,
        cmZStar L (y+q) * cmZStar L (x+p+(y+q))) =
      (∑ q ∈ cmKer L c, cmZStar L (y+q)) * ∑ p ∈ cmKer L c, cmZStar L (x+y+p) := by
    rw [Finset.sum_comm]
    simpa only [add_comm y x,add_comm (y+_) (x+_)] using
      trace_product L c hc (cmZStar L) _ (cm_zstar_period L) y x
  have hlast : (∑ p ∈ cmKer L c, ∑ q ∈ cmKer L c, cmFStar L (x+p+(y+q))) =
      (cmKer L c).card * ∑ p ∈ cmKer L c, cmFStar L (x+y+p) := by
    simpa using trace_product L c hc (fun _ => 1) _ (cm_f_period L) x y
  simp only [add_mul,Finset.sum_add_distrib,hfst,hsnd,hlast] at ht
  simp only [Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_mul] at ht
  linear_combination ht

include hs hc in
/-- Distribution of the completed F₂ function under any nonzero
endomorphism of a square torus, with F₂(O) assigned zero. -/
theorem cm_trace_f_all (z : ℂ) :
    (∑ p ∈ cmKer L c, cmFStar L (z+p)) = c / star c * cmFStar L (c*z) := by
  by_cases hz : c*z ∈ L.lattice
  · have hrot := trace_rotation L hs c hc 0
    rw [mul_zero] at hrot
    have hh := cm_f_i L hs 0
    rw [mul_zero] at hh
    rw [cm_ker_shift L c hc z 0 (by simpa using hz) _ (cm_f_period L),
      CharZero.eq_neg_self_iff.mp hrot, cm_f_period L (c*z) 0 (by simpa using hz),
      CharZero.eq_neg_self_iff.mp hh, mul_zero]
  let x := z/(1+I)
  have he : x+I*x = z := by
    have hn : 1+I ≠ 0 := by norm_num [Complex.ext_iff]
    rw [← one_add_mul]
    exact mul_div_cancel₀ _ hn
  have hx : c*x ∉ L.lattice := by
    intro h
    apply hz
    rw [← he,mul_add,mul_left_comm c I]
    exact add_mem h ((cm_lattice_i L hs _).mpr h)
  have hy : I*(c*x) ∉ L.lattice := mt (cm_lattice_i L hs _).mp hx
  have he' : c*x + I*(c*x) = c*z := by rw [← he,mul_add,mul_left_comm c I]
  have h := trace_frobenius L c hc x (I*x) hx (by rwa [mul_left_comm c I]) (by rwa [he])
  rw [trace_rotation L hs c hc,add_neg_cancel,zero_add,he,hc.2.2.2,
    cm_trace_z L hs c hc,cm_trace_z L hs c hc,cm_trace_z L hs c hc,mul_left_comm c I x] at h
  have h' := f_frobenius L (c*x) (I*(c*x)) hx hy (by rwa [he'])
  rw [he',cm_f_i L hs] at h'
  have hn : star c ≠ 0 := by simpa using hc.1
  apply mul_left_cancel₀ (mul_ne_zero hc.1 hn)
  rw [← mul_assoc (c*star c),mul_assoc c (star c) (c/star c),mul_div_cancel₀ _ hn]
  linear_combination c^2*h' - h

end
end Paper20
