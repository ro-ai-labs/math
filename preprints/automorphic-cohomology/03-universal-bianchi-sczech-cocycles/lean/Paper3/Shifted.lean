import Paper3.AnalyticKernel
import Paper3.Legendre
import Paper3.Regular
import Paper3.Triangular

/-! Paper 03, Theorem 2.1. The input is a period pair, two determinant-one
matrices over its actual multiplier ring and a row of points on its quotient
torus. No hypothesis is made about the position of the row relative to poles. -/
namespace Paper3
open scoped Classical ComplexConjugate
noncomputable section

theorem Kernel.cocycle {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]
    (k : Kernel R E) (a b c d e f g h : R)
    (hp : a*d-b*c=1) (hq : e*h-f*g=1) (x y : E) :
    k.phi (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) x y =
      k.phi a b c d x y + k.phi e f g h (a • x + c • y) (b • x + d • y) := by
  by_cases hd : c = 0 ∨ g = 0 ∨ c*e+d*g = 0
  · exact k.degenerate a b c d e f g h hp hq hd x y
  push Not at hd
  exact k.nondegenerate a b c d e f g h hp hq hd.1 hd.2.1 hd.2.2 x y

abbrev SL (L : PeriodPair) := Matrix.SpecialLinearGroup (Fin 2) (endRing L)
abbrev Row (L : PeriodPair) := Torus L × Torus L

variable {L : PeriodPair}

def act (z : Row L) (P : SL L) : Row L :=
  (P 0 0 • z.1 + P 1 0 • z.2, P 0 1 • z.1 + P 1 1 • z.2)

theorem act_mul (z : Row L) (P Q : SL L) : act z (P*Q) = act (act z P) Q := by
  simp only [act,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  exact Prod.ext (by module) (by module)

/-- The finite term at one endpoint, expressed in the manuscript's
original convention F₂(0) = ℘*(0) = 0. -/
def endpoint (q : ℂ) (z : Row L) : ℂ :=
  conj q * F₂ L z.1 + delta z.1 * (q * wpStar L z.2 - (q - conj q) * G L)

theorem endpoint_eq (q : ℂ) (z : Row L) :
    endpoint q z = (analyticKernel L).K q z.1 z.2 := by
  simp only [endpoint,Kernel.K,analyticKernel,F,torusX]
  ring

/-- The periodic function in the product sum has exactly the normalization
in the manuscript. This also fixes the sign convention for G. -/
theorem Z_eval (L : PeriodPair) (z : ℂ) :
    Z L (proj L z) = if z ∈ L.lattice then 0 else
      Paper20.cmZeta L z + G L*z - (Real.pi : ℂ)/(area L:ℂ) * star z := by
  rw [Z_proj]
  split
  · next h => simp [Paper20.cmZStar,h]
  · next h => exact completed L z h

/-- The shifted Sczech symbol in the original Weierstrass coordinates. -/
def shifted (P : SL L) (z : Row L) : ℂ :=
  if P 1 0 = 0 then -endpoint ((P 0 0 : ℂ) * (P 0 1 : ℂ)) z
  else (1 / (P 1 0 : ℂ)) *
    (∑ t ∈ fib L (P 1 0) z.1, Z L t * Z L (P 0 0 • t + z.2)) -
    endpoint ((P 0 0 : ℂ) / (P 1 0 : ℂ)) z -
    endpoint ((P 1 1 : ℂ) / (P 1 0 : ℂ)) (act z P)

theorem shifted_eq (P : SL L) (z : Row L) :
    shifted P z = (analyticKernel L).phi (P 0 0) (P 0 1) (P 1 0) (P 1 1) z.1 z.2 := by
  by_cases h : P 1 0 = 0 <;>
    simp only [shifted,endpoint_eq,Kernel.phi,Kernel.H,act,analyticKernel,h,ite_false,ite_true] <;> rfl

/-- Theorem 2.1, including the origin, for every complex period pair. -/
theorem shifted_cocycle (P Q : SL L) (z : Row L) :
    shifted (P*Q) z = shifted P z + shifted Q (act z P) := by
  have det (M : SL L) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
    (Matrix.det_fin_two M.val).symm.trans M.property
  simp only [shifted_eq,act,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  exact (analyticKernel L).cocycle _ _ _ _ _ _ _ _ (det P) (det Q) _ _

/-- Every fixed row, including the origin, gives an additive character on
its stabilizer. -/
theorem fixed_add (P Q : SL L) (z : Row L) (hp : act z P = z) :
    shifted (P*Q) z = shifted P z + shifted Q z := by
  rw [shifted_cocycle,hp]

theorem origin_add (P Q : SL L) :
    shifted (P*Q) 0 = shifted P 0 + shifted Q 0 :=
  fixed_add P Q 0 (by ext <;> simp [act])

/-- The level-one specialization, including the nonzero completed
weight-two term even when the kernel is trivial. -/
theorem origin_formula (P : SL L) (h : P 1 0 ≠ 0) :
    let q := ((P 0 0 : ℂ) + (P 1 1 : ℂ)) / (P 1 0 : ℂ)
    shifted P 0 = (q - conj q) * G L + (1 / (P 1 0 : ℂ)) *
      ∑ t ∈ (fib L (P 1 0) 0).erase 0, Z L (P 0 0 • t) * Z L t := by
  have hm := (mem_fib L (P 1 0) h 0 0).mpr (smul_zero _)
  have he := Finset.sum_erase_add _ (fun t => Z L (P 0 0 • t) * Z L t) hm
  simp only [smul_zero,Z_zero,mul_zero,add_zero] at he
  simp only [shifted,ite_eq_right h,endpoint,act,Prod.fst_zero,Prod.snd_zero,
    smul_zero,add_zero,F₂_zero,wpStar_zero,show delta (0 : Torus L) = 1 by simp [delta],he]
  simp only [add_div,map_add,mul_comm]
  ring

theorem origin_triangular (P : SL L) (h : P 1 0 = 0) :
    let q := (P 0 0 : ℂ) * (P 0 1 : ℂ)
    shifted P 0 = (q - conj q) * G L := by
  simp [shifted,h,endpoint,delta]

/-- Any finite weighted family fixed pointwise by the first matrix is
additive under composition. This includes the rows of Corollary 2.2. -/
theorem weighted_add {ι : Type} (s : Finset ι) (w : ι → ℂ) (z : ι → Row L)
    (P Q : SL L) (hp : ∀ i ∈ s, act (z i) P = z i) :
    (∑ i ∈ s, w i * shifted (P*Q) (z i)) =
      (∑ i ∈ s, w i * shifted P (z i)) + ∑ i ∈ s, w i * shifted Q (z i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [fixed_add _ _ _ (hp i hi),mul_add]

end
end Paper3
