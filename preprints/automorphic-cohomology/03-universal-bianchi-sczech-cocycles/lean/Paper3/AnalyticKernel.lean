import Paper3.Functions
import Paper3.Torus

/-! The analytic functions and finite fibres of any complex torus
satisfy all the hypotheses of the finite-sum calculation. -/
namespace Paper3
open Paper20
open scoped PeriodPair ComplexConjugate Classical
noncomputable section

variable (L : PeriodPair) (c : endRing L) (hc : c ≠ 0)
include hc

theorem trace_Z (x : Torus L) :
    (∑ t ∈ fib L c x, Z L t) = (c:ℂ) * Z L x := by
  obtain ⟨z,rfl⟩ := proj_mul_surjective L c hc x
  obtain ⟨s,hs,hn⟩ := kernel_exists L c hc
  rw [sum_fib L c hc s hs z (Z L)]
  simp only [Z_proj]
  exact z_dist L _ (fun h => hc (Subtype.ext h)) c.property s hs hn z

theorem trace_X (x : Torus L) :
    (∑ t ∈ fib L c x, torusX L t) = (c:ℂ)^2 * torusX L x := by
  obtain ⟨z,rfl⟩ := proj_mul_surjective L c hc x
  obtain ⟨s,hs,hn⟩ := kernel_exists L c hc
  rw [sum_fib L c hc s hs z (torusX L)]
  simp only [torusX_proj]
  exact x_dist L _ (fun h => hc (Subtype.ext h)) c.property s hs hn z

theorem trace_corrected_F (x : Torus L) :
    (∑ t ∈ fib L c x, F L t) = ((c:ℂ) / conj (c:ℂ)) * F L x :=
  trace_F (DistribSMul.toAddMonoidHom (Torus L) c) (fib L c) (mem_fib L c hc)
    c (fun h => hc (Subtype.ext h)) (card_fib L c hc) (Z L) (torusX L) (F L)
    (trace_Z L c hc) (trace_X L c hc) (addition L) x

/-- In the original zero-value convention, the kernel sum includes the
weight-two correction. It need not vanish for a non-real multiplier. -/
theorem sum_kernel_F₂ :
    (∑ t ∈ fib L c 0, F₂ L t) = ((c:ℂ)/conj (c:ℂ) - 1) * G L := by
  have h := trace_corrected_F L c hc 0
  have hd : (∑ t ∈ fib L c 0, delta t) = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 ((mem_fib L c hc _ _).mpr (smul_zero c))]
    · simp [delta]
    exact fun t _ ht => by simp [delta,ht]
  simp only [F,Finset.sum_add_distrib,← Finset.mul_sum,hd,F₂_zero,
    show delta (0 : Torus L) = 1 by simp [delta]] at h
  linear_combination h

omit hc in
/-- The actual torus data for the right cocycle law. -/
def analyticKernel : Kernel (endRing L) (Torus L) where
  ι := (endRing L).subtype
  inj := Subtype.val_injective
  fib := fib L
  mem_fib := mem_fib L
  card := card_fib L
  Z := Z L
  X := torusX L
  F := F L
  zneg := Z_neg L
  xneg := torusX_neg L
  ztrace := trace_Z L
  xtrace := trace_X L
  ftrace := trace_corrected_F L
  addition := addition L

end
end Paper3
