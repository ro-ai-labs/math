import Paper3.Endpoint
import Paper3.Admissible
import Paper3.RatioSum

/-! Corollary 2.2. The weighted character on a primitive column, with
the complete correction term for an unrestricted numerator. -/
namespace Paper3
open scoped Classical
noncomputable section

variable {L : PeriodPair}

/-- At each of the three arguments of a summand, both logarithmic
derivatives are defined and nonzero. -/
theorem ratio_regular (P : SL L) (U : Torus L) (hu : U+U ≠ 0)
    (hc : GoodDenominator (P 1 0) U) (p : Torus L)
    (hp : p ∈ (fib L (P 1 0) 0).erase 0) (i : Fin 3) :
    let z := p + marks U i
    ∀ w ∈ ({z, P 0 0 • z} : Set (Torus L)), w ≠ 0 ∧ wpStar L w ≠ wpStar L U ∧
      wpPrime L w ≠ 0 ∧ logDerivative U w ≠ 0 := by
  obtain ⟨hn,h⟩ := Finset.mem_erase.mp hp
  obtain ⟨hz,ha⟩ := admissible_safe P U hc p h hn i
  intro z w hw
  rcases hw with rfl | hw
  · exact log_regular hu hz
  · rw [Set.mem_singleton_iff.mp hw]
    exact log_regular hu ha

private def productAt (P : SL L) (T : Fin 3 → Torus L) (U p : Torus L) : ℂ :=
  ∑ i : Fin 3, ![(2:ℂ),-1,-1] i * (∑ j, residue T U j * Z L ((p+marks U i)-T j)) *
    (∑ k : Fin 3, ![(-2:ℂ),1,1] k * Z L (P 0 0 • (p+marks U i) + marks U k))

private lemma product_sum (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator (P 1 0) U) :
    ∑ p ∈ fib L (P 1 0) 0, productAt P T U p = 4 * ratioSum (P 0 0) (P 1 0) U := by
  have hz : productAt P T U 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [zero_add,reciprocal_marks ht U hu i,mul_zero,zero_mul]
  have h0 := (mem_fib L (P 1 0) hc.1 0 0).mpr (smul_zero _)
  have he := Finset.sum_erase_add _ (productAt P T U) h0
  rw [hz,add_zero] at he
  rw [← he,ratioSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hn,h⟩ := Finset.mem_erase.mp hp
  have hs := admissible_safe P U hc p h hn
  unfold productAt
  simp_rw [fun i => reciprocal_sum ht U _ (hs i).1.1,
    fun i => translate_sum hu (hs i).2]
  simp [Fin.sum_univ_three,marks,ratio,sub_eq_add_neg,div_eq_mul_inv]
  ring

/-- All primitive columns with denominator prime to twice the annihilator
of the mark. The dependence on the second column is affine. -/
theorem weighted_ratio_general (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hc : GoodDenominator (P 1 0) U) :
    weighted (P 0 0) (P 1 0) T U (residue T U) P =
      ratioSum (P 0 0) (P 1 0) U / (P 1 0 : ℂ) +
        (P 1 1 : ℂ) / (P 1 0 : ℂ) * columnSlope (P 0 0) U := by
  obtain ⟨hi,he⟩ := admissible_rows P T U ht hu hc
  rw [weighted_product P T U (residue T U) hu hc.1 hi he (residue_moments ht U).1
    (endpoint_moments ht U hu)]
  congr 1
  change 1 / (4 * (P 1 0 : ℂ)) * (∑ p ∈ fib L (P 1 0) 0, productAt P T U p) = _
  rw [product_sum P T U ht hu hc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Corollary 2.2 on the admissible locus. -/
theorem weighted_ratio (P : SL L) (T : Fin 3 → Torus L) (U : Torus L)
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hp : Admissible P U) :
    weighted (P 0 0) (P 1 0) T U (residue T U) P =
      ratioSum (P 0 0) (P 1 0) U / (P 1 0 : ℂ) := by
  rw [weighted_ratio_general P T U ht hu hp.1, columnSlope,ite_eq_left hp.2,mul_zero,add_zero]

end
end Paper3
