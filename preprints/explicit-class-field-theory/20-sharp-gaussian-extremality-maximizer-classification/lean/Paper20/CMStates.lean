import Paper20.CMModel

/-! Initial rows from D = 2(O) − (U) − (−U).
The two translates have opposite signs. The residue factor belongs
to the generator value, leaving coefficients −b(j)b(k) in st11. -/
namespace Paper20
open Paper7

/-- Indices of 2U, (1+i)U, and (−1+i)U in that order. -/
def cmRoot (j : Fin 3) : Fin 8 := ![2,5,7] j

/-- Indices of O, U, and −U. -/
def cmShift (a : Fin 3) : Fin 8 := ![0,1,3] a

def cmWeight (a : Fin 3) : ℤ := if a = 0 then 2 else -1

/-- The translates give the complete initial list, including its order. -/
theorem cm_states :
    st11 = (List.finRange 3).flatMap fun j =>
      (List.finRange 3).flatMap fun a =>
        (List.finRange 3).map fun b =>
          (j, add8 (cmShift a) (neg8 (cmRoot j)), add8 (cmRoot j) (cmShift b),
            -(cmWeight a * cmWeight b)) := by decide +kernel

/-- No cancellation or merging of equal triples is required. -/
theorem cm_states_support :
    st11.length = 27 ∧ (st11.map fun t => (t.1,t.2.1,t.2.2.1)).Nodup ∧
      ∀ t ∈ st11, t.2.2.2 ≠ 0 := by decide +kernel

private lemma sum_three {α : Type} (f : α → ℂ) (w : Fin 3 → List α) :
    (((List.finRange 3).flatMap w).map f).sum =
      ∑ i, ((w i).map f).sum := by
  rw [show List.finRange 3 = [0,1,2] by decide,Fin.sum_univ_three]
  simp only [List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_nil,
    List.sum_append,List.sum_nil,add_zero,add_assoc]

/-- Every complex-valued row evaluator gives the same sum in either presentation. -/
theorem cm_rows (f : Fin 3 → Fin 8 → Fin 8 → ℂ) :
    (st11.map fun t => (t.2.2.2:ℂ) * f t.1 t.2.1 t.2.2.1).sum =
    ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      -((cmWeight a:ℂ) * cmWeight b) *
        f j (add8 (cmShift a) (neg8 (cmRoot j))) (add8 (cmRoot j) (cmShift b)) := by
  rw [cm_states]
  simp only [sum_three,List.map_ofFn,← List.ofFn_eq_map,List.sum_ofFn,
    Function.comp_apply,Int.cast_neg,Int.cast_mul]

/-- Terms depending on only one of the two translated points cancel,
even with different functions at each root. -/
theorem cm_rows_cancel (f g : Fin 3 → Fin 8 → ℂ) :
    (st11.map fun t => (t.2.2.2:ℂ) * (f t.1 t.2.1 + g t.1 t.2.2.1)).sum = 0 := by
  rw [cm_rows (fun j u v => f j u + g j v)]
  apply Finset.sum_eq_zero
  intro j _
  have hz : ∑ a : Fin 3, (cmWeight a : ℂ) = 0 := by
    norm_num [Fin.sum_univ_three,cmWeight]
  simp only [mul_add,Finset.sum_add_distrib]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : ℂ))
  · apply Finset.sum_eq_zero
    intro a _
    rw [← Finset.sum_mul,Finset.sum_neg_distrib,← Finset.mul_sum,hz]
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    rw [← Finset.sum_mul,Finset.sum_neg_distrib,← Finset.sum_mul,hz]
    ring

end Paper20
