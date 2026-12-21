import Paper3.Completions

/-! Two elementary matrices in a nonzero principal congruence level. -/
namespace Paper3
variable {L : PeriodPair}

theorem test_matrices {n : Ideal (endRing L)} (s : endRing L) (hs : s ∈ level n) :
    ∃ A B : principal (level n), A.val 1 0 = s ∧ A.val 1 1 = 1 ∧ B.val 1 0 = 0 ∧
      (A*B).val 1 0 = s ∧ (A*B).val 1 1 = 1+s^2 := by
  let P : SL L := ⟨!![1,0; s,1],by simp [Matrix.det_fin_two]⟩
  have he : Ideal.Quotient.mk (level n) s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hs
  have hp : P ∈ principal (level n) := by
    change Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (level n)) P = 1
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change Ideal.Quotient.mk (level n) (P i j) =
      (1 : Matrix (Fin 2) (Fin 2) ((endRing L) ⧸ level n)) i j
    fin_cases i <;> fin_cases j <;> simp [P,he]
  have hq : shear s ∈ principal (level n) := by
    change Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (level n)) (shear s) = 1
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change Ideal.Quotient.mk (level n) (shear s i j) =
      (1 : Matrix (Fin 2) (Fin 2) ((endRing L) ⧸ level n)) i j
    fin_cases i <;> fin_cases j <;> simp [shear,he]
  refine ⟨⟨P,hp⟩,⟨shear s,hq⟩,rfl,rfl,rfl,?_⟩
  change (P * shear s) 1 0 = s ∧ (P * shear s) 1 1 = 1+s^2
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  simp [P,shear,pow_two,add_comm]

theorem level_nonzero {n : Ideal (endRing L)} (hn : n ≠ ⊥) : ∃ s ∈ level n, s ≠ 0 := by
  obtain ⟨t,ht,ht₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨2*t,⟨Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),n.mul_mem_left 2 ht⟩,
    mul_ne_zero (by norm_num) ht₀⟩

end Paper3
