import Paper3.Seven
import Paper3.HalfPeriods

/-! The half-periods and the two pairs of points of order four
used for discriminant −7, in the chosen period basis. -/
namespace Paper3
open scoped PeriodPair Classical
noncomputable section

def sevenU (L : PeriodPair) : Torus L := proj L (-(L.ω₁+L.ω₂)/4)

def sevenT (L : PeriodPair) : Fin 3 → Torus L :=
  ![proj L (L.ω₁/2), proj L (L.ω₂/2), proj L ((L.ω₁+L.ω₂)/2)]

def sevenV (L : PeriodPair) : Torus L := sevenU L + sevenT L 0

theorem seven_T_add (L : PeriodPair) : sevenT L 0 + sevenT L 1 = sevenT L 2 := by
  change proj L (L.ω₁/2) + proj L (L.ω₂/2) = proj L ((L.ω₁+L.ω₂)/2)
  rw [add_div,map_add]

theorem seven_half (L : PeriodPair) : HalfPeriods (sevenT L) := by
  have hn (i : Fin 3) : sevenT L i ≠ 0 := by
    fin_cases i
    · exact (proj_eq_zero L _).not.mpr L.ω₁_div_two_notMem_lattice
    · exact (proj_eq_zero L _).not.mpr L.ω₂_div_two_notMem_lattice
    · apply (proj_eq_zero L ((L.ω₁+L.ω₂)/2)).not.mpr
      simpa [add_div,inv_mul_eq_div] using
        (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1/2) (β := 1/2)).not.mpr (by simp)
  have hz (x : ℂ) (hx : x ∈ L.lattice) : proj L (x/2) + proj L (x/2) = 0 := by
    rw [← map_add,add_halves,proj_eq_zero]
    exact hx
  have hd (i : Fin 3) : sevenT L i + sevenT L i = 0 := by
    fin_cases i
    · exact hz _ L.ω₁_mem_lattice
    · exact hz _ L.ω₂_mem_lattice
    · exact hz _ (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
  have h₀₁ : sevenT L 0 ≠ sevenT L 1 := fun h =>
    hn 2 (by rw [← seven_T_add,h,hd])
  have h₀₂ : sevenT L 0 ≠ sevenT L 2 := by rw [← seven_T_add]; simpa using hn 1
  have h₁₂ : sevenT L 1 ≠ sevenT L 2 := by rw [← seven_T_add]; simpa using hn 0
  refine ⟨?_,fun i => ⟨hn i,hd i⟩⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  · exact (h₀₁ h).elim
  · exact (h₀₂ h).elim
  · exact (h₀₁ h.symm).elim
  · exact (h₁₂ h).elim
  · exact (h₀₂ h.symm).elim
  · exact (h₁₂ h.symm).elim

theorem seven_double (L : PeriodPair) :
    sevenU L + sevenU L = sevenT L 2 ∧ sevenV L + sevenV L = sevenT L 2 ∧
    sevenU L + sevenV L = sevenT L 1 := by
  have h₀ := ((seven_half L).2 0).2
  have hu : sevenU L + sevenU L = sevenT L 2 := by
    rw [sevenU,← map_add,show -(L.ω₁+L.ω₂)/4 + -(L.ω₁+L.ω₂)/4 = -((L.ω₁+L.ω₂)/2) by ring,
      map_neg]
    exact neg_eq_iff_add_eq_zero.mpr ((seven_half L).2 2).2
  refine ⟨hu,?_,?_⟩
  · rw [sevenV,add_add_add_comm,hu,h₀,add_zero]
  · rw [sevenV,← add_assoc,hu,← seven_T_add,add_right_comm,h₀,zero_add]

/-- Since τ² = τ−2, its reciprocal is −(1+τ)/4. -/
theorem seven_U_rep (L : PeriodPair) (τ : ℂ) (ht : τ^2 = τ-2) (hs : L.ω₂ = τ*L.ω₁) :
    sevenU L = proj L (L.ω₁/τ^2) := by
  have hn : τ ≠ 0 := by intro h; norm_num [h] at ht
  rw [sevenU,hs]
  congr 1
  rw [eq_div_iff (pow_ne_zero _ hn)]
  linear_combination -(τ+2)*L.ω₁*ht/4

theorem seven_action (L : PeriodPair) (τ : endRing L) (ht : (τ:ℂ)^2 = (τ:ℂ)-2)
    (hs : L.ω₂ = (τ:ℂ)*L.ω₁) :
    τ • sevenU L = sevenT L 2 ∧ τ • sevenV L = sevenT L 0 ∧ τ • sevenT L 2 = 0 := by
  have hu : τ • sevenU L = sevenT L 2 := by
    change τ • proj L (-(L.ω₁+L.ω₂)/4) = proj L ((L.ω₁+L.ω₂)/2)
    rw [← proj_smul,proj_eq]
    convert neg_mem L.ω₂_mem_lattice using 1
    rw [hs]
    linear_combination -L.ω₁*ht/4
  have ht₀ : τ • sevenT L 0 = sevenT L 1 := by
    change τ • proj L (L.ω₁/2) = proj L (L.ω₂/2)
    rw [← proj_smul,← mul_div_assoc,← hs]
  refine ⟨hu,?_,?_⟩
  · rw [sevenV,smul_add,hu,ht₀,← seven_T_add,add_assoc,((seven_half L).2 1).2,add_zero]
  · rw [← (seven_double L).1,smul_add,hu]
    exact ((seven_half L).2 2).2

end
end Paper3
