import Paper3.Seven

/-! Exact denominator at discriminant −7. Each scaled torsion value
8z has even constant coefficient, and each scaled residue 56r has
even coefficient sum. Their product therefore contributes a factor
of two, reducing the common denominator from 448 to 224. -/
namespace Paper3
open scoped Classical ComplexConjugate
noncomputable section

def inSeven (τ z : ℂ) : Prop := ∃ a b : ℤ, z = (a:ℂ) + (b:ℂ)*τ

def sevenR (τ : ℂ) : Fin 3 → ℂ :=
  ![(-3-τ)/56,(-1-5*τ)/56,(4+6*τ)/56]

def sevenEntries (τ : ℂ) : Finset ℂ :=
  {1, -7, 3+τ, 4-τ, -1+2*τ, 9-4*τ, 7/2, -(3+τ)/2, -(4-τ)/2,
    (12-10*τ)/16, (-28+14*τ)/16, (4+6*τ)/8, (44-18*τ)/8, (20+2*τ)/8}

theorem inSeven_zero (τ : ℂ) : inSeven τ 0 := by
  exact ⟨0,0,by simp⟩

theorem inSeven_neg {τ z : ℂ} (h : inSeven τ z) : inSeven τ (-z) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨-a,-b,by push_cast; ring⟩

private lemma scaled_residue (τ : ℂ) (j : Fin 3) :
    ∃ c d : ℤ, 56 * sevenR τ j = 2*(c:ℂ) + (d:ℂ)*(τ-1) := by
  fin_cases j
  · exact ⟨-2,-1,by norm_num [sevenR]; ring⟩
  · exact ⟨-3,-5,by norm_num [sevenR]; ring⟩
  · exact ⟨5,6,by norm_num [sevenR]; ring⟩

private lemma scaled_entry (τ z : ℂ) (hz : z ∈ sevenEntries τ) :
    ∃ a b : ℤ, 8*z = 2*(a:ℂ) + (b:ℂ)*τ := by
  simp only [sevenEntries,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨4,0,by norm_num⟩
  · exact ⟨-28,0,by norm_num⟩
  · exact ⟨12,8,by push_cast; ring⟩
  · exact ⟨16,-8,by push_cast; ring⟩
  · exact ⟨-4,16,by push_cast; ring⟩
  · exact ⟨36,-32,by push_cast; ring⟩
  · exact ⟨14,0,by norm_num⟩
  · exact ⟨-6,-4,by push_cast; ring⟩
  · exact ⟨-8,4,by push_cast; ring⟩
  · exact ⟨3,-5,by push_cast; ring⟩
  · exact ⟨-7,7,by push_cast; ring⟩
  · exact ⟨2,6,by push_cast; ring⟩
  · exact ⟨22,-18,by push_cast; ring⟩
  · exact ⟨10,2,by push_cast; ring⟩

/-- All 42 products lie in the quadratic order after scaling by 224. -/
theorem seven_clears (τ : ℂ) (ht : τ^2 = τ-2) (j : Fin 3)
    (z : ℂ) (hz : z ∈ sevenEntries τ) : inSeven τ (224 * sevenR τ j * z) := by
  obtain ⟨a,b,hz⟩ := scaled_entry τ z hz
  obtain ⟨c,d,hr⟩ := scaled_residue τ j
  refine ⟨(2*c-d)*a-d*b,c*b+d*a,?_⟩
  rw [show 224 * sevenR τ j * z = (56 * sevenR τ j) * (8*z)/2 by ring,hr,hz]
  push_cast
  linear_combination (b:ℂ)*d*ht/2

private lemma second_coeff (τ : ℂ) (ht : τ^2 = τ-2)
    (a b : ℤ) (he : (a:ℂ) + (b:ℂ)*τ = 0) : b = 0 := by
  have hn : τ - conj τ ≠ 0 := by
    intro h
    rw [← Complex.star_def,seven_conj τ ht] at h
    have hr : τ = 1/2 := by linear_combination h/2
    rw [hr] at ht
    norm_num at ht
  have hs := congrArg (starRingEnd ℂ) he
  simp only [map_add,map_intCast,map_mul,map_zero] at hs
  have hb : (b:ℂ) * (τ - conj τ) = 0 := by linear_combination he - hs
  exact_mod_cast (mul_eq_zero.mp hb).resolve_right hn

/-- The first residue has τ-coefficient −1/56. Its product with
(12−10τ)/16 has τ-coefficient 1/32. The two denominators force 224. -/
theorem seven_necessary (τ : ℂ) (ht : τ^2 = τ-2) (d : ℕ)
    (h1 : inSeven τ ((d:ℂ) * sevenR τ 0 * 1))
    (h2 : inSeven τ ((d:ℂ) * sevenR τ 0 * ((12-10*τ)/16))) : 224 ∣ d := by
  obtain ⟨a,b,h₁⟩ := h1
  obtain ⟨c,e,h₂⟩ := h2
  change (d:ℂ) * ((-3-τ)/56) * 1 = _ at h₁
  change (d:ℂ) * ((-3-τ)/56) * ((12-10*τ)/16) = _ at h₂
  have hb := second_coeff τ ht (56*a+3*d) (56*b+d) (by
    push_cast
    linear_combination -56*h₁)
  have he := second_coeff τ ht (32*c+2*d) (32*e-d) (by
    push_cast
    linear_combination -32*h₂ + (5:ℂ)*d*ht/14)
  omega

end
end Paper3
