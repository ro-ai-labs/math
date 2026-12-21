import Paper3.Shifted

/-! The congruence character in Corollary 2.2(i). The calculation works
for any three weights, and for points killed by 2 even if they coincide. -/
namespace Paper3
open scoped Classical
noncomputable section

variable {L : PeriodPair}
def level (n : Ideal (endRing L)) := Ideal.span {(2 : endRing L)} ⊓ n

def principal (m : Ideal (endRing L)) : Subgroup (SL L) :=
  (Matrix.SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk m)).ker

theorem principal_fixes (m : Ideal (endRing L)) (P : SL L) (hp : P ∈ principal m)
    (z : Row L) (hz : ∀ r ∈ m, r • z.1 = 0 ∧ r • z.2 = 0) : act z P = z := by
  have he (i j : Fin 2) : P i j - (1 : Matrix (Fin 2) (Fin 2) (endRing L)) i j ∈ m := by
    rw [← Ideal.Quotient.eq]
    change Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk m) P = 1 at hp
    have h := congrArg (fun M => M.val i j) hp
    simpa [Matrix.one_apply] using h
  have h₀ := (hz _ (he 0 0)).1
  have h₁ := (hz _ (he 1 0)).2
  have h₂ := (hz _ (he 0 1)).1
  have h₃ := (hz _ (he 1 1)).2
  simp only [Matrix.one_apply,Fin.isValue,ite_true,zero_ne_one,one_ne_zero,ite_false,
    sub_zero,sub_smul,one_smul,sub_eq_zero] at h₀ h₁ h₂ h₃
  simp [act,h₀,h₁,h₂,h₃]

/-- Points in the two translates are indexed by 0,1,2. -/
def marks (U : Torus L) : Fin 3 → Torus L := ![0,U,-U]

def markedRow (a c : endRing L) (T : Fin 3 → Torus L) (U : Torus L)
    (i : Fin 3 × Fin 3 × Fin 3) : Row L :=
  (c • (marks U i.2.1 - T i.1), a • T i.1 + marks U i.2.2)

private theorem row_torsion (n : Ideal (endRing L)) (a c : endRing L)
    (T : Fin 3 → Torus L) (U : Torus L)
    (ht : ∀ j, (2 : endRing L) • T j = 0) (hu : ∀ r ∈ n, r • U = 0)
    (i : Fin 3 × Fin 3 × Fin 3) (r : endRing L) (hr : r ∈ level n) :
    r • (markedRow a c T U i).1 = 0 ∧ r • (markedRow a c T U i).2 = 0 := by
  have hw (j : Fin 3) : r • marks U j = 0 := by
    fin_cases j <;> simp [marks,hu r hr.2]
  have hv (j : Fin 3) : r • T j = 0 := by
    obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp hr.1
    rw [hk,mul_comm,mul_smul,ht,smul_zero]
  dsimp only [markedRow]
  rw [smul_comm r c,smul_sub,hw,hv,smul_add,smul_comm r a,hv,hw]
  simp

/-- The weighted sum is independent of the lifts of the two residue entries. -/
theorem markedRow_congr (n : Ideal (endRing L)) (a c a' c' : endRing L)
    (ha : a-a' ∈ level n) (hc : c-c' ∈ level n)
    (T : Fin 3 → Torus L) (U : Torus L)
    (ht : ∀ j, (2 : endRing L) • T j = 0) (hu : ∀ r ∈ n, r • U = 0) :
    markedRow a c T U = markedRow a' c' T U := by
  funext i
  have hx := (row_torsion n 1 1 T U ht hu i _ hc).1
  have hy := (row_torsion n 1 1 T U ht hu i _ ha).2
  have hw (j : Fin 3) : (a-a') • marks U j = 0 := by
    fin_cases j <;> simp [marks,hu _ ha.2]
  simp only [markedRow,one_smul,sub_smul,sub_eq_zero] at hx
  simp only [markedRow,one_smul,smul_add,hw,add_zero,sub_smul,sub_eq_zero] at hy
  simp only [markedRow,hx,hy]

def weight (r : Fin 3 → ℂ) (i : Fin 3 × Fin 3 × Fin 3) : ℂ :=
  r i.1 * ![(2 : ℂ),-1,-1] i.2.1 * ![(-2 : ℂ),1,1] i.2.2 / 4

def weighted (a c : endRing L) (T : Fin 3 → Torus L) (U : Torus L)
    (r : Fin 3 → ℂ) (P : SL L) : ℂ :=
  ∑ i, weight r i * shifted P (markedRow a c T U i)

/-- The cocycle is additive whenever the left matrix fixes the marked rows. -/
theorem weighted_left (n : Ideal (endRing L)) (a c : endRing L)
    (T : Fin 3 → Torus L) (U : Torus L) (r : Fin 3 → ℂ)
    (ht : ∀ j, (2 : endRing L) • T j = 0) (hu : ∀ t ∈ n, t • U = 0)
    (P : principal (level n)) (Q : SL L) :
    weighted a c T U r (P.val*Q) = weighted a c T U r P.val + weighted a c T U r Q :=
  weighted_add _ _ _ P.val Q fun i _ =>
    principal_fixes _ _ P.property _ (row_torsion n a c T U ht hu i)

/-- The 27-term weighted sum is an additive character of Γ((2) ∩ n). -/
theorem weighted_character (n : Ideal (endRing L)) (a c : endRing L)
    (T : Fin 3 → Torus L) (U : Torus L) (r : Fin 3 → ℂ)
    (ht : ∀ j, (2 : endRing L) • T j = 0) (hu : ∀ t ∈ n, t • U = 0)
    (P Q : principal (level n)) :
    weighted a c T U r (P*Q).val = weighted a c T U r P.val + weighted a c T U r Q.val :=
  weighted_left n a c T U r ht hu P Q.val

end
end Paper3
