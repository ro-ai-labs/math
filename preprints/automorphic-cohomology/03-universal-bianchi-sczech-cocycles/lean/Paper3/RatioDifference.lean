import Paper3.ColumnLevel
import Paper3.Completions

/-! Character differences for a fixed base column. The shear correction
induces a second correction when a congruence matrix acts on the left. -/
namespace Paper3
open scoped Classical
noncomputable section

variable {L : PeriodPair} {U : Torus L} {n : Ideal (endRing L)} {T : Fin 3 → Torus L}

def columnValue (U : Torus L) (P : SL L) : ℂ :=
  ratioSum (P 0 0) (P 1 0) U / (P 1 0 : ℂ)

def ratioDifference (U : Torus L) (P Q : SL L) : ℂ :=
  columnValue U (Q * P) - columnValue U P

private lemma fraction_change (Q P : SL L) (hc : P 1 0 ≠ 0) (hc' : (Q*P) 1 0 ≠ 0) :
    (P 1 1 : ℂ) / (P 1 0 : ℂ) - ((Q*P) 1 1 : ℂ) / ((Q*P) 1 0 : ℂ) =
      (Q 1 0 : ℂ) / ((P 1 0 : ℂ) * ((Q*P) 1 0 : ℂ)) := by
  have hn : (P 1 0 : ℂ) ≠ 0 := fun h => hc (Subtype.ext h)
  have hn' : ((Q*P) 1 0 : ℂ) ≠ 0 := fun h => hc' (Subtype.ext h)
  have hd : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 :=
    (Matrix.det_fin_two P.val).symm.trans P.property
  have hd' := congrArg (fun x : endRing L => (x:ℂ)) hd
  field_simp
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  push_cast at hd' ⊢
  linear_combination (Q 1 0 : ℂ) * hd'

/-- The actual difference of two normalized ratio sums, with no restriction
on the action of the numerator on U. -/
theorem ratio_difference (P : SL L) (Q : principal (level n))
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hn : ∀ t ∈ n, t • U = 0)
    (hc : GoodDenominator (P 1 0) U) :
    ratioDifference U P Q.val =
      weighted (P 0 0) (P 1 0) T U (residue T U) Q.val +
      (Q.val 1 0 : ℂ) / ((P 1 0 : ℂ) * ((Q.val * P) 1 0 : ℂ)) * columnSlope (P 0 0) U := by
  have ht' (j : Fin 3) : (2 : endRing L) • T j = 0 := by rw [two_smul,(ht.2 j).2]
  have ha := principal_mul_sub Q P 0 0
  have h := principal_mul_sub Q P 1 0
  have hc' := good_congr hu hn hc h
  have hs : columnSlope ((Q.val * P) 0 0) U = columnSlope (P 0 0) U := by
    have he := hn _ ha.2
    rw [sub_smul,sub_eq_zero] at he
    unfold columnSlope
    rw [he]
  have hm := markedRow_congr n _ _ _ _ ha h T U ht' hn
  have hw : weighted ((Q.val * P) 0 0) ((Q.val * P) 1 0) T U (residue T U) (Q.val * P) =
      weighted (P 0 0) (P 1 0) T U (residue T U) (Q.val * P) := by
    unfold weighted
    rw [hm]
  rw [weighted_ratio_general _ T U ht hu hc',hs,weighted_left n _ _ _ _ _ ht' hn,
    weighted_ratio_general _ T U ht hu hc] at hw
  rw [ratioDifference,columnValue,columnValue,← fraction_change Q.val P hc.1 hc'.1]
  linear_combination hw

/-- On admissible columns the ratio difference itself is the fixed
27-term character of the principal congruence subgroup. -/
theorem ratio_difference_admissible (P : SL L) (Q : principal (level n))
    (ht : HalfPeriods T) (hu : U+U ≠ 0) (hn : ∀ t ∈ n, t • U = 0) (hp : Admissible P U) :
    ratioDifference U P Q.val = weighted (P 0 0) (P 1 0) T U (residue T U) Q.val := by
  rw [ratio_difference P Q ht hu hn hp.1,columnSlope,ite_eq_left hp.2,mul_zero,add_zero]

end
end Paper3
