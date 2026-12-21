import Paper20.CMStates
import Paper20.CMLaw
import Paper20.CMKernel

/-! The three roots of X³−X give the residue functional.
On the eight torsion points we evaluate X, Z and F₂ directly in ℂ and
identify all the scaled integer data used by the word evaluator. -/
namespace Paper20
open Paper7 Complex
noncomputable section

def cmEmbed (q : GInt) : ℂ := (q.1:ℂ) + q.2*I

def cmX : Option (ℂ × ℂ) → ℂ
  | none => 0
  | some (x,_) => x

/-- At a point of order four, twice Z is minus the tangent slope.
Division by zero implements the zero value at order two. -/
def cmZ : Option (ℂ × ℂ) → ℂ
  | none => 0
  | some (x,y) => -((3*x^2-1)/(2*y))

def cmF (P : Option (ℂ × ℂ)) : ℂ := ((cmZ P)^2 - cmX P)/2

def cmResidue (j : Fin 3) : ℂ :=
  let e := cmX (cmPoint (cmRoot j))
  (e-I)/(3*e^2-1)

/-- The three translated divisors run through all nonzero points of order two. -/
theorem cm_roots (x : ℂ) :
    x^3-x = 0 ↔ ∃! j : Fin 3, cmPoint (cmRoot j) = some (x,0) := by
  constructor
  · intro hx
    have hu : ∃ j : Fin 3, cmPoint (cmRoot j) = some (x,0) := by
      have h : x*(x-1)*(x+1) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact ⟨0,by rw [h]; rfl⟩
        · exact ⟨1,by rw [sub_eq_zero.mp h]; rfl⟩
      · exact ⟨2,by rw [eq_neg_of_add_eq_zero_left h]; rfl⟩
    obtain ⟨j,hj⟩ := hu
    have hi : ∀ a b : Fin 3, cmRoot a = cmRoot b → a = b := by decide
    exact ⟨j,hj,fun k hk => hi k j (cm_injective (hk.trans hj.symm))⟩
  · rintro ⟨j,hj,_⟩
    have h := cm_on (cmRoot j)
    rw [hj,cmCurve] at h
    linear_combination -h/4

theorem cm_wp_table (a : Fin 8) :
    cmEmbed (wp4Tab a) = 4*cmX (cmPoint a) := by
  fin_cases a <;> delta wp4Tab <;> norm_num [cmEmbed,cmX,cmPoint,Complex.ext_iff]

theorem cm_z_table (a : Fin 8) :
    cmEmbed (z2Tab a) = 2*cmZ (cmPoint a) := by
  fin_cases a <;> delta z2Tab <;> norm_num [cmEmbed,cmZ,cmPoint,Complex.ext_iff,pow_two,
    Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem cm_f_table (a : Fin 8) :
    cmEmbed (f24Tab a) = 4*cmF (cmPoint a) := by
  fin_cases a <;> delta f24Tab <;> norm_num [cmEmbed,cmF,cmZ,cmX,cmPoint,Complex.ext_iff,pow_two,
    Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem cm_residue_table (j : Fin 3) :
    cmEmbed (facDiv4 j) = 2*cmResidue j/I := by
  fin_cases j <;> delta facDiv4 <;> norm_num [cmEmbed,cmResidue,cmX,cmPoint,cmRoot,
    Complex.ext_iff,pow_two,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem cm_interpolation :
    (∑ j, cmResidue j) = 0 ∧
    (∑ j, cmResidue j * cmX (cmPoint (cmRoot j))) = 1 ∧
    (∑ j, cmResidue j * (cmX (cmPoint (cmRoot j)))^2) = -I := by
  norm_num [Fin.sum_univ_three,cmResidue,cmX,cmPoint,cmRoot,
    Complex.ext_iff,pow_two,Complex.div_re,Complex.div_im,Complex.normSq_apply]

end
end Paper20
