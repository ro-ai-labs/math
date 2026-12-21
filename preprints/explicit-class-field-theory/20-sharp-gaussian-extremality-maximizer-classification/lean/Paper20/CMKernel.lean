import Paper20.CMModel

/-! The kernel of 2(1+i) on the Gaussian curve.
At a point with nonzero ordinate the duplication formula forces
(X² + 1)² = 0. This restricts the whole complex kernel to the
enumerated points without an assumption about the size of the kernel. -/

namespace Paper20
open Paper7 Complex

theorem cm_injective : Function.Injective cmPoint := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [cmPoint,Complex.ext_iff] at h

theorem cm_on (a : Fin 8) : cmCurve (cmPoint a) := by
  fin_cases a <;> norm_num [cmPoint,cmCurve,Complex.ext_iff,pow_succ]

private lemma nonvertical (x y : ℂ) (h : y^2 = 4*x^3 - 4*x) (hy : y ≠ 0)
    (hk : cmPlus (cmPlus (some (x,y)) (some (x,y)))
      (cmI (cmPlus (some (x,y)) (some (x,y)))) = none) :
    x = I ∨ x = -I := by
  have hn : y+y ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) hy
  let m := (3*x^2-1)/y
  let t := m^2-x-x
  have hd : cmPlus (some (x,y)) (some (x,y)) = some (t,2*m*(x-t)-y) := by
    simp [cmPlus,hn,t,m]
  have ht : t = 0 := by
    rw [hd] at hk
    by_contra ht
    have hu : t ≠ -t := fun he => ht (neg_eq_self.mp he.symm)
    simp [cmPlus,cmI,hu] at hk
  unfold t m at ht
  rw [sub_eq_zero,sub_eq_iff_eq_add,← two_mul,div_pow,div_eq_iff (pow_ne_zero _ hy),h] at ht
  have hs : (x^2 + 1)^2 = 0 := by linear_combination ht
  rw [← sq_eq_sq_iff_eq_or_eq_neg,Complex.I_sq]
  linear_combination sq_eq_zero_iff.mp hs

private lemma enumerate (P : Option (ℂ × ℂ)) (hc : cmCurve P)
    (hk : cmPlus (cmPlus P P) (cmI (cmPlus P P)) = none) :
    ∃ a : Fin 8, cmPoint a = P := by
  rcases P with _ | ⟨x,y⟩
  · exact ⟨0,rfl⟩
  change y^2 = 4*x^3-4*x at hc
  by_cases hy : y = 0
  · subst y
    have h : x*(x-1)*(x+1) = 0 := by linear_combination -hc/4
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨2,by rw [h]; rfl⟩
      · exact ⟨5,by rw [sub_eq_zero.mp h]; rfl⟩
    · exact ⟨7,by rw [eq_neg_of_add_eq_zero_left h]; rfl⟩
  rcases nonvertical x y hc hy hk with rfl | rfl
  · have h : y^2 = (2-2*I)^2 := by rw [hc]; norm_num [Complex.ext_iff,pow_succ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
  · have h : y^2 = (2+2*I)^2 := by rw [hc]; norm_num [Complex.ext_iff,pow_succ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
    · exact ⟨4,rfl⟩
    · exact ⟨6,rfl⟩

private lemma killed (a : Fin 8) :
    cmPlus (cmPlus (cmPoint a) (cmPoint a)) (cmI (cmPlus (cmPoint a) (cmPoint a))) = none := by
  fin_cases a <;>
    norm_num [cmPoint,cmPlus,cmI,Complex.ext_iff,pow_succ,Complex.div_re,Complex.div_im,
      Complex.normSq_apply]

theorem cm_kernel (P : Option (ℂ × ℂ)) :
    (cmCurve P ∧ cmPlus (cmPlus P P) (cmI (cmPlus P P)) = none) ↔
      ∃! a : Fin 8, cmPoint a = P := by
  constructor
  · rintro ⟨hc,hk⟩
    obtain ⟨a,rfl⟩ := enumerate P hc hk
    exact ⟨a,rfl,fun _ h => cm_injective h⟩
  · rintro ⟨a,rfl,_⟩
    exact ⟨cm_on a,killed a⟩

end Paper20
