import Paper3.FourthDivision

/-! The mixed fourth-division product. The quotient of the two sums
fixes the sign of the square root of −1. -/
namespace Paper3
noncomputable section

/-- Two distinct half-period abscissae suffice. The third abscissa
cancels on subtracting the two diagonal relations. -/
theorem fourth_algebra (p p' q q' r h x y t s d : ℂ) (hne : t ≠ s)
    (hu : (p+p')^2 = t-s) (hv : (p-p')^2 = t-d)
    (hl : (q+q')^2 = s-t) (hw : (q-q')^2 = s-d)
    (hr : 2*((p-p')+(q-q'))*r = (p+p')*(q+q'))
    (hh : 2*((p-p')-(q-q'))*h = -(p+p')*(q+q'))
    (hx : 4*p^2 = 2*x+t) (hy : 4*q^2 = 2*y+s) :
    let j := (q+q')/(p+p')
    j^2 = -1 ∧ 4*p*q = j*(x-y)+(r^2-h^2) ∧ r-h = j*(p-p') := by
  intro j
  let u := p+p'
  let v := p-p'
  let l := q+q'
  let w := q-q'
  have hu₂ : u^2 ≠ 0 := by rw [show u^2 = t-s from hu]; exact sub_ne_zero.mpr hne
  have hj : j*u = l := div_mul_cancel₀ _ (fun h => hu₂ (sq_eq_zero_iff.mpr h))
  have hj₂ : j^2 = -1 := by
    apply mul_right_cancel₀ hu₂
    rw [← mul_pow,hj,hl,hu]
    ring
  have he : (v+w)*(v-w) = u^2 := by linear_combination hv - hw - hu
  have hn : (v+w)*(v-w) ≠ 0 := he.symm ▸ hu₂
  have hr' : 2*r = j*(v-w) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
    linear_combination hr - u*hj - j*he
  have hh' : 2*h = -j*(v+w) := by
    apply mul_left_cancel₀ (right_ne_zero_of_mul hn)
    linear_combination hh + u*hj + j*he
  have hprod : r^2-h^2 = v*w := by
    linear_combination ((2*r+j*(v-w))*hr' - (2*h-j*(v+w))*hh')/4 - v*w*hj₂
  have hd : u*v-l*w = x-y-(t-s) := by
    linear_combination (hx - hy - hu - hv + hl + hw)/2
  refine ⟨hj₂,?_,by linear_combination (hr'-hh')/2⟩
  linear_combination -(u+v+j*w)*hj + w*u*hj₂ + j*hd + j*hu - hprod

end
end Paper3
