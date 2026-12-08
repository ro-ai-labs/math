import TraceCriterion.OrdinaryTraceMultiplicity

namespace TraceCriterion.NonsquareMarkedQuotient
variable {K : Type*} [Field K]

/-- The normalized two-torsion branch coordinates are all anti-invariant
exactly when the Cardano parameter can be chosen anti-invariant. -/
theorem antiBranch_iff (σ : K →+* K) {w : K} (hw : w^2+w+1=0) (h3 : (3:K)≠0) (hwσ : σ w = w) (a : K) :
    (∃ x y z : K, x+y+z=0 ∧ x*y+y*z+z*x = -3 ∧ x*y*z = -a ∧
      σ x = -x ∧ σ y = -y ∧ σ z = -z) ↔ ∃ r : K, r≠0 ∧ σ r = -r ∧ a=r^3+(r⁻¹)^3 := by
  let v := -1-w
  have wv : w*v=1 := by dsimp [v]; linear_combination -hw
  have den : (v-w)^2 = -3 := by dsimp [v]; linear_combination 4*hw
  have hn : v-w≠0 := by intro h; rw [h] at den; exact h3 (by simpa using den.symm)
  have hvσ : σ v = v := by simp [v, hwσ]
  constructor
  · rintro ⟨x,y,z,hs,hp,hq,hxσ,hyσ,_⟩
    have mag : x^2+x*y+y^2=3 := by linear_combination (x+y)*hs-hp
    have hx : x^3-3*x+a=0 := by linear_combination x^2*hs-x*hp+hq
    let r := (y-v*x)/(v-w)
    let s := (w*x-y)/(v-w)
    have rs : r*s=1 := by
      dsimp [r,s]
      rw [div_mul_div_comm,←sq,div_eq_one_iff_eq (pow_ne_zero 2 hn),den]
      dsimp [v]
      linear_combination x^2*hw-mag
    have plus : r+s = -x := by
      dsimp [r,s]
      rw [←add_div,div_eq_iff hn]
      ring
    have r0 : r≠0 := by intro h; simp [h] at rs
    have sinv : s=r⁻¹ := by apply mul_left_cancel₀ r0; rw [rs,mul_inv_cancel₀ r0]
    have hrσ : σ r = -r := by
      simp only [r,map_div₀,map_sub,map_mul,hvσ,hwσ,hxσ,hyσ]
      ring
    refine ⟨r,r0,hrσ,?_⟩
    rw [←sinv,show r^3+s^3=(r+s)^3-3*(r*s)*(r+s) by ring,plus,rs]
    linear_combination hx
  · rintro ⟨r,hr,hrσ,rfl⟩
    refine ⟨-(r+r⁻¹),-(w*r+v*r⁻¹),-(v*r+w*r⁻¹),?_,?_,?_,?_,?_,?_⟩ <;> try dsimp [v]
    · ring
    · field_simp
      linear_combination (-r^4+2*r^2-1)*hw
    · field_simp
      linear_combination (r^6-r^4-r^2+1)*hw
    all_goals simp [hwσ,hrσ] <;> ring

/-- Translation and scaling of the Vélu quotient cubic at the marked flex.
Here D=A-2, so the conjugate parameter has D'=-D-4. -/
theorem velu_target (D X : K) :
    let T := -3*X-12
    T^3+9*T^2+54*D*T+432*D-27*D^2 =
      -27*(X^3+(3*X+D+4)^2) := by dsimp; ring

end TraceCriterion.NonsquareMarkedQuotient

#print axioms TraceCriterion.NonsquareMarkedQuotient.antiBranch_iff
#print axioms TraceCriterion.NonsquareMarkedQuotient.velu_target
