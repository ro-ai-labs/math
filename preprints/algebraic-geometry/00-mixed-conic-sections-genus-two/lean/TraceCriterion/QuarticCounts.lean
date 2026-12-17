import TraceCriterion.SectionCounts
import TraceCriterion.SectionAsymptotics

/-! The five scalar coefficients for the signed four-point count of §3. -/

namespace TraceCriterion.QuarticCounts

open Finset SectionCounts

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
local notation "R" => AddMonoidAlgebra ℤ G

noncomputable def indicator (k : ℕ) (T : G) : ℤ :=
  if T ∈ Set.range (fun x : G => k • x) then 1 else 0

theorem multiples_coeff (k : ℕ) (T : G) :
    (multiples k : R).coeff T = ((multipleFiber k T).card : ℤ) := by
  classical
  simp [multiples,multipleFiber,pointTerm,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    Finsupp.single_apply,Finset.sum_boole]

private theorem multiples_coeff_indicator (k : ℕ) (T : G) :
    (multiples k : R).coeff T = ((multipleFiber k (0:G)).card : ℤ)*indicator k T := by
  classical
  rw [multiples_coeff,card_multipleFiber]
  unfold indicator
  split_ifs <;> simp

private theorem multiples_one_coeff (T : G) : (multiples 1 : R).coeff T = 1 := by
  rw [multiples_coeff]
  have H : multipleFiber 1 T = {T} := by ext x; simp [multipleFiber]
  simp [H]

private theorem torsion_coeff (T : G) : (torsionSum : R).coeff T = if 2 • T = 0 then 1 else 0 := by
  classical
  simp [torsionSum,pointTerm,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    Finsupp.single_apply]

omit [Fintype G] [DecidableEq G] in
theorem int_mul_coeff (z : ℤ) (A : R) (T : G) : ((z : R)*A).coeff T = z*A.coeff T := by
  rw [← zsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul, Int.cast_id]

omit [Fintype G] [DecidableEq G] in
private theorem int_coeff_nonzero (z : ℤ) {T : G} (h : T ≠ 0) : (z : R).coeff T = 0 := by
  rw [← mul_one (z : R),int_mul_coeff,AddMonoidAlgebra.one_def]
  simp [h.symm]

omit [DecidableEq G] in
theorem multiples_translate (k : ℕ) (y : G) :
    (multiples k : R) * pointTerm (k • y) = multiples k := by
  rw [multiples,sum_mul]
  simp only [pointTerm,AddMonoidAlgebra.single_mul_single,one_mul,← nsmul_add]
  exact Equiv.sum_comp (Equiv.addRight y) (fun x : G => AddMonoidAlgebra.single (k • x) (1:ℤ))

omit [DecidableEq G] in
theorem U_mul_U (j : ℕ) :
    (multiples 1 : R)*multiples j = ((Fintype.card G : ℕ) : R)*multiples 1 := by
  conv_lhs => rhs; unfold multiples
  rw [mul_sum]
  have h (x : G) : (multiples 1 : R)*pointTerm (j • x) = multiples 1 := by
    simpa only [one_nsmul] using multiples_translate 1 (j • x)
  simp [h,nsmul_eq_mul]

private theorem U_mul_V : (multiples 1 : R)*torsionSum =
    (((multipleFiber 2 (0:G)).card : ℕ) : R)*multiples 1 := by
  rw [torsionSum,mul_sum]
  have h (x : G) : (multiples 1 : R)*pointTerm x = multiples 1 := by
    simpa only [one_nsmul] using multiples_translate 1 x
  simp [h,nsmul_eq_mul]

omit [DecidableEq G] in
private theorem U_two_sq : (multiples 2 : R)*multiples 2 = ((Fintype.card G : ℕ) : R)*multiples 2 := by
  conv_lhs => rhs; unfold multiples
  rw [mul_sum]
  simp [multiples_translate,nsmul_eq_mul]

private theorem torsion_translate {x : G} (hx : 2 • x = 0) :
    (torsionSum : R)*pointTerm x = torsionSum := by
  ext T
  simp [pointTerm, torsion_coeff, hx]

private theorem V_sq : (torsionSum : R)*torsionSum =
    (((multipleFiber 2 (0:G)).card : ℕ) : R)*torsionSum := by
  conv_lhs => rhs; unfold torsionSum
  rw [mul_sum]
  rw [sum_congr rfl fun x hx => torsion_translate (mem_multipleFiber.mp hx)]
  simp [nsmul_eq_mul]

private theorem V_U_two {T : G} (hT : 2 • T = 0) :
    ((torsionSum : R)*multiples 2).coeff T = ((multipleFiber 4 (0:G)).card : ℤ) := by
  rw [multiples,mul_sum,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  have h (x : G) : ((torsionSum : R)*pointTerm (2 • x)).coeff T = if 4 • x = 0 then 1 else 0 := by
    simp [pointTerm,torsion_coeff,hT, ← mul_nsmul]
  simp [h,multipleFiber]

private theorem V_U_three {T : G} (hT : 2 • T = 0) :
    ((torsionSum : R)*multiples 3).coeff T =
      ((multipleFiber 2 (0:G)).card : ℤ)*((multipleFiber 3 (0:G)).card : ℤ) := by
  rw [mul_comm,torsionSum,mul_sum,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  have h (x : G) (hx : x ∈ multipleFiber 2 (0:G)) :
      ((multiples 3 : R)*pointTerm x).coeff T = ((multipleFiber 3 (0:G)).card : ℤ) := by
    have hz : 2 • (T-x) = 0 := by rw [nsmul_sub,hT,mem_multipleFiber.mp hx, sub_self]
    have hr : T-x ∈ Set.range (fun w : G => 3 • w) :=
      ⟨T-x, by change 3 • (T-x) = T-x; rw [show 3=2+1 by decide,add_nsmul,hz,zero_add,one_nsmul]⟩
    simp only [pointTerm, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg,
      multiples_coeff_indicator, indicator, ite_eq_left hr, mul_one]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]


/-- All five scalar rows of the Newton four-point expression, evaluated at
each nonidentity two-torsion subtotal in any finite abelian group. -/
theorem quartic_coefficients {T : G} (hT : 2 • T = 0) (hn : T ≠ 0) :
    let h : ℤ := Fintype.card G
    let d : ℤ := (multipleFiber 2 (0:G)).card
    let u : ℤ := (multipleFiber 4 (0:G)).card
    let t : ℤ := (multipleFiber 3 (0:G)).card
    let p := signPower G
    (p 1 ^ 4).coeff T = h^3-4*h^2*d+6*h*d^2-3*d^3 ∧
    (p 1^2 * p 2).coeff T = (h-2*d)*(2*h-2*d)+d*(u+h-2*d) ∧
    (p 2^2).coeff T = d*(3*h-4*d)*indicator 2 T ∧
    (p 1 * p 3).coeff T = 4*h-3*d-d*t ∧
    (p 4).coeff T = u*indicator 4 T+4*d*indicator 2 T := by
  let h : ℤ := Fintype.card G
  let d : ℤ := (multipleFiber 2 (0:G)).card
  let U : R := multiples 1
  let V : R := torsionSum
  let W : R := multiples 2
  let J : R := multiples 3
  let P := signPower G
  have uu : U*U=(h:R)*U := U_mul_U 1
  have uw : U*W=(h:R)*U := U_mul_U 2
  have uj : U*J=(h:R)*U := U_mul_U 3
  have uv : U*V=(d:R)*U := U_mul_V
  have vv : V*V=(d:R)*V := V_sq
  have ww : W*W=(h:R)*W := U_two_sq
  have uT : U.coeff T=1 := multiples_one_coeff T
  have vT : V.coeff T=1 := by rw [show V = torsionSum by rfl,torsion_coeff,ite_eq_left hT]
  obtain ⟨p1,p2,p3,p4⟩ := signPower_formulas (G := G)
  change P 1 = U-V at p1
  change P 2 = W+((h:R)-2*d) at p2
  change P 3 = J+3*U-4*V at p3
  change P 4 = multiples 4+4*W+(3*(h:R)-8*(d:R)) at p4
  have p1sq : P 1 ^ 2 = ((h:R)-2*d)*U + (d:R)*V := by
    rw [p1]
    linear_combination uu - 2*uv + vv
  have h₁ : P 1^4 =
      (((h-2*d)^2*h+2*(h-2*d)*d^2:ℤ):R)*U+((d^3:ℤ):R)*V := by
    rw [show P 1^4 = (P 1^2)^2 by ring,p1sq]
    push_cast
    linear_combination ((h:R)-2*d)^2*uu + 2*((h:R)-2*(d:R))*(d:R)*uv + (d:R)^2*vv
  have h₂ : P 1^2*P 2 =
      (((h-2*d)*(2*h-2*d):ℤ):R)*U+(d:R)*(V*W)+(((h-2*d)*d:ℤ):R)*V := by
    rw [p1sq,p2]
    push_cast
    linear_combination ((h:R)-2*d)*uw
  have h₃ : P 2^2 = ((3*h-4*d:ℤ):R)*W+(((h-2*d)^2:ℤ):R) := by
    rw [p2]
    push_cast
    linear_combination ww
  have h₄ : P 1*P 3 = ((4*h-7*d:ℤ):R)*U+((4*d:ℤ):R)*V-V*J := by
    rw [p1,p3]
    push_cast
    linear_combination uj + 3*uu - 7*uv + 4*vv
  have h₅ : P 4 = multiples 4 + ((4:ℤ):R)*W+((3*h-8*d:ℤ):R) := by push_cast; exact p4
  have wT : W.coeff T=d*indicator 2 T := multiples_coeff_indicator 2 T
  have vWT : (V*W).coeff T = _ := V_U_two hT
  have vJT : (V*J).coeff T = _ := V_U_three hT
  dsimp only
  change signPower G 4 = _ at h₅
  rw [h₁,h₂,h₃,h₄,h₅]
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,Finsupp.add_apply,Finsupp.sub_apply,
    int_mul_coeff,int_coeff_nonzero _ hn,uT,vT,wT,vWT,vJT,multiples_coeff_indicator]
  dsimp only [h,d]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩


/-- The scalar polynomial used by the asymptotic estimate equals the
cardinality of the actual signed four-point fiber, without any bound on
the order of the finite abelian group. -/
theorem four_count_scalar {T : G} (hT : 2 • T = 0) (hn : T ≠ 0) :
    ((configurations 4 T).card : ℝ) =
    SectionAsymptotics.four (Fintype.card G) (multipleFiber 2 (0:G)).card
      (multipleFiber 4 (0:G)).card (multipleFiber 3 (0:G)).card (indicator 2 T) (indicator 4 T) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := quartic_coefficients hT hn
  have H := four_count_newton T
  rw [mul_assoc 6,mul_assoc 8] at H
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,Finsupp.add_apply,Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_ofNat_mul,h₁,h₂,h₃,h₄,h₅] at H
  unfold SectionAsymptotics.four
  apply (eq_div_iff (by norm_num : (24:ℝ) ≠ 0)).mpr
  rw [mul_comm]
  have H' := congrArg (fun z : ℤ => (z : ℝ)) H
  push_cast at H'
  linear_combination H'

end TraceCriterion.QuarticCounts
