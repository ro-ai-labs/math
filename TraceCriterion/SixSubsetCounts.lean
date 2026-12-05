import TraceCriterion.QuarticCounts

/-! The exact number of zero-sum six-subsets with no opposite pair in an odd-order group. -/

namespace TraceCriterion.SixSubsetCounts

open Finset Polynomial SectionCounts QuarticCounts

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
local notation "R" => AddMonoidAlgebra ℤ G

private def fifth {A : Type*} [CommRing A] (P : ℕ → A) : A :=
  P 1^5 - 10*P 1^3*P 2 + 15*P 1*P 2^2 + 20*P 1^2*P 3 -
  20*P 2*P 3 - 30*P 1*P 4 + 24*P 5

private def sixth {A : Type*} [CommRing A] (P : ℕ → A) : A :=
  P 1^6 - 15*P 1^4*P 2 + 40*P 1^3*P 3 + 45*P 1^2*P 2^2 -
  90*P 1^2*P 4 - 120*P 1*P 2*P 3 + 144*P 1*P 5 - 15*P 2^3 +
  90*P 2*P 4 + 40*P 3^2 - 120*P 6

private theorem newton_six {X A : Type*} [CommRing A] (s : Finset X) (f : X → A) :
    120*(polyE s f).coeff 5 = fifth (powerP s f) ∧
    720*(polyE s f).coeff 6 = sixth (powerP s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyE, powerP, fifth, sixth, Polynomial.coeff_one]
  | @insert a s ha ih =>
    obtain ⟨h5,h6⟩ := ih
    have h4 := (newton_four s f).2.2.2
    have hp (k : ℕ) : powerP (insert a s) f k = f a ^ k + powerP s f k := by simp [powerP, ha]
    rw [polyE_succ ha f 4, polyE_succ ha f 5]
    unfold fifth at h5 ⊢
    unfold sixth at h6 ⊢
    simp only [hp]
    constructor
    · linear_combination h5 + 5*f a*h4
    · linear_combination h6 + 6*f a*h5

private theorem sixth_signed (T : G) :
    720 * ((configurations 6 T).card : ℤ) = (sixth (signPower G)).coeff T := by
  have he := (newton_six (reps G) signTerm).2
  change 720*(signedProduct G).coeff 6 = sixth (signPower G) at he
  rw [← signedProduct_coeff, ← he]
  exact (int_mul_coeff 720 _ _).symm

omit [Fintype G] [DecidableEq G] in
private theorem higher_power (x : G) :
    signTerm x ^ 5 = pointTerm (5 • x) + pointTerm (5 • -x) +
      5*(pointTerm (3 • x) + pointTerm (3 • -x)) + 10*signTerm x ∧
    signTerm x ^ 6 = pointTerm (6 • x) + pointTerm (6 • -x) +
      6*(pointTerm (4 • x) + pointTerm (4 • -x)) +
      15*(pointTerm (2 • x) + pointTerm (2 • -x)) + 20 := by
  have h : pointTerm x * pointTerm (-x) = 1 := by
    simp [pointTerm, AddMonoidAlgebra.one_def]
  have hw (a : G) (k : ℕ) : pointTerm (k • a) = pointTerm a ^ k := by simp [pointTerm]
  simp only [signTerm,hw]
  generalize pointTerm x = a at h ⊢
  generalize pointTerm (-x) = b at h ⊢
  constructor
  · linear_combination (5*(a^3+b^3) + 10*(a+b)*(a*b+1))*h
  · linear_combination (6*(a^4+b^4) + 15*(a^2+b^2)*(a*b+1) +
      20*((a*b)^2+a*b+1))*h

private theorem two_fiber (hodd : Odd (Fintype.card G)) : multipleFiber 2 (0:G) = {0} := by
  have hi : Function.Injective (fun x : G => 2 • x) :=
    (Nat.coprime_two_right.mpr (show Odd (Nat.card G) by simpa [Nat.card_eq_fintype_card] using hodd)).nsmul_right_bijective.injective
  ext x
  simp only [mem_multipleFiber,mem_singleton]
  simpa only [nsmul_zero] using hi.eq_iff (a := x) (b := 0)

private theorem paired (hodd : Odd (Fintype.card G)) (k : ℕ) :
    (∑ x ∈ reps G, (pointTerm (k • x)+pointTerm (k • -x))) = (multiples k : R)-1 := by
  rw [← paired_sum]
  change ∑ x ∈ univ \ multipleFiber 2 0, _ = _
  rw [sum_sdiff_eq_sub (subset_univ _), two_fiber hodd]
  simp [multiples, pointTerm, AddMonoidAlgebra.one_def]

omit [DecidableEq G] in
private theorem doubled (hodd : Odd (Fintype.card G)) (k : ℕ) :
    (multiples (k*2) : R) = multiples k := by
  have hb : Function.Bijective (fun x : G => 2 • x) :=
    (Nat.coprime_two_right.mpr (show Odd (Nat.card G) by simpa [Nat.card_eq_fintype_card] using hodd)).nsmul_right_bijective
  simpa only [multiples,Nat.mul_comm k 2,mul_nsmul,Equiv.ofBijective_apply] using
    (Equiv.ofBijective _ hb).sum_comp (fun x : G => pointTerm (k • x))

private theorem odd_powers (hodd : Odd (Fintype.card G)) :
    let h : R := Fintype.card G
    let P := signPower G
    let U : R := multiples 1
    let J : R := multiples 3
    P 1 = U-1 ∧ P 2 = U+h-2 ∧ P 3 = J+3*U-4 ∧ P 4 = 5*U+3*h-8 ∧
    P 5 = multiples 5+5*J+10*U-16 ∧ P 6 = J+21*U+10*h-32 := by
  dsimp only
  have d2 : (multiples 2 : R) = multiples 1 := doubled hodd 1
  have d4 : (multiples 4 : R) = multiples 1 := (doubled hodd 2).trans d2
  have d6 : (multiples 6 : R) = multiples 3 := doubled hodd 3
  have t : (torsionSum : R) = 1 := by simp [torsionSum, two_fiber hodd,pointTerm,AddMonoidAlgebra.one_def]
  obtain ⟨p1,p2,p3,p4⟩ := signPower_formulas (G := G)
  simp only [two_fiber hodd,card_singleton,Nat.cast_one,d2,d4,t] at p1 p2 p3 p4
  have hc : (2:R) * (reps G).card = Fintype.card G - 1 := by
    have he := congrArg (Int.castRingHom R) (two_card_reps (G := G))
    simpa [two_fiber hodd] using he
  refine ⟨p1, by rw [p2]; ring, by rw [p3]; ring, by rw [p4]; ring, ?_, ?_⟩
  · simp only [signPower,powerP,(higher_power _).1,sum_add_distrib,← mul_sum]
    have h1 := paired hodd 1
    simp only [one_smul] at h1
    change ∑ x ∈ reps G, signTerm x = (multiples 1 : R)-1 at h1
    rw [← sum_add_distrib,paired hodd 5,← sum_add_distrib, paired hodd 3,h1]
    ring
  · simp only [signPower,powerP,(higher_power _).2,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    rw [← sum_add_distrib,paired hodd 6,← sum_add_distrib,paired hodd 4,
      ← sum_add_distrib,paired hodd 2,d2,d4,d6]
    linear_combination 10*hc

omit [DecidableEq G] in
private theorem cube_square :
    (multiples 3 : R) * multiples 3 = ((Fintype.card G : ℕ) : R)*multiples 3 := by
  conv_lhs => rhs; unfold multiples
  rw [mul_sum]
  simp [multiples_translate,nsmul_eq_mul]

/-- For an odd-order finite abelian group, the exact signed six-subset count
depends only on its order and its numbers of 3- and 5-torsion points. -/
theorem six_count (hodd : Odd (Fintype.card G)) :
    let h : ℤ := Fintype.card G
    let t₃ : ℤ := (multipleFiber 3 (0:G)).card
    let t₅ : ℤ := (multipleFiber 5 (0:G)).card
    720*((configurations 6 (0:G)).card : ℤ) =
      h^5 - 36*h^4 + 490*h^3 - 3060*h^2 + 7989*h - 3960 +
      160*(h-9)*t₃ - 144*t₅ := by
  let h : ℤ := Fintype.card G
  let U : R := multiples 1
  let J : R := multiples 3
  let V : R := multiples 5
  have uu : U*U=(h:R)*U := U_mul_U 1
  have uj : U*J=(h:R)*U := U_mul_U 3
  have uv : U*V=(h:R)*U := U_mul_U 5
  have jj : J*J=(h:R)*J := cube_square
  have he : sixth (signPower G) =
      ((h^5-36*h^4+505*h^3-3465*h^2+11574*h-14355:ℤ):R)*U +
      ((160*(h-9):ℤ):R)*J - (144:R)*V -
      ((15*(h-11)*(h-9)*(h-7):ℤ):R) := by
    obtain ⟨p1,p2,p3,p4,p5,p6⟩ := odd_powers hodd
    rw [sixth,p1,p2,p3,p4,p5,p6]
    change (U-1)^6 - 15*(U-1)^4*(U+(h:R)-2) + 40*(U-1)^3*(J+3*U-4) +
      45*(U-1)^2*(U+(h:R)-2)^2 - 90*(U-1)^2*(5*U+3*(h:R)-8) -
      120*(U-1)*(U+(h:R)-2)*(J+3*U-4) + 144*(U-1)*(V+5*J+10*U-16) -
      15*(U+(h:R)-2)^3 + 90*(U+(h:R)-2)*(5*U+3*(h:R)-8) + 40*(J+3*U-4)^2 -
      120*(J+21*U+10*(h:R)-32) = _
    push_cast
    linear_combination
      (40*J*U+40*J*(h:R)-240*J+U^4+U^3*(h:R)-21*U^3+U^2*(h:R)^2-
       36*U^2*(h:R)+270*U^2+U*(h:R)^3-36*U*(h:R)^2+420*U*(h:R)-1845*U+
       (h:R)^4-36*(h:R)^3+465*(h:R)^2-2970*(h:R)+7200)*uu +
      (40*(h:R)^2-360*(h:R)+1440)*uj + 144*uv + 40*jj
  have hu : U.coeff 0 = 1 := by
    rw [show U = multiples 1 by rfl,multiples_coeff]
    have h1 : multipleFiber 1 (0:G) = {0} := by ext x; simp [multipleFiber]
    simp [h1]
  have hc (z : ℤ) : (z:R).coeff (0:G) = z := by
    rw [← mul_one (z:R),int_mul_coeff, AddMonoidAlgebra.one_def]
    simp
  rw [sixth_signed,he]
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,Finsupp.add_apply,Finsupp.sub_apply,int_mul_coeff,hu,mul_one,hc]
  rw [show (144:R) = ((144:ℤ):R) by norm_num,int_mul_coeff]
  change _ + _ * (multiples 3 : R).coeff 0 - _ * (multiples 5 : R).coeff 0 - _ = _
  rw [multiples_coeff,multiples_coeff]
  dsimp only [h]
  ring

/-- A uniform explicit error term for the degree-five leading contribution.
This estimate also holds for groups with arbitrarily large torsion rank. -/
theorem six_count_error (hodd : Odd (Fintype.card G)) :
    let h : ℤ := Fintype.card G
    |720*((configurations 6 (0:G)).card : ℤ) - h^5| ≤ 8640*h^4 := by
  let h : ℤ := Fintype.card G
  let a : ℤ := (multipleFiber 3 (0:G)).card
  let b : ℤ := (multipleFiber 5 (0:G)).card
  have ha : a ≤ h := by dsimp [a,h]; exact_mod_cast card_le_univ (multipleFiber 3 (0:G))
  have hb : b ≤ h := by dsimp [b,h]; exact_mod_cast card_le_univ (multipleFiber 5 (0:G))
  have h1 : 1 ≤ h := by dsimp [h]; exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have b0 : 0 ≤ b := by dsimp [b]; positivity
  have h0 : 0 ≤ h := by omega
  have h2 : h ≤ h^2 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have h3 : h^2 ≤ h^3 := by nlinarith [mul_le_mul_of_nonneg_left h2 h0]
  have h4 : h^3 ≤ h^4 := by nlinarith [mul_le_mul_of_nonneg_left h3 h0]
  have ha2 : h*a ≤ h^2 := by nlinarith [mul_le_mul_of_nonneg_left ha h0]
  have ha0 := mul_nonneg h0 a0
  rw [six_count hodd]
  change |h^5-36*h^4+490*h^3-3060*h^2+7989*h-3960+160*(h-9)*a-144*b-h^5| ≤ 8640*h^4
  apply abs_le.mpr
  constructor <;> linarith

end TraceCriterion.SixSubsetCounts
