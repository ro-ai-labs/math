import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! The radical number fields occurring in the two-scale density calculation. -/

namespace TraceCriterion.DensityFields

open Polynomial
open scoped QuadraticAlgebra

/-- The Eisenstein field in the basis `1, ζ₃`. -/
abbrev E := QuadraticAlgebra ℚ (-1) (-1)

instance : Fact (∀ r : ℚ, r^2 ≠ -1 + -1*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg (2*r+1)]⟩

private theorem zeta_primitive : IsPrimitiveRoot (QuadraticAlgebra.omega : E) 3 := by
  apply isPrimitiveRoot_of_mem_nthRootsFinset Nat.prime_three
  · apply (Polynomial.mem_nthRootsFinset (by decide : 0 < 3) _).2
    ext <;> norm_num [pow_succ,QuadraticAlgebra.omega]
  · intro h
    have := congrArg QuadraticAlgebra.im h
    norm_num [QuadraticAlgebra.omega] at this

private theorem primitive_three : (primitiveRoots 3 E).Nonempty :=
  ⟨_,(mem_primitiveRoots (by decide : 0<3)).2 zeta_primitive⟩

private theorem val_unit (p n : ℕ) (h : ¬ p ∣ n) : padicValRat p n = 0 := by
  rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd h, Nat.cast_zero]

private theorem val_five (n : ℕ) (hn : ¬5 ∣ n) (hn0 : n ≠ 0) :
    padicValRat 5 (5/(n:ℚ)) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [padicValRat.div (by norm_num) (by exact_mod_cast hn0),val_unit _ _ hn,
    show padicValRat 5 (5:ℚ) = 1 from padicValRat.self (by decide : 1<5)]
  norm_num

private theorem five_fourths_irred : Irreducible (X^3-C (algebraMap ℚ E (5/4))) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_three
  intro b he
  have h := congrArg (Algebra.norm ℚ) he
  rw [map_pow,Algebra.norm_algebraMap,QuadraticAlgebra.finrank_eq_two] at h
  have hv := congrArg (padicValRat 5) h
  rw [padicValRat.pow,padicValRat.pow,show padicValRat 5 (5/4:ℚ)=1 from
    val_five 4 (by decide) (by decide)] at hv
  norm_num at hv
  omega

/-- Adjoining the cube roots of `5/4` to the Eisenstein field. -/
noncomputable abbrev K₀ := (X^3-C (algebraMap ℚ E (5/4))).SplittingField

theorem cubic_degree : Module.finrank E K₀ = 3 :=
  finrank_of_isSplittingField_X_pow_sub_C primitive_three five_fourths_irred _

theorem degree_six : Module.finrank ℚ K₀ = 6 := by
  rw [← Module.finrank_mul_finrank ℚ E K₀,QuadraticAlgebra.finrank_eq_two,cubic_degree]

private theorem neg_five_nonsquare_E (z : E) : z^2 ≠ algebraMap ℚ E (-5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hz
  have hr := congrArg QuadraticAlgebra.re hz
  have hi := congrArg QuadraticAlgebra.im hz
  simp [sq] at hr hi
  have hi' : z.im*(2*z.re-z.im)=0 := by linear_combination hi
  rcases mul_eq_zero.mp hi' with hi'|hi'
  · rw [hi'] at hr
    nlinarith [sq_nonneg z.re]
  · have H : z.re^2 = (5/3:ℚ) := by nlinarith [hr,show z.im=2*z.re by linarith]
    have hv := congrArg (padicValRat 5) H
    rw [padicValRat.pow,show padicValRat 5 (5/3:ℚ)=1 from val_five 3 (by decide) (by decide)] at hv
    norm_num at hv
    omega

private theorem neg_five_irred : Irreducible (X^2-C (algebraMap E K₀ (algebraMap ℚ E (-5)))) := by
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
  intro b he
  have h := congrArg (Algebra.norm E) he
  rw [map_pow,Algebra.norm_algebraMap,cubic_degree] at h
  let a := algebraMap ℚ E (-5)
  have ha : a ≠ 0 := (_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num)
  apply neg_five_nonsquare_E (Algebra.norm E b / a)
  change _ = a
  change Algebra.norm E b ^ 2 = a ^ 3 at h
  field_simp
  linear_combination h

/-- Adjoining the roots of `X²+5` to `K₀`. -/
noncomputable abbrev K := (X^2-C (algebraMap E K₀ (algebraMap ℚ E (-5)))).SplittingField

theorem quadratic_degree : Module.finrank K₀ K = 2 := by
  apply finrank_of_isSplittingField_X_pow_sub_C _ neg_five_irred
  exact ⟨-1,(mem_primitiveRoots (by decide : 0<2)).2 (IsPrimitiveRoot.neg_one 0 (by decide))⟩

theorem degree_twelve : Module.finrank ℚ K = 12 := by
  rw [← Module.finrank_mul_finrank ℚ K₀ K,degree_six,quadratic_degree]

/-- A cube root of an element of the base in a cyclic cubic Kummer extension
is a base multiple of a power of its chosen cubic generator. -/
private theorem kummer_cube {B L : Type*} [Field B] [Field L] [Algebra B L]
    {a b ζ : B} (hζ : IsPrimitiveRoot ζ 3) (ha : Irreducible (X^3-C a))
    [IsSplittingField B L (X^3-C a)] {x y : L} (hx : x^3 = algebraMap B L a)
    (hy : y^3 = algebraMap B L b) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ i < 3, ∃ c : B, c^3 = b/a^i := by
  let e := autEquivZmod ha L hζ
  let σ := e.symm (Multiplicative.ofAdd (1:ZMod 3))
  let w := algebraMap B L ζ
  have hw : w ≠ 0 := (_root_.map_ne_zero _).2 (hζ.ne_zero (by decide))
  have hs : σ x = w*x := by
    simpa [σ,e,w,Algebra.smul_def] using autEquivZmod_symm_apply_natCast ha L hx hζ 1
  have hr : (σ y / y)^3 = 1 := by rw [div_pow,← map_pow,hy,AlgEquiv.commutes,div_self (hy ▸ pow_ne_zero 3 hy0)]
  obtain ⟨i,hi,he⟩ := (hζ.map_of_injective (algebraMap B L).injective).eq_pow_of_pow_eq_one hr
  have hsy : σ y = w^i*y := ((eq_div_iff hy0).mp he).symm
  let q := y/x^i
  have hq : σ q = q := by
    dsimp only [q]
    rw [map_div₀,map_pow,hsy,hs,mul_pow]
    field_simp
  have hfix (j : ℕ) : (σ^j) q = q := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ,AlgEquiv.mul_apply,hq,ih]
  have hg : IsGalois B L := isGalois_of_isSplittingField_X_pow_sub_C
    ⟨ζ,(mem_primitiveRoots (by decide : 0<3)).2 hζ⟩ ha L
  have hf := Polynomial.IsSplittingField.finiteDimensional L (X^3-C a)
  obtain ⟨c,hc⟩ : q ∈ Set.range (algebraMap B L) := by
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro τ
    let j := (e τ).toAdd.val
    have hu : σ^j = τ := by
      apply e.injective
      rw [map_pow,show e σ = Multiplicative.ofAdd (1:ZMod 3) from e.apply_symm_apply _,
        ← ofAdd_nsmul,nsmul_one]
      exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val _)
    rw [← hu]
    exact hfix j
  refine ⟨i,hi,c,(algebraMap B L).injective ?_⟩
  rw [map_pow,hc,map_div₀,map_pow]
  change (y/x^i)^3 = _
  rw [div_pow,←pow_mul,Nat.mul_comm i 3,pow_mul,hx,hy]

private theorem seven_irred : Irreducible (X^3-C (algebraMap E K₀ (algebraMap ℚ E 7))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let a := algebraMap ℚ E (5/4)
  let x := rootOfSplitsXPowSubC (by decide : 0<3) a K₀
  have hx : x^3 = algebraMap E K₀ a := rootOfSplitsXPowSubC_pow a K₀
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_three
  intro y hy
  have hx0 : x ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 3 ≠ 0)] at hx
    apply (_root_.map_ne_zero (algebraMap E K₀)).2 ((_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num : (5/4:ℚ)≠0)) hx.symm
  have hy0 : y ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 3 ≠ 0)] at hy
    exact (_root_.map_ne_zero (algebraMap E K₀)).2 ((_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num : (7:ℚ)≠0)) hy.symm
  obtain ⟨i,_,c,hc⟩ := kummer_cube zeta_primitive five_fourths_irred hx hy hx0 hy0
  change c^3 = algebraMap ℚ E 7 / (algebraMap ℚ E (5/4))^i at hc
  rw [← map_pow,← map_div₀] at hc
  have h := congrArg (Algebra.norm ℚ) hc
  rw [map_pow,Algebra.norm_algebraMap,QuadraticAlgebra.finrank_eq_two] at h
  have hv := congrArg (padicValRat 7) h
  rw [padicValRat.pow,padicValRat.pow,padicValRat.div (by norm_num) (by positivity),
    show padicValRat 7 (7:ℚ) = 1 from padicValRat.self (by decide : 1<7),
    padicValRat.pow,padicValRat.div (by norm_num) (by norm_num),
    show padicValRat 7 (5:ℚ)=0 from val_unit 7 5 (by decide),
    show padicValRat 7 (4:ℚ)=0 from val_unit 7 4 (by decide)] at hv
  norm_num at hv
  omega

/-- Adjoining the cube roots of seven to the first field. -/
noncomputable abbrev K₇ := (X^3-C (algebraMap E K₀ (algebraMap ℚ E 7))).SplittingField

theorem degree_eighteen : Module.finrank ℚ K₇ = 18 := by
  have hz : (primitiveRoots 3 K₀).Nonempty :=
    ⟨_,(mem_primitiveRoots (by decide : 0<3)).2 (zeta_primitive.map_of_injective (algebraMap E K₀).injective)⟩
  rw [← Module.finrank_mul_finrank ℚ K₀ K₇,degree_six,
    finrank_of_isSplittingField_X_pow_sub_C hz seven_irred]

private theorem seven_irred_K : Irreducible
    (X^3-C (algebraMap K₀ K (algebraMap E K₀ (algebraMap ℚ E 7)))) := by
  let b := algebraMap E K₀ (algebraMap ℚ E 7)
  have hb : b ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 (by norm_num : (7:ℚ) ≠ 0))
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_three
  intro z hz
  have h := congrArg (Algebra.norm K₀) hz
  rw [map_pow,Algebra.norm_algebraMap,quadratic_degree] at h
  change Algebra.norm K₀ z ^ 3 = b^2 at h
  have hn : Algebra.norm K₀ z ≠ 0 := fun h0 => (pow_ne_zero 2 hb) (by simpa [h0] using h.symm)
  apply (pow_ne_of_irreducible_X_pow_sub_C seven_irred dvd_rfl (by decide : 3 ≠ 1)) (b / Algebra.norm K₀ z)
  change _ = b
  rw [div_pow,h]
  field_simp

/-- Adjoining the cube roots of seven to the field containing `√−5`. -/
noncomputable abbrev K₇' :=
  (X^3-C (algebraMap K₀ K (algebraMap E K₀ (algebraMap ℚ E 7)))).SplittingField

theorem degree_thirty_six : Module.finrank ℚ K₇' = 36 := by
  have hp := zeta_primitive.map_of_injective (algebraMap E K₀).injective
  have hz : (primitiveRoots 3 K).Nonempty := ⟨_,(mem_primitiveRoots (by decide : 0<3)).2
    (hp.map_of_injective (algebraMap K₀ K).injective)⟩
  rw [← Module.finrank_mul_finrank ℚ K K₇',degree_twelve,
    finrank_of_isSplittingField_X_pow_sub_C hz seven_irred_K]

/-- The three rational polynomials defining the density fields. -/
noncomputable abbrev cubic : ℚ[X] := X^3-C (5/4)
noncomputable abbrev quadratic : ℚ[X] := X^2-C (-5)
noncomputable abbrev seven : ℚ[X] := X^3-C 7

/-- All roots of the rational cubic generate the entire first tower. Their
ratios contain `ζ₃`, so it is unnecessary to separately adjoin `ζ₃`. -/
theorem cubic_splitting : IsSplittingField ℚ K₀ cubic := by
  let a := algebraMap ℚ E (5/4)
  let x := rootOfSplitsXPowSubC (by decide : 0<3) a K₀
  let w := algebraMap E K₀ (QuadraticAlgebra.omega : E)
  have hx : x^3 = algebraMap E K₀ a := rootOfSplitsXPowSubC_pow a K₀
  have hw : w^3=1 := (zeta_primitive.map_of_injective (algebraMap E K₀).injective).pow_eq_one
  have hx0 : x ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 3 ≠ 0)] at hx
    exact (_root_.map_ne_zero (algebraMap E K₀)).2
      ((_root_.map_ne_zero (algebraMap ℚ E)).2 (by norm_num : (5/4:ℚ)≠0)) hx.symm
  have hx' : x^3 = algebraMap ℚ K₀ (5/4) := hx.trans (IsScalarTower.algebraMap_apply ℚ E K₀ _).symm
  constructor
  · rw [cubic,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      (zeta_primitive.map_of_injective (algebraMap E K₀).injective) hx'
  · let S := IntermediateField.adjoin ℚ (cubic.rootSet K₀)
    have hmem {z : K₀} (hz : z^3 = algebraMap ℚ K₀ (5/4)) : z ∈ S := by
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by decide : 0<3) _)]
      simpa only [cubic,map_sub,aeval_X_pow,aeval_C,sub_eq_zero] using hz
    have Hx := hmem hx'
    have Hwx := hmem (z:=w*x) (by rw [mul_pow,hw,one_mul,hx'])
    have Hw : w ∈ S := by simpa [hx0] using S.div_mem Hwx Hx
    have HE (y : E) : algebraMap E K₀ y ∈ S := by
      rw [← QuadraticAlgebra.re_smul_add_im_smul y]
      simp only [Algebra.smul_def,mul_one,map_add,map_mul,
        ← IsScalarTower.algebraMap_apply ℚ E K₀]
      exact S.add_mem (S.algebraMap_mem _) (S.mul_mem (S.algebraMap_mem _) Hw)
    let T : IntermediateField E K₀ := S.toSubfield.toIntermediateField HE
    have hT : T = ⊤ := by
      rw [eq_top_iff,← IntermediateField.adjoin_root_eq_top_of_isSplittingField primitive_three five_fourths_irred hx,
        IntermediateField.adjoin_le_iff,Set.singleton_subset_iff]
      exact Hx
    have hS : S = ⊤ := by
      apply top_unique
      intro u _
      change u ∈ T
      rw [hT]
      trivial
    have : FiniteDimensional ℚ K₀ := Module.Finite.trans E K₀
    rw [← IntermediateField.adjoin_toSubalgebra]
    change S.toSubalgebra = ⊤
    rw [hS]
    rfl

private theorem product_splitting {B L : Type*} [Field B] [Field L] [Algebra ℚ B] [Algebra ℚ L]
    [Algebra B L] [IsScalarTower ℚ B L] (f : ℚ[X]) [IsSplittingField ℚ B f] (hf : f ≠ 0)
    (n : ℕ) (hn : 0<n) (b : ℚ) [IsSplittingField B L (X^n-C (algebraMap ℚ B b))] :
    IsSplittingField ℚ L (f*(X^n-C b)) := by
  have : IsSplittingField B L ((X^n-C b).map (algebraMap ℚ B)) := by
    simp only [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_C]
    infer_instance
  exact IsSplittingField.mul (K:=B) L f _ hf (X_pow_sub_C_ne_zero hn b)

theorem rational_splitting_degrees :
    Module.finrank ℚ cubic.SplittingField = 6 ∧
    Module.finrank ℚ (cubic*quadratic).SplittingField = 12 ∧
    Module.finrank ℚ (cubic*seven).SplittingField = 18 ∧
    Module.finrank ℚ ((cubic*quadratic)*seven).SplittingField = 36 := by
  have : IsSplittingField ℚ K₀ cubic := cubic_splitting
  have eqn (b : ℚ) : algebraMap ℚ K₀ b = algebraMap E K₀ (algebraMap ℚ E b) :=
    IsScalarTower.algebraMap_apply ℚ E K₀ b
  have : IsSplittingField K₀ K (X^2-C (algebraMap ℚ K₀ (-5))) := by rw [eqn]; infer_instance
  have : IsSplittingField K₀ K₇ (X^3-C (algebraMap ℚ K₀ 7)) := by rw [eqn]; infer_instance
  have : IsSplittingField K K₇' (X^3-C (algebraMap ℚ K 7)) := by
    rw [IsScalarTower.algebraMap_apply ℚ K₀ K,eqn]; infer_instance
  have hc : cubic ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
  have hq : quadratic ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
  have : IsSplittingField ℚ K (cubic*quadratic) := product_splitting (B:=K₀) cubic hc 2 (by decide) (-5)
  have : IsSplittingField ℚ K₇ (cubic*seven) := product_splitting (B:=K₀) cubic hc 3 (by decide) 7
  have : IsSplittingField ℚ K₇' ((cubic*quadratic)*seven) :=
    product_splitting (B:=K) (cubic*quadratic) (mul_ne_zero hc hq) 3 (by decide) 7
  constructor
  · exact (IsSplittingField.algEquiv K₀ cubic).toLinearEquiv.finrank_eq.symm.trans degree_six
  refine ⟨?_,?_,?_⟩
  · exact (IsSplittingField.algEquiv K (cubic*quadratic)).toLinearEquiv.finrank_eq.symm.trans degree_twelve
  · exact (IsSplittingField.algEquiv K₇ (cubic*seven)).toLinearEquiv.finrank_eq.symm.trans degree_eighteen
  · exact (IsSplittingField.algEquiv K₇' ((cubic*quadratic)*seven)).toLinearEquiv.finrank_eq.symm.trans
      degree_thirty_six

end TraceCriterion.DensityFields
