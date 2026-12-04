import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.LinearCombination

open Polynomial
open scoped BigOperators Polynomial.Bivariate nonZeroDivisors

namespace TraceCriterion.Results

open WeierstrassCurve.Affine

variable {K : Type*} [Field K]

/-- The regular affine function represented by `a(X) + b(X)Y`. -/
noncomputable def affinePolynomialFunction (W : WeierstrassCurve.Affine K)
    (a b : K[X]) : W.CoordinateRing :=
  a • (1 : W.CoordinateRing) + b • CoordinateRing.mk W Y

theorem affine_norm_ne_zero_iff (W : WeierstrassCurve.Affine K) {F : W.CoordinateRing} :
    Algebra.norm K[X] F ≠ 0 ↔ F ≠ 0 := by
  let : Module.Finite K[X] W.CoordinateRing := Module.Finite.of_basis (CoordinateRing.basis W)
  exact Algebra.norm_ne_zero_iff

private theorem affinePolynomialFunction_mem_XYIdeal (W : WeierstrassCurve.Affine K)
    (a b : K[X]) (x y : K) (hinc : a.eval x + b.eval x * y = 0) :
    affinePolynomialFunction W a b ∈ CoordinateRing.XYIdeal W x (Polynomial.C y) := by
  have hroot : (a + b * Polynomial.C y).IsRoot x := by
    simpa only [Polynomial.IsRoot.def, eval_add, eval_mul, eval_C] using hinc
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hq' := congrArg (CoordinateRing.mk W ∘ Polynomial.C) hq
  simp only [Function.comp_apply, map_add, map_mul, map_sub] at hq'
  have hF : affinePolynomialFunction W a b =
      CoordinateRing.mk W (Polynomial.C q) * CoordinateRing.XClass W x +
        CoordinateRing.mk W (Polynomial.C b) * CoordinateRing.YClass W (Polynomial.C y) := by
    simp only [affinePolynomialFunction, CoordinateRing.smul, mul_one,
      CoordinateRing.XClass, CoordinateRing.YClass, map_sub]
    linear_combination hq'
  rw [hF]
  apply Ideal.add_mem
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private theorem affine_incidence_of_mem_XYIdeal (W : WeierstrassCurve.Affine K)
    (a b : K[X]) (x y : K) (hpt : W.Equation x y)
    (hmem : affinePolynomialFunction W a b ∈ CoordinateRing.XYIdeal W x (Polynomial.C y)) :
    a.eval x + b.eval x * y = 0 := by
  let e : W.CoordinateRing →+* K := AdjoinRoot.evalEval hpt
  have he (f : K[X][Y]) : e (CoordinateRing.mk W f) = f.evalEval x y :=
    AdjoinRoot.evalEval_mk hpt f
  have hker : CoordinateRing.XYIdeal W x (Polynomial.C y) ≤ RingHom.ker e := by
    rw [CoordinateRing.XYIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor <;> rw [SetLike.mem_coe, RingHom.mem_ker]
    · rw [CoordinateRing.XClass, he, evalEval_C, eval_sub, eval_X, eval_C, sub_self]
    · rw [CoordinateRing.YClass, he, evalEval_sub, evalEval_X, evalEval_C, eval_C, sub_self]
  have h := RingHom.mem_ker.mp (hker hmem)
  simpa only [affinePolynomialFunction, CoordinateRing.smul, mul_one, map_add, map_mul,
    he, evalEval_C, evalEval_X] using h

private theorem affine_point_ideals_isCoprime (W : WeierstrassCurve.Affine K)
    {x₁ x₂ y₁ y₂ : K} (hx : x₁ ≠ x₂) :
    IsCoprime (CoordinateRing.XYIdeal W x₁ (Polynomial.C y₁))
      (CoordinateRing.XYIdeal W x₂ (Polynomial.C y₂)) := by
  let c := algebraMap K W.CoordinateRing (x₂ - x₁)⁻¹
  have hsub : CoordinateRing.XClass W x₁ - CoordinateRing.XClass W x₂ =
      algebraMap K W.CoordinateRing (x₂ - x₁) := by
    change CoordinateRing.mk W (Polynomial.C (X - Polynomial.C x₁)) -
      CoordinateRing.mk W (Polynomial.C (X - Polynomial.C x₂)) =
        CoordinateRing.mk W (Polynomial.C (Polynomial.C (x₂ - x₁)))
    rw [← map_sub, ← map_sub]
    congr 2
    rw [map_sub]
    ring
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨c * CoordinateRing.XClass W x₁, ?_, -(c * CoordinateRing.XClass W x₂), ?_, ?_⟩
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · exact (CoordinateRing.XYIdeal W x₂ (Polynomial.C y₂)).neg_mem
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  · rw [← sub_eq_add_neg, ← mul_sub, hsub]
    dsimp only [c]
    rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hx.symm), map_one]

private theorem affine_point_ideals_prod (W : WeierstrassCurve.Affine K)
    {ι : Type*} [Fintype ι] (x y : ι → K) (hx : Function.Injective x) :
    (∏ i, CoordinateRing.XYIdeal W (x i) (Polynomial.C (y i))) =
      ⨅ i, CoordinateRing.XYIdeal W (x i) (Polynomial.C (y i)) := by
  classical
  simpa only [Finset.mem_univ, iInf_pos] using
    (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
      (J := fun i => CoordinateRing.XYIdeal W (x i) (Polynomial.C (y i)))
      (fun _ _ _ _ hij => affine_point_ideals_isCoprime W (hx.ne hij)))

private noncomputable def affine_point_ideals_crt (W : WeierstrassCurve.Affine K)
    {ι : Type*} [Fintype ι] (x y : ι → K) (hx : Function.Injective x)
    (hpts : ∀ i, W.Nonsingular (x i) (y i)) :
    (W.CoordinateRing ⧸ (⨅ i, CoordinateRing.XYIdeal W (x i) (Polynomial.C (y i)))) ≃ₐ[K]
      (ι → K) := by
  classical
  let I (i : ι) := CoordinateRing.XYIdeal W (x i) (Polynomial.C (y i))
  have hcop : Pairwise (Function.onFun IsCoprime I) :=
    fun _ _ hij => affine_point_ideals_isCoprime W (hx.ne hij)
  have hq (i : ι) : (W.polynomial.eval (Polynomial.C (y i))).eval (x i) = 0 := (hpts i).1
  let crt : (W.CoordinateRing ⧸ (⨅ i, I i)) ≃ₐ[K] (∀ i, W.CoordinateRing ⧸ I i) :=
    { __ := Ideal.quotientInfRingEquivPiQuotient I hcop
      commutes' := fun _ => rfl }
  exact crt.trans (AlgEquiv.piCongrRight fun i => CoordinateRing.quotientXYIdealEquiv (hq i))

/-- Distinct affine incidences account for the entire principal ideal once
their number matches the degree of the coordinate-ring norm. -/
theorem affine_incidence_ideal_factorization (W : WeierstrassCurve.Affine K)
    (a b : K[X]) {ι : Type*} [Fintype ι] (x y : ι → K) (hx : Function.Injective x)
    (hpts : ∀ i, W.Nonsingular (x i) (y i))
    (hinc : ∀ i, a.eval (x i) + b.eval (x i) * y i = 0)
    (hnormNe : Algebra.norm K[X] (affinePolynomialFunction W a b) ≠ 0)
    (hdeg : (Algebra.norm K[X] (affinePolynomialFunction W a b)).natDegree = Fintype.card ι) :
    Ideal.span {affinePolynomialFunction W a b} =
      ∏ i, CoordinateRing.XYIdeal W (x i) (Polynomial.C (y i)) := by
  classical
  let I (i : ι) := CoordinateRing.XYIdeal W (x i) (Polynomial.C (y i))
  let F := affinePolynomialFunction W a b
  let J : Ideal W.CoordinateRing := Ideal.span {F}
  let L : Ideal W.CoordinateRing := ⨅ i, I i
  have hJL : J ≤ L := by
    apply le_iInf
    intro i
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      (affinePolynomialFunction_mem_XYIdeal W a b (x i) (y i) (hinc i))
  have hF : F ≠ 0 := (affine_norm_ne_zero_iff W).mp hnormNe
  have hJ : J ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hF
  let e : (W.CoordinateRing ⧸ L) ≃ₐ[K] (ι → K) := affine_point_ideals_crt W x y hx hpts
  let q : (W.CoordinateRing ⧸ J) →ₐ[K] (W.CoordinateRing ⧸ L) :=
    { __ := Ideal.Quotient.factor hJL
      commutes' := fun _ => rfl }
  let φ : (W.CoordinateRing ⧸ J) →ₗ[K] (ι → K) :=
    e.toLinearEquiv.toLinearMap.comp q.toLinearMap
  have hφsurj : Function.Surjective φ :=
    e.surjective.comp (Ideal.Quotient.factor_surjective hJL)
  let smith := (Ideal.quotientEquivDirectSum K (CoordinateRing.basis W) hJ).trans
    (DirectSum.linearEquivFunOnFintype K _ _)
  have : ∀ i : Fin 2, Module.Finite K
      (K[X] ⧸ Ideal.span ({J.smithCoeffs (CoordinateRing.basis W) hJ i} : Set K[X])) :=
    fun i => (AdjoinRoot.powerBasis (J.smithCoeffs_ne_zero (CoordinateRing.basis W) hJ i)).finite
  have : FiniteDimensional K (W.CoordinateRing ⧸ J) :=
    Module.Finite.of_injective smith.toLinearMap smith.injective
  have hrank : Module.finrank K (W.CoordinateRing ⧸ J) = Module.finrank K (ι → K) :=
    (finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hF).trans
      (hdeg.trans (Module.finrank_pi K).symm)
  have hφinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hφsurj
  have hLJ : L ≤ J := by
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hφinj
    rw [map_zero]
    change e (Ideal.Quotient.factor hJL (Ideal.Quotient.mk J z)) = 0
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  exact (le_antisymm hJL hLJ).trans (affine_point_ideals_prod W x y hx).symm

/-- A zero sum of nonsingular points with distinct abscissae gives a regular affine function
vanishing there whose norm has degree equal to the number of points. -/
theorem affine_incidence_generator_of_sum_zero [DecidableEq K]
    (W : WeierstrassCurve.Affine K) {ι : Type*} [Fintype ι] (x y : ι → K)
    (hx : Function.Injective x) (hpts : ∀ i, W.Nonsingular (x i) (y i))
    (hsum : (∑ i, Point.some (x i) (y i) (hpts i)) = (0 : W.Point)) :
    ∃ a b : K[X], Algebra.norm K[X] (affinePolynomialFunction W a b) ≠ 0 ∧
      (Algebra.norm K[X] (affinePolynomialFunction W a b)).natDegree = Fintype.card ι ∧
      ∀ i, a.eval (x i) + b.eval (x i) * y i = 0 := by
  classical
  let I (i : ι) := CoordinateRing.XYIdeal W (x i) (Polynomial.C (y i))
  let J (i : ι) := CoordinateRing.XYIdeal' (W := W) (hpts i)
  have hclass : ClassGroup.mk W.FunctionField (∏ i, J i) = 1 := by
    have h := congrArg (Point.toClass (W := W)) hsum
    rw [map_sum, map_zero] at h
    change (∑ i, Additive.ofMul (ClassGroup.mk W.FunctionField (J i))) = Additive.ofMul 1 at h
    rw [← ofMul_prod, ← map_prod] at h
    exact Additive.ofMul.injective h
  have hcoe : (↑(∏ i, J i) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      ↑(∏ i, I i : Ideal W.CoordinateRing) := by
    rw [Units.coe_prod]
    calc
      (∏ i, (J i : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) =
          ∏ i, (I i : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) :=
        Finset.prod_congr rfl fun i _ => CoordinateRing.XYIdeal'_eq (hpts i)
      _ = ↑(∏ i, I i : Ideal W.CoordinateRing) :=
        (map_prod (FractionalIdeal.coeIdealHom W.CoordinateRing⁰ W.FunctionField) I _).symm
  obtain ⟨F, hF, hspan⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mp hclass
  obtain ⟨a, b, hab⟩ := CoordinateRing.exists_smul_basis_eq F
  change affinePolynomialFunction W a b = F at hab
  have hideal : Ideal.span {F} = ⨅ i, I i :=
    hspan.symm.trans (affine_point_ideals_prod W x y hx)
  let e := (Ideal.quotientEquivAlgOfEq K hideal).trans (affine_point_ideals_crt W x y hx hpts)
  refine ⟨a, b, (affine_norm_ne_zero_iff W).mpr (hab.symm ▸ hF), ?_, ?_⟩
  · rw [hab, ← finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hF,
      e.toLinearEquiv.finrank_eq, Module.finrank_pi K]
  · intro i
    apply affine_incidence_of_mem_XYIdeal W a b (x i) (y i) (hpts i).1
    rw [hab]
    exact (iInf_le I i) (hideal ▸ Ideal.subset_span rfl)

end TraceCriterion.Results
