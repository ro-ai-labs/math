import TraceCriterion.CoverProjection
import TraceCriterion.MarkedScales
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Ideal.GoingUp

/-! The two affine charts of the marked sextic as smooth algebras and their field-valued points. -/

namespace TraceCriterion.SexticAtlas

open Polynomial

variable {K : Type*} [Field K]

/-- Coordinate ring of the double cover of the affine line with equation `y² = f(x)`. -/
abbrev ChartRing (f : K[X]) := AdjoinRoot (X^2 - C f)

private noncomputable abbrev abscissa (f : K[X]) : ChartRing f := AdjoinRoot.of _ X
private noncomputable abbrev ordinate (f : K[X]) : ChartRing f := AdjoinRoot.root _

private theorem ordinate_sq (f : K[X]) :
    ordinate f ^ 2 = AdjoinRoot.of (X^2 - C f) f := by
  have h := (eval₂_sub _).symm.trans (AdjoinRoot.eval₂_root (X^2 - C f))
  simpa only [ordinate, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h

private theorem image_eq_aeval {B : Type*} [CommRing B] [Algebra K B] {f : K[X]}
    (g : ChartRing f →ₐ[K] B) :
    g (ordinate f)^2 = aeval (g (abscissa f)) f := by
  let h := g.comp (AdjoinRoot.ofAlgHom K (X^2 - C f))
  have he : h = aeval (g (abscissa f)) := Polynomial.algHom_ext (by simp [h, abscissa])
  change g (ordinate f)^2 = (aeval (g (abscissa f))) f
  rw [← he, ← map_pow, ordinate_sq]
  rfl

/-- A nonconstant squarefree branch polynomial gives an integral coordinate ring. -/
theorem chart_isDomain (f : K[X]) (hf : Squarefree f) (hn : f.natDegree ≠ 0) :
    IsDomain (ChartRing f) := by
  apply AdjoinRoot.isDomain_of_prime
  apply Irreducible.prime
  apply ((monic_X_pow_sub_C f (by decide : 2 ≠ 0)).irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc K)).2
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  exact irreducible_X_pow_sub_C_of_prime Nat.prime_two (CoverProjection.squarefree_nonsquare hf hn)

/-- The abscissa is an integral, injective extension of the polynomial ring, so each
integral chart has Krull dimension one. -/
theorem chart_dimension (f : K[X]) (hf : Squarefree f) (hn : f.natDegree ≠ 0) :
    ringKrullDim (ChartRing f) = 1 := by
  let : IsDomain (ChartRing f) := chart_isDomain f hf hn
  have hm := monic_X_pow_sub_C f (by decide : 2 ≠ 0)
  let : Algebra.IsIntegral K[X] (ChartRing f) := AdjoinRoot.isIntegral_of_monic hm
  have inj : Function.Injective (algebraMap K[X] (ChartRing f)) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos hm (by rw [degree_X_pow_sub_C (by decide)]; norm_num)
  have dimle : ringKrullDim (ChartRing f) ≤ ringKrullDim K[X] := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap K[X] (ChartRing f)))
    exact fun {_ _} h => Ideal.IsIntegral.under_lt_under (R := K[X]) h
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)] at dimle
  apply eq_of_le_of_not_lt dimle
  intro hlt
  have hz : ringKrullDim (ChartRing f) ≤ 0 := Order.le_of_lt_succ hlt
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at hz
  exact Polynomial.not_isField K
    (isField_of_isIntegral_of_isField inj Ring.KrullDimLE.isField_of_isDomain)

/-- Giving both affine coordinates satisfying the equation is equivalent to giving an
algebra-valued point of the chart. -/
noncomputable def chartPointsEquiv (f : K[X]) (B : Type*) [CommRing B] [Algebra K B] :
    (ChartRing f →ₐ[K] B) ≃ (Σ x : B, {y : B // y^2 = aeval x f}) where
  toFun g := ⟨g (abscissa f), g (ordinate f), image_eq_aeval g⟩
  invFun z := AdjoinRoot.liftAlgHom _ (aeval z.1) z.2.1 (by simpa [sub_eq_zero] using z.2.2)
  left_inv g := AdjoinRoot.algHom_ext' (Polynomial.algHom_ext (by simp [abscissa])) (by simp [ordinate])
  right_inv z := by
    rcases z with ⟨x, y, h⟩
    apply Sigma.ext
    · simp [abscissa]
    · apply (Subtype.heq_iff_coe_eq _).2
      · simp [ordinate]
      · intro w
        simp [abscissa]

/-- A separable branch polynomial gives a smooth affine coordinate ring in odd
characteristic. The proof corrects both coordinates over an arbitrary square-zero ideal. -/
theorem chart_smooth (f : K[X]) (hf : f.Separable) (h2 : (2 : K) ≠ 0) :
    Algebra.Smooth K (ChartRing f) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_, inferInstance⟩
  intro B _ _ I hI g
  let q := Ideal.Quotient.mkₐ K I
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g (abscissa f))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (g (ordinate f))
  change q x = _ at hx
  change q y = _ at hy
  let e := y^2 - aeval x f
  have he : q e = 0 := by
    simp only [e, map_sub, map_pow, ← aeval_algHom_apply, hx, hy, image_eq_aeval, sub_self]
  have hsq : e^2 = 0 := by
    have mem : e ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp he
    exact Ideal.mem_bot.mp (hI ▸ I.pow_mem_pow mem 2)
  obtain ⟨a, d, hbez⟩ := hf
  let A := aeval x a
  let D := aeval x d
  let t := algebraMap K B (2 : K)⁻¹
  have ht : 2*t = 1 := by
    dsimp [t]
    rw [← map_ofNat (algebraMap K B) 2, ← map_mul, mul_inv_cancel₀ h2, map_one]
  have hbez' : A * aeval x f + D * aeval x f.derivative = 1 := by
    simpa [A, D] using congrArg (aeval x) hbez
  let dx := e*D
  let dy := -e*A*y*t
  have dx_sq : dx^2 = 0 := by simp [dx, mul_pow, hsq]
  have dy_sq : dy^2 = 0 := by simp [dy, mul_pow, hsq]
  have relation : (y+dy)^2 = aeval (x+dx) f := by
    rw [add_sq, dy_sq, add_zero, aeval_add_of_sq_eq_zero _ _ _ dx_sq]
    dsimp only [dx, dy]
    have he_def : y^2 - aeval x f = e := rfl
    linear_combination (norm := ring) -e*hbez' - (e*A*y^2)*ht - A*hsq +
      (1-e*A)*he_def
  let lift := (chartPointsEquiv f B).symm ⟨x+dx, y+dy, relation⟩
  refine ⟨lift, AdjoinRoot.algHom_ext' (Polynomial.algHom_ext ?_) ?_⟩
  · change q (lift (abscissa f)) = g (abscissa f)
    simpa [lift, chartPointsEquiv, abscissa, dx, he] using hx
  · change q (lift (ordinate f)) = g (ordinate f)
    simpa [lift, chartPointsEquiv, ordinate, dy, he] using hy

/-- Branch polynomial on the chart with abscissa `x`. -/
noncomputable def branch (b c : K) : K[X] := (X^3 + C b) * (C c * X^3 + C b)

/-- Branch polynomial on the chart with abscissa `u = 1/x` and ordinate `w = y/x³`. -/
noncomputable def infinityBranch (b c : K) : K[X] := (C b * X^3 + 1) * (C b * X^3 + C c)

private theorem normalize_branch (b c : K) (hc : c ≠ 0) :
    branch b c = (X^3 + C b) * (X^3 + C (b/c)) * C c := by
  have h : C (b/c) * C c = C b := by rw [← map_mul, div_mul_cancel₀ _ hc]
  unfold branch
  linear_combination -(X^3 + C b) * h

theorem branch_separable {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (h3 : (3 : K) ≠ 0) : (branch b c).Separable := by
  rw [normalize_branch _ _ hc]
  exact CoverProjection.source_polynomial_separable hb hc hc1 h3

private theorem branch_degree (b c : K) (hc : c ≠ 0) : (branch b c).natDegree = 6 := by
  have nz (a : K) : (X^3 + C a : K[X]) ≠ 0 := by
    intro he
    have := congrArg natDegree he
    simp at this
  rw [normalize_branch _ _ hc, natDegree_mul_C hc, natDegree_mul (nz _) (nz _)]
  simp

/-- All six affine branch abscissae are distinct over an algebraically closed extension. -/
theorem six_branch_roots {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (h3 : (3 : K) ≠ 0) (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] :
    Fintype.card ((branch b c).rootSet L) = 6 := by
  rw [card_rootSet_eq_natDegree (branch_separable hb hc hc1 h3) (IsAlgClosed.splits _),
    branch_degree b c hc]

private theorem normalize_infinity (b c : K) (hb : b ≠ 0) (hc : c ≠ 0) :
    infinityBranch b c = branch b⁻¹ c⁻¹ * C (b^2*c) := by
  have e₁ : C b * (X^3 + C b⁻¹) = C b * X^3 + 1 := by
    rw [mul_add, ← map_mul, mul_inv_cancel₀ hb, map_one]
  have e₂ : C (b*c) * (C c⁻¹ * X^3 + C b⁻¹) = C b * X^3 + C c := by
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul]
    rw [mul_inv_cancel_right₀ hc, mul_comm b c, mul_inv_cancel_right₀ hb]
  unfold infinityBranch branch
  rw [← e₁, ← e₂, map_mul, map_mul, map_pow]
  ring

theorem infinityBranch_separable {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (h3 : (3 : K) ≠ 0) : (infinityBranch b c).Separable := by
  rw [normalize_infinity _ _ hb hc]
  exact (branch_separable (inv_ne_zero hb) (inv_ne_zero hc) (by simpa) h3).mul_unit
    ((mul_ne_zero (pow_ne_zero _ hb) hc).isUnit.map C)

/-- Both actual coordinate rings are smooth, including the fiber at `u=0`. -/
theorem smooth_charts {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Algebra.Smooth K (ChartRing (branch b c)) ∧
    Algebra.Smooth K (ChartRing (infinityBranch b c)) :=
  ⟨chart_smooth _ (branch_separable hb hc hc1 h3) h2,
   chart_smooth _ (infinityBranch_separable hb hc hc1 h3) h2⟩

open AlgebraicGeometry

/-- On each affine chart the double cover is finite and free of rank two over the
abscissa line, with basis given by the first two powers of the ordinate. -/
theorem finite_double_cover (f : K[X]) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K[X] (ChartRing f)))) ∧
    Module.Free K[X] (ChartRing f) ∧ Module.finrank K[X] (ChartRing f) = 2 := by
  have hm := monic_X_pow_sub_C f (by decide : 2 ≠ 0)
  refine ⟨(IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr hm.finite_adjoinRoot),
    hm.free_adjoinRoot, ?_⟩
  rw [(AdjoinRoot.powerBasis' hm).finrank]
  exact natDegree_X_pow_sub_C f

/-- The structure morphism of either smooth affine chart is smooth in the scheme API. -/
theorem chart_spec_smooth (f : K[X]) (hf : f.Separable) (h2 : (2 : K) ≠ 0) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (ChartRing f)))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  exact RingHom.smooth_algebraMap.mpr (chart_smooth f hf h2)

/-- Both coordinate rings are domains over every field in which the parameters remain good. -/
theorem integral_charts {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (h3 : (3 : K) ≠ 0) : IsDomain (ChartRing (branch b c)) ∧
    IsDomain (ChartRing (infinityBranch b c)) := by
  refine ⟨chart_isDomain _ (branch_separable hb hc hc1 h3).squarefree (by simp [branch_degree _ _ hc]),
    chart_isDomain _ (infinityBranch_separable hb hc hc1 h3).squarefree ?_⟩
  rw [normalize_infinity _ _ hb hc, natDegree_mul_C (mul_ne_zero (pow_ne_zero _ hb) hc),
    branch_degree _ _ (inv_ne_zero hc)]
  decide

/-- For either standard scale at every prime above seven, both affine charts are smooth schemes
and the branch locus has six distinct abscissae over the algebraic closure. -/
theorem standard_smooth_charts {p : ℕ} [Fact p.Prime] [CharP K p] (hp : 7 < p)
    {c : K} (hc : c = -1 ∨ c = 5/4) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (ChartRing (branch 7 c))))) ∧
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (ChartRing (infinityBranch 7 c))))) ∧
    Fintype.card ((branch 7 c).rootSet (AlgebraicClosure K)) = 6 := by
  have nz (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : K) ≠ 0 := by
    intro he
    exact Nat.not_dvd_of_pos_of_lt hn hlt ((CharP.cast_eq_zero_iff K p n).mp he)
  have h2 : (2 : K) ≠ 0 := nz 2 (by decide) (by omega)
  have h3 : (3 : K) ≠ 0 := nz 3 (by decide) (by omega)
  have h4 : (4 : K) ≠ 0 := nz 4 (by decide) (by omega)
  have h7 : (7 : K) ≠ 0 := nz 7 (by decide) hp
  have good : c ≠ 0 ∧ c ≠ 1 := by
    rcases hc with rfl | rfl
    · exact ⟨neg_ne_zero.mpr one_ne_zero, fun h => h2 (by linear_combination -h)⟩
    · refine ⟨div_ne_zero (nz 5 (by decide) (by omega)) h4, ?_⟩
      intro he
      have hh := (div_eq_iff h4).mp he
      exact one_ne_zero (by linear_combination hh : (1 : K) = 0)
  exact ⟨chart_spec_smooth _ (branch_separable h7 good.1 good.2 h3) h2,
    chart_spec_smooth _ (infinityBranch_separable h7 good.1 good.2 h3) h2,
    six_branch_roots h7 good.1 good.2 h3 _⟩

/-- On the overlap, `(x,y) ↦ (1/x,y/x³)` identifies the affine equations. -/
theorem overlap_equations (b c : K) {x : K} (hx : x ≠ 0) (y : K) :
    y^2 = (branch b c).eval x ↔ (y/x^3)^2 = (infinityBranch b c).eval x⁻¹ := by
  simp [branch, infinityBranch, div_pow]
  field_simp
  ring_nf

/-- The extra points in the second chart are its algebra-valued points above zero. -/
noncomputable def infinityPointsEquiv (b c : K) :
    {g : ChartRing (infinityBranch b c) →ₐ[K] K //
      g (abscissa (infinityBranch b c)) = 0} ≃ {w : K // w^2 = c} where
  toFun g := ⟨g.1 (ordinate _), by rw [image_eq_aeval, g.2]; simp [infinityBranch]⟩
  invFun w := ⟨AdjoinRoot.liftAlgHom _ (aeval (0 : K)) w.1
    (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
      simpa [infinityBranch] using w.2), by simp [abscissa]⟩
  left_inv g := by
    apply Subtype.ext
    refine AdjoinRoot.algHom_ext' (Polynomial.algHom_ext ?_) ?_
    · simpa [abscissa] using g.2.symm
    · simp [ordinate]
  right_inv w := by apply Subtype.ext; simp [ordinate]

/-- Points in the first chart together with the fiber of the second chart above zero. -/
abbrev AtlasPoints (b c : K) :=
  (ChartRing (branch b c) →ₐ[K] K) ⊕
    {g : ChartRing (infinityBranch b c) →ₐ[K] K // g (abscissa (infinityBranch b c)) = 0}

/-- The integer used in the trace calculation counts these algebra-valued chart points. -/
theorem atlas_point_count [Fintype K] [DecidableEq K] (b c : K) :
    (Nat.card (AtlasPoints b c) : ℤ) = MarkedScales.sexticPoints b c := by
  classical
  rw [Nat.card_congr (Equiv.sumCongr (chartPointsEquiv (branch b c) K) (infinityPointsEquiv b c))]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, Nat.cast_add, Nat.cast_sum]
  simp [MarkedScales.sexticPoints, MarkedScales.fiberSize, branch, add_comm, Fintype.card_subtype]

/-- Homogeneous solutions with coordinate weights 1, 3, 1. The curve has no point
at the vertex `x=z=0` of the weighted projective plane. -/
structure Homogeneous (b c : K) where
  x : K
  y : K
  z : K
  nonzero : x ≠ 0 ∨ z ≠ 0
  equation : y^2 = (x^3 + b*z^3) * (c*x^3 + b*z^3)

private def scaling (b c : K) : Setoid (Homogeneous b c) where
  r P Q := ∃ a : K, a ≠ 0 ∧ Q.x = a*P.x ∧ Q.y = a^3*P.y ∧ Q.z = a*P.z
  iseqv := {
    refl P := ⟨1, one_ne_zero, by simp, by simp, by simp⟩
    symm := by
      rintro P Q ⟨a, ha, hx, hy, hz⟩
      exact ⟨a⁻¹, inv_ne_zero ha, by simp [hx, ha], by simp [hy, ha], by simp [hz, ha]⟩
    trans := by
      rintro P Q R ⟨a, ha, hx, hy, hz⟩ ⟨d, hd, hx', hy', hz'⟩
      exact ⟨d*a, mul_ne_zero hd ha, by rw [hx', hx, mul_assoc],
        by rw [hy', hy, mul_pow, mul_assoc], by rw [hz', hz, mul_assoc]⟩ }

/-- Rational points in weighted projective coordinates, modulo weighted scalar multiplication. -/
def WeightedPoints (b c : K) := Quotient (scaling b c)

private abbrev Coordinates (b c : K) :=
  {xy : K × K // xy.2^2 = (branch b c).eval xy.1} ⊕ {w : K // w^2 = c}

private noncomputable def normalize {b c : K} (P : Homogeneous b c) : Coordinates b c := by
  classical
  by_cases hz : P.z = 0
  · have hx : P.x ≠ 0 := P.nonzero.resolve_right (not_not.mpr hz)
    refine .inr ⟨P.y/P.x^3, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hx)), P.equation, hz]
    ring
  · refine .inl ⟨(P.x/P.z, P.y/P.z^3), ?_⟩
    simp only [branch, eval_mul, eval_add, eval_pow, eval_X, eval_C, div_pow]
    rw [P.equation]
    field_simp

private theorem normalize_eq {b c : K} {P Q : Homogeneous b c} (h : (scaling b c).r P Q) :
    normalize P = normalize Q := by
  classical
  obtain ⟨a, ha, hx, hy, hz⟩ := h
  by_cases hP : P.z = 0
  · have hQ : Q.z = 0 := by simp [hz, hP]
    simp only [normalize, dite_eq_left hP, dite_eq_left hQ, Sum.inr.injEq, Subtype.mk.injEq]
    rw [hx, hy, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  · have hQ : Q.z ≠ 0 := hz ▸ mul_ne_zero ha hP
    simp only [normalize, dite_eq_right hP, dite_eq_right hQ, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq]
    rw [hx, hy, hz, mul_pow, mul_div_mul_left _ _ ha, mul_div_mul_left _ _ (pow_ne_zero _ ha)]
    exact ⟨rfl, rfl⟩

private def representative {b c : K} : Coordinates b c → Homogeneous b c
  | .inl xy => ⟨xy.1.1, xy.1.2, 1, Or.inr one_ne_zero, by simpa [branch] using xy.2⟩
  | .inr w => ⟨1, w.1, 0, Or.inl one_ne_zero, by simpa using w.2⟩

private theorem representative_related {b c : K} (P : Homogeneous b c) :
    (scaling b c).r (representative (normalize P)) P := by
  classical
  by_cases hz : P.z = 0
  · have hx : P.x ≠ 0 := P.nonzero.resolve_right (not_not.mpr hz)
    refine ⟨P.x, hx, ?_⟩
    simp [normalize, representative, hz]
    field_simp
  · refine ⟨P.z, hz, ?_⟩
    simp [normalize, representative, hz]
    constructor <;> field_simp

/-- Every weighted-projective point has exactly one representative in the affine chart
or in the infinity fiber. -/
noncomputable def weightedPointsEquiv (b c : K) : WeightedPoints b c ≃ AtlasPoints b c := by
  classical
  let e : WeightedPoints b c ≃ Coordinates b c := {
    toFun := Quotient.lift normalize (fun _ _ h => normalize_eq h)
    invFun := fun r => Quotient.mk _ (representative r)
    left_inv := by
      intro P
      induction P using Quotient.inductionOn with
      | _ P => exact Quotient.sound (representative_related P)
    right_inv := by
      rintro (xy | w) <;> simp [Quotient.lift_mk, normalize, representative] }
  refine e.trans (Equiv.sumCongr
    ((Equiv.subtypeProdEquivSigmaSubtype (fun x y : K => y^2 = (branch b c).eval x)).trans ?_)
    (infinityPointsEquiv b c).symm)
  simpa [aeval_def] using (chartPointsEquiv (branch b c) K).symm

/-- The measured integer is the number of rational weighted-projective points. -/
theorem weighted_point_count [Fintype K] [DecidableEq K] (b c : K) :
    (Nat.card (WeightedPoints b c) : ℤ) = MarkedScales.sexticPoints b c := by
  rw [Nat.card_congr (weightedPointsEquiv b c), atlas_point_count]

end TraceCriterion.SexticAtlas
