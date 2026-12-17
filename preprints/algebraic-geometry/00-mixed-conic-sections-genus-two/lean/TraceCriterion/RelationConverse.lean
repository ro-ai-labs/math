import TraceCriterion.ConicNormalize
import TraceCriterion.RelationSoundness

open Polynomial
open scoped BigOperators

namespace TraceCriterion.Results

open WeierstrassCurve.Affine

variable {K : Type*} [Field K]

/-- Six distinct signed incidences determine the entire monic norm polynomial. -/
theorem conic_norm_eq_splitPoly_of_incidence (c : Fin 5 → K) (x y : Fin 6 → K)
    (hx : Function.Injective x) (hpts : ∀ i, y i ^ 2 = x i ^ 3 + 7)
    (hinc : ∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0) :
    conicNorm c = Targets.splitPoly x := by
  have hroot (i : Fin 6) : (conicNorm c).IsRoot (x i) := by
    change (conicNorm c).eval (x i) = 0
    rw [conicNorm, eval_sub, eval_mul, eval_pow, eval_pow, eval_add, eval_pow, eval_X, eval_C,
      ← hpts i, eq_neg_iff_add_eq_zero.mpr (hinc i)]
    ring
  have hdiv : Targets.splitPoly x ∣ conicNorm c :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hx) (fun i => dvd_iff_isRoot.mpr (hroot i))
  have hmonic : (conicNorm c).Monic := by
    unfold conicNorm Targets.conicA Targets.conicB
    monicity!
  have hdeg : (conicNorm c).natDegree ≤ 6 := by
    unfold conicNorm Targets.conicA Targets.conicB
    compute_degree!
  have hprodDegree : (Targets.splitPoly x).natDegree = 6 := by
    change (Lagrange.nodal Finset.univ x).natDegree = 6
    rw [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  have hprodMonic : (Targets.splitPoly x).Monic := monic_prod_X_sub_C x Finset.univ
  exact (eq_of_dvd_of_natDegree_le_of_leadingCoeff hdiv (by rwa [hprodDegree])
    (hprodMonic.leadingCoeff.trans hmonic.leadingCoeff.symm)).symm

/-- A given five-point relation with six distinct affine abscissae admits
exactly one normalized expression, with the specified signed incidences
and norm factorization. -/
theorem distinct_affine_relation_normalized_converse [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0)
    (x y : Fin 5 → K) (r yR : K) (hx : Function.Injective (Fin.cons r x))
    (hy : ∀ i, y i ^ 2 = x i ^ 3 + 7) (hyR : yR ^ 2 = r ^ 3 + 7)
    (hsum : (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = shortWeierstrassSevenPoint hΔ hyR) :
    ∃! c : Fin 5 → K,
      (Targets.conicA c).eval r - yR * (Targets.conicB c).eval r = 0 ∧
      (∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0) ∧
      conicNorm c = (X - C r) * Targets.splitPoly x ∧
      (Targets.conicB c).eval r ≠ 0 ∧
      ∀ i, (Targets.conicB c).eval (x i) ≠ 0 ∧
        y i = signedOrdinate (Targets.conicA c) (Targets.conicB c) (x i) := by
  let xs : Fin 6 → K := Fin.cons r x
  let ys : Fin 6 → K := Fin.cons (-yR) y
  have hyNeg : (-yR) ^ 2 = r ^ 3 + 7 := by simpa only [neg_sq] using hyR
  have hpts (i : Fin 6) : ys i ^ 2 = xs i ^ 3 + 7 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hyNeg
    · exact hy j
  have hzero : (∑ i, shortWeierstrassSevenPoint hΔ (hpts i)) = 0 := by
    rw [Fin.sum_univ_succ]
    have hhead : shortWeierstrassSevenPoint hΔ (hpts 0) =
        -shortWeierstrassSevenPoint hΔ hyR := short_curve_point_neg hΔ hyR hyNeg
    have htail (i : Fin 5) : shortWeierstrassSevenPoint hΔ (hpts i.succ) =
        shortWeierstrassSevenPoint hΔ (hy i) := rfl
    simp only [hhead, htail, hsum, neg_add_cancel]
  let W := (shortWeierstrassSeven K).toAffine
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv (shortWeierstrassSeven K).toProjective
  have hnonsing (i : Fin 6) : W.Nonsingular (xs i) (ys i) := short_curve_nonsingular hΔ (hpts i)
  have hAffine :
      (∑ i, Point.some (xs i) (ys i) (hnonsing i)) = (0 : W.Point) := by
    have he := congrArg e hzero
    rw [map_sum, map_zero] at he
    change (∑ i, e (e.symm (Point.some (xs i) (ys i) (hnonsing i)))) = 0 at he
    simpa only [AddEquiv.apply_symm_apply] using he
  obtain ⟨a, b, hnonzero, hdegree, hincidence⟩ :=
    affine_incidence_generator_of_sum_zero W xs ys hx hnonsing hAffine
  have hnorm := short_curve_norm_eq a b
  rw [hnorm] at hnonzero hdegree
  obtain ⟨c, _, _, hc⟩ := normalize_conic_generator_incidence a b hnonzero
    (by simpa only [Fintype.card_fin] using hdegree) hincidence
  have hanchor : (Targets.conicA c).eval r - yR * (Targets.conicB c).eval r = 0 := by
    simpa only [xs, ys, Fin.cons_zero, mul_neg, neg_mul, sub_eq_add_neg, mul_comm] using hc 0
  have htail (i : Fin 5) :
      (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0 := hc i.succ
  have hnormRoots := conic_norm_eq_splitPoly_of_incidence c xs ys hx hpts hc
  have hfactor : conicNorm c = (X - C r) * Targets.splitPoly x := by
    rw [hnormRoots]
    simp only [Targets.splitPoly, xs, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hsq : Squarefree (conicNorm c) := by
    rw [hnormRoots, Targets.splitPoly]
    exact (separable_prod_X_sub_C_iff.mpr hx).squarefree
  have hb (i : Fin 6) : (Targets.conicB c).eval (xs i) ≠ 0 := by
    apply squarefree_norm_root_b_ne_zero hsq
    change (conicNorm c).IsRoot (xs i)
    rw [hnormRoots, Targets.splitPoly]
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hsign (i : Fin 5) : y i = signedOrdinate (Targets.conicA c) (Targets.conicB c) (x i) := by
    apply (eq_div_iff (hb i.succ)).mpr
    rw [mul_comm (y i), eq_neg_iff_add_eq_zero, add_comm]
    exact htail i
  refine ⟨c, ⟨hanchor, htail, hfactor, hb 0, fun i => ⟨hb i.succ, hsign i⟩⟩, ?_⟩
  rintro d ⟨hdAnchor, hdTail, _⟩
  apply six_point_normalized_uniqueness K xs ys hx hpts d c _ hc
  intro i
  refine Fin.cases ?_ hdTail i
  simpa only [xs, ys, Fin.cons_zero, mul_neg, neg_mul, sub_eq_add_neg, mul_comm] using hdAnchor

end TraceCriterion.Results
