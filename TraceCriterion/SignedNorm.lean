import TraceCriterion.WeilCubic

open Polynomial
open scoped BigOperators

namespace TraceCriterion.Results

open WeierstrassCurve.Affine

/-- The coordinate-ring norm of the regular function `a(X) + d(X)Y` on
the short Weierstrass curve `Y² = X³ + b`. -/
noncomputable def shortCurveNorm {K : Type*} [Field K] (b : K) (a d : K[X]) : K[X] :=
  a ^ 2 - (X ^ 3 + C b) * d ^ 2

theorem affinePolynomialFunction_short_norm {K : Type*} [Field K] (b : K) (a d : K[X]) :
    Algebra.norm K[X] (affinePolynomialFunction (shortWeierstrass b).toAffine a d) =
      shortCurveNorm b a d := by
  rw [affinePolynomialFunction, CoordinateRing.norm_smul_basis]
  simp [shortCurveNorm, shortWeierstrass, mul_comm]

private theorem anchor_sum_iff {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    {b r yR : K} (hΔ : (shortWeierstrass b).Δ ≠ 0) (hyR : yR ^ 2 = r ^ 3 + b)
    (x y : Fin n → K) (hy : ∀ i, y i ^ 2 = x i ^ 3 + b)
    (hpts : ∀ i, ((Fin.cons (-yR) y : Fin (n+1) → K) i) ^ 2 = ((Fin.cons r x : Fin (n+1) → K) i) ^ 3 + b) :
    (∑ i, Point.some ((Fin.cons r x : Fin (n+1) → K) i) ((Fin.cons (-yR) y : Fin (n+1) → K) i)
      (shortWeierstrass_nonsingular hΔ (hpts i))) = 0 ↔
    (∑ i, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR := by
  let e := (WeierstrassCurve.Projective.Point.toAffineAddEquiv (shortWeierstrass b).toProjective).symm
  have he : (∑ i, shortWeierstrassPoint hΔ (hpts i)) =
      e (∑ i, Point.some ((Fin.cons r x : Fin (n+1) → K) i) ((Fin.cons (-yR) y : Fin (n+1) → K) i)
        (shortWeierstrass_nonsingular hΔ (hpts i))) := by
    rw [map_sum]
    rfl
  have hhead : shortWeierstrassPoint hΔ (hpts 0) = -shortWeierstrassPoint hΔ hyR :=
    shortWeierstrass_point_neg hΔ hyR (hpts 0)
  have htail (i : Fin n) : shortWeierstrassPoint hΔ (hpts i.succ) =
      shortWeierstrassPoint hΔ (hy i) := rfl
  rw [← e.map_eq_zero_iff, ← he, Fin.sum_univ_succ, hhead]
  simp only [htail, ← sub_eq_neg_add, sub_eq_zero]

private theorem splitPoly_cons_map {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n : ℕ} (r : L) (x : Fin n → F) :
    Targets.splitPoly (Fin.cons r (algebraMap F L ∘ x)) =
      (X - C r) * (Targets.splitPoly x).map (algebraMap F L) := by
  rw [Targets.splitPoly, Fin.prod_univ_succ]
  simp [Targets.splitPoly, Polynomial.map_prod]

/-- Any nonzero scalar factor in the norm is allowed, including both signs
that arise from normalized even and odd pole orders. Each residual root
has a unique signed ordinate, and the resulting projective points sum to
the supplied anchor. -/
theorem signed_norm_relation_soundness {F L : Type*} [Field F] [Field L] [DecidableEq L]
    [Algebra F L] {n : ℕ} {b : L} (hΔ : (shortWeierstrass b).Δ ≠ 0)
    (f : F[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f) (hdeg : f.natDegree = n)
    (r yR : L) (hyR : yR ^ 2 = r ^ 3 + b) (hr : (f.map (algebraMap F L)).eval r ≠ 0)
    (a d : L[X]) (c : L) (hc : c ≠ 0) (hanchor : a.eval r - d.eval r * yR = 0)
    (hnorm : shortCurveNorm b a d = C c * ((X - C r) * f.map (algebraMap F L))) :
    let ι := algebraMap F L
    d.eval r ≠ 0 ∧ ∃ x : Fin n → F,
      f = Targets.splitPoly x ∧ Function.Injective (Fin.cons r (ι ∘ x)) ∧
      (∀ i, d.eval (ι (x i)) ≠ 0) ∧
      let y := signedOrdinate a d ∘ ι ∘ x
      ∃ hy : ∀ i, y i ^ 2 = ι (x i) ^ 3 + b,
        (∀ i, a.eval (ι (x i)) + d.eval (ι (x i)) * y i = 0) ∧
        (∑ i, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR := by
  let ι := algebraMap F L
  obtain ⟨x, hx, hfactor, _⟩ := monic_split_squarefree_root_enumeration hm hs hsq hdeg
  let xL := ι ∘ x
  let xs : Fin (n+1) → L := Fin.cons r xL
  have hrange : r ∉ Set.range xL := by
    rintro ⟨i, rfl⟩
    apply hr
    rw [hfactor, Targets.splitPoly, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hinj : Function.Injective xs :=
    Fin.cons_injective_of_injective hrange (ι.injective.comp hx)
  have hfactorL : shortCurveNorm b a d = C c * Targets.splitPoly xs := by
    rw [hnorm, hfactor, splitPoly_cons_map]
  have hunit : IsUnit (C c : L[X]) := (isUnit_iff_ne_zero.mpr hc).map C
  have hNsq : Squarefree (shortCurveNorm b a d) := by
    rw [hfactorL, squarefree_mul_iff]
    exact ⟨hunit.isRelPrime_left, hunit.squarefree, (separable_prod_X_sub_C_iff.mpr hinj).squarefree⟩
  have hroot (i) : (shortCurveNorm b a d).IsRoot (xs i) := by
    apply dvd_iff_isRoot.mp
    rw [hfactorL]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have hsign (i) := norm_root_signed_incidence hNsq (hroot i)
  let y := signedOrdinate a d ∘ xL
  have hy (i : Fin n) : y i ^ 2 = (xL i) ^ 3 + b := by
    simpa only [xs, Fin.cons_succ, y, Function.comp_apply, eval_add, eval_pow, eval_X, eval_C] using (hsign (Fin.succ i)).2.1
  let ys : Fin (n+1) → L := Fin.cons (-yR) y
  have hpts (i) : ys i ^ 2 = xs i ^ 3 + b := by
    refine Fin.cases ?_ hy i
    simpa only [ys, xs, Fin.cons_zero, neg_sq] using hyR
  have hinc (i) : a.eval (xs i) + d.eval (xs i) * ys i = 0 := by
    refine Fin.cases ?_ (fun j => (hsign j.succ).2.2) i
    simpa only [xs, ys, Fin.cons_zero, mul_neg, sub_eq_add_neg] using hanchor
  have hmonic : (Targets.splitPoly xs).Monic := monic_prod_X_sub_C xs Finset.univ
  have hne : shortCurveNorm b a d ≠ 0 := hfactorL ▸ mul_ne_zero (C_ne_zero.mpr hc) hmonic.ne_zero
  have hNdeg : (shortCurveNorm b a d).natDegree = Fintype.card (Fin (n+1)) := by
    rw [hfactorL, natDegree_C_mul hc]
    exact Lagrange.natDegree_nodal.trans Finset.card_univ
  have hzero := affine_incidence_points_sum_zero (shortWeierstrass b).toAffine a d xs ys hinj
    (fun i => shortWeierstrass_nonsingular hΔ (hpts i)) hinc
    (by rwa [affinePolynomialFunction_short_norm]) (by rwa [affinePolynomialFunction_short_norm])
  exact ⟨(hsign 0).1, x, hfactor, hinj, fun i => (hsign i.succ).1, hy,
    fun i => (hsign i.succ).2.2, (anchor_sum_iff hΔ hyR xL y hy hpts).mp hzero⟩

/-- The general `L(5O)` chart, normalized by setting the coefficient of `XY` to one. -/
noncomputable def quarticChartA {K : Type*} [Field K] (a₂ a₁ a₀ : K) : K[X] :=
  C a₂ * X ^ 2 + C a₁ * X + C a₀

noncomputable def quarticChartB {K : Type*} [Field K] (d₀ : K) : K[X] :=
  X + C d₀

/-- In the `L(5O)` chart the negative norm is monic of degree five. -/
theorem quartic_chart_neg_norm_monic {K : Type*} [Field K] (b a₂ a₁ a₀ d₀ : K) :
    (-(shortCurveNorm b (quarticChartA a₂ a₁ a₀) (quarticChartB d₀))).Monic ∧
    (shortCurveNorm b (quarticChartA a₂ a₁ a₀) (quarticChartB d₀)).natDegree = 5 := by
  unfold shortCurveNorm quarticChartA quarticChartB
  rw [neg_sub]
  constructor
  · monicity!
  · compute_degree!

/-- A split squarefree quartic and the negative norm identity in the normalized
`L(5O)` chart yield four signed points with base-field abscissae summing to `R`. -/
theorem weil_quartic_relation_soundness {F L : Type*} [Field F] [Field L] [DecidableEq L]
    [Algebra F L] {b : L} (hΔ : (shortWeierstrass b).Δ ≠ 0)
    (f : F[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f) (hdeg : f.natDegree = 4)
    (r yR : L) (hyR : yR ^ 2 = r ^ 3 + b) (hr : (f.map (algebraMap F L)).eval r ≠ 0)
    (a₂ a₁ a₀ d₀ : L)
    (hanchor : (quarticChartA a₂ a₁ a₀).eval r - (r + d₀) * yR = 0)
    (hnorm : shortCurveNorm b (quarticChartA a₂ a₁ a₀) (quarticChartB d₀) =
      -((X - C r) * f.map (algebraMap F L))) :
    let ι := algebraMap F L
    r + d₀ ≠ 0 ∧ ∃ x : Fin 4 → F,
      f = Targets.splitPoly x ∧ Function.Injective (Fin.cons r (ι ∘ x)) ∧
      (∀ i, ι (x i) + d₀ ≠ 0) ∧
      let y (i : Fin 4) := -(a₂ * ι (x i) ^ 2 + a₁ * ι (x i) + a₀) / (ι (x i) + d₀)
      ∃ hy : ∀ i, y i ^ 2 = ι (x i) ^ 3 + b,
        (∑ i, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR := by
  obtain ⟨hd, x, hfac, hx, hdn, hy, _, hsum⟩ := signed_norm_relation_soundness hΔ f hm hs hsq
    hdeg r yR hyR hr (quarticChartA a₂ a₁ a₀) (quarticChartB d₀) (-1) (neg_ne_zero.mpr one_ne_zero)
    (by simpa [quarticChartB] using hanchor) (by simpa using hnorm)
  simp only [quarticChartB, eval_add, eval_X, eval_C] at hd hdn
  refine ⟨hd, x, hfac, hx, hdn, ?_⟩
  simpa [signedOrdinate, quarticChartA, quarticChartB] using (show ∃ hy' : ∀ i,
    (signedOrdinate (quarticChartA a₂ a₁ a₀) (quarticChartB d₀) (algebraMap F L (x i))) ^ 2 =
      algebraMap F L (x i) ^ 3 + b,
    (∑ i, shortWeierstrassPoint hΔ (hy' i)) = shortWeierstrassPoint hΔ hyR from ⟨hy, hsum⟩)

private theorem norm_isRoot_of_incidence {K : Type*} [Field K] {b z w : K}
    {a d : K[X]} (hcurve : w ^ 2 = z ^ 3 + b) (hinc : a.eval z + d.eval z * w = 0) :
    (shortCurveNorm b a d).IsRoot z := by
  rw [IsRoot.def, shortCurveNorm, eval_sub, eval_mul, eval_pow, eval_pow, eval_add, eval_pow,
    eval_X, eval_C, ← hcurve, eq_neg_iff_add_eq_zero.mpr hinc]
  ring

/-- Conversely, each supplied relation with pairwise distinct abscissae
gives a regular function with the prescribed signed incidences. Its norm
is the split anchor-and-residual product times a nonzero field scalar. -/
theorem signed_norm_relation_converse {F L : Type*} [Field F] [Field L] [DecidableEq L]
    [Algebra F L] {n : ℕ} {b : L} (hΔ : (shortWeierstrass b).Δ ≠ 0)
    (x : Fin n → F) (y : Fin n → L) (r yR : L)
    (hx : Function.Injective (Fin.cons r (algebraMap F L ∘ x)))
    (hy : ∀ i, y i ^ 2 = (algebraMap F L (x i)) ^ 3 + b) (hyR : yR ^ 2 = r ^ 3 + b)
    (hsum : (∑ i, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR) :
    let ι := algebraMap F L
    ∃ (a d : L[X]) (c : L), c ≠ 0 ∧
      a.eval r - d.eval r * yR = 0 ∧ (∀ i, a.eval (ι (x i)) + d.eval (ι (x i)) * y i = 0) ∧
      shortCurveNorm b a d = C c * ((X - C r) * (Targets.splitPoly x).map ι) ∧
      d.eval r ≠ 0 ∧ ∀ i, d.eval (ι (x i)) ≠ 0 ∧ y i = signedOrdinate a d (ι (x i)) := by
  let ι := algebraMap F L
  let xL := ι ∘ x
  let xs : Fin (n+1) → L := Fin.cons r xL
  let ys : Fin (n+1) → L := Fin.cons (-yR) y
  have hpts (i) : ys i ^ 2 = xs i ^ 3 + b := by
    refine Fin.cases ?_ hy i
    simpa only [ys, xs, Fin.cons_zero, neg_sq] using hyR
  have hzero := (anchor_sum_iff hΔ hyR xL y hy hpts).mpr hsum
  obtain ⟨a, d, hne, hdegree, hinc⟩ :=
    affine_incidence_generator_of_sum_zero (shortWeierstrass b).toAffine xs ys hx
      (fun i => shortWeierstrass_nonsingular hΔ (hpts i)) hzero
  rw [affinePolynomialFunction_short_norm] at hne hdegree
  let N := shortCurveNorm b a d
  let c := N.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hroot (i) : N.IsRoot (xs i) := norm_isRoot_of_incidence (hpts i) (hinc i)
  have hdiv : Targets.splitPoly xs ∣ N :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hx) (fun i => dvd_iff_isRoot.mpr (hroot i))
  have hunit : IsUnit (C c : L[X]) := (isUnit_iff_ne_zero.mpr hc).map C
  have hmonic : (Targets.splitPoly xs).Monic := monic_prod_X_sub_C xs Finset.univ
  have hfactor : N = C c * Targets.splitPoly xs := by
    apply Eq.symm
    apply eq_of_dvd_of_natDegree_le_of_leadingCoeff ((hunit.mul_left_dvd).mpr hdiv)
    · rw [natDegree_C_mul hc]
      change (shortCurveNorm b a d).natDegree ≤ (Lagrange.nodal Finset.univ xs).natDegree
      rw [hdegree, Lagrange.natDegree_nodal, Finset.card_univ]
    · exact hmonic.leadingCoeff_C_mul c
  have hNsq : Squarefree N := by
    rw [hfactor, squarefree_mul_iff]
    exact ⟨hunit.isRelPrime_left, hunit.squarefree, (separable_prod_X_sub_C_iff.mpr hx).squarefree⟩
  have hd (i) := squarefree_norm_root_b_ne_zero hNsq (hroot i)
  refine ⟨a, d, c, hc, ?_, fun i => hinc i.succ, hfactor.trans ?_, hd 0, ?_⟩
  · simpa only [xs, ys, Fin.cons_zero, mul_neg, sub_eq_add_neg] using hinc 0
  · rw [splitPoly_cons_map]
  · intro i
    refine ⟨hd i.succ, (eq_div_iff (hd i.succ)).mpr ?_⟩
    change y i * d.eval (ι (x i)) = -a.eval (ι (x i))
    have hi : a.eval (ι (x i)) + d.eval (ι (x i)) * y i = 0 := hinc i.succ
    linear_combination hi

/-- The two summands of the norm have disjoint pole-order parities. The
dominant coefficient is a square in even degree and a negative square in
odd degree, with the corresponding sharp bounds on the two components. -/
theorem shortCurveNorm_degree_leadingCoeff {K : Type*} [Field K] (b : K) (a d : K[X])
    (hne : shortCurveNorm b a d ≠ 0) :
    let N := shortCurveNorm b a d
    (a ≠ 0 ∧ N.natDegree = 2 * a.natDegree ∧ N.leadingCoeff = a.leadingCoeff ^ 2 ∧
      (d = 0 ∨ 3 + 2 * d.natDegree < N.natDegree)) ∨
    (d ≠ 0 ∧ N.natDegree = 3 + 2 * d.natDegree ∧ N.leadingCoeff = -d.leadingCoeff ^ 2 ∧
      2 * a.natDegree < N.natDegree) := by
  let g : K[X] := X ^ 3 + C b
  have hg : g.Monic := monic_X_pow_add_C _ (by decide)
  by_cases hd : d = 0
  · have ha : a ≠ 0 := by
      rintro rfl
      simp [shortCurveNorm, hd] at hne
    exact Or.inl ⟨ha, by simp [shortCurveNorm, hd, natDegree_pow, mul_comm],
      by simp [shortCurveNorm, hd, leadingCoeff_pow], Or.inl hd⟩
  have hD : (g * d ^ 2).natDegree = 3 + 2 * d.natDegree := by
    rw [natDegree_mul hg.ne_zero (pow_ne_zero _ hd), natDegree_pow]
    simp [g]
  have hDlc : (g * d ^ 2).leadingCoeff = d.leadingCoeff ^ 2 := by
    rw [leadingCoeff_mul, hg.leadingCoeff, one_mul, leadingCoeff_pow]
  have hA : (a ^ 2).natDegree = 2 * a.natDegree := natDegree_pow _ _
  change ((a ≠ 0 ∧ (a ^ 2 - g * d ^ 2).natDegree = _ ∧ (a ^ 2 - g * d ^ 2).leadingCoeff = _ ∧ _) ∨
    (d ≠ 0 ∧ (a ^ 2 - g * d ^ 2).natDegree = _ ∧ (a ^ 2 - g * d ^ 2).leadingCoeff = _ ∧ _))
  by_cases h : (a ^ 2).natDegree < (g * d ^ 2).natDegree
  · have hdeg := natDegree_sub_eq_right_of_natDegree_lt h
    exact Or.inr ⟨hd, hdeg.trans hD, (leadingCoeff_sub_of_degree_lt' (degree_lt_degree h)).trans
      (congrArg Neg.neg hDlc), by
        change 2 * a.natDegree < (a ^ 2 - g * d ^ 2).natDegree
        rwa [← hA, hdeg]⟩
  · have hlt : (g * d ^ 2).natDegree < (a ^ 2).natDegree := by omega
    have ha : a ≠ 0 := by rintro rfl; simp at hlt
    have hdeg := natDegree_sub_eq_left_of_natDegree_lt hlt
    exact Or.inl ⟨ha, hdeg.trans hA, (leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)).trans
      (leadingCoeff_pow a 2), Or.inr (by
        change 3 + 2 * d.natDegree < (a ^ 2 - g * d ^ 2).natDegree
        rwa [← hD, hdeg])⟩

/-- Rescaling both components multiplies the norm by the square of the scalar. -/
theorem shortCurveNorm_scale {K : Type*} [Field K] (b u : K) (a d : K[X]) :
    shortCurveNorm b (C u * a) (C u * d) = C (u ^ 2) * shortCurveNorm b a d := by
  simp only [shortCurveNorm, map_pow]
  ring

private theorem norm_normalizing_scalar {K : Type*} [Field K] (b : K) (a d : K[X])
    (hne : shortCurveNorm b a d ≠ 0) :
    let N := shortCurveNorm b a d
    ∃ u : K, u ≠ 0 ∧ u ^ 2 * N.leadingCoeff = (-1 : K) ^ N.natDegree ∧
      ((Even N.natDegree ∧ (C u * a).Monic) ∨ (Odd N.natDegree ∧ (C u * d).Monic)) := by
  rcases shortCurveNorm_degree_leadingCoeff b a d hne with
    ⟨ha, he, hl, _⟩ | ⟨hd, ho, hl, _⟩
  · have h := leadingCoeff_ne_zero.mpr ha
    refine ⟨a.leadingCoeff⁻¹, inv_ne_zero h, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [hl, he, ← mul_pow, inv_mul_cancel₀ h, pow_mul]
      simp
    · exact ⟨a.natDegree, by omega⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ h]
  · have h := leadingCoeff_ne_zero.mpr hd
    refine ⟨d.leadingCoeff⁻¹, inv_ne_zero h, ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [hl, ho, mul_neg, ← mul_pow, inv_mul_cancel₀ h, pow_add, pow_mul]
      norm_num
    · exact ⟨d.natDegree + 1, by omega⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ h]

/-- Every supplied relation has a parity-normalized function. At even
pole order the polynomial part is monic; at odd pole order the coefficient
of `Y` is monic. In both cases the norm factor is exactly `(-1)^(n+1)`. -/
theorem signed_norm_relation_normalized_converse {F L : Type*} [Field F] [Field L] [DecidableEq L]
    [Algebra F L] {n : ℕ} {b : L} (hΔ : (shortWeierstrass b).Δ ≠ 0)
    (x : Fin n → F) (y : Fin n → L) (r yR : L)
    (hx : Function.Injective (Fin.cons r (algebraMap F L ∘ x)))
    (hy : ∀ i, y i ^ 2 = (algebraMap F L (x i)) ^ 3 + b) (hyR : yR ^ 2 = r ^ 3 + b)
    (hsum : (∑ i, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR) :
    let ι := algebraMap F L
    ∃ a d : L[X], ((Even (n+1) ∧ a.Monic) ∨ (Odd (n+1) ∧ d.Monic)) ∧
      a.eval r - d.eval r * yR = 0 ∧ (∀ i, a.eval (ι (x i)) + d.eval (ι (x i)) * y i = 0) ∧
      shortCurveNorm b a d = C ((-1 : L) ^ (n+1)) * ((X - C r) * (Targets.splitPoly x).map ι) ∧
      d.eval r ≠ 0 ∧ ∀ i, d.eval (ι (x i)) ≠ 0 ∧ y i = signedOrdinate a d (ι (x i)) := by
  let ι := algebraMap F L
  let xs : Fin (n+1) → L := Fin.cons r (ι ∘ x)
  let p := Targets.splitPoly xs
  have hp : p.Monic := monic_prod_X_sub_C xs Finset.univ
  have hpdeg : p.natDegree = n+1 := by
    change (Lagrange.nodal Finset.univ xs).natDegree = n+1
    rw [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  obtain ⟨a, d, c, hc, hanchor, hinc, hnorm, hd₀, hd⟩ :=
    signed_norm_relation_converse hΔ x y r yR hx hy hyR hsum
  rw [← splitPoly_cons_map] at hnorm
  change shortCurveNorm b a d = C c * p at hnorm
  have hne : shortCurveNorm b a d ≠ 0 := hnorm ▸ mul_ne_zero (C_ne_zero.mpr hc) hp.ne_zero
  obtain ⟨u, hu, hscale, hmonic⟩ := norm_normalizing_scalar b a d hne
  rw [hnorm, natDegree_C_mul hc, hpdeg] at hmonic hscale
  rw [hp.leadingCoeff_C_mul] at hscale
  have htail (i) : (C u * a).eval (ι (x i)) + (C u * d).eval (ι (x i)) * y i = 0 := by
    rw [eval_mul, eval_mul, eval_C, mul_assoc, ← mul_add, hinc i, mul_zero]
  refine ⟨C u * a, C u * d, hmonic, ?_, htail, ?_, ?_, ?_⟩
  · rw [eval_mul, eval_mul, eval_C, mul_assoc, ← mul_sub, hanchor, mul_zero]
  · rw [shortCurveNorm_scale, hnorm, ← mul_assoc, ← map_mul, hscale, ← splitPoly_cons_map]
  · simpa only [eval_mul, eval_C] using mul_ne_zero hu hd₀
  · intro i
    have hdd : (C u * d).eval (ι (x i)) ≠ 0 := by
      simpa only [eval_mul, eval_C] using mul_ne_zero hu (hd i).1
    refine ⟨hdd, (eq_div_iff hdd).mpr ?_⟩
    linear_combination htail i

/-- Each supplied four-summand relation with five distinct abscissae admits a
normalized `L(5O)` function. Its norm has the negative orientation; the
signed incidences include the target with ordinate `-yR`. -/
theorem weil_quartic_relation_converse {F L : Type*} [Field F] [Field L] [DecidableEq L]
    [Algebra F L] {b : L} (hΔ : (shortWeierstrass b).Δ ≠ 0)
    (x : Fin 4 → F) (y : Fin 4 → L) (r yR : L)
    (hx : Function.Injective (Fin.cons r (algebraMap F L ∘ x)))
    (hy : ∀ i, y i ^ 2 = (algebraMap F L (x i)) ^ 3 + b) (hyR : yR ^ 2 = r ^ 3 + b)
    (hsum : (∑ i, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR) :
    let ι := algebraMap F L
    ∃ a₂ a₁ a₀ d₀ : L,
      (quarticChartA a₂ a₁ a₀).eval r - (r + d₀) * yR = 0 ∧
      (∀ i, (quarticChartA a₂ a₁ a₀).eval (ι (x i)) + (ι (x i) + d₀) * y i = 0) ∧
      shortCurveNorm b (quarticChartA a₂ a₁ a₀) (quarticChartB d₀) =
        -((X - C r) * (Targets.splitPoly x).map ι) ∧
      r + d₀ ≠ 0 ∧ ∀ i, ι (x i) + d₀ ≠ 0 ∧
        y i = -(a₂ * ι (x i) ^ 2 + a₁ * ι (x i) + a₀) / (ι (x i) + d₀) := by
  let ι := algebraMap F L
  let xs : Fin 5 → L := Fin.cons r (ι ∘ x)
  let p := Targets.splitPoly xs
  have hp : p.Monic := monic_prod_X_sub_C xs Finset.univ
  have hpdeg : p.natDegree = 5 := by
    change (Lagrange.nodal Finset.univ xs).natDegree = 5
    rw [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  obtain ⟨A, D, hm, hanchor, hinc, hnorm, hd₀, hd⟩ :=
    signed_norm_relation_normalized_converse hΔ x y r yR hx hy hyR hsum
  have hDmonic : D.Monic := (hm.resolve_left (by rintro ⟨⟨k, hk⟩, _⟩; omega)).2
  have hnorm' : shortCurveNorm b A D = -p := by
    rw [← splitPoly_cons_map] at hnorm
    norm_num [p, xs, ι] at hnorm ⊢
    exact hnorm
  have hne : shortCurveNorm b A D ≠ 0 := hnorm' ▸ neg_ne_zero.mpr hp.ne_zero
  have hdeg : (shortCurveNorm b A D).natDegree = 5 := by rw [hnorm', natDegree_neg, hpdeg]
  obtain ⟨_, ddeg, _, adeg⟩ := (shortCurveNorm_degree_leadingCoeff b A D hne).resolve_left (by
    rintro ⟨_, h, _⟩
    omega)
  let a₂ := A.coeff 2
  let a₁ := A.coeff 1
  let a₀ := A.coeff 0
  let d₀ := D.coeff 0
  have hAdeg : A.natDegree < 3 := by omega
  have hDdeg : D.natDegree < 2 := by omega
  have hDtop : D.coeff 1 = 1 := by
    rw [show 1 = D.natDegree by omega, coeff_natDegree, hDmonic.leadingCoeff]
  have hA : quarticChartA a₂ a₁ a₀ = A := by
    calc
      _ = ∑ n ∈ Finset.range 3, C (A.coeff n) * X ^ n := by
        simp [quarticChartA, a₂, a₁, a₀, Finset.sum_range_succ]
        ring
      _ = A := (A.as_sum_range_C_mul_X_pow' hAdeg).symm
  have hD : quarticChartB d₀ = D := by
    calc
      _ = ∑ n ∈ Finset.range 2, C (D.coeff n) * X ^ n := by
        simp [quarticChartB, d₀, Finset.sum_range_succ, hDtop, add_comm]
      _ = D := (D.as_sum_range_C_mul_X_pow' hDdeg).symm
  have hDeval (z : L) : z + d₀ = D.eval z := by
    simpa [quarticChartB] using congrArg (eval z) hD
  refine ⟨a₂, a₁, a₀, d₀, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hA, hDeval]
  · intro i
    simpa only [hA, hDeval] using hinc i
  · rw [hA, hD, hnorm']
    exact congrArg Neg.neg (splitPoly_cons_map r x)
  · rwa [hDeval]
  · intro i
    constructor
    · simpa only [hDeval] using (hd i).1
    · have hsign := (hd i).2
      rw [signedOrdinate, ← hA, ← hDeval] at hsign
      simpa only [quarticChartA, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hsign

/-- A normalized quartic chart function is determined by five signed
incidences with distinct abscissae. Together with the quartic converse
this gives existence and uniqueness on the four-summand relation chart. -/
theorem quartic_chart_incidence_unique {K : Type*} [Field K] {b : K} (z w : Fin 5 → K)
    (hz : Function.Injective z) (hw : ∀ i, w i ^ 2 = z i ^ 3 + b)
    (a₂ a₁ a₀ d₀ a₂' a₁' a₀' d₀' : K)
    (hp : ∀ i, (quarticChartA a₂ a₁ a₀).eval (z i) + (z i + d₀) * w i = 0)
    (hq : ∀ i, (quarticChartA a₂' a₁' a₀').eval (z i) + (z i + d₀') * w i = 0) :
    a₂ = a₂' ∧ a₁ = a₁' ∧ a₀ = a₀' ∧ d₀ = d₀' := by
  let a := quarticChartA (a₂ - a₂') (a₁ - a₁') (a₀ - a₀')
  let d : K[X] := C (d₀ - d₀')
  have hroot (i) : (shortCurveNorm b a d).IsRoot (z i) := by
    apply norm_isRoot_of_incidence (hw i)
    have h := hp i
    have h' := hq i
    simp only [quarticChartA, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h h'
    simp only [a, d, quarticChartA, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination h - h'
  have hlow : (shortCurveNorm b a d).natDegree < Fintype.card (Fin 5) := by
    simp only [Fintype.card_fin, shortCurveNorm, a, d, quarticChartA]
    compute_degree!
  have hzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hz hroot hlow
  rw [← affinePolynomialFunction_short_norm, ← not_ne_iff, affine_norm_ne_zero_iff,
    not_ne_iff] at hzero
  obtain ⟨ha, hd⟩ := CoordinateRing.smul_basis_eq_zero hzero
  have coeff (k : ℕ) := congrArg (fun q : K[X] => q.coeff k) ha
  have hcoeff (k : ℕ) : (quarticChartA (a₂ - a₂') (a₁ - a₁') (a₀ - a₀')).coeff k = 0 := by
    simpa only [coeff_zero] using coeff k
  simp only [quarticChartA, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hcoeff
  exact ⟨sub_eq_zero.mp (by simpa using hcoeff 2), sub_eq_zero.mp (by simpa using hcoeff 1),
    sub_eq_zero.mp (by simpa using hcoeff 0), sub_eq_zero.mp (C_eq_zero.mp hd)⟩

end TraceCriterion.Results
