import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import TraceCriterion.AffineZeros
import TraceCriterion.NormDescent

open Polynomial
open scoped BigOperators nonZeroDivisors

namespace TraceCriterion.Results

open WeierstrassCurve.Affine

variable {K : Type*} [Field K]

/-- The principal ideal of a function has trivial class. Apply the injective
point-to-class homomorphism to a product of the actual point ideals. -/
theorem affine_incidence_points_sum_zero [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (a b : K[X])
    {ι : Type*} [Fintype ι] (x y : ι → K) (hx : Function.Injective x)
    (hpts : ∀ i, W.Nonsingular (x i) (y i))
    (hinc : ∀ i, a.eval (x i) + b.eval (x i) * y i = 0)
    (hnormNe : Algebra.norm K[X] (affinePolynomialFunction W a b) ≠ 0)
    (hdeg : (Algebra.norm K[X] (affinePolynomialFunction W a b)).natDegree = Fintype.card ι) :
    (∑ i, Point.some (x i) (y i) (hpts i)) = (0 : W.Point) := by
  let F := affinePolynomialFunction W a b
  let J (i : ι) := CoordinateRing.XYIdeal' (W := W) (hpts i)
  let I (i : ι) := CoordinateRing.XYIdeal W (x i) (C (y i))
  have hI : Ideal.span {F} = ∏ i, I i :=
    affine_incidence_ideal_factorization W a b x y hx hpts hinc hnormNe hdeg
  have hF : F ≠ 0 := (affine_norm_ne_zero_iff W).mp hnormNe
  have hcoe : (↑(∏ i, J i) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      (Ideal.span {F} : Ideal W.CoordinateRing) := by
    rw [Units.coe_prod, hI]
    calc
      (∏ i, (J i : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) =
          ∏ i, (I i : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) :=
        Finset.prod_congr rfl fun i _ => CoordinateRing.XYIdeal'_eq (hpts i)
      _ = ((∏ i, I i : Ideal W.CoordinateRing) :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) :=
        (map_prod (FractionalIdeal.coeIdealHom W.CoordinateRing⁰ W.FunctionField) I _).symm
  have hclass : ClassGroup.mk W.FunctionField (∏ i, J i) = 1 :=
    (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨F, hF, rfl⟩
  apply (Point.toClass_injective (W := W))
  rw [map_sum, map_zero]
  change (∑ i, Additive.ofMul (ClassGroup.mk W.FunctionField (J i))) = Additive.ofMul 1
  rw [← ofMul_prod, ← map_prod, hclass]

/-- The Weierstrass model of `Y²Z = X³ + 7Z³`. -/
def shortWeierstrassSeven (K : Type*) [Field K] : WeierstrassCurve K :=
  ⟨0, 0, 0, 0, 7⟩

theorem shortWeierstrassSeven_discriminant (K : Type*) [Field K] :
    (shortWeierstrassSeven K).Δ = -((2 : K) ^ 4 * (3 : K) ^ 3 * (7 : K) ^ 2) := by
  simp [shortWeierstrassSeven, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem shortWeierstrassSeven_discriminant_ne_zero
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p) (hp7 : p ≠ 7) :
    letI : Fact p.Prime := ⟨hp⟩
    (shortWeierstrassSeven (ZMod p)).Δ ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [shortWeierstrassSeven_discriminant]
  have hsmall (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))
  have h2 : (2 : ZMod p) ≠ 0 := by simpa only [Nat.cast_ofNat] using hsmall 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa only [Nat.cast_ofNat] using hsmall 3 (by decide) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp (by simpa only [Nat.cast_ofNat] using h)
    exact ((Nat.dvd_prime Nat.prime_seven).mp hd).elim hp.ne_one hp7
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
    (pow_ne_zero _ h7))

theorem short_curve_nonsingular
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0) {x y : K} (h : y ^ 2 = x ^ 3 + 7) :
    (shortWeierstrassSeven K).toAffine.Nonsingular x y := by
  apply ((shortWeierstrassSeven K).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
  simpa [equation_iff, shortWeierstrassSeven] using h

/-- The projective point with homogeneous coordinates `[x : y : 1]`. -/
noncomputable def shortWeierstrassSevenPoint
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0) {x y : K} (h : y ^ 2 = x ^ 3 + 7) :
    (shortWeierstrassSeven K).toProjective.Point :=
  WeierstrassCurve.Projective.Point.fromAffine (.some x y (short_curve_nonsingular hΔ h))

theorem short_curve_norm_eq (a b : K[X]) :
    Algebra.norm K[X] (affinePolynomialFunction (shortWeierstrassSeven K).toAffine a b) =
      a ^ 2 - (X ^ 3 + C (7 : K)) * b ^ 2 := by
  rw [affinePolynomialFunction, CoordinateRing.norm_smul_basis]
  simp [shortWeierstrassSeven, mul_comm]

theorem short_curve_norm (c : Fin 5 → K) :
    Algebra.norm K[X] (affinePolynomialFunction (shortWeierstrassSeven K).toAffine
        (Targets.conicA c) (Targets.conicB c)) = conicNorm c :=
  short_curve_norm_eq (Targets.conicA c) (Targets.conicB c)

private theorem conic_norm_degree (c : Fin 5 → K) (f : K[X]) (r : K)
    (hm : f.Monic) (hdeg : f.natDegree = 5) (hnorm : conicNorm c = (X - C r) * f) :
    conicNorm c ≠ 0 ∧ (conicNorm c).natDegree = Fintype.card (Fin 6) := by
  rw [hnorm]
  exact ⟨mul_ne_zero (X_sub_C_ne_zero r) hm.ne_zero, by
    rw [natDegree_mul (X_sub_C_ne_zero r) hm.ne_zero, natDegree_X_sub_C, hdeg, Fintype.card_fin]⟩

/-- The ideal of the affine zeros of the actual conic function consists of
the six point ideals, each occurring once. -/
theorem conic_affine_zero_ideal (hΔ : (shortWeierstrassSeven K).Δ ≠ 0)
    (c : Fin 5 → K) (f : K[X]) (r : K)
    (hm : f.Monic) (hdeg : f.natDegree = 5) (hnorm : conicNorm c = (X - C r) * f)
    (x y : Fin 6 → K) (hx : Function.Injective x)
    (hpts : ∀ i, y i ^ 2 = x i ^ 3 + 7)
    (hinc : ∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0) :
    Ideal.span (Set.singleton (affinePolynomialFunction (shortWeierstrassSeven K).toAffine
        (Targets.conicA c) (Targets.conicB c))) =
      ∏ i, CoordinateRing.XYIdeal (shortWeierstrassSeven K).toAffine (x i) (C (y i)) := by
  have ⟨h0, hn⟩ := conic_norm_degree c f r hm hdeg hnorm
  exact affine_incidence_ideal_factorization _ _ _ x y hx (fun i => short_curve_nonsingular hΔ (hpts i))
    hinc (by rwa [short_curve_norm]) (by rwa [short_curve_norm])

private theorem conic_projective_incidence_sum_zero [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0) (c : Fin 5 → K) (f : K[X]) (r : K)
    (hm : f.Monic) (hdeg : f.natDegree = 5) (hnorm : conicNorm c = (X - C r) * f)
    (x y : Fin 6 → K) (hx : Function.Injective x) (hpts : ∀ i, y i ^ 2 = x i ^ 3 + 7)
    (hinc : ∀ i, (Targets.conicA c).eval (x i) + (Targets.conicB c).eval (x i) * y i = 0) :
    (∑ i, shortWeierstrassSevenPoint hΔ (hpts i)) =
      (0 : (shortWeierstrassSeven K).toProjective.Point) := by
  have ⟨h0, hn⟩ := conic_norm_degree c f r hm hdeg hnorm
  have ha := affine_incidence_points_sum_zero (shortWeierstrassSeven K).toAffine
    (Targets.conicA c) (Targets.conicB c) x y hx (fun i => short_curve_nonsingular hΔ (hpts i))
    hinc (by rwa [short_curve_norm]) (by rwa [short_curve_norm])
  let e := (WeierstrassCurve.Projective.Point.toAffineAddEquiv
    (shortWeierstrassSeven K).toProjective).symm
  change (∑ i, e (Point.some (x i) (y i) (short_curve_nonsingular hΔ (hpts i)))) = 0
  simpa only [map_sum, map_zero] using congrArg e ha

private theorem split_projective_incidence_sum [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0)
    {r y₀ : K} {x y : Fin 5 → K} (h₀ : y₀ ^ 2 = r ^ 3 + 7)
    (ht : ∀ i, y i ^ 2 = x i ^ 3 + 7)
    (h₆ : ∀ i : Fin 6, (Fin.cons y₀ y : Fin 6 → K) i ^ 2 = (Fin.cons r x : Fin 6 → K) i ^ 3 + 7)
    (hz : (∑ i, shortWeierstrassSevenPoint hΔ (h₆ i)) = 0) :
    (∑ i, shortWeierstrassSevenPoint hΔ (ht i)) = -shortWeierstrassSevenPoint hΔ h₀ := by
  rw [Fin.sum_univ_succ] at hz
  have hhead : shortWeierstrassSevenPoint hΔ (h₆ 0) = shortWeierstrassSevenPoint hΔ h₀ := by
    unfold shortWeierstrassSevenPoint
    apply congrArg WeierstrassCurve.Projective.Point.fromAffine
    simp only [Fin.cons_zero]
  have htail (i : Fin 5) : shortWeierstrassSevenPoint hΔ (h₆ i.succ) =
      shortWeierstrassSevenPoint hΔ (ht i) := by
    unfold shortWeierstrassSevenPoint
    apply congrArg WeierstrassCurve.Projective.Point.fromAffine
    simp only [Fin.cons_succ]
  simp only [hhead, htail] at hz
  exact eq_neg_of_add_eq_zero_right hz

/-- For a supplied ordering of the five residual roots, their conic-signed points
sum to the negative signed anchor. -/
theorem norm_residual_points_sum_of_roots [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0) (c : Fin 5 → K) (f : K[X])
    (hm : f.Monic) (hsq : Squarefree f) (hdeg : f.natDegree = 5)
    (x : Fin 5 → K) (hx : Function.Injective x) (hfactor : f = Targets.splitPoly x)
    (r y₀ : K) (hr : f.eval r ≠ 0) (hy₀ : y₀ ^ 2 = r ^ 3 + 7)
    (hanchor : (Targets.conicA c).eval r + (Targets.conicB c).eval r * y₀ = 0)
    (hnorm : conicNorm c = (X - C r) * f) :
    let y (i : Fin 5) := signedOrdinate (Targets.conicA c) (Targets.conicB c) (x i)
    Function.Injective (Fin.cons r x) ∧
      ∃ hy : ∀ i, y i ^ 2 = x i ^ 3 + 7,
        (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = -shortWeierstrassSevenPoint hΔ hy₀ := by
  obtain ⟨_, _, _, hx₆, hpts, hinc⟩ :=
    norm_incidences_of_roots c f x hx hfactor hsq r y₀ hr hy₀ hanchor hnorm
  let y (i : Fin 5) := signedOrdinate (Targets.conicA c) (Targets.conicB c) (x i)
  let xs : Fin 6 → K := Fin.cons r x
  let ys : Fin 6 → K := Fin.cons y₀ y
  have hz := conic_projective_incidence_sum_zero hΔ c f r hm hdeg hnorm xs ys hx₆ hpts hinc
  have hy (i : Fin 5) : y i ^ 2 = x i ^ 3 + 7 := hpts i.succ
  exact ⟨hx₆, hy, split_projective_incidence_sum hΔ hy₀ hy hpts hz⟩

/-- The residual points add to the negative of the signed anchor in the
projective elliptic group. -/
theorem norm_residual_points_sum [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0) (c : Fin 5 → K) (f : K[X])
    (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f) (hdeg : f.natDegree = 5)
    (r y₀ : K) (hr : f.eval r ≠ 0) (hy₀ : y₀ ^ 2 = r ^ 3 + 7)
    (hanchor : (Targets.conicA c).eval r + (Targets.conicB c).eval r * y₀ = 0)
    (hnorm : conicNorm c = (X - C r) * f) :
    ∃ x : Fin 5 → K, f = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      let y (i : Fin 5) := signedOrdinate (Targets.conicA c) (Targets.conicB c) (x i)
      ∃ hy : ∀ i, y i ^ 2 = x i ^ 3 + 7,
        (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = -shortWeierstrassSevenPoint hΔ hy₀ := by
  obtain ⟨x, hx, hfactor, _⟩ := monic_split_squarefree_root_enumeration hm hs hsq hdeg
  exact ⟨x, hfactor,
    norm_residual_points_sum_of_roots hΔ c f hm hsq hdeg x hx hfactor r y₀ hr hy₀ hanchor hnorm⟩

theorem short_curve_point_neg [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0)
    {r y : K} (hy : y ^ 2 = r ^ 3 + 7) (hny : (-y) ^ 2 = r ^ 3 + 7) :
    shortWeierstrassSevenPoint hΔ hny = -shortWeierstrassSevenPoint hΔ hy := by
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv (shortWeierstrassSeven K).toProjective
  change e.symm (Point.some r (-y) (short_curve_nonsingular hΔ hny)) =
    -e.symm (Point.some r y (short_curve_nonsingular hΔ hy))
  rw [← map_neg]
  apply congrArg e.symm
  rw [Point.neg_some]
  simp [shortWeierstrassSeven]

/-- Imposing the incidence at the negative of the target fixes the sign
of the residual group sum. Every residual abscissa is a root of any
multiple of the residual quintic. -/
theorem norm_residual_points_sum_target [DecidableEq K]
    (hΔ : (shortWeierstrassSeven K).Δ ≠ 0) (c : Fin 5 → K) (f : K[X])
    (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f) (hdeg : f.natDegree = 5)
    (r yR : K) (hr : f.eval r ≠ 0) (hyR : yR ^ 2 = r ^ 3 + 7)
    (hanchor : (Targets.conicA c).eval r - yR * (Targets.conicB c).eval r = 0)
    (hnorm : conicNorm c = (X - C r) * f) :
    ∃ x : Fin 5 → K, f = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      (∀ H : K[X], f ∣ H → ∀ i, H.IsRoot (x i)) ∧
      let y (i : Fin 5) := signedOrdinate (Targets.conicA c) (Targets.conicB c) (x i)
      ∃ hy : ∀ i, y i ^ 2 = x i ^ 3 + 7,
        (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = shortWeierstrassSevenPoint hΔ hyR := by
  have hcurve : (-yR) ^ 2 = r ^ 3 + 7 := by simpa only [neg_sq] using hyR
  have hinc : (Targets.conicA c).eval r + (Targets.conicB c).eval r * (-yR) = 0 := by
    simpa only [mul_neg, neg_mul, sub_eq_add_neg, mul_comm] using hanchor
  obtain ⟨x, hfactor, hx, hy, hsum⟩ :=
    norm_residual_points_sum hΔ c f hm hs hsq hdeg r (-yR) hr hcurve hinc hnorm
  refine ⟨x, hfactor, hx, ?_, hy, ?_⟩
  · intro H hdvd i
    apply dvd_iff_isRoot.mp
    apply dvd_trans _ hdvd
    rw [hfactor, Targets.splitPoly]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  · simpa only [short_curve_point_neg hΔ hyR hcurve, neg_neg] using hsum

/-- The prime-field wrapper reconstructs five signed points from the norm.
Their abscissae are roots of the ambient polynomial, and their sum in the
projective curve group over the prime field is the target. -/
theorem norm_quintic_relation_soundness
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p) (hp7 : p ≠ 7)
    {L : Type*} [Field L] [Algebra (ZMod p) L]
    (f H : (ZMod p)[X]) (hm : f.Monic) (hdeg : f.natDegree = 5) (hdvd : f ∣ H)
    (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0)
    (htrace : Algebra.trace (ZMod p) (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p))
    (r yR : ZMod p) (hyR : yR ^ 2 = r ^ 3 + 7) (hr : f.eval r ≠ 0)
    (c : Fin 5 → L)
    (hanchor : (Targets.conicA c).eval (algebraMap (ZMod p) L r) -
      algebraMap (ZMod p) L yR * (Targets.conicB c).eval (algebraMap (ZMod p) L r) = 0)
    (hnorm : conicNorm c = (X - C (algebraMap (ZMod p) L r)) * f.map (algebraMap (ZMod p) L)) :
    letI : Fact p.Prime := ⟨hp⟩
    let hΔ := shortWeierstrassSeven_discriminant_ne_zero p hp hp5 hp7
    let ι := algebraMap (ZMod p) L
    ∃ (x y d : Fin 5 → ZMod p),
      f = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      (∀ j, ι (d j) = c j) ∧ (∀ i, H.IsRoot (x i)) ∧
      (∀ i, y i ≠ 0 ∧
        y i = signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i) ∧
        ι (y i) = signedOrdinate (Targets.conicA c) (Targets.conicB c) (ι (x i))) ∧
      ∃ hy : ∀ i, y i ^ 2 = x i ^ 3 + 7,
        (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = shortWeierstrassSevenPoint hΔ hyR := by
  have : Fact p.Prime := ⟨hp⟩
  let ι := algebraMap (ZMod p) L
  let hΔ := shortWeierstrassSeven_discriminant_ne_zero p hp hp5 hp7
  have hcurve : (-yR) ^ 2 = r ^ 3 + 7 := by simpa only [neg_sq] using hyR
  have hinc : (Targets.conicA c).eval (ι r) + (Targets.conicB c).eval (ι r) * ι (-yR) = 0 := by
    change (Targets.conicA c).eval (ι r) - ι yR * (Targets.conicB c).eval (ι r) = 0 at hanchor
    simpa only [map_neg, mul_neg, neg_mul, sub_eq_add_neg, mul_comm] using hanchor
  obtain ⟨x, y, d, hfactor, hx₆, hd, hH, hy, hsign, hn, ha⟩ :=
    norm_quintic_coefficients_descend p hp hp5 f H hm hdeg hdvd hHs hHsq hHnz htrace
      r (-yR) hcurve hr c hinc hnorm
  have hx : Function.Injective x := hx₆.comp (Fin.succ_injective 5)
  have hY : y = fun i => signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i) := funext hsign
  subst y
  obtain ⟨_, hy', hsum⟩ := norm_residual_points_sum_of_roots hΔ d f hm
    (hHsq.squarefree_of_dvd hdvd) hdeg x hx hfactor r (-yR) hr hcurve ha hn
  refine ⟨x, _, d, hfactor, hx₆, hd, hH, fun i => ⟨(hy i).2.1, rfl, (hy i).2.2⟩, hy', ?_⟩
  simpa only [short_curve_point_neg hΔ hyR hcurve, neg_neg] using hsum

/-- Extension-supplied version of `norm_quintic_relation_soundness`: the residual
quintic `f` may be supplied initially over the field extension `L` as a monic divisor
of `H.map ι`, with the trace test evaluated over `L`. Both `f` and `c` descend to
`ZMod p`, reconstructing five prime-field factor-base points summing to the target. -/
theorem norm_quintic_relation_soundness_ext
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p) (hp7 : p ≠ 7)
    {L : Type*} [Field L] [Algebra (ZMod p) L]
    (H : (ZMod p)[X]) (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0)
    (f : L[X]) (hm : f.Monic) (hdeg : f.natDegree = 5)
    (hdvd : f ∣ H.map (algebraMap (ZMod p) L))
    (htrace : Algebra.trace L (AdjoinRoot f)
      (AdjoinRoot.mk f (X ^ 3 + C (7 : L)) ^ ((p - 1) / 2)) = (5 : L))
    (r yR : ZMod p) (hyR : yR ^ 2 = r ^ 3 + 7)
    (hr : f.eval (algebraMap (ZMod p) L r) ≠ 0)
    (c : Fin 5 → L)
    (hanchor : (Targets.conicA c).eval (algebraMap (ZMod p) L r) -
      algebraMap (ZMod p) L yR * (Targets.conicB c).eval (algebraMap (ZMod p) L r) = 0)
    (hnorm : conicNorm c = (X - C (algebraMap (ZMod p) L r)) * f) :
    letI : Fact p.Prime := ⟨hp⟩
    let hΔ := shortWeierstrassSeven_discriminant_ne_zero p hp hp5 hp7
    let ι := algebraMap (ZMod p) L
    ∃ (f₀ : (ZMod p)[X]) (x y d : Fin 5 → ZMod p),
      f₀.Monic ∧ f₀.natDegree = 5 ∧ f₀ ∣ H ∧ f₀.map ι = f ∧
      f₀ = Targets.splitPoly x ∧ Function.Injective (Fin.cons r x) ∧
      (∀ j, ι (d j) = c j) ∧ (∀ i, H.IsRoot (x i)) ∧
      (∀ i, y i ≠ 0 ∧
        y i = signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i) ∧
        ι (y i) = signedOrdinate (Targets.conicA c) (Targets.conicB c) (ι (x i))) ∧
      ∃ hy : ∀ i, y i ^ 2 = x i ^ 3 + 7,
        (∑ i, shortWeierstrassSevenPoint hΔ (hy i)) = shortWeierstrassSevenPoint hΔ hyR := by
  have : Fact p.Prime := ⟨hp⟩
  let ι := algebraMap (ZMod p) L
  let hΔ := shortWeierstrassSeven_discriminant_ne_zero p hp hp5 hp7
  have hcurve : (-yR) ^ 2 = r ^ 3 + 7 := by simpa only [neg_sq] using hyR
  have hinc : (Targets.conicA c).eval (ι r) + (Targets.conicB c).eval (ι r) * ι (-yR) = 0 := by
    change (Targets.conicA c).eval (ι r) - ι yR * (Targets.conicB c).eval (ι r) = 0 at hanchor
    simpa only [map_neg, mul_neg, neg_mul, sub_eq_add_neg, mul_comm] using hanchor
  obtain ⟨f₀, x, y, d, hm₀, hdeg₀, hdvd₀, hmap₀, hfactor, hx₆, hd, hH, hy, hsign, hn, ha⟩ :=
    norm_quintic_coefficients_descend_ext p hp hp5 H hHs hHsq hHnz f hm hdeg hdvd htrace
      r (-yR) hcurve hr c hinc hnorm
  have hx : Function.Injective x := hx₆.comp (Fin.succ_injective 5)
  have hY : y = fun i => signedOrdinate (Targets.conicA d) (Targets.conicB d) (x i) := funext hsign
  subst y
  have hr₀ : f₀.eval r ≠ 0 := by
    intro h
    apply hr
    rw [← hmap₀, eval_map_apply, h, map_zero]
  obtain ⟨_, hy', hsum⟩ := norm_residual_points_sum_of_roots hΔ d f₀ hm₀
    (hHsq.squarefree_of_dvd hdvd₀) hdeg₀ x hx hfactor r (-yR) hr₀ hcurve ha hn
  refine ⟨f₀, x, _, d, hm₀, hdeg₀, hdvd₀, hmap₀, hfactor, hx₆, hd, hH,
    fun i => ⟨(hy i).2.1, rfl, (hy i).2.2⟩, hy', ?_⟩
  simpa only [short_curve_point_neg hΔ hyR hcurve, neg_neg] using hsum

end TraceCriterion.Results
