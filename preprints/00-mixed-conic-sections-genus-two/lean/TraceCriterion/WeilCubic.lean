import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TraceCriterion.AffineZeros
import TraceCriterion.NormIncidence
import TraceCriterion.RelationSoundness

open Polynomial
open scoped BigOperators

namespace TraceCriterion.Results

open WeierstrassCurve.Affine

/-- The short Weierstrass model `Y²Z = X³ + bZ³` over an arbitrary field `K`. -/
def shortWeierstrass {K : Type*} [Field K] (b : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, 0, b⟩

theorem shortWeierstrass_discriminant {K : Type*} [Field K] (b : K) :
    (shortWeierstrass b).Δ = -((2 : K) ^ 4 * (3 : K) ^ 3 * b ^ 2) := by
  simp [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem shortWeierstrass_nonsingular {K : Type*} [Field K] {b : K}
    (hΔ : (shortWeierstrass b).Δ ≠ 0) {x y : K} (h : y ^ 2 = x ^ 3 + b) :
    (shortWeierstrass b).toAffine.Nonsingular x y := by
  apply ((shortWeierstrass b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
  simpa [equation_iff, shortWeierstrass] using h

/-- The projective point `[x : y : 1]` on `Y²Z = X³ + bZ³`. -/
noncomputable def shortWeierstrassPoint {K : Type*} [Field K] {b : K}
    (hΔ : (shortWeierstrass b).Δ ≠ 0) {x y : K} (h : y ^ 2 = x ^ 3 + b) :
    (shortWeierstrass b).toProjective.Point :=
  WeierstrassCurve.Projective.Point.fromAffine (.some x y (shortWeierstrass_nonsingular hΔ h))

theorem shortWeierstrass_point_neg {K : Type*} [Field K] [DecidableEq K] {b : K}
    (hΔ : (shortWeierstrass b).Δ ≠ 0)
    {r y : K} (hy : y ^ 2 = r ^ 3 + b) (hny : (-y) ^ 2 = r ^ 3 + b) :
    shortWeierstrassPoint hΔ hny = -shortWeierstrassPoint hΔ hy := by
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv (shortWeierstrass b).toProjective
  change e.symm (Point.some r (-y) (shortWeierstrass_nonsingular hΔ hny)) =
    -e.symm (Point.some r y (shortWeierstrass_nonsingular hΔ hy))
  rw [← map_neg]
  apply congrArg e.symm
  rw [Point.neg_some]
  simp [shortWeierstrass]

/-- The quadratic `a(X) = X² + a₁X + a₀` in the `L(4O)` Weil-descent chart. -/
noncomputable def cubicConicA {K : Type*} [Field K] (a₁ a₀ : K) : K[X] :=
  X ^ 2 + C a₁ * X + C a₀

/-- The constant `b(X) = b₀` in the `L(4O)` Weil-descent chart. -/
noncomputable def cubicConicB {K : Type*} [Field K] (b₀ : K) : K[X] :=
  C b₀

/-- The degree-four norm polynomial `a(X)² - (X³ + b)b₀²`. -/
noncomputable def cubicConicNorm {K : Type*} [Field K] (b a₁ a₀ b₀ : K) : K[X] :=
  cubicConicA a₁ a₀ ^ 2 - (X ^ 3 + C b) * cubicConicB b₀ ^ 2

private theorem shortWeierstrass_norm_eq {K : Type*} [Field K] (b : K) (a f : K[X]) :
    Algebra.norm K[X] (affinePolynomialFunction (shortWeierstrass b).toAffine a f) =
      a ^ 2 - (X ^ 3 + C b) * f ^ 2 := by
  rw [affinePolynomialFunction, CoordinateRing.norm_smul_basis]
  simp [shortWeierstrass, mul_comm]

/-- Soundness of the `L(4O)` cubic Weil-descent relation over an arbitrary field
extension `L / F`. Given a monic split squarefree cubic `C₀ ∈ F[X]` and an `L`-rational
divisor function `a(X) + b₀Y` vanishing at `-R` whose norm factors as `(X - r) * C₀.map ι`,
the denominator `b₀` is nonzero and the three reconstructed points with base-field
abscissae `x : Fin 3 → F` sum to `R` in the projective elliptic-curve group over `L`. -/
theorem weil_cubic_relation_soundness {F L : Type*} [Field F] [Field L] [DecidableEq L]
    [Algebra F L] {b : L} (hΔ : (shortWeierstrass b).Δ ≠ 0)
    (C₀ : F[X]) (hm : C₀.Monic) (hs : C₀.Splits) (hsq : Squarefree C₀) (hdeg : C₀.natDegree = 3)
    (r yR : L) (hyR : yR ^ 2 = r ^ 3 + b)
    (hr : (C₀.map (algebraMap F L)).eval r ≠ 0)
    (a₁ a₀ b₀ : L)
    (hanchor : (cubicConicA a₁ a₀).eval r - yR * b₀ = 0)
    (hnorm : cubicConicNorm b a₁ a₀ b₀ = (X - C r) * C₀.map (algebraMap F L)) :
    let ι := algebraMap F L
    b₀ ≠ 0 ∧
      ∃ x : Fin 3 → F,
        C₀ = Targets.splitPoly x ∧
        Function.Injective (Fin.cons r (ι ∘ x)) ∧
        let y (i : Fin 3) := -((ι (x i)) ^ 2 + a₁ * ι (x i) + a₀) / b₀
        ∃ hy : ∀ i, y i ^ 2 = (ι (x i)) ^ 3 + b,
          (∑ i : Fin 3, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR := by
  let ι := algebraMap F L
  obtain ⟨x, hx, hfactor, _⟩ := monic_split_squarefree_root_enumeration hm hs hsq hdeg
  let xL : Fin 3 → L := ι ∘ x
  have hxL : Function.Injective xL := ι.injective.comp hx
  have hfactorL : C₀.map ι = Targets.splitPoly xL := by
    rw [hfactor]
    simp [Targets.splitPoly, Polynomial.map_prod, xL]
  have hsqL : Squarefree (C₀.map ι) := by
    rw [hfactorL, Targets.splitPoly]
    exact (separable_prod_X_sub_C_iff.mpr hxL).squarefree
  have hNsq : Squarefree (cubicConicNorm b a₁ a₀ b₀) :=
    hnorm ▸ squarefree_mul_X_sub_C_of_eval_ne_zero hsqL hr
  have hNroot₀ : (cubicConicNorm b a₁ a₀ b₀).IsRoot r := by
    rw [hnorm]
    simp only [IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hb₀ : b₀ ≠ 0 := by
    simpa only [cubicConicB, eval_C] using squarefree_norm_root_b_ne_zero hNsq hNroot₀
  have hxroot (i : Fin 3) : (C₀.map ι).IsRoot (xL i) := by
    apply dvd_iff_isRoot.mp
    rw [hfactorL, Targets.splitPoly]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hNroot (i : Fin 3) : (cubicConicNorm b a₁ a₀ b₀).IsRoot (xL i) := by
    rw [hnorm, IsRoot.def, eval_mul]
    change (X - C r).eval (xL i) * (C₀.map ι).eval (xL i) = 0
    rw [show (C₀.map ι).eval (xL i) = 0 from hxroot i, mul_zero]
  have hrange : r ∉ Set.range xL := by
    rintro ⟨i, hi⟩
    exact hr (hi ▸ hxroot i)
  have hx₄ : Function.Injective (Fin.cons r xL) := Fin.cons_injective_of_injective hrange hxL
  have hsign (i : Fin 3) := norm_root_signed_incidence hNsq (hNroot i)
  let y (i : Fin 3) : L := -((xL i) ^ 2 + a₁ * xL i + a₀) / b₀
  have hy_eq (i : Fin 3) : y i = signedOrdinate (cubicConicA a₁ a₀) (cubicConicB b₀) (xL i) := by
    simp [y, signedOrdinate, cubicConicA, cubicConicB]
  have hy (i : Fin 3) : y i ^ 2 = (xL i) ^ 3 + b := by
    rw [hy_eq i]
    simpa only [eval_add, eval_pow, eval_X, eval_C] using (hsign i).2.1
  have hyNeg : (-yR) ^ 2 = r ^ 3 + b := by simpa only [neg_sq] using hyR
  let xs : Fin 4 → L := Fin.cons r xL
  let ys : Fin 4 → L := Fin.cons (-yR) y
  have hpts (i : Fin 4) : ys i ^ 2 = xs i ^ 3 + b := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hyNeg
    · exact hy j
  have hinc (i : Fin 4) :
      (cubicConicA a₁ a₀).eval (xs i) + (cubicConicB b₀).eval (xs i) * ys i = 0 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (cubicConicA a₁ a₀).eval r + (cubicConicB b₀).eval r * (-yR) = 0
      simp only [cubicConicB, eval_C]
      simpa only [mul_neg, neg_mul, sub_eq_add_neg, mul_comm] using hanchor
    · change (cubicConicA a₁ a₀).eval (xL j) + (cubicConicB b₀).eval (xL j) * y j = 0
      rw [hy_eq j]
      exact (hsign j).2.2
  have hmL : (C₀.map ι).Monic := hm.map ι
  have hdegL : (C₀.map ι).natDegree = 3 := by
    rw [natDegree_map_eq_of_injective ι.injective, hdeg]
  have hnormNe : cubicConicNorm b a₁ a₀ b₀ ≠ 0 := by
    rw [hnorm]
    exact mul_ne_zero (X_sub_C_ne_zero r) hmL.ne_zero
  have hnormDeg : (cubicConicNorm b a₁ a₀ b₀).natDegree = Fintype.card (Fin 4) := by
    rw [hnorm, natDegree_mul (X_sub_C_ne_zero r) hmL.ne_zero, natDegree_X_sub_C, hdegL,
      Fintype.card_fin]
  have ha := affine_incidence_points_sum_zero (shortWeierstrass b).toAffine
    (cubicConicA a₁ a₀) (cubicConicB b₀) xs ys hx₄
    (fun i => shortWeierstrass_nonsingular hΔ (hpts i)) hinc
    (by rwa [shortWeierstrass_norm_eq]) (by rwa [shortWeierstrass_norm_eq])
  let e := (WeierstrassCurve.Projective.Point.toAffineAddEquiv (shortWeierstrass b).toProjective).symm
  have hzero : (∑ i : Fin 4, shortWeierstrassPoint hΔ (hpts i)) = 0 := by
    change (∑ i : Fin 4, e (Point.some (xs i) (ys i) (shortWeierstrass_nonsingular hΔ (hpts i)))) = 0
    simpa only [map_sum, map_zero] using congrArg e ha
  rw [Fin.sum_univ_succ] at hzero
  have hhead : shortWeierstrassPoint hΔ (hpts 0) = -shortWeierstrassPoint hΔ hyR :=
    shortWeierstrass_point_neg hΔ hyR hyNeg
  have htail (i : Fin 3) : shortWeierstrassPoint hΔ (hpts i.succ) =
      shortWeierstrassPoint hΔ (hy i) := rfl
  simp only [hhead, htail] at hzero
  have hsum : (∑ i : Fin 3, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR := by
    simpa only [neg_neg] using eq_neg_of_add_eq_zero_right hzero
  exact ⟨hb₀, x, hfactor, hx₄, hy, hsum⟩

/-- Uniqueness of the normalized `L(4O)` divisor function `a(X) + b₀Y` through
four points on `y² = x³ + b` with distinct abscissae. -/
theorem four_point_cubic_uniqueness {K : Type*} [Field K] {b : K}
    (x y : Fin 4 → K) (hx : Function.Injective x) (hcurve : ∀ i, y i ^ 2 = x i ^ 3 + b)
    (a₁ a₀ b₀ a₁' a₀' b₀' : K)
    (hc : ∀ i, (cubicConicA a₁ a₀).eval (x i) + b₀ * y i = 0)
    (hd : ∀ i, (cubicConicA a₁' a₀').eval (x i) + b₀' * y i = 0) :
    a₁ = a₁' ∧ a₀ = a₀' ∧ b₀ = b₀' := by
  let d₁ := a₁ - a₁'
  let d₀ := a₀ - a₀'
  let db := b₀ - b₀'
  let u : K[X] := C d₁ * X + C d₀
  let v : K[X] := C db
  let N := u ^ 2 - (X ^ 3 + C b) * v ^ 2
  have hu : u = cubicConicA a₁ a₀ - cubicConicA a₁' a₀' := by
    simp only [u, d₁, d₀, cubicConicA, map_sub]
    ring
  have hroot (i : Fin 4) : N.eval (x i) = 0 := by
    have hdiff : u.eval (x i) + db * y i = 0 := by
      rw [hu, eval_sub]
      linear_combination (hc i) - (hd i)
    have heval : u.eval (x i) = -(db * y i) := by linear_combination hdiff
    have hcubic : (X ^ 3 + C b).eval (x i) = y i ^ 2 := by
      simpa only [eval_add, eval_pow, eval_X, eval_C] using (hcurve i).symm
    change (u ^ 2 - (X ^ 3 + C b) * v ^ 2).eval (x i) = 0
    rw [eval_sub, eval_mul, eval_pow, eval_pow, heval, hcubic]
    simp only [v, eval_C]
    ring
  have hdegree : N.natDegree < Fintype.card (Fin 4) := by
    simp only [Fintype.card_fin]
    dsimp only [N, u, v]
    compute_degree!
  have hzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero N hx hroot hdegree
  have hexpand : N =
      C (-(db ^ 2)) * X ^ 3 +
      C (d₁ ^ 2) * X ^ 2 +
      C (2 * d₁ * d₀) * X +
      C (d₀ ^ 2 - b * db ^ 2) := by
    simp only [N, u, v, map_neg, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hcoeff (n : ℕ) : N.coeff n = 0 := by rw [hzero, coeff_zero]
  simp only [hexpand, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hcoeff
  have hdb : db = 0 := by simpa [pow_two] using hcoeff 3
  have hd₁ : d₁ = 0 := by simpa [pow_two] using hcoeff 2
  have hd₀ : d₀ = 0 := by simpa [hdb, pow_two] using hcoeff 0
  exact ⟨sub_eq_zero.mp hd₁, sub_eq_zero.mp hd₀, sub_eq_zero.mp hdb⟩

private theorem cubic_generator_degrees {K : Type*} [Field K] {b : K} (a f : K[X])
    (hN : a ^ 2 - (X ^ 3 + C b) * f ^ 2 ≠ 0)
    (hdeg : (a ^ 2 - (X ^ 3 + C b) * f ^ 2).natDegree = 4) :
    a.natDegree = 2 ∧ f.natDegree = 0 := by
  let W : WeierstrassCurve.Affine K := ⟨0, 0, 0, 0, b⟩
  have hnorm := CoordinateRing.degree_norm_smul_basis (W' := W) a f
  rw [CoordinateRing.norm_smul_basis] at hnorm
  simp only [W, map_zero, zero_mul, add_zero, mul_zero, sub_zero, mul_comm (f ^ 2)] at hnorm
  have hweighted : max (2 • a.degree) (2 • f.degree + 3) = (4 : WithBot ℕ) := by
    rw [← hnorm, degree_eq_natDegree hN, hdeg]
    rfl
  have hfweighted : f.natDegree = 0 ∧ 2 • f.degree + 3 < (4 : WithBot ℕ) := by
    by_cases hf : f = 0
    · simpa [hf] using WithBot.bot_lt_coe (4 : ℕ)
    have hfcast : 2 • f.degree + 3 = (↑(f.natDegree + f.natDegree + 3) : WithBot ℕ) := by
      rw [two_nsmul, degree_eq_natDegree hf]
      rfl
    have hf_le := le_max_right (2 • a.degree) (2 • f.degree + 3)
    rw [hweighted, hfcast] at hf_le
    have hf_nat : f.natDegree + f.natDegree + 3 ≤ 4 := WithBot.coe_le_coe.mp hf_le
    have hf_lt : f.natDegree + f.natDegree + 3 < 4 := by omega
    rw [hfcast]
    exact ⟨by omega, WithBot.coe_lt_coe.mpr hf_lt⟩
  have haf : 2 • f.degree + 3 ≤ 2 • a.degree := by
    by_contra! h
    rw [max_eq_right h.le] at hweighted
    exact hfweighted.2.ne hweighted
  rw [max_eq_left haf] at hweighted
  have ha : a ≠ 0 := by
    intro ha
    simp [ha] at hweighted
  rw [two_nsmul, degree_eq_natDegree ha] at hweighted
  have ha_nat : a.natDegree + a.natDegree = 4 := WithBot.coe_injective hweighted
  exact ⟨by omega, hfweighted.1⟩

/-- Converse for the `L(4O)` cubic Weil-descent chart: any 3-point projective group
relation `∑ P_i = R` over `L` whose three abscissae lie in the base field `F` and are
distinct from each other and from `r` admits a unique normalized `L(4O)` divisor
function `a(X) + b₀Y` with the signed incidences, base-field cubic norm factorization,
and nonzero denominator `b₀`. -/
theorem weil_cubic_relation_converse {F L : Type*} [Field F] [Field L] [DecidableEq L]
    [Algebra F L] {b : L} (hΔ : (shortWeierstrass b).Δ ≠ 0)
    (x : Fin 3 → F) (y : Fin 3 → L) (r yR : L)
    (hx : Function.Injective (Fin.cons r (algebraMap F L ∘ x)))
    (hy : ∀ i, y i ^ 2 = (algebraMap F L (x i)) ^ 3 + b)
    (hyR : yR ^ 2 = r ^ 3 + b)
    (hsum : (∑ i : Fin 3, shortWeierstrassPoint hΔ (hy i)) = shortWeierstrassPoint hΔ hyR) :
    let ι := algebraMap F L
    ∃! p : L × L × L,
      (cubicConicA p.1 p.2.1).eval r - yR * p.2.2 = 0 ∧
      (∀ i, (cubicConicA p.1 p.2.1).eval (ι (x i)) + p.2.2 * y i = 0) ∧
      cubicConicNorm b p.1 p.2.1 p.2.2 = (X - C r) * (Targets.splitPoly x).map ι ∧
      p.2.2 ≠ 0 ∧
      ∀ i, y i = -((ι (x i)) ^ 2 + p.1 * ι (x i) + p.2.1) / p.2.2 := by
  let ι := algebraMap F L
  let xL : Fin 3 → L := ι ∘ x
  let xs : Fin 4 → L := Fin.cons r xL
  let ys : Fin 4 → L := Fin.cons (-yR) y
  have hyNeg : (-yR) ^ 2 = r ^ 3 + b := by simpa only [neg_sq] using hyR
  have hpts (i : Fin 4) : ys i ^ 2 = xs i ^ 3 + b := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hyNeg
    · exact hy j
  have hzero : (∑ i : Fin 4, shortWeierstrassPoint hΔ (hpts i)) = 0 := by
    rw [Fin.sum_univ_succ]
    have hhead : shortWeierstrassPoint hΔ (hpts 0) = -shortWeierstrassPoint hΔ hyR :=
      shortWeierstrass_point_neg hΔ hyR hyNeg
    have htail (i : Fin 3) : shortWeierstrassPoint hΔ (hpts i.succ) =
        shortWeierstrassPoint hΔ (hy i) := rfl
    simp only [hhead, htail, hsum, neg_add_cancel]
  let W := (shortWeierstrass b).toAffine
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv (shortWeierstrass b).toProjective
  have hnonsing (i : Fin 4) : W.Nonsingular (xs i) (ys i) := shortWeierstrass_nonsingular hΔ (hpts i)
  have hAffine : (∑ i : Fin 4, Point.some (xs i) (ys i) (hnonsing i)) = (0 : W.Point) := by
    have he := congrArg e hzero
    rw [map_sum, map_zero] at he
    change (∑ i : Fin 4, e (e.symm (Point.some (xs i) (ys i) (hnonsing i)))) = 0 at he
    simpa only [AddEquiv.apply_symm_apply] using he
  obtain ⟨a, f, hnonzero, hdegree, hincidence⟩ :=
    affine_incidence_generator_of_sum_zero W xs ys hx hnonsing hAffine
  rw [shortWeierstrass_norm_eq] at hnonzero hdegree
  obtain ⟨haDeg, hfDeg⟩ := cubic_generator_degrees a f hnonzero
    (by simpa only [Fintype.card_fin] using hdegree)
  have hlead : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at haDeg)
  let A := C a.leadingCoeff⁻¹ * a
  let B := C a.leadingCoeff⁻¹ * f
  let a₁ := A.coeff 1
  let a₀ := A.coeff 0
  let b₀ := B.coeff 0
  have hAdeg : A.natDegree < 3 := (natDegree_C_mul_le _ a).trans_lt (by omega)
  have hBdeg : B.natDegree = 0 := by
    have hle : B.natDegree ≤ 0 := (natDegree_C_mul_le _ f).trans (le_of_eq hfDeg)
    omega
  have hAtop : A.coeff 2 = 1 := by
    change (C a.leadingCoeff⁻¹ * a).coeff 2 = 1
    rw [coeff_C_mul, ← haDeg, coeff_natDegree, inv_mul_cancel₀ hlead]
  have hAeq : cubicConicA a₁ a₀ = A := by
    calc
      cubicConicA a₁ a₀ = ∑ n ∈ Finset.range 3, C (A.coeff n) * X ^ n := by
        simp [cubicConicA, a₁, a₀, Finset.sum_range_succ, hAtop]
        ring
      _ = A := (A.as_sum_range_C_mul_X_pow' hAdeg).symm
  have hBeq : cubicConicB b₀ = B := (eq_C_of_natDegree_eq_zero hBdeg).symm
  have hincScaled (i : Fin 4) : (cubicConicA a₁ a₀).eval (xs i) + b₀ * ys i = 0 := by
    have h := hincidence i
    rw [hAeq, show b₀ = (cubicConicB b₀).eval (xs i) from (eval_C).symm, hBeq]
    dsimp only [A, B]
    rw [eval_mul, eval_mul, eval_C, mul_assoc, ← mul_add, h, mul_zero]
  have hanchor : (cubicConicA a₁ a₀).eval r - yR * b₀ = 0 := by
    simpa only [xs, ys, Fin.cons_zero, mul_neg, neg_mul, sub_eq_add_neg, mul_comm] using hincScaled 0
  have htail (i : Fin 3) : (cubicConicA a₁ a₀).eval (ι (x i)) + b₀ * y i = 0 := hincScaled i.succ
  have hNroot (i : Fin 4) : (cubicConicNorm b a₁ a₀ b₀).IsRoot (xs i) := by
    change (cubicConicNorm b a₁ a₀ b₀).eval (xs i) = 0
    rw [cubicConicNorm, eval_sub, eval_mul, eval_pow, eval_pow, eval_add, eval_pow, eval_X,
      eval_C, cubicConicB, eval_C, ← hpts i, eq_neg_iff_add_eq_zero.mpr (hincScaled i)]
    ring
  have hdiv : Targets.splitPoly xs ∣ cubicConicNorm b a₁ a₀ b₀ :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hx) (fun i => dvd_iff_isRoot.mpr (hNroot i))
  have hNmonic : (cubicConicNorm b a₁ a₀ b₀).Monic := by
    unfold cubicConicNorm cubicConicA cubicConicB
    monicity!
  have hNdeg : (cubicConicNorm b a₁ a₀ b₀).natDegree ≤ 4 := by
    unfold cubicConicNorm cubicConicA cubicConicB
    compute_degree!
  have hprodDeg : (Targets.splitPoly xs).natDegree = 4 := by
    change (Lagrange.nodal Finset.univ xs).natDegree = 4
    rw [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  have hprodMonic : (Targets.splitPoly xs).Monic := monic_prod_X_sub_C xs Finset.univ
  have hNsplit : cubicConicNorm b a₁ a₀ b₀ = Targets.splitPoly xs :=
    (eq_of_dvd_of_natDegree_le_of_leadingCoeff hdiv (by rwa [hprodDeg])
      (hprodMonic.leadingCoeff.trans hNmonic.leadingCoeff.symm)).symm
  have hfactor : cubicConicNorm b a₁ a₀ b₀ = (X - C r) * (Targets.splitPoly x).map ι := by
    rw [hNsplit, Targets.splitPoly, Fin.prod_univ_succ]
    simp [Targets.splitPoly, xs, xL, Polynomial.map_prod]
  have hNsq : Squarefree (cubicConicNorm b a₁ a₀ b₀) := by
    rw [hNsplit, Targets.splitPoly]
    exact (separable_prod_X_sub_C_iff.mpr hx).squarefree
  have hb₀ : b₀ ≠ 0 := by
    simpa only [cubicConicB, eval_C] using squarefree_norm_root_b_ne_zero hNsq (hNroot 0)
  have hsign (i : Fin 3) : y i = -((ι (x i)) ^ 2 + a₁ * ι (x i) + a₀) / b₀ := by
    apply (eq_div_iff hb₀).mpr
    have hi := htail i
    simp only [cubicConicA, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hi
    linear_combination hi
  refine ⟨(a₁, a₀, b₀), ⟨hanchor, htail, hfactor, hb₀, hsign⟩, ?_⟩
  rintro ⟨a₁', a₀', b₀'⟩ ⟨hdAnchor, hdTail, _⟩
  have hinc' (i : Fin 4) : (cubicConicA a₁' a₀').eval (xs i) + b₀' * ys i = 0 := by
    refine Fin.cases ?_ hdTail i
    simpa only [xs, ys, Fin.cons_zero, mul_neg, neg_mul, sub_eq_add_neg, mul_comm] using hdAnchor
  obtain ⟨rfl, rfl, rfl⟩ := four_point_cubic_uniqueness xs ys hx hpts a₁' a₀' b₀' a₁ a₀ b₀ hinc' hincScaled
  rfl

end TraceCriterion.Results
