import TraceCriterion.ConicNormalize
import TraceCriterion.ConicCriterion
import TraceCriterion.SixSignLifts

/-! # Normalized conics on a fixed six-element set of abscissae

The coefficients are ordered as the quadratic, linear, and constant terms
in the abscissa, followed by the two coefficients multiplying the ordinate.
-/

open Polynomial
open scoped BigOperators Polynomial.Bivariate

namespace TraceCriterion.ConicFibers

open Results WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K]

/-- Incidence with the normalized conic monic of degree two in the ordinate. -/
def Incident (c : Fin 5 → K) (x y : K) : Prop :=
  y^2 + (c 3 * x + c 4)*y + (c 0*x^2 + c 1*x + c 2) = 0

private noncomputable def A (W : WeierstrassCurve.Affine K) (c : Fin 5 → K) : K[X] :=
  X^3 + C (W.a₂+c 0)*X^2 + C (W.a₄+c 1)*X + C (W.a₆+c 2)

private noncomputable def B (W : WeierstrassCurve.Affine K) (c : Fin 5 → K) : K[X] :=
  C (c 3-W.a₁)*X + C (c 4-W.a₃)

omit [DecidableEq K] in
private theorem incidence_iff (W : WeierstrassCurve.Affine K) (c : Fin 5 → K) {x y : K}
    (h : W.Equation x y) : Incident c x y ↔ (A W c).eval x + (B W c).eval x * y = 0 := by
  have he := (W.equation_iff x y).mp h
  simp only [A, B, Incident, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  constructor <;> intro hi
  · linear_combination hi - he
  · linear_combination hi + he

private noncomputable def normAB (W : WeierstrassCurve.Affine K) (a b : K[X]) : K[X] :=
  Algebra.norm K[X] (affinePolynomialFunction W a b)

omit [DecidableEq K] in
private theorem norm_root (W : WeierstrassCurve.Affine K) (a b : K[X]) {x y : K}
    (h : W.Equation x y) (hi : a.eval x + b.eval x*y = 0) : (normAB W a b).IsRoot x := by
  have he := (W.equation_iff x y).mp h
  have ha := eq_neg_of_add_eq_zero_left hi
  simp only [IsRoot.def, normAB, affinePolynomialFunction, CoordinateRing.norm_smul_basis,
    eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, ha]
  linear_combination (b.eval x)^2 * he

omit [DecidableEq K] in
/-- Distinct abscissae and six signed incidences determine the normalized conic. -/
theorem six_incidence_unique (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hx : Function.Injective x) (hpts : ∀ i, W.Nonsingular (x i) (y i)) (c d : Fin 5 → K)
    (hc : ∀ i, Incident c (x i) (y i)) (hd : ∀ i, Incident d (x i) (y i)) : c = d := by
  let u : K[X] := C (c 0 - d 0)*X^2 + C (c 1 - d 1)*X + C (c 2 - d 2)
  let v : K[X] := C (c 3 - d 3)*X + C (c 4 - d 4)
  have he (i) : u.eval (x i) + v.eval (x i) * y i = 0 := by
    simp only [u,v,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    have h1 := hc i
    have h2 := hd i
    unfold Incident at h1 h2
    linear_combination h1 - h2
  have hn : normAB W u v = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx (fun i => norm_root W u v (hpts i).1 (he i))
    rw [Fintype.card_fin]
    dsimp only [normAB, affinePolynomialFunction]
    rw [CoordinateRing.norm_smul_basis]
    dsimp only [u,v]
    compute_degree!
  have hf : affinePolynomialFunction W u v = 0 :=
    not_ne_iff.mp (fun h => (affine_norm_ne_zero_iff W).mpr h hn)
  obtain ⟨hu,hv⟩ := CoordinateRing.smul_basis_eq_zero hf
  have hu' (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) hu
  have hv' (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) hv
  simp only [u, v, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at hu' hv'
  funext i
  fin_cases i
  · apply sub_eq_zero.mp; simpa using hu' 2
  · apply sub_eq_zero.mp; simpa using hu' 1
  · apply sub_eq_zero.mp; simpa using hu' 0
  · apply sub_eq_zero.mp; simpa using hv' 1
  · apply sub_eq_zero.mp; simpa using hv' 0

/-- On any Weierstrass curve a six-point zero sum gives a unique normalized
plane conic. -/
theorem six_zero_sum_unique_conic (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hx : Function.Injective x) (hpts : ∀ i, W.Nonsingular (x i) (y i))
    (hzero : ∑ i, Point.some _ _ (hpts i) = 0) :
    ∃! c : Fin 5 → K, ∀ i, Incident c (x i) (y i) := by
  obtain ⟨a,b,hn,hdeg,hi⟩ := affine_incidence_generator_of_sum_zero W x y hx hpts hzero
  have hw : max (2 • a.degree) (2 • b.degree + 3) = (6 : WithBot ℕ) := by
    rw [← CoordinateRing.degree_norm_smul_basis (W' := W)]
    change (Algebra.norm K[X] (affinePolynomialFunction W a b)).degree = _
    rw [degree_eq_natDegree hn, hdeg, Fintype.card_fin]
    rfl
  obtain ⟨ha,hb⟩ := conic_degrees_of_weighted_six a b hw
  obtain ⟨k,hA,hB⟩ := normalize_conic_of_degrees a b ha hb
  let c : Fin 5 → K := ![k 0-W.a₂, k 1-W.a₄, k 2-W.a₆, k 3+W.a₁, k 4+W.a₃]
  have h₁ : A W c = Targets.conicA k := by simp [A,c,Targets.conicA]
  have h₂ : B W c = Targets.conicB k := by simp [B,c,Targets.conicB]
  have hinc (i) : Incident c (x i) (y i) := by
    rw [incidence_iff W c (hpts i).1, h₁,h₂,hA,hB,eval_mul,eval_mul,eval_C,mul_assoc,← mul_add,hi,mul_zero]
  exact ⟨c,hinc,fun d hd => six_incidence_unique W x y hx hpts d c hd hinc⟩

/-- The incidence criterion in both directions. -/
theorem conic_exists_iff_sum_zero (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hx : Function.Injective x) (hpts : ∀ i, W.Nonsingular (x i) (y i)) :
    (∃ c : Fin 5 → K, ∀ i, Incident c (x i) (y i)) ↔ ∑ i, Point.some _ _ (hpts i) = 0 := by
  constructor
  · rintro ⟨c,hc⟩
    exact six_conic_points_sum_zero W x y hx hpts _ _ _ _ _ hc
  · intro h
    exact (six_zero_sum_unique_conic W x y hx hpts h).exists

omit [DecidableEq K] in
private theorem conic_norm_split (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hx : Function.Injective x) (hpts : ∀ i, W.Nonsingular (x i) (y i))
    (c : Fin 5 → K) (hi : ∀ i, Incident c (x i) (y i)) :
    normAB W (A W c) (B W c) = ∏ i, (X - C (x i)) := by
  let N := normAB W (A W c) (B W c)
  have hd : (∏ i, (X - C (x i))) ∣ N :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hx) (fun i =>
      dvd_iff_isRoot.mpr (norm_root W _ _ (hpts i).1 ((incidence_iff W c (hpts i).1).mp (hi i))))
  have hm : N.Monic := by
    dsimp only [N, normAB, affinePolynomialFunction]
    rw [CoordinateRing.norm_smul_basis]
    unfold A B
    monicity!
  have hN : N.natDegree ≤ 6 := by
    dsimp only [N, normAB, affinePolynomialFunction]
    rw [CoordinateRing.norm_smul_basis]
    unfold A B
    compute_degree!
  have hdeg : (∏ i, (X - C (x i))).natDegree = 6 := by
    change (Lagrange.nodal Finset.univ x).natDegree = _
    simp [Lagrange.natDegree_nodal]
  exact (eq_of_dvd_of_natDegree_le_of_leadingCoeff hd (by rwa [hdeg])
    ((monic_prod_X_sub_C x Finset.univ).leadingCoeff.trans hm.leadingCoeff.symm)).symm

omit [DecidableEq K] in
/-- A normalized conic meeting all six abscissae has at most one ordinate
above each of them. -/
theorem conic_ordinates_unique (W : WeierstrassCurve.Affine K) (x y z : Fin 6 → K)
    (hx : Function.Injective x) (hy : ∀ i, W.Nonsingular (x i) (y i))
    (hz : ∀ i, W.Nonsingular (x i) (z i)) (c : Fin 5 → K)
    (hc : ∀ i, Incident c (x i) (y i)) (hc' : ∀ i, Incident c (x i) (z i)) : y = z := by
  have hsq : Squarefree (normAB W (A W c) (B W c)) := by
    rw [conic_norm_split W x y hx hy c hc]
    exact (separable_prod_X_sub_C_iff.mpr hx).squarefree
  funext i
  have h1 := (incidence_iff W c (hy i).1).mp (hc i)
  have h2 := (incidence_iff W c (hz i).1).mp (hc' i)
  have he : (B W c).eval (x i) * (y i - z i) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp he with hb | hyz
  · have ha : (A W c).eval (x i) = 0 := by simpa [hb] using h1
    have hda := dvd_iff_isRoot.mpr ha
    have hdb := dvd_iff_isRoot.mpr hb
    have hdiv : (X - C (x i)) * (X - C (x i)) ∣ normAB W (A W c) (B W c) := by
      unfold normAB affinePolynomialFunction
      rw [CoordinateRing.norm_smul_basis]
      apply dvd_sub
      · apply dvd_sub
        · simpa only [pow_two] using mul_dvd_mul hda hda
        · exact dvd_mul_of_dvd_left (mul_dvd_mul hda hdb) _
      · exact dvd_mul_of_dvd_left (by simpa only [pow_two] using mul_dvd_mul hdb hdb) _
    exact False.elim ((prime_X_sub_C (x i)).not_isUnit (hsq _ hdiv))
  · exact sub_eq_zero.mp hyz

/-- Six distinct incidences exhaust all affine intersection points of the
normalized conic and the curve. -/
theorem six_exhaust_incidence (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hx : Function.Injective x) (hy : ∀ i, W.Nonsingular (x i) (y i)) (c : Fin 5 → K)
    (hc : ∀ i, Incident c (x i) (y i)) {a b : K} (hab : W.Nonsingular a b)
    (hi : Incident c a b) : ∃ i, x i = a ∧ y i = b := by
  have hn := norm_root W _ _ hab.1 ((incidence_iff W c hab.1).mp hi)
  rw [conic_norm_split W x y hx hy c hc,IsRoot.def,eval_prod] at hn
  obtain ⟨i,_,he⟩ := Finset.prod_eq_zero_iff.mp hn
  have hi' : a = x i := sub_eq_zero.mp (by simpa using he)
  subst a
  let z := Function.update y i b
  have hz (j) : W.Nonsingular (x j) (z j) := by
    by_cases h : j=i
    · subst j; simpa [z] using hab
    · simpa [z,Function.update_of_ne h] using hy j
  have hz' (j) : Incident c (x j) (z j) := by
    by_cases h : j=i
    · subst j; simpa [z] using hi
    · simpa [z,Function.update_of_ne h] using hc j
  exact ⟨i,rfl,by simpa [z] using congrFun (conic_ordinates_unique W x y z hx hy hz c hc hz') i⟩

/-- The normalized conic coefficient tuples admitting six signed intersections
above exactly the prescribed abscissae. -/
def Fiber (W : WeierstrassCurve.Affine K) (x : Fin 6 → K) :=
  {c : Fin 5 → K // ∃ y : Fin 6 → K, (∀ i, W.Nonsingular (x i) (y i)) ∧ ∀ i, Incident c (x i) (y i)}

private def flipY (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K) (s : Finset (Fin 6)) (i : Fin 6) :=
  if i ∈ s then W.negY (x i) (y i) else y i

omit [DecidableEq K] in
private theorem flip_valid (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hy : ∀ i, W.Nonsingular (x i) (y i)) (s : Finset (Fin 6)) (i : Fin 6) :
    W.Nonsingular (x i) (flipY W x y s i) := by
  unfold flipY
  split
  · exact (nonsingular_neg ..).mpr (hy i)
  · exact hy i

private theorem flip_eq (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hy : ∀ i, W.Nonsingular (x i) (y i)) (s : Finset (Fin 6)) (i : Fin 6) :
    Point.some _ _ (flip_valid W x y hy s i) = signFlip (fun j => Point.some _ _ (hy j)) s i := by
  by_cases h : i ∈ s <;> simp [signFlip, Finset.piecewise, flipY, h]

/-- Every sign choice preserving the zero sum gives one normalized conic in
the fiber, and each conic determines precisely one of these sign choices. -/
noncomputable def signFlipEquiv (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hx : Function.Injective x) (hy : ∀ i, W.Nonsingular (x i) (y i))
    (hbranch : ∀ i, y i ≠ W.negY (x i) (y i)) :
    ↥(zeroSumSignFlips (fun i => Point.some _ _ (hy i))) ≃ Fiber W x := by
  classical
  let P (i) := Point.some _ _ (hy i)
  let ordinates (s : Finset (Fin 6)) := flipY W x y s
  have hh (s : ↥(zeroSumSignFlips P)) : ∃! c : Fin 5 → K, ∀ i, Incident c (x i) (ordinates s i) := by
    refine six_zero_sum_unique_conic W x (ordinates s) hx (flip_valid W x y hy s) ?_
    calc
      _ = ∑ i, signFlip P s i := Finset.sum_congr rfl fun i _ => flip_eq W x y hy s i
      _ = 0 := (mem_zeroSumSignFlips P s).mp s.property
  let conicOf (s : ↥(zeroSumSignFlips P)) : Fiber W x :=
    ⟨(hh s).choose, ordinates s, flip_valid W x y hy s, (hh s).choose_spec.1⟩
  have injY : Function.Injective ordinates := by
    intro s t e
    ext i
    have he := congrFun e i
    change (if i ∈ s then W.negY (x i) (y i) else y i) =
      (if i ∈ t then W.negY (x i) (y i) else y i) at he
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp only [hs, ht, ite_true, ite_false] at he ⊢
    · exact False.elim ((hbranch i) he.symm)
    · exact False.elim ((hbranch i) he)
  refine Equiv.ofBijective conicOf ⟨?_, ?_⟩
  · intro s t e
    have ce : (hh s).choose = (hh t).choose := congrArg Subtype.val e
    apply Subtype.ext
    apply injY
    exact conic_ordinates_unique W x (ordinates s) (ordinates t) hx (flip_valid W x y hy s) (flip_valid W x y hy t)
      (hh t).choose (ce ▸ (hh s).choose_spec.1) (hh t).choose_spec.1
  · rintro ⟨c,z,hz,hc⟩
    let Q (i) := Point.some _ _ (hz i)
    obtain ⟨s,hs⟩ := (exists_signFlip_iff P Q).mpr
      (fun i => Point.X_eq_iff.mp (rfl : x i = x i))
    have hsum : ∑ i, Q i = 0 := (conic_exists_iff_sum_zero W x z hx hz).mp ⟨c,hc⟩
    have hm : s ∈ zeroSumSignFlips P := (mem_zeroSumSignFlips P s).mpr (hs ▸ hsum)
    have hY : ordinates s = z := funext (fun i =>
      (Point.some.inj ((flip_eq W x y hy s i).trans (congrFun hs i))).2)
    refine ⟨⟨s,hm⟩, Subtype.ext ?_⟩
    exact ((hh ⟨s,hm⟩).choose_spec.2 c (hY.symm ▸ hc)).symm

/-- The exact cardinality identity applies even in an infinite ordinate field. -/
theorem conic_card_eq_signFlips (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hx : Function.Injective x) (hy : ∀ i, W.Nonsingular (x i) (y i))
    (hbranch : ∀ i, y i ≠ W.negY (x i) (y i)) :
    Nat.card (Fiber W x) = (zeroSumSignFlips (fun i => Point.some _ _ (hy i))).card := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    (Nat.card_congr (signFlipEquiv W x y hx hy hbranch)).symm

/-- A two-torsion-free subgroup containing the six points suffices for the
two-or-four count, even when the entire ordinate field has two-torsion. -/
theorem conic_card_of_subgroup (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hx : Function.Injective x) (hy : ∀ i, W.Nonsingular (x i) (y i))
    (hbranch : ∀ i, y i ≠ W.negY (x i) (y i))
    (hzero : ∑ i, Point.some _ _ (hy i) = 0) (S : AddSubgroup W.Point)
    (hS : ∀ i, Point.some _ _ (hy i) ∈ S) (h₂ : ∀ Q : S, Q = -Q → Q = 0) :
    open scoped Classical in
    Nat.card (Fiber W x) = if ∃ t : Finset (Fin 6), t.card = 3 ∧ ∑ i ∈ t, Point.some _ _ (hy i) = 0
      then 4 else 2 := by
  classical
  let P (i) := Point.some _ _ (hy i)
  let Q (i) : S := ⟨P i,hS i⟩
  have mapQ (i) : S.subtype (Q i) = P i := rfl
  have sz (t : Finset (Fin 6)) : (∑ i ∈ t, Q i) = 0 ↔ (∑ i ∈ t, P i) = 0 := by
    rw [← S.subtype_injective.eq_iff]
    simp only [map_sum, map_zero, mapQ]
  have flipQ (s : Finset (Fin 6)) (i) : S.subtype (signFlip Q s i) = signFlip P s i := by
    by_cases h : i ∈ s <;> simp [signFlip, Finset.piecewise, h, Q]
  have fe : zeroSumSignFlips Q = zeroSumSignFlips P := by
    ext s
    rw [mem_zeroSumSignFlips, mem_zeroSumSignFlips, ← S.subtype_injective.eq_iff]
    simp only [map_sum, flipQ, map_zero]
  have hn (i) : Q i ≠ 0 := fun e => Point.some_ne_zero (hy i) (congrArg S.subtype e)
  have hi : Function.Injective Q := by
    intro i j e
    exact hx (Point.some.inj (congrArg S.subtype e)).1
  have hd (i j) (hij : i ≠ j) : Q i ≠ -Q j := by
    intro e
    have e' : P i = -P j := congrArg S.subtype e
    exact hij (hx (Point.X_eq_iff.mpr (Or.inr e')))
  have hc := six_signFlip_card Q (Fintype.card_fin 6) ((sz Finset.univ).mpr hzero) h₂ hn hi hd
  rw [conic_card_eq_signFlips W x y hx hy hbranch, ← fe, hc]
  simp only [sz, P]

private theorem square_fixed_torsion {G : Type*} [AddCommGroup G] (φ : G →+ G)
    (ht : ∀ q, φ q = q → q = -q → q = 0) {q : G} (h₂ : φ (φ q) = q) (hq : q = -q) : q = 0 := by
  have hp : φ q = -(φ q) := (congrArg φ hq).trans (map_neg φ q)
  have he : q + φ q = 0 := ht _ (by rw [map_add, h₂, add_comm]) (by
    calc q + φ q = -q + -(φ q) := congrArg₂ (· + ·) hq hp
         _ = _ := by abel)
  exact ht _ ((eq_neg_of_add_eq_zero_right he).trans hq.symm) hq

private theorem odd_torsion {G : Type*} [AddCommGroup G] (ho : Odd (Nat.card G))
    (q : G) (hq : q = -q) : q = 0 := by
  apply (Nat.coprime_two_right.mpr ho).nsmul_right_bijective.injective
  change 2 • q = 2 • (0 : G)
  rw [nsmul_zero, two_nsmul, ← eq_neg_iff_add_eq_zero]
  exact hq

section FiniteBase

variable {F L : Type*} [Field F] [Fintype F] [DecidableEq F] [Field L] [Algebra F L] [DecidableEq L]

/-- At odd rational group order a signed zero sum yields exactly two or four
actual normalized conics over its six rational abscissae. -/
theorem odd_order_conic_card (W : WeierstrassCurve.Affine F)
    (ho : Odd (Nat.card (W⁄F).Point)) (x : Fin 6 → F) (y : Fin 6 → L)
    (hx : Function.Injective x) (hy : ∀ i, (W⁄L).Nonsingular (algebraMap F L (x i)) (y i))
    (hzero : ∑ i, Point.some _ _ (hy i) = 0) :
    open scoped Classical in
    Nat.card (Fiber (W⁄L) (algebraMap F L ∘ x)) =
      if ∃ t : Finset (Fin 6), t.card = 3 ∧ ∑ i ∈ t, Point.some _ _ (hy i) = 0 then 4 else 2 := by
  classical
  let P (i) := Point.some _ _ (hy i)
  let σ := FiniteField.frobeniusAlgHom F L
  let φ := Point.map (W' := W) σ
  have hs (i) : φ (P i) = P i ∨ φ (P i) = -P i := Point.X_eq_iff.mp (σ.commutes (x i))
  have ht := fixed_two_torsion_vanishes (L := L) W (odd_torsion ho)
  let S := (φ.comp φ).eqLocus (AddMonoidHom.id _)
  have hS (i) : P i ∈ S := by
    change φ (φ (P i)) = P i
    rcases hs i with he | he
    · rw [he, he]
    · rw [he, map_neg, he, neg_neg]
  have hsub (q : S) (he : q = -q) : q = 0 :=
    Subtype.ext (square_fixed_torsion φ ht q.property (congrArg S.subtype he))
  have hb (i) : y i ≠ (W⁄L).negY (algebraMap F L (x i)) (y i) := by
    intro he
    have hh : P i = -P i := (Point.some.injEq ..).mpr ⟨rfl,he⟩
    exact Point.some_ne_zero (hy i) (square_fixed_torsion φ ht (hS i) hh)
  exact conic_card_of_subgroup (W⁄L) _ y ((algebraMap F L).injective.comp hx) hy hb hzero S hS hsub

/-- Without choosing an initial lift, the possible cardinalities are zero,
two, and four. -/
theorem conic_fiber_zero_two_four (W : WeierstrassCurve.Affine F)
    (ho : Odd (Nat.card (W⁄F).Point)) (x : Fin 6 → F) (hx : Function.Injective x) :
    Nat.card (Fiber (W⁄L) (algebraMap F L ∘ x)) ∈ ({0,2,4} : Finset ℕ) := by
  classical
  by_cases hn : Nonempty (Fiber (W⁄L) (algebraMap F L ∘ x))
  · obtain ⟨⟨c,y,hy,hi⟩⟩ := hn
    have hz := (conic_exists_iff_sum_zero (W⁄L) _ y ((algebraMap F L).injective.comp hx) hy).mp ⟨c,hi⟩
    rw [odd_order_conic_card W ho x y hx hy hz]
    split <;> decide
  · have : IsEmpty (Fiber (W⁄L) (algebraMap F L ∘ x)) := not_nonempty_iff.mp hn
    simp

end FiniteBase

/-- Reducibility and a zero-summing triple coincide also for pure sections. -/
theorem splits_iff_zero_triple (W : WeierstrassCurve.Affine K) (x y : Fin 6 → K)
    (hx : Function.Injective x) (hy : ∀ i, W.Nonsingular (x i) (y i))
    (c : Fin 5 → K) (hi : ∀ i, Incident c (x i) (y i)) :
    conicSplitsIntoLines (c 3) (c 4) (c 0) (c 1) (c 2) ↔
      ∃ t : Finset (Fin 6), t.card = 3 ∧ ∑ i ∈ t, Point.some _ _ (hy i) = 0 := by
  classical
  constructor
  · rintro ⟨m,b,m',b',hh⟩
    let t := Finset.univ.filter fun i => y i = m*x i+b
    have ht (i) (h : i ∈ t) : y i = m*x i+b := (Finset.mem_filter.mp h).2
    have htc (i) (h : i ∈ tᶜ) : y i = m'*x i+b' := by
      have e := congrArg (fun p : K[X][X] => (p.eval (C (y i))).eval (x i)) hh
      simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X] at e
      rw [show (y i)^2 + (c 3*x i+c 4)*y i + (c 0*(x i)^2+c 1*x i+c 2) = 0 from hi i] at e
      have hn : y i ≠ m*x i + b := by simpa [t] using h
      exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr hn))
    have bounds (s : Finset (Fin 6)) (a b : K) (hs : ∀ i ∈ s, y i = a*x i+b) :
        s.card ≤ 3 ∧ (s.card = 3 → ∑ i ∈ s, Point.some _ _ (hy i) = 0) := by
      have e := line_card_sum W (fun i : s => x i) (fun i : s => y i) (hx.comp Subtype.val_injective)
        (fun i => hy i) a b (fun i => hs i i.property)
      rw [Fintype.card_coe] at e
      exact ⟨e.1,fun h => (Finset.sum_coe_sort s (fun i => Point.some _ _ (hy i))) ▸ e.2 h⟩
    have h₁ := bounds t m b ht
    have h₂ := (bounds tᶜ m' b' htc).1
    have h₃ := Finset.card_compl_add_card t
    rw [Fintype.card_fin] at h₃
    have hh : t.card = 3 := by omega
    exact ⟨t,hh,h₁.2 hh⟩
  · rintro ⟨t,ht,hs⟩
    exact line_factor_of_zero_triple W x y hx hy t ht hs _ _ _ _ _ hi

/-- The actual bivariate polynomial corresponding to a normalized coefficient tuple. -/
noncomputable def poly (c : Fin 5 → K) : K[X][X] :=
  X^2 + C (C (c 3)*X+C (c 4))*X + C (C (c 0)*X^2+C (c 1)*X+C (c 2))

/-- Each conic in a two-lift fiber is irreducible; each conic in a four-lift
fiber splits. Over an algebraic closure, this tests geometric irreducibility. -/
theorem irreducible_iff_card_two {F L : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field L] [Algebra F L] [DecidableEq L] (W : WeierstrassCurve.Affine F)
    (ho : Odd (Nat.card (W⁄F).Point)) (x : Fin 6 → F) (hx : Function.Injective x)
    (c : Fiber (W⁄L) (algebraMap F L ∘ x)) :
    Irreducible (poly c.val) ↔ Nat.card (Fiber (W⁄L) (algebraMap F L ∘ x)) = 2 := by
  classical
  obtain ⟨y,hy,hi⟩ := c.property
  have hz := (conic_exists_iff_sum_zero (W⁄L) _ y ((algebraMap F L).injective.comp hx) hy).mp ⟨c.val,hi⟩
  have e := (conic_not_irreducible_iff_splits (c.val 3) (c.val 4) (c.val 0) (c.val 1) (c.val 2)).trans
    (splits_iff_zero_triple (W⁄L) _ y ((algebraMap F L).injective.comp hx) hy c.val hi)
  change ¬Irreducible (poly c.val) ↔ _ at e
  rw [odd_order_conic_card W ho x y hx hy hz]
  split
  · next h => simp [e.mpr h]
  · next h => simp [not_not.mp (fun hn => h (e.mp hn))]

/-- The two blocks admit collinear lifts, with independently chosen ordinates. -/
def CollinearPartition (W : WeierstrassCurve.Affine K) (x : Fin 6 → K) (s : Finset (Fin 6)) : Prop :=
  s.card = 3 ∧ ∃ y : Fin 6 → K, (∀ i, W.Nonsingular (x i) (y i)) ∧
    (∃ m b : K, ∀ i ∈ s, y i = m*x i+b) ∧ (∃ m b : K, ∀ i ∈ sᶜ, y i = m*x i+b)

private theorem triple_persists {G : Type*} [AddCommGroup G] (P Q : Fin 6 → G)
    (hp : ∑ i, P i = 0) (hq : ∑ i, Q i = 0) (hc : (zeroSumSignFlips P).card = 4)
    (hrel : ∀ i, Q i = P i ∨ Q i = -P i) (t : Finset (Fin 6)) (ht : t.card = 3)
    (hz : ∑ i ∈ t, P i = 0) : ∑ i ∈ t, Q i = 0 := by
  classical
  have hcomp (s : Finset (Fin 6)) (h : ∑ i ∈ s, P i = 0) : ∑ i ∈ sᶜ, P i = 0 := by
    simpa [h] using (Finset.sum_add_sum_compl s P).trans hp
  have hmem (s : Finset (Fin 6)) (h : ∑ i ∈ s, P i = 0) : s ∈ zeroSumSignFlips P := by
    simp only [mem_zeroSumSignFlips, signFlip, Finset.sum_piecewise, Finset.univ_inter,
      ← Finset.compl_eq_univ_sdiff, Finset.sum_neg_distrib, h, hcomp s h, neg_zero, add_zero]
  let choices : Finset (Finset (Fin 6)) := {∅,Finset.univ,t,tᶜ}
  have sub : choices ⊆ zeroSumSignFlips P := by
    intro s hs
    simp only [choices, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    exacts [hmem _ Finset.sum_empty, hmem _ hp, hmem _ hz, hmem _ (hcomp _ hz)]
  have ht' : tᶜ.card = 3 := by simp [Finset.card_compl, ht]
  have ends (s : Finset (Fin 6)) (h : s.card = 3) : s ≠ ∅ ∧ s ≠ Finset.univ := by
    constructor <;> rintro rfl <;> simp at h
  obtain ⟨he, hu⟩ := ends t ht
  obtain ⟨he', hu'⟩ := ends tᶜ ht'
  have hchoices : choices = zeroSumSignFlips P := Finset.eq_of_subset_of_card_le sub (by
    simp [hc, choices, he.symm, hu.symm, he'.symm, hu'.symm, (compl_ne_self (a := t)).symm,
      Finset.univ_nonempty.ne_empty.symm])
  obtain ⟨s,rfl⟩ := (exists_signFlip_iff P Q).mpr hrel
  have hs : s ∈ choices := hchoices ▸ (mem_zeroSumSignFlips P s).mpr hq
  have hb : (t ⊆ s) ∨ Disjoint t s := by
    simp only [choices, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp
    exact Or.inr disjoint_compl_right
  rcases hb with h | h
  · have hh (i) (hi : i ∈ t) : signFlip P s i = -P i := by simp [signFlip, Finset.piecewise, h hi]
    rw [Finset.sum_congr rfl hh, Finset.sum_neg_distrib, hz, neg_zero]
  · have hh (i) (hi : i ∈ t) : signFlip P s i = P i := by
      simp [signFlip, Finset.piecewise, Finset.disjoint_left.mp h hi]
    rw [Finset.sum_congr rfl hh, hz]

/-- At four lifts there is exactly one unordered partition of the abscissae
admitting collinear lifts. Every oriented partition equals either block
of the one exhibited here, regardless of which ordinates witness collinearity. -/
theorem four_conics_unique_partition {F L : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field L] [Algebra F L] [DecidableEq L] (W : WeierstrassCurve.Affine F)
    (ho : Odd (Nat.card (W⁄F).Point)) (x : Fin 6 → F) (hx : Function.Injective x)
    (hfour : Nat.card (Fiber (W⁄L) (algebraMap F L ∘ x)) = 4) :
    ∃ t : Finset (Fin 6), CollinearPartition (W⁄L) (algebraMap F L ∘ x) t ∧
      ∀ s, CollinearPartition (W⁄L) (algebraMap F L ∘ x) s → s = t ∨ s = tᶜ := by
  classical
  let z := algebraMap F L ∘ x
  have hinj : Function.Injective z := (algebraMap F L).injective.comp hx
  have hn : Nonempty (Fiber (W⁄L) z) := (Nat.card_pos_iff.mp (by rw [hfour]; decide)).1
  obtain ⟨⟨c,y,hy,hi⟩⟩ := hn
  let P (i) := Point.some _ _ (hy i)
  have hz : ∑ i, P i = 0 := (conic_exists_iff_sum_zero (W⁄L) z y hinj hy).mp ⟨c,hi⟩
  have hsplit := odd_order_conic_card W ho x y hx hy hz
  rw [hfour] at hsplit
  split at hsplit
  next h =>
    obtain ⟨t,ht,htz⟩ := h
    have htc : tᶜ.card = 3 := by simp [Finset.card_compl, ht]
    have hl := (six_zero_subtotal_iff_collinear_triples (W⁄L) z y hinj hy t
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hz).mp htz
    refine ⟨t,⟨ht,y,hy,hl.1.2,hl.2.2⟩,?_⟩
    rintro s ⟨hs,v,hv,⟨m,b,hl₁⟩,⟨m',b',hl₂⟩⟩
    let Q (i) := Point.some _ _ (hv i)
    have hline (u : Finset (Fin 6)) (hu : u.card = 3) (a b : L) (hh : ∀ i ∈ u, v i = a*z i+b) :
        ∑ i ∈ u, Q i = 0 := by
      have hh' := (line_card_sum (W⁄L) (fun i : u => z i) (fun i : u => v i)
        (hinj.comp Subtype.val_injective) (fun i => hv i) a b (fun i => hh i i.property)).2
      exact (Finset.sum_coe_sort u Q) ▸ hh' (by rwa [Fintype.card_coe])
    have hs0 := hline s hs m b hl₁
    have hs1 := hline sᶜ (by simp [Finset.card_compl, hs]) m' b' hl₂
    have hQ : ∑ i, Q i = 0 := by rw [← s.sum_add_sum_compl Q, hs0, hs1, add_zero]
    have hbranch (i) : v i ≠ (W⁄L).negY (z i) (v i) := by
      intro he
      have hh : Q i = -Q i := (Point.some.injEq ..).mpr ⟨rfl,he⟩
      let σ := FiniteField.frobeniusAlgHom F L
      let φ := Point.map (W' := W) σ
      have hh' : φ (Q i) = Q i ∨ φ (Q i) = -Q i := Point.X_eq_iff.mp (σ.commutes (x i))
      exact Point.some_ne_zero (hv i) (fixed_two_torsion_vanishes (L := L) W (odd_torsion ho) _
        (hh'.elim id (fun e => e.trans hh.symm)) hh)
    have hcard : (zeroSumSignFlips Q).card = 4 := (conic_card_eq_signFlips (W⁄L) z v hinj hv hbranch).symm.trans hfour
    have hsP := triple_persists Q P hQ hz hcard (fun i => Point.X_eq_iff.mp (rfl : z i = z i)) s hs hs0
    exact six_zero_triples_eq_or_compl P (Fintype.card_fin 6) hz
      (fun i j e => hinj (Point.some.inj e).1) ht hs htz hsP
  next => contradiction

end TraceCriterion.ConicFibers
