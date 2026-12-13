import TraceCriterion.FrobeniusBlocks
import Mathlib.Algebra.Polynomial.SpecificDegree

open Polynomial
open scoped BigOperators
open WeierstrassCurve.Affine

namespace TraceCriterion.Results

/-- A zero-sum triple of Frobenius eigenpoints with eigenvalues ±1 has a
single sign if none of its members is its own negative. -/
theorem signed_triple_one_block {G ι : Type*} [AddCommGroup G] [Fintype ι] [DecidableEq ι]
    (φ : G →+ G) (P : ι → G) (s t : Finset ι)
    (hp : ∀ i ∈ s, φ (P i) = P i) (hm : ∀ i ∈ sᶜ, φ (P i) = -P i)
    (hn : ∀ i ∈ t, P i ≠ -P i) (ht : t.card = 3) (hz : ∑ i ∈ t, P i = 0) :
    t ⊆ s ∨ t ⊆ sᶜ := by
  let U := t ∩ s
  let V := t \ s
  let A := ∑ i ∈ U, P i
  let B := ∑ i ∈ V, P i
  have he : A + B = 0 := (t.sum_inter_add_sum_sdiff s P).trans hz
  have hA : φ A = A := by
    change φ (∑ i ∈ U, P i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => hp _ (Finset.mem_inter.mp hi).2
  have hB : φ B = -B := by
    change φ (∑ i ∈ V, P i) = -(∑ i ∈ V, P i)
    rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => hm _ (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)
  have he' := congrArg φ he
  rw [map_add, hA, hB, map_zero] at he'
  have hab : A = B := by simpa using eq_neg_of_add_eq_zero_left he'
  have hna : A = -A := by simpa only [← hab] using eq_neg_of_add_eq_zero_left he
  have hnb : B = -B := hab ▸ hna
  by_contra! h
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp h.1
  obtain ⟨k, hk, hk'⟩ := Finset.not_subset.mp h.2
  have hU : 0 < U.card := Finset.card_pos.mpr ⟨k, Finset.mem_inter.mpr ⟨hk, by simpa using hk'⟩⟩
  have hV : 0 < V.card := Finset.card_pos.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hj, hj'⟩⟩
  have hcard : U.card + V.card = 3 := (Finset.card_inter_add_card_sdiff t s).trans ht
  have hsingle (u : Finset ι) (hsub : u ⊆ t) (hcard : u.card = 1)
      (hneg : (∑ i ∈ u, P i) = -(∑ i ∈ u, P i)) : False := by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    exact hn i (hsub (Finset.mem_singleton_self _)) (by simpa using hneg)
  rcases (show U.card = 1 ∨ V.card = 1 by omega) with hu | hv
  · exact hsingle U Finset.inter_subset_left hu hna
  · exact hsingle V Finset.sdiff_subset hv hnb

/-- Explicit factorization into two graph lines, as a polynomial identity
over the field of the ordinates. -/
def conicSplitsIntoLines {K : Type*} [Field K] (d₁ d₀ e₂ e₁ e₀ : K) : Prop :=
  let D : K[X] := C d₁ * X + C d₀
  let E : K[X] := C e₂ * X^2 + C e₁ * X + C e₀
  ∃ m c m' c' : K, (X^2 + C D * X + C E : K[X][X]) =
    (X - C (C m * X + C c)) * (X - C (C m' * X + C c'))

/-- Reducibility in the bivariate polynomial ring is equivalent to splitting
as graph lines. A polynomial root in `Y` has degree at most one in `X`
by comparing its square with the remaining terms. -/
theorem conic_not_irreducible_iff_splits {K : Type*} [Field K] (d₁ d₀ e₂ e₁ e₀ : K) :
    let D : K[X] := C d₁ * X + C d₀
    let E : K[X] := C e₂ * X^2 + C e₁ * X + C e₀
    ¬ Irreducible (X^2 + C D * X + C E : K[X][X]) ↔ conicSplitsIntoLines d₁ d₀ e₂ e₁ e₀ := by
  intro D E
  let Q : K[X][X] := X^2 + C D * X + C E
  have hm : Q.Monic := by dsimp [Q]; monicity!
  have hdeg : Q.natDegree = 2 := by dsimp [Q]; compute_degree!
  change ¬ Irreducible Q ↔ _
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hm.ne_zero]
  push Not
  constructor
  · rintro ⟨v, hroot⟩
    have hv : v^2 + D*v + E = 0 := by simpa [Q, IsRoot] using hroot
    have hv' : v^2 = -(D*v + E) := eq_neg_of_add_eq_zero_left (by linear_combination hv)
    have hdegD : D.natDegree ≤ 1 := by dsimp [D]; compute_degree!
    have hdegE : E.natDegree ≤ 2 := by dsimp [E]; compute_degree!
    have hmul : (D*v).natDegree ≤ D.natDegree + v.natDegree := natDegree_mul_le
    have hle := natDegree_add_le (D*v) E
    have hpow := congrArg natDegree hv'
    rw [natDegree_pow, natDegree_neg] at hpow
    obtain ⟨m,c,hlin⟩ := exists_eq_X_add_C_of_natDegree_le_one (p := v) (by omega)
    have hE : E = -(v^2+D*v) := eq_neg_of_add_eq_zero_right hv
    refine ⟨m,c,-(d₁+m),-(d₀+c), ?_⟩
    change (X^2+C D*X+C E : K[X][X]) = _
    rw [hE, hlin]
    dsimp only [D]
    simp only [map_neg, map_add, map_pow, map_mul]
    ring
  · rintro ⟨m,c,m',c',he⟩
    refine ⟨C m * X + C c, ?_⟩
    change ((X^2 + C D*X + C E : K[X][X]).eval (C m*X+C c)) = 0
    rw [he]
    simp

/-- A graph line meets at most three points with distinct abscissae, and if it meets three they sum to zero. -/
theorem line_card_sum {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) {ι : Type*} [Fintype ι]
    (z y : ι → K) (hx : Function.Injective z) (hpts : ∀ i, W.Nonsingular (z i) (y i))
    (m c : K) (hline : ∀ i, y i = m * z i + c) :
    Fintype.card ι ≤ 3 ∧ (Fintype.card ι = 3 → (∑ i, Point.some _ _ (hpts i)) = 0) := by
  let a : K[X] := -(C m * X + C c)
  let N := Algebra.norm K[X] (affinePolynomialFunction W a 1)
  have haf : a.degree ≤ 1 := by dsimp [a]; compute_degree!
  have hN : N.degree = 3 := by
    dsimp only [N, affinePolynomialFunction]
    rw [CoordinateRing.degree_norm_smul_basis, degree_one, smul_zero, zero_add, max_eq_right]
    grw [haf]
    decide
  have hne : N ≠ 0 := fun h => by simp [h] at hN
  have hdeg : N.natDegree = 3 := natDegree_eq_of_degree_eq_some hN
  have hroot (i) : N.eval (z i) = 0 := by
    have hc := (W.equation_iff _ _).mp (hpts i).1
    dsimp only [N, affinePolynomialFunction]
    rw [CoordinateRing.norm_smul_basis]
    simp only [a, eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_C, eval_X,
      one_pow, one_mul, mul_one, ← hline i]
    linear_combination hc
  refine ⟨?_, fun h => affine_incidence_points_sum_zero W a 1 z y hx hpts (fun i => ?_) hne
    (hdeg.trans h.symm)⟩
  · by_contra! h
    exact hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero N hx hroot (hdeg ▸ h))
  · simp only [a, eval_neg, eval_add, eval_mul, eval_C, eval_X, eval_one, one_mul, ← hline i, neg_add_cancel]

private theorem line_on_zero_triple {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (z y : Fin 6 → K) (hx : Function.Injective z)
    (hpts : ∀ i, W.Nonsingular (z i) (y i)) (s : Finset (Fin 6)) (hcard : s.card = 3)
    (hs : ∑ i ∈ s, Point.some _ _ (hpts i) = 0) :
    ∃ m c : K, ∀ i ∈ s, y i = m*z i + c := by
  obtain ⟨a,b,k,hab,hak,hbk,hset⟩ := Finset.card_eq_three.mp hcard
  rw [hset] at hs
  simp only [Finset.sum_insert (by simp [hab,hak] : a ∉ ({b,k} : Finset _)),
    Finset.sum_insert (by simpa using hbk : b ∉ ({k} : Finset _)), Finset.sum_singleton, ← add_assoc] at hs
  obtain ⟨m,c,h₁,h₂,h₃⟩ := three_collinear (hx.ne hab) hs
  refine ⟨m,c, ?_⟩

  intro i hi
  rw [hset] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  exacts [h₁, h₂, h₃]

/-- A nonempty proper block of a six-point zero sum has subtotal zero exactly
when both blocks consist of three collinear points. -/
theorem six_zero_subtotal_iff_collinear_triples {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (z y : Fin 6 → K) (hx : Function.Injective z)
    (hpts : ∀ i, W.Nonsingular (z i) (y i)) (s : Finset (Fin 6))
    (hpos : s.Nonempty) (hneg : sᶜ.Nonempty) (hall : ∑ i, Point.some _ _ (hpts i) = 0) :
    (∑ i ∈ s, Point.some _ _ (hpts i) = 0) ↔
      (s.card = 3 ∧ ∃ m c : K, ∀ i ∈ s, y i = m * z i + c) ∧
        (sᶜ.card = 3 ∧ ∃ m c : K, ∀ i ∈ sᶜ, y i = m * z i + c) := by
  let P (i : Fin 6) := Point.some _ _ (hpts i)
  constructor
  · intro hs
    have hc := (s.sum_add_sum_compl P).trans hall
    change ∑ i ∈ s, P i = 0 at hs
    rw [hs, zero_add] at hc
    have hd (i j) (hij : i ≠ j) : P i ≠ -P j :=
      fun he => hij (hx (Point.X_eq_iff.mpr (Or.inr he)))
    have h₁ := three_le_of_zero_sum P (fun i => Point.some_ne_zero (hpts i)) hd s hpos hs
    have h₂ := three_le_of_zero_sum P (fun i => Point.some_ne_zero (hpts i)) hd sᶜ hneg hc
    have ht := Finset.card_compl_add_card s
    rw [Fintype.card_fin] at ht
    have he₁ : s.card = 3 := by omega
    have he₂ : sᶜ.card = 3 := by omega
    exact ⟨⟨he₁, line_on_zero_triple W z y hx hpts s he₁ hs⟩,
      ⟨he₂, line_on_zero_triple W z y hx hpts sᶜ he₂ hc⟩⟩
  · rintro ⟨⟨hc, m, c, hl⟩, _⟩
    have hh := (line_card_sum W (fun i : s => z i) (fun i : s => y i)
      (hx.comp Subtype.val_injective) (fun i => hpts i) m c (fun i => hl i i.property)).2
    exact (Finset.sum_coe_sort s P) ▸ hh (by rwa [Fintype.card_coe])

/-- Any zero-summing triple in the six-point section determines a linear factor. -/
theorem line_factor_of_zero_triple {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (z y : Fin 6 → K) (hx : Function.Injective z)
    (hpts : ∀ i, W.Nonsingular (z i) (y i)) (s : Finset (Fin 6)) (hcard : s.card = 3)
    (hs : ∑ i ∈ s, Point.some _ _ (hpts i) = 0) (d₁ d₀ e₂ e₁ e₀ : K)
    (hinc : ∀ i, (y i)^2 + (d₁*z i+d₀)*y i + (e₂*(z i)^2+e₁*z i+e₀) = 0) :
    conicSplitsIntoLines d₁ d₀ e₂ e₁ e₀ := by
  let D : K[X] := C d₁ * X + C d₀
  let E : K[X] := C e₂ * X^2 + C e₁ * X + C e₀
  obtain ⟨m,c,hv⟩ := line_on_zero_triple W z y hx hpts s hcard hs
  let v : K[X] := C m * X + C c
  have hpoly : v^2+D*v+E = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (hx.comp (Subtype.val_injective (p := (· ∈ s))))
    · intro i
      change (v^2+D*v+E).eval (z i) = 0
      simp only [v,D,E,eval_add,eval_pow,eval_mul,eval_C,eval_X, ← hv i i.property]
      exact hinc i
    · rw [Fintype.card_coe, hcard]
      dsimp only [v,D,E]
      compute_degree!
  have hE : E = -(v^2+D*v) := eq_neg_of_add_eq_zero_right hpoly
  refine ⟨m,c,-(d₁+m),-(d₀+c), ?_⟩
  change (X^2+C D*X+C E : K[X][X]) = (X-C v)*(X-C (C (-(d₁+m))*X+C (-(d₀+c))))
  rw [hE]
  simp only [D,v,map_neg,map_add,map_pow,map_mul]
  ring

/-- A mixed six-point conic with pairwise distinct base-field abscissae and
no branch points factors into graph lines if and only if its Frobenius-fixed
point subtotal vanishes. This includes curves with rational two-torsion. -/
theorem mixed_six_conic_factor_iff_subtotal_zero {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] [DecidableEq L] (W : WeierstrassCurve.Affine F)
    (x : Fin 6 → F) (y : Fin 6 → L) (hx : Function.Injective x)
    (hpts : ∀ i, (W⁄L).Nonsingular (algebraMap F L (x i)) (y i))
    (hbranch : ∀ i, y i ≠ (W⁄L).negY (algebraMap F L (x i)) (y i))
    (ha : ∃ i, y i ∈ Set.range (algebraMap F L)) (hb : ∃ i, y i ∉ Set.range (algebraMap F L))
    (d₁ d₀ e₂ e₁ e₀ : L)
    (hinc : ∀ i, let z := algebraMap F L (x i)
                 (y i)^2 + (d₁*z+d₀)*y i + (e₂*z^2+e₁*z+e₀) = 0) :
    let σ := FiniteField.frobeniusAlgHom F L
    let s := Finset.univ.filter fun i => σ (y i) = y i
    conicSplitsIntoLines d₁ d₀ e₂ e₁ e₀ ↔ (∑ i ∈ s, Point.some _ _ (hpts i)) = 0 := by
  intro σ s
  let z := algebraMap F L ∘ x
  have hz : Function.Injective z := (algebraMap F L).injective.comp hx
  let P (i : Fin 6) := Point.some _ _ (hpts i)
  let φ := Point.map (W' := W) σ
  have hp (i) (hi : i ∈ s) : φ (P i) = P i :=
    Point.some.injEq .. |>.mpr ⟨σ.commutes _, (Finset.mem_filter.mp hi).2⟩
  have hm (i) (hi : i ∈ sᶜ) : φ (P i) = -P i := by
    have hh : σ (y i) ≠ y i := by simpa [s] using hi
    have he : φ (P i) = P i ∨ φ (P i) = -P i := Point.X_eq_iff.mp (σ.commutes (x i))
    exact he.resolve_left (fun h => hh (Point.some.inj h).2)
  have hn (i) : P i ≠ -P i := fun hi => hbranch i (Point.some.inj hi).2
  obtain ⟨j, c, hc⟩ := ha
  obtain ⟨k, hk⟩ := hb
  have hsPos : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc ▸ σ.commutes c⟩⟩
  have hsNeg : sᶜ.Nonempty := ⟨k, Finset.mem_compl.mpr (fun hm => hk
    (frobenius_fixed_in_base (Finset.mem_filter.mp hm).2))⟩
  change _ ↔ ∑ i ∈ s, P i = 0
  constructor
  · rintro ⟨m,c,m',c',hfac⟩
    let t := Finset.univ.filter fun i => y i = m * z i + c
    have hline₁ (i) (hi : i ∈ t) : y i = m * z i + c := (Finset.mem_filter.mp hi).2
    have hline₂ (i) (hi : i ∈ tᶜ) : y i = m' * z i + c' := by
      have hh := congrArg (fun p : L[X][X] => (p.eval (C (y i))).eval (z i)) hfac
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hh
      rw [show (y i)^2 + (d₁*z i+d₀)*y i + (e₂*(z i)^2+e₁*z i+e₀) = 0 from hinc i] at hh
      have hno : y i ≠ m*z i + c := by simpa [t] using hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hno))
    have hline (u : Finset (Fin 6)) (M C₀ : L) (h : ∀ i ∈ u, y i = M * z i + C₀) :
        u.card ≤ 3 ∧ (u.card = 3 → ∑ i ∈ u, P i = 0) := by
      obtain ⟨hle, hzero⟩ := line_card_sum (W⁄L) (fun i : u => z i) (fun i : u => y i)
        (hz.comp Subtype.val_injective) (fun i => hpts i) M C₀ (fun i => h i i.property)
      rw [Fintype.card_coe] at hle hzero
      refine ⟨hle, fun hu => ?_⟩
      rw [← Finset.sum_coe_sort]
      exact hzero hu
    obtain ⟨hlt, hzero₁⟩ := hline t m c hline₁
    obtain ⟨hlc, hzero₂⟩ := hline tᶜ m' c' hline₂
    have htotal := Finset.card_compl_add_card t
    rw [Fintype.card_fin] at htotal
    have ht₁ : t.card = 3 := by omega
    have ht₂ : tᶜ.card = 3 := by omega
    have hzt := hzero₁ ht₁
    have hzc := hzero₂ ht₂
    rcases signed_triple_one_block φ P s t hp hm (fun i _ => hn i) ht₁ hzt with h₁ | h₁ <;>
      rcases signed_triple_one_block φ P s tᶜ hp hm (fun i _ => hn i) ht₂ hzc with h₂ | h₂
    · obtain ⟨i, hi⟩ := hsNeg
      exact False.elim (Finset.mem_compl.mp hi (by by_cases h : i ∈ t; exact h₁ h; exact h₂ (Finset.mem_compl.mpr h)))
    · have heq : s = t := Finset.Subset.antisymm (fun i hi => by
        by_contra ht
        exact Finset.mem_compl.mp (h₂ (Finset.mem_compl.mpr ht)) hi) h₁
      rwa [heq]
    · have heq : s = tᶜ := Finset.Subset.antisymm (fun i hi => Finset.mem_compl.mpr
        (fun ht => Finset.mem_compl.mp (h₁ ht) hi)) h₂
      rwa [heq]
    · obtain ⟨i, hi⟩ := hsPos
      by_cases h : i ∈ t
      · exact False.elim (Finset.mem_compl.mp (h₁ h) hi)
      · exact False.elim (Finset.mem_compl.mp (h₂ (Finset.mem_compl.mpr h)) hi)
  · intro hs
    have hall : ∑ i, P i = 0 := six_conic_points_sum_zero (W⁄L) z y hz hpts d₁ d₀ e₂ e₁ e₀ hinc
    have hh := (six_zero_subtotal_iff_collinear_triples (W⁄L) z y hz hpts s hsPos hsNeg hall).mp hs
    exact line_factor_of_zero_triple (W⁄L) z y hz hpts s hh.1.1 hs d₁ d₀ e₂ e₁ e₀ hinc

/-- On the nonbranch chart the conic polynomial is irreducible over the
ordinate field precisely when the rational subtotal is nonzero. Taking
the ordinate field to be an algebraic closure tests geometric irreducibility. -/
theorem mixed_six_conic_irreducible_iff {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] [DecidableEq L] (W : WeierstrassCurve.Affine F)
    (x : Fin 6 → F) (y : Fin 6 → L) (hx : Function.Injective x)
    (hpts : ∀ i, (W⁄L).Nonsingular (algebraMap F L (x i)) (y i))
    (hbranch : ∀ i, y i ≠ (W⁄L).negY (algebraMap F L (x i)) (y i))
    (ha : ∃ i, y i ∈ Set.range (algebraMap F L)) (hb : ∃ i, y i ∉ Set.range (algebraMap F L))
    (d₁ d₀ e₂ e₁ e₀ : L)
    (hinc : ∀ i, let z := algebraMap F L (x i)
                 (y i)^2 + (d₁*z+d₀)*y i + (e₂*z^2+e₁*z+e₀) = 0) :
    let D : L[X] := C d₁ * X + C d₀
    let E : L[X] := C e₂ * X^2 + C e₁ * X + C e₀
    let σ := FiniteField.frobeniusAlgHom F L
    let s := Finset.univ.filter fun i => σ (y i) = y i
    Irreducible (X^2 + C D * X + C E : L[X][X]) ↔ (∑ i ∈ s, Point.some _ _ (hpts i)) ≠ 0 := by
  simpa only [not_not] using not_congr ((conic_not_irreducible_iff_splits d₁ d₀ e₂ e₁ e₀).trans
    (mixed_six_conic_factor_iff_subtotal_zero W x y hx hpts hbranch ha hb d₁ d₀ e₂ e₁ e₀ hinc))

end TraceCriterion.Results
