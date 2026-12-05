import TraceCriterion.WeilCubic
import Mathlib.FieldTheory.Finite.Basic

open scoped BigOperators
open WeierstrassCurve.Affine

namespace TraceCriterion.Results

/-- In a zero-sum relation, the subtotal of the fixed summands is fixed and is its
own negative when every other summand is negated by the endomorphism. -/
theorem signed_block_subtotal {G ι : Type*} [AddCommGroup G] [Fintype ι] [DecidableEq ι]
    (φ : G →+ G) (P : ι → G) (s : Finset ι) (h : ∑ i, P i = 0)
    (hp : ∀ i ∈ s, φ (P i) = P i) (hm : ∀ i ∈ sᶜ, φ (P i) = -P i) :
    let S := ∑ i ∈ s, P i
    φ S = S ∧ S = -S := by
  let S := ∑ i ∈ s, P i
  let T := ∑ i ∈ sᶜ, P i
  have hz : S + T = 0 := (Finset.sum_add_sum_compl s P).trans h
  have hs : φ S = S := by
    dsimp [S]
    rw [map_sum]
    exact Finset.sum_congr rfl hp
  have ht : φ T = -T := by
    dsimp [T]
    rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hm
  have hj := congrArg φ hz
  rw [map_add, hs, ht, map_zero] at hj
  exact ⟨hs, by change S = -S; abel_nf at *; grind⟩

theorem three_le_of_zero_sum {G ι : Type*} [AddCommGroup G] [DecidableEq ι]
    (P : ι → G) (hn : ∀ i, P i ≠ 0) (hd : ∀ i j, i ≠ j → P i ≠ -P j)
    (s : Finset ι) (hne : s.Nonempty) (hz : ∑ i ∈ s, P i = 0) : 3 ≤ s.card := by
  have hpos := Finset.card_pos.mpr hne
  by_contra! hsmall
  have hc : s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h1 | h2
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    exact hn i (by simpa using hz)
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    exact hd i j hij (eq_neg_of_add_eq_zero_left (by simpa [hij] using hz))

/-- If the fixed subgroup has trivial two-torsion, a mixed zero-sum relation of
nonzero points with no inverse pair has at least three indices of each sign. -/
theorem mixed_blocks_min_three {G ι : Type*} [AddCommGroup G] [Fintype ι] [DecidableEq ι]
    (φ : G →+ G) (P : ι → G) (s : Finset ι) (h : ∑ i, P i = 0)
    (hp : ∀ i ∈ s, φ (P i) = P i) (hm : ∀ i ∈ sᶜ, φ (P i) = -P i)
    (h₂ : ∀ Q : G, φ Q = Q → Q = -Q → Q = 0)
    (hn : ∀ i, P i ≠ 0) (hd : ∀ i j, i ≠ j → P i ≠ -P j)
    (hplus : s.Nonempty) (hminus : sᶜ.Nonempty) :
    (∑ i ∈ s, P i) = 0 ∧ (∑ i ∈ sᶜ, P i) = 0 ∧ 3 ≤ s.card ∧ 3 ≤ sᶜ.card := by
  obtain ⟨hfix, htors⟩ := signed_block_subtotal φ P s h hp hm
  have hs := h₂ _ hfix htors
  have ht := (Finset.sum_add_sum_compl s P).trans h
  rw [hs, zero_add] at ht
  exact ⟨hs, ht, three_le_of_zero_sum P hn hd _ hplus hs,
    three_le_of_zero_sum P hn hd _ hminus ht⟩

section Curve

open Polynomial

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

theorem frobenius_fixed_in_base {z : L}
    (h : FiniteField.frobeniusAlgHom F L z = z) : z ∈ Set.range (algebraMap F L) := by
  let f : F[X] := X ^ Fintype.card F - X
  have hs : f.Splits := by
    rw [splits_iff_card_roots]
    simp [f, FiniteField.roots_X_pow_card_sub_X, natDegree_X_pow_sub_X Fintype.one_lt_card]
  apply hs.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card)
  simpa [f, IsRoot, FiniteField.coe_frobeniusAlgHom] using sub_eq_zero.mpr h

variable [DecidableEq F] [DecidableEq L] (W : WeierstrassCurve.Affine F)

/-- A Frobenius-fixed point killed by two descends to rational two-torsion. -/
theorem fixed_two_torsion_vanishes
    (h₂ : ∀ Q : (W⁄F).Point, Q = -Q → Q = 0)
    (Q : (W⁄L).Point) (hfix : Point.map (FiniteField.frobeniusAlgHom F L) Q = Q)
    (hneg : Q = -Q) : Q = 0 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    obtain ⟨hx, hy⟩ := Point.some.inj hfix
    obtain ⟨x₀, rfl⟩ := frobenius_fixed_in_base hx
    obtain ⟨y₀, rfl⟩ := frobenius_fixed_in_base hy
    let j := Algebra.ofId F L
    have h₀ : (W⁄F).Nonsingular x₀ y₀ := (W.baseChange_nonsingular j.injective x₀ y₀).mp h
    let P₀ : (W⁄F).Point := Point.some x₀ y₀ h₀
    let lift := Point.map (W' := W) j
    have he : lift P₀ = Point.some _ _ h := rfl
    have hneg₀ : P₀ = -P₀ := by
      apply Point.map_injective (W' := W) j
      change lift P₀ = lift (-P₀)
      rw [map_neg, he]
      exact hneg
    rw [← he, h₂ _ hneg₀, map_zero]

/-- On any base-changed Weierstrass curve over a finite field, nonrational
points above rational abscissae are negated by Frobenius. In a mixed
zero-sum fiber with distinct abscissae and no rational two-torsion, both
parts have zero sum and cardinality at least three. -/
theorem frobenius_relation_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → F) (y : ι → L) (hx : Function.Injective x)
    (hpts : ∀ i, (W⁄L).Nonsingular (algebraMap F L (x i)) (y i))
    (h₂ : ∀ Q : (W⁄F).Point, Q = -Q → Q = 0)
    (hsum : (∑ i, Point.some _ _ (hpts i)) = 0) :
    let σ := FiniteField.frobeniusAlgHom F L
    let s := Finset.univ.filter fun i => σ (y i) = y i
    s.Nonempty → sᶜ.Nonempty →
    (∑ i ∈ s, Point.some _ _ (hpts i)) = 0 ∧
    (∑ i ∈ sᶜ, Point.some _ _ (hpts i)) = 0 ∧ 3 ≤ s.card ∧ 3 ≤ sᶜ.card := by
  intro σ s hp hm
  let P (i : ι) := Point.some _ _ (hpts i)
  let φ := Point.map (W' := W) σ
  apply mixed_blocks_min_three φ P s hsum _ _ (fixed_two_torsion_vanishes W h₂)
    (fun i => Point.some_ne_zero (hpts i)) _ hp hm
  · intro i hi
    have hσ := (Finset.mem_filter.mp hi).2
    exact Point.some.injEq .. |>.mpr ⟨σ.commutes _, hσ⟩
  · intro i hi
    have hσ : σ (y i) ≠ y i := by simpa [s] using hi
    have hcases : φ (P i) = P i ∨ φ (P i) = -P i :=
      Point.X_eq_iff.mp (σ.commutes (x i))
    exact hcases.resolve_left (fun h => hσ (Point.some.inj h).2)
  · intro i j hij he
    exact hij (hx ((algebraMap F L).injective (Point.X_eq_iff.mpr (Or.inr he))))

/-- For at most five points a single rational point forces all ordinates to descend. -/
theorem short_relation_descends {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → F) (y : ι → L) (hx : Function.Injective x)
    (hpts : ∀ i, (W⁄L).Nonsingular (algebraMap F L (x i)) (y i))
    (h₂ : ∀ Q : (W⁄F).Point, Q = -Q → Q = 0)
    (hsum : (∑ i, Point.some _ _ (hpts i)) = 0) (hn : Fintype.card ι ≤ 5)
    (ha : ∃ i, y i ∈ Set.range (algebraMap F L)) : ∀ i, y i ∈ Set.range (algebraMap F L) := by
  let σ := FiniteField.frobeniusAlgHom F L
  let s := Finset.univ.filter fun i => σ (y i) = y i
  obtain ⟨j, c, hc⟩ := ha
  have hp : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc ▸ σ.commutes c⟩⟩
  intro i
  by_contra hi
  have hm : sᶜ.Nonempty := ⟨i, by exact Finset.mem_compl.mpr (fun hm => hi (frobenius_fixed_in_base (Finset.mem_filter.mp hm).2))⟩
  obtain ⟨_, _, h₁, h₃⟩ := frobenius_relation_blocks W x y hx hpts h₂ hsum hp hm
  have hc' := Finset.card_compl_add_card s
  change 3 ≤ s.card at h₁
  change 3 ≤ sᶜ.card at h₃
  omega

theorem three_collinear {K : Type*} [Field K] [DecidableEq K]
    {V : WeierstrassCurve.Affine K} {x₁ x₂ x₃ y₁ y₂ y₃ : K}
    {h₁ : V.Nonsingular x₁ y₁} {h₂ : V.Nonsingular x₂ y₂} {h₃ : V.Nonsingular x₃ y₃}
    (hx : x₁ ≠ x₂) (hs : Point.some _ _ h₁ + Point.some _ _ h₂ + Point.some _ _ h₃ = 0) :
    ∃ m c : K, y₁ = m*x₁+c ∧ y₂ = m*x₂+c ∧ y₃ = m*x₃+c := by
  let m := V.slope x₁ x₂ y₁ y₂
  have he := (Point.add_of_X_ne' (h₁ := h₁) (h₂ := h₂) hx).symm.trans
    (eq_neg_of_add_eq_zero_left hs)
  obtain ⟨hex, hey⟩ := Point.some.inj (neg_inj.mp he)
  change V.addX x₁ x₂ m = x₃ at hex
  change m * (V.addX x₁ x₂ m - x₁) + y₁ = y₃ at hey
  rw [hex] at hey
  have hd : m*(x₁-x₂) = y₁-y₂ := by
    rw [show m = _ from V.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  exact ⟨m, y₁-m*x₁, by ring, by linear_combination hd, by linear_combination -hey⟩

/-- Six distinct affine intersections with a conic monic in Y give a zero-sum
relation on a Weierstrass curve. Reduction modulo the curve equation gives
a monic cubic plus a linear polynomial times Y. -/
theorem six_conic_points_sum_zero {K : Type*} [Field K] [DecidableEq K]
    (V : WeierstrassCurve.Affine K) (z y : Fin 6 → K) (hx : Function.Injective z)
    (hpts : ∀ i, V.Nonsingular (z i) (y i)) (d₁ d₀ e₂ e₁ e₀ : K)
    (hinc : ∀ i, (y i)^2 + (d₁*z i+d₀)*y i + (e₂*(z i)^2+e₁*z i+e₀) = 0) :
    (∑ i, Point.some _ _ (hpts i)) = 0 := by
  let A : K[X] := X^3 + C (V.a₂+e₂)*X^2 + C (V.a₄+e₁)*X + C (V.a₆+e₀)
  let B : K[X] := C (d₁-V.a₁)*X+C (d₀-V.a₃)
  have hA : A.degree = 3 := by dsimp [A]; compute_degree!
  have hB : B.degree ≤ 1 := by dsimp [B]; compute_degree!
  let N := Algebra.norm K[X] (affinePolynomialFunction V A B)
  have hN : N.degree = 6 := by
    dsimp only [N, affinePolynomialFunction]
    rw [CoordinateRing.degree_norm_smul_basis, hA, max_eq_left]
    · rfl
    · grw [hB]
      decide
  have hn : N ≠ 0 := fun h => by simp [h] at hN
  refine affine_incidence_points_sum_zero V A B z y hx hpts ?_ hn ?_
  · intro i
    have hc := (V.equation_iff _ _).mp (hpts i).1
    simp only [A, B, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination hinc i - hc
  · change N.natDegree = Fintype.card (Fin 6)
    rw [Fintype.card_fin]
    exact natDegree_eq_of_degree_eq_some hN

/-- A monic plane conic through a mixed six-point relation splits as two affine lines.
The factorization is an identity of polynomials in Y over L[X], also over finite fields. -/
theorem mixed_six_conic_factors
    (x : Fin 6 → F) (y : Fin 6 → L) (hx : Function.Injective x)
    (hpts : ∀ i, (W⁄L).Nonsingular (algebraMap F L (x i)) (y i))
    (h₂ : ∀ Q : (W⁄F).Point, Q = -Q → Q = 0)
    (ha : ∃ i, y i ∈ Set.range (algebraMap F L)) (hb : ∃ i, y i ∉ Set.range (algebraMap F L))
    (d₁ d₀ e₂ e₁ e₀ : L)
    (hinc : ∀ i, let z := algebraMap F L (x i)
                 (y i)^2 + (d₁*z+d₀)*y i + (e₂*z^2+e₁*z+e₀) = 0) :
    let D : L[X] := C d₁ * X + C d₀
    let E : L[X] := C e₂ * X^2 + C e₁ * X + C e₀
    ∃ m c : L, let v : L[X] := C m * X + C c
               (X^2 + C D * X + C E : L[X][X]) = (X-C v)*(X+C (D+v)) := by
  intro D E
  let σ := FiniteField.frobeniusAlgHom F L
  let s := Finset.univ.filter fun i => σ (y i) = y i
  obtain ⟨j, c, hc⟩ := ha
  obtain ⟨k, hk⟩ := hb
  have hp : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc ▸ σ.commutes c⟩⟩
  have hm : sᶜ.Nonempty := ⟨k, by exact Finset.mem_compl.mpr (fun hm => hk (frobenius_fixed_in_base (Finset.mem_filter.mp hm).2))⟩
  have hsum := six_conic_points_sum_zero (W⁄L) (algebraMap F L ∘ x) y
    ((algebraMap F L).injective.comp hx) hpts d₁ d₀ e₂ e₁ e₀ hinc
  obtain ⟨hs, _, hpos, hneg⟩ := frobenius_relation_blocks W x y hx hpts h₂ hsum hp hm
  change (∑ i ∈ s, _) = _ at hs
  change 3 ≤ s.card at hpos
  change 3 ≤ sᶜ.card at hneg
  have hcard := Finset.card_compl_add_card s
  rw [Fintype.card_fin] at hcard
  have heq : s.card = 3 := by omega
  obtain ⟨a,b,k,hab,hak,hbk,hset⟩ := Finset.card_eq_three.mp heq
  rw [hset] at hs
  simp only [Finset.sum_insert (by simp [hab,hak] : a ∉ ({b,k} : Finset _)),
    Finset.sum_insert (by simpa using hbk : b ∉ ({k} : Finset _)), Finset.sum_singleton, ← add_assoc] at hs
  let z := algebraMap F L ∘ x
  have hz : Function.Injective z := (algebraMap F L).injective.comp hx
  obtain ⟨m,c',h₁,h₂',h₃⟩ := three_collinear (hz.ne hab) hs
  refine ⟨m,c', ?_⟩
  let v : L[X] := C m * X + C c'
  have hv : ∀ i ∈ s, y i = m*z i + c' := by
    intro i hi
    rw [hset] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h₁, h₂', h₃]
  have hpoly : v^2+D*v+E = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (hz.comp (Subtype.val_injective (p := (· ∈ s))))
    · intro i
      change (v^2+D*v+E).eval (z i) = 0
      simp only [v,D,E,eval_add,eval_pow,eval_mul,eval_C,eval_X, ← hv i i.property]
      exact hinc i
    · rw [Fintype.card_coe, heq]
      dsimp only [v,D,E]
      compute_degree!
  have hE : E = -(v^2+D*v) := eq_neg_of_add_eq_zero_right hpoly
  change (X^2+C D*X+C E : L[X][X]) = (X-C v)*(X+C (D+v))
  rw [hE]
  simp only [map_neg, map_add, map_pow, map_mul]
  ring

end Curve
end TraceCriterion.Results
