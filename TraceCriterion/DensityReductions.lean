import TraceCriterion.DensityFields
import TraceCriterion.MarkedDensity

/-! Complete splitting of the reductions defining the two-scale density predicates. -/

namespace TraceCriterion.DensityReductions

open Polynomial Finset Filter
open scoped Topology

/-- Labels indicate the rational splitting-field degree. -/
inductive Model | six | twelve | eighteen | thirtySix

namespace Model

/-- Integral models obtained by clearing the denominator four in the first factor. -/
noncomputable def integral (m : Model) : ℤ[X] :=
  let f := C 4 * X^3 - C 5
  let g := X^2-C (-5)
  let h := X^3-C 7
  match m with
  | .six => f
  | .twelve => f*g
  | .eighteen => f*h
  | .thirtySix => f*g*h

noncomputable def rational : Model → ℚ[X]
  | .six => DensityFields.cubic
  | .twelve => DensityFields.cubic * DensityFields.quadratic
  | .eighteen => DensityFields.cubic * DensityFields.seven
  | .thirtySix => (DensityFields.cubic * DensityFields.quadratic) * DensityFields.seven

theorem integral_map_rat (m : Model) :
    m.integral.map (Int.castRingHom ℚ) = C 4 * m.rational := by
  have h : (C 4 * X^3 - C 5 : ℚ[X]) = C 4 * (X^3-C (5/4)) := by
    rw [mul_sub,← C_mul]
    norm_num
  cases m <;> simp only [integral,rational,DensityFields.cubic,DensityFields.quadratic,DensityFields.seven,
    Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_pow,map_X,Int.coe_castRingHom,
    Int.cast_ofNat,Int.cast_neg,h,mul_assoc]

/-- Complete splitting of the integral reduction at a prime above seven. -/
def splitsAt (m : Model) (p : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime), 7 < p ∧ (m.integral.map (Int.castRingHom (ZMod p))).Splits

end Model

private theorem small {p : ℕ} (a : ℕ) (h : 0<a) (hh : a<p) : (a:ZMod p) ≠ 0 :=
  fun e => (Nat.not_dvd_of_pos_of_lt h hh) ((ZMod.natCast_eq_zero_iff a p).mp e)

private theorem cube_splits {p : ℕ} [Fact p.Prime] (hp : 7<p) {a : ZMod p} (ha : a ≠ 0) :
    (X^3-C a).Splits ↔ p%3=1 ∧ ∃ x : ZMod p, x^3=a := by
  classical
  let f : (ZMod p)[X] := X^3-C a
  have h3 : f.natDegree = 3 := natDegree_X_pow_sub_C a
  constructor
  · intro hs
    obtain ⟨r,hr⟩ := hs.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide : 0<3)]; decide)
    have hmod : p%3≠0 := by
      intro h
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 (Nat.dvd_of_mod_eq_zero h) with h|h <;> omega
    refine ⟨?_,r,by simpa [sub_eq_zero] using hr⟩
    by_contra hn
    have h2 : p%3=2 := by omega
    have hd : f.roots.Nodup := nodup_roots (separable_X_pow_sub_C a (small 3 (by decide) (by omega)) ha)
    have hc : f.roots.toFinset.card=3 := (Multiset.toFinset_card_of_nodup hd).trans
      (hs.natDegree_eq_card_roots.symm.trans h3)
    have hl : f.roots.toFinset.card ≤ 1 := Finset.card_le_one.mpr (by
      intro x hx y hy
      have ex : x^3=a := by simpa [f,Polynomial.mem_roots,Polynomial.IsRoot,sub_eq_zero, X_pow_sub_C_ne_zero (by decide : 0<3) a] using hx
      have ey : y^3=a := by simpa [f,Polynomial.mem_roots,Polynomial.IsRoot,sub_eq_zero, X_pow_sub_C_ne_zero (by decide : 0<3) a] using hy
      exact (SexticTwist.cube_bijective h2).injective (ex.trans ey.symm))
    omega
  · rintro ⟨h, r, hr⟩
    have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
      rw [Fintype.card_units,ZMod.card]
      omega
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 hd
    have H : IsPrimitiveRoot (z : ZMod p) 3 := by
      rw [← hz,← orderOf_units]
      exact IsPrimitiveRoot.orderOf _
    exact X_pow_sub_C_splits_of_isPrimitiveRoot H hr

private theorem square_splits {p : ℕ} [Fact p.Prime] (hp : 7<p) (a : ZMod p) :
    (X^2-C a).Splits ↔ IsSquare a := by
  constructor
  · intro hs
    obtain ⟨r,hr⟩ := hs.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide : 0<2)]; decide)
    exact ⟨r,by simpa [sq] using (show r^2=a by simpa [sub_eq_zero] using hr).symm⟩
  · rintro ⟨r,hr⟩
    exact X_pow_sub_C_splits_of_isPrimitiveRoot (IsPrimitiveRoot.neg_one p (by omega)) (by simpa [sq] using hr.symm)

set_option maxHeartbeats 600000 in
private theorem reductions {p : ℕ} [Fact p.Prime] (hp : 7<p) :
    let s (m : Model) := (m.integral.map (Int.castRingHom (ZMod p))).Splits
    let c := p%3=1 ∧ ∃ x : ZMod p, x^3=5/4
    let q := IsSquare (-5:ZMod p)
    let e := ∃ x : ZMod p, x^3=7
    (s .six ↔ c) ∧ (s .twelve ↔ c ∧ q) ∧ (s .eighteen ↔ c ∧ e) ∧
      (s .thirtySix ↔ c ∧ q ∧ e) := by
  have n4 : (4:ZMod p) ≠ 0 := small 4 (by decide) (by omega)
  have n5 : (5:ZMod p) ≠ 0 := small 5 (by decide) (by omega)
  have n7 : (7:ZMod p) ≠ 0 := small 7 (by decide) hp
  have n45 := div_ne_zero n5 n4
  have r : (C 4 * X^3 - C 5 : (ZMod p)[X]) = C 4 * (X^3-C (5/4)) := by
    rw [mul_sub,← C_mul]; congr 2; field_simp
  have hz : (C 4 : (ZMod p)[X]) ≠ 0 := C_ne_zero.mpr n4
  have h1 := X_pow_sub_C_ne_zero (by decide : 0<3) (5/4:ZMod p)
  have h2 := X_pow_sub_C_ne_zero (by decide : 0<2) (-5:ZMod p)
  have h3 := X_pow_sub_C_ne_zero (by decide : 0<3) (7:ZMod p)
  simp only [Model.integral,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_pow,map_X,
    Int.coe_castRingHom,Int.cast_ofNat,Int.cast_neg,r,splits_mul (mul_ne_zero (mul_ne_zero hz h1) h2) h3,
    splits_mul (mul_ne_zero hz h1) h2,splits_mul (mul_ne_zero hz h1) h3,splits_mul hz h1,Splits.C,true_and,
    cube_splits hp n45,cube_splits hp n7,square_splits hp]
  tauto

private theorem good_iff {p : ℕ} [h : Fact p.Prime] (hp : 7<p) (m : Model) :
    m.splitsAt p ↔ (m.integral.map (Int.castRingHom (ZMod p))).Splits :=
  ⟨fun ⟨_,_,H⟩ => H,fun H => ⟨h,hp,H⟩⟩

/-- The cubic model splits completely precisely on split primes where five
fourths has a cube root. -/
theorem six_splits_iff {p : ℕ} [Fact p.Prime] (hp : 7 < p) :
    Model.six.splitsAt p ↔ p % 3 = 1 ∧ ∃ x : ZMod p, x ^ 3 = 5/4 :=
  (good_iff hp .six).trans (reductions hp).1

/-- The good split primes and both marked sampling families are respectively
a complete-splitting class and differences of nested complete-splitting classes. -/
theorem prime_predicates (p : ℕ) :
    (MarkedDensity.Split p ↔ Model.twelve.splitsAt p) ∧
    (MarkedDensity.Eligible p ↔ Model.six.splitsAt p ∧ ¬Model.eighteen.splitsAt p) ∧
    (MarkedDensity.SquareEligible p ↔ Model.twelve.splitsAt p ∧ ¬Model.thirtySix.splitsAt p) := by
  by_cases H : p.Prime ∧ 7<p
  · have : Fact p.Prime := ⟨H.1⟩
    have hp := H.2
    have hsplit : MarkedDensity.Split p ↔ p%3=1 ∧ (∃ x : ZMod p,x^3=5/4) ∧ IsSquare (-5:ZMod p) :=
      ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨inferInstance,hp,h⟩⟩
    have hel : MarkedDensity.Eligible p ↔ p%3=1 ∧ (∀ x : ZMod p,x^3≠7) ∧ ∃ x : ZMod p,x^3=5/4 :=
      ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨inferInstance,hp,h⟩⟩
    obtain ⟨h₆,h₁₂,h₁₈,h₃₆⟩ := reductions hp
    have g₆ := (good_iff hp .six).trans h₆
    have g₁₂ := (good_iff hp .twelve).trans h₁₂
    have g₁₈ := (good_iff hp .eighteen).trans h₁₈
    have g₃₆ := (good_iff hp .thirtySix).trans h₃₆
    have he : MarkedDensity.Eligible p ↔ Model.six.splitsAt p ∧ ¬Model.eighteen.splitsAt p := by
      constructor
      · intro H
        obtain ⟨hs,hn,hc⟩ := hel.mp H
        exact ⟨g₆.mpr ⟨hs,hc⟩,fun h => let ⟨x,hx⟩ := (g₁₈.mp h).2; hn x hx⟩
      · rintro ⟨h,hn⟩
        obtain ⟨hs,hc⟩ := g₆.mp h
        exact hel.mpr ⟨hs,fun x hx => hn (g₁₈.mpr ⟨⟨hs,hc⟩,x,hx⟩),hc⟩
    refine ⟨hsplit.trans (and_assoc.symm.trans g₁₂.symm),he,?_⟩
    constructor
    · rintro ⟨h,hq⟩
      obtain ⟨hs,hn,hc⟩ := hel.mp h
      exact ⟨g₁₂.mpr ⟨⟨hs,hc⟩,hq⟩,fun h => let ⟨x,hx⟩ := (g₃₆.mp h).2.2; hn x hx⟩
    · rintro ⟨h,hn⟩
      obtain ⟨⟨hs,hc⟩,hq⟩ := g₁₂.mp h
      exact ⟨hel.mpr ⟨hs,fun x hx => hn (g₃₆.mpr ⟨⟨hs,hc⟩,hq,x,hx⟩),hc⟩,hq⟩
  · have hn (m : Model) : ¬m.splitsAt p := fun ⟨h,h7,_⟩ => H ⟨h.out,h7⟩
    have he : ¬MarkedDensity.Eligible p := fun ⟨h,h7,_⟩ => H ⟨h.out,h7⟩
    have hs : ¬MarkedDensity.Split p := fun ⟨h,h7,_⟩ => H ⟨h.out,h7⟩
    simp [hs,he,hn,MarkedDensity.SquareEligible]

private theorem nested {p : ℕ} :
    (Model.eighteen.splitsAt p → Model.six.splitsAt p) ∧
    (Model.thirtySix.splitsAt p → Model.twelve.splitsAt p) := by
  constructor
  · rintro ⟨h,hp,hs⟩
    exact (good_iff hp _).mpr ((reductions hp).1.mpr (((reductions hp).2.2.1.mp hs).1))
  · rintro ⟨h,hp,hs⟩
    obtain ⟨hc,hq,_⟩ := (reductions hp).2.2.2.mp hs
    exact (good_iff hp _).mpr ((reductions hp).2.1.mpr ⟨hc,hq⟩)

/-- A prime-density limit over real cutoffs restricts to natural cutoffs. -/
theorem nat_density {A : ℕ → Prop} {a : ℝ} (h : PrimeDensities.HasDensity A a) :
    MarkedDensity.HasDensity A a := by
  apply (h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).congr
  intro n
  classical
  simp [PrimeDensities.count,MarkedDensity.count,Nat.primesLE_eq_filter_Ioc_zero,filter_filter]

/-- The density of the difference of two nested prime sets. -/
theorem density_diff {A B : ℕ → Prop} {a b : ℝ}
    (hA : MarkedDensity.HasDensity A a) (hB : MarkedDensity.HasDensity B b)
    (hsub : ∀ p,B p → A p) : MarkedDensity.HasDensity (fun p => A p ∧ ¬B p) (a-b) := by
  classical
  apply (hA.sub hB).congr
  intro n
  let f (P : ℕ → Prop) := (Nat.primesLE n).filter P
  have he : f (fun p => A p ∧ ¬B p) = f A \ f B := by
    ext x; simp [f]; tauto
  have hle : f B ⊆ f A := Finset.monotone_filter_right _ fun x _ => hsub x
  change (↑(f A).card:ℝ)/_ - (↑(f B).card:ℝ)/_ = (↑(f _).card:ℝ)/_
  rw [← sub_div,he,Finset.card_sdiff_of_subset hle,Nat.cast_sub (Finset.card_le_card hle)]

/-- The four complete-splitting densities alone imply all three density
conclusions for the actual point and marked-count predicates. -/
theorem densities_of_complete_splitting
    (h₆ : PrimeDensities.HasDensity Model.six.splitsAt (1/6))
    (h₁₂ : PrimeDensities.HasDensity Model.twelve.splitsAt (1/12))
    (h₁₈ : PrimeDensities.HasDensity Model.eighteen.splitsAt (1/18))
    (h₃₆ : PrimeDensities.HasDensity Model.thirtySix.splitsAt (1/36)) :
    MarkedDensity.HasDensity MarkedDensity.PointsAgree (7/12) ∧
    MarkedDensity.HasDensity MarkedDensity.Agreement (1/18) ∧
    Tendsto (fun n => (MarkedDensity.count MarkedDensity.Agreement n : ℝ) /
      MarkedDensity.count MarkedDensity.Eligible n) atTop (𝓝 (1/2)) := by
  have hS : MarkedDensity.Split = Model.twelve.splitsAt := funext fun p => propext (prime_predicates p).1
  have hE := density_diff (nat_density h₆) (nat_density h₁₈) (fun _ => nested.1)
  have hQ := density_diff (nat_density h₁₂) (nat_density h₃₆) (fun _ => nested.2)
  have he : MarkedDensity.Eligible = _ := funext fun p => propext (prime_predicates p).2.1
  have hq : MarkedDensity.SquareEligible = _ := funext fun p => propext (prime_predicates p).2.2
  rw [← he] at hE
  rw [← hq] at hQ
  rw [show (1/6-1/18:ℝ) = 1/9 by norm_num] at hE
  rw [show (1/12-1/36:ℝ) = 1/18 by norm_num] at hQ
  exact ⟨MarkedDensity.point_density_of_splitting (hS ▸ h₁₂),MarkedDensity.marked_densities_of_splitting hQ hE⟩

end TraceCriterion.DensityReductions
