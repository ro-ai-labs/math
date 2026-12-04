import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Basic
import TraceCriterion.Results

open Polynomial
open scoped BigOperators

namespace TraceCriterion.Results

/-- A monic split squarefree polynomial of degree `r` has an injective enumeration of
its roots whose linear factors multiply to the original polynomial. -/
theorem monic_split_squarefree_root_enumeration {F : Type*} [Field F] {f : F[X]} {r : ℕ}
    (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f) (hdeg : f.natDegree = r) :
    ∃ x : Fin r → F, Function.Injective x ∧ f = Targets.splitPoly x ∧
      ∀ a : F, f.IsRoot a ↔ ∃ i, x i = a := by
  classical
  have hnodup : f.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro a
    rw [count_roots, rootMultiplicity_le_iff hm.ne_zero]
    intro hd
    have hd' : (X - C a) * (X - C a) ∣ f := by
      simpa only [pow_add, pow_one] using hd
    exact (prime_X_sub_C a).not_isUnit (hsq (X - C a) hd')
  let roots : Finset F := ⟨f.roots, hnodup⟩
  have hcard : roots.card = r := by
    change f.roots.card = r
    exact hs.natDegree_eq_card_roots.symm.trans hdeg
  let e : Fin r ≃ roots := (Finset.equivFinOfCardEq hcard).symm
  let x : Fin r → F := fun i => (e i : F)
  refine ⟨x, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · calc
      f = (f.roots.map fun a => X - C a).prod := hs.eq_prod_roots_of_monic hm
      _ = ∏ a ∈ roots, (X - C a) := rfl
      _ = ∏ a : roots, (X - C (a : F)) := (Finset.prod_coe_sort roots _).symm
      _ = Targets.splitPoly x := (e.prod_comp fun a : roots => X - C (a : F)).symm
  · intro a
    constructor
    · intro ha
      have hmem : a ∈ roots := (mem_roots hm.ne_zero).mpr ha
      obtain ⟨i, hi⟩ := e.surjective (⟨a, hmem⟩ : roots)
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (mem_roots hm.ne_zero).mp (e i).property

/-- The quotient-algebra character criterion stated in terms of the roots of `f`. -/
theorem root_free_quotient_character_criterion
    (p r : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hr : 0 < r) (hrp : r < p)
    (f g : (ZMod p)[X]) (hm : f.Monic) (hs : f.Splits) (hsq : Squarefree f)
    (hdeg : f.natDegree = r) (hg : ∀ a : ZMod p, f.IsRoot a → g.eval a ≠ 0) :
    Algebra.trace (ZMod p) (AdjoinRoot f) (AdjoinRoot.mk f g ^ ((p - 1) / 2)) =
      (r : ZMod p) ↔ ∀ a : ZMod p, f.IsRoot a → ∃ y : ZMod p, y ^ 2 = g.eval a := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨x, hx, hfactor, hroot⟩ := monic_split_squarefree_root_enumeration hm hs hsq hdeg
  have hvalues : ∀ i, g.eval (x i) ≠ 0 :=
    fun i => hg (x i) ((hroot (x i)).mpr ⟨i, rfl⟩)
  calc
    Algebra.trace (ZMod p) (AdjoinRoot f) (AdjoinRoot.mk f g ^ ((p - 1) / 2)) =
        (r : ZMod p) ↔ ∀ i, ∃ y : ZMod p, y ^ 2 = g.eval (x i) := by
      rw [hfactor]
      exact quotient_character_criterion_half p r hp hodd hr hrp x hx g hvalues
    _ ↔ ∀ a : ZMod p, f.IsRoot a → ∃ y : ZMod p, y ^ 2 = g.eval a := by
      constructor
      · intro hall a ha
        obtain ⟨i, rfl⟩ := (hroot a).mp ha
        exact hall i
      · intro hall i
        exact hall (x i) ((hroot (x i)).mpr ⟨i, rfl⟩)

/-- A monic quintic divisor inherits splitting, squarefreeness, and the cubic's
nonvanishing from the ambient polynomial. -/
theorem quintic_cubic_quotient_character_criterion
    (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 < p)
    (f H : (ZMod p)[X]) (hm : f.Monic) (hdeg : f.natDegree = 5) (hdvd : f ∣ H)
    (hHs : H.Splits) (hHsq : Squarefree H)
    (hHnz : ∀ a : ZMod p, H.IsRoot a → a ^ 3 + 7 ≠ 0) :
    Algebra.trace (ZMod p) (AdjoinRoot f)
        (AdjoinRoot.mk f (X ^ 3 + C (7 : ZMod p)) ^ ((p - 1) / 2)) = (5 : ZMod p) ↔
      ∀ a : ZMod p, f.IsRoot a → ∃ y : ZMod p, y ^ 2 = a ^ 3 + 7 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two (ne_of_gt (lt_trans (by decide : 2 < 5) hp5))
  have hs : f.Splits := hHs.of_dvd hHsq.ne_zero hdvd
  have hsq : Squarefree f := hHsq.squarefree_of_dvd hdvd
  have hnz (a : ZMod p) (ha : f.IsRoot a) :
      (X ^ 3 + C (7 : ZMod p)).eval a ≠ 0 := by
    have hHa : H.IsRoot a := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ha).trans hdvd)
    simpa only [eval_add, eval_pow, eval_X, eval_C] using hHnz a hHa
  simpa only [eval_add, eval_pow, eval_X, eval_C, Nat.cast_ofNat] using
    root_free_quotient_character_criterion p 5 hp hodd (by decide) hp5
      f (X ^ 3 + C (7 : ZMod p)) hm hs hsq hdeg hnz

end TraceCriterion.Results
