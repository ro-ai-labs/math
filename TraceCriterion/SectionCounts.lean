import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! # Signed configurations in a finite abelian group

A signed configuration contains no point together with its negative. This also
excludes points of order dividing two. The cardinalities below count unordered
sets of actual group elements, retaining the sign of each chosen point.
-/

namespace TraceCriterion.SectionCounts

open Finset
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Configurations of size `j` and prescribed subtotal `T`. -/
def configurations (j : ℕ) (T : G) : Finset (Finset G) :=
  (univ.powersetCard j).filter fun s => (∑ x ∈ s, x) = T ∧ ∀ x ∈ s, -x ∉ s

@[simp] theorem mem_configurations {s : Finset G} {j : ℕ} {T : G} :
    s ∈ configurations j T ↔ s.card = j ∧ (∑ x ∈ s, x) = T ∧ ∀ x ∈ s, -x ∉ s := by
  simp [configurations]

/-- A fiber of multiplication by a natural number. Its fiber at zero is the
corresponding torsion subgroup, viewed as a finite set. -/
def multipleFiber (j : ℕ) (T : G) : Finset G := univ.filter fun x => j • x = T

@[simp] theorem mem_multipleFiber {j : ℕ} {T x : G} :
    x ∈ multipleFiber j T ↔ j • x = T := by simp [multipleFiber]

/-- Every nonempty fiber of multiplication has the cardinality of its kernel. -/
theorem card_multipleFiber (j : ℕ) (T : G) :
    (multipleFiber j T).card =
      if T ∈ Set.range (fun x : G => j • x) then (multipleFiber j (0 : G)).card else 0 := by
  classical
  split_ifs with h
  · obtain ⟨a, rfl⟩ := h
    apply card_nbij' (fun x => x - a) (fun x => x + a)
    · intro x hx
      simp_all [nsmul_sub, mem_multipleFiber]
    · intro x hx
      simp_all [mem_multipleFiber]
    · intro x _
      simp
    · intro x _
      simp
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x hx => h ⟨x, mem_multipleFiber.mp hx⟩

omit [Fintype G] [DecidableEq G] in
private theorem neg_ne_iff {x : G} : -x ≠ x ↔ 2 • x ≠ 0 := by
  rw [two_nsmul]
  apply not_congr
  constructor
  · intro h
    calc x + x = -x + x := congrArg (· + x) h.symm
         _ = 0 := neg_add_cancel x
  · intro h
    exact (eq_neg_of_add_eq_zero_left h).symm

/-- No signed singleton can have a two-torsion subtotal. -/
theorem configurations_one_empty {T : G} (hT : 2 • T = 0) : configurations 1 T = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hc, hsum, hf⟩ := mem_configurations.mp hs
  obtain ⟨x, rfl⟩ := card_eq_one.mp hc
  simp only [sum_singleton] at hsum
  subst x
  exact (neg_ne_iff.mp (by simpa using hf T (by simp))) hT

private def pairStarts (T : G) : Finset G :=
  univ \ (multipleFiber 2 0 ∪ multipleFiber 2 T)

private theorem mem_pairStarts {T x : G} :
    x ∈ pairStarts T ↔ 2 • x ≠ 0 ∧ 2 • x ≠ T := by
  simp [pairStarts]

private theorem pair_ok {T x : G} (hT : 2 • T = 0) (hn : T ≠ 0)
    (hx : x ∈ pairStarts T) : ({x, T - x} : Finset G) ∈ configurations 2 T := by
  obtain ⟨h0, h1⟩ := mem_pairStarts.mp hx
  have hd : x ≠ T - x := fun he => h1 (by rw [two_nsmul]; exact (sub_eq_iff_eq_add.mp he.symm).symm)
  have hy : 2 • (T - x) ≠ 0 := by simpa [nsmul_sub, hT] using h0
  have hxy : -x ≠ T - x := fun he => hn (by simpa using sub_eq_iff_eq_add.mp he.symm)
  have hyx : -(T - x) ≠ x := fun he => hxy (by simpa using (congrArg Neg.neg he).symm)
  rw [mem_configurations]
  refine ⟨by simp [hd], by simp [hd], ?_⟩
  intro z hz
  simp only [mem_insert, mem_singleton] at hz ⊢
  rcases hz with rfl | rfl
  · exact not_or.mpr ⟨neg_ne_iff.mpr h0, hxy⟩
  · exact not_or.mpr ⟨hyx, neg_ne_iff.mpr hy⟩

private theorem pair_fiber {T : G} {s : Finset G} (hs : s ∈ configurations 2 T) :
    ((pairStarts T).filter fun x => ({x, T - x} : Finset G) = s) = s := by
  obtain ⟨hc, hsum, hf⟩ := mem_configurations.mp hs
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  simp only [sum_insert (by simpa using hab : a ∉ ({b} : Finset G)), sum_singleton] at hsum
  subst T
  have ha := neg_ne_iff.mp (show -a ≠ a from fun he => hf a (by simp) (by simp [he]))
  have hb := neg_ne_iff.mp (show -b ≠ b from fun he => hf b (by simp) (by simp [he]))
  ext x
  constructor
  · intro hx
    rw [← (mem_filter.mp hx).2]
    simp
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine mem_filter.mpr ⟨mem_pairStarts.mpr ⟨ha, ?_⟩, ?_⟩
      · simpa [two_nsmul] using hab
      · simp
    · refine mem_filter.mpr ⟨mem_pairStarts.mpr ⟨hb, ?_⟩, ?_⟩
      · simpa [two_nsmul] using Ne.symm hab
      · simp [pair_comm]

/-- The nonzero two-torsion pair formula of Section 3, counting unordered
signed pairs. -/
theorem pair_count {T : G} (hT : 2 • T = 0) (hn : T ≠ 0) :
    (configurations 2 T).card =
      (Fintype.card G - (multipleFiber 2 (0 : G)).card -
        (if T ∈ Set.range (fun x : G => 2 • x) then (multipleFiber 2 (0 : G)).card else 0)) / 2 := by
  classical
  have hc := card_eq_sum_card_fiberwise
    (s := pairStarts T) (t := configurations 2 T) (fun x hx => pair_ok hT hn hx)
  have hf : (pairStarts T).card = (configurations 2 T).card * 2 := by
    refine hc.trans (sum_const_nat ?_)
    intro s hs
    rw [pair_fiber hs]
    exact (mem_configurations.mp hs).1
  have hd : Disjoint (multipleFiber 2 0) (multipleFiber 2 T) := by
    rw [disjoint_left]
    exact fun x hx hy => hn ((mem_multipleFiber.mp hy).symm.trans (mem_multipleFiber.mp hx))
  rw [pairStarts, card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint hd,
    card_multipleFiber 2 T] at hf
  omega

/-- Two distinct signed points cannot sum to zero. -/
theorem configurations_two_zero_empty : configurations 2 (0 : G) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hc, hsum, hf⟩ := mem_configurations.mp hs
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  simp [hab] at hsum
  exact hf a (by simp) (mem_insert.mpr (.inr (mem_singleton.mpr (eq_neg_of_add_eq_zero_right hsum).symm)))

private theorem translate_mem {n : ℕ} {S T : G} (hT : 2 • T = 0)
    {s : Finset G} (hs : s ∈ configurations n S) :
    s.image (· + T) ∈ configurations n (S + n • T) := by
  obtain ⟨hc, hsum, hf⟩ := mem_configurations.mp hs
  rw [mem_configurations]
  refine ⟨(card_image_of_injective _ (add_left_injective T)).trans hc, ?_, ?_⟩
  · rw [sum_image (fun _ _ _ _ h => add_right_cancel h), sum_add_distrib, hsum, sum_const, hc]
  · have hneg : -T = T := (eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using hT : T + T = 0)).symm
    intro x hx hnx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, he⟩ := mem_image.mp hnx
    have e : b = -a := add_right_cancel (b := T) (he.trans (by rw [neg_add_rev, hneg]; abel))
    exact hf a ha (e ▸ hb)

/-- Translation by a two-torsion point preserves the sign exclusion and
shifts the subtotal by the size of the configuration times that point. -/
theorem translate_count (n : ℕ) (S : G) {T : G} (hT : 2 • T = 0) :
    (configurations n S).card = (configurations n (S + n • T)).card := by
  have ht : T + T = 0 := by simpa [two_nsmul] using hT
  have hh : S + n • T + n • T = S := by rw [add_assoc, ← nsmul_add, ht, nsmul_zero, add_zero]
  have hi (s : Finset G) : (s.image (· + T)).image (· + T) = s := by
    rw [image_image]
    change s.image (fun a => a + T + T) = s
    simp only [add_assoc, ht, add_zero, image_id']
  apply card_nbij' (fun s => s.image (· + T)) (fun s => s.image (· + T))
  · exact fun _ hs => translate_mem hT hs
  · intro s hs
    simpa [hh] using translate_mem hT hs
  · exact fun s _ => hi s
  · exact fun s _ => hi s

/-- All two-torsion subtotals have the same number of triples. -/
theorem triple_count_translate {T : G} (hT : 2 • T = 0) :
    (configurations 3 (0 : G)).card = (configurations 3 T).card := by
  simpa [show 3 • T = T by rw [show 3 = 2 + 1 by decide, add_nsmul, hT]; simp]
    using translate_count 3 (0 : G) hT

private def outside (j : ℕ) : Finset G := univ \ multipleFiber j 0

private theorem mem_outside {j : ℕ} {x : G} : x ∈ outside j ↔ j • x ≠ 0 := by
  simp [outside]

private theorem card_outside (j : ℕ) : (outside j : Finset G).card =
    Fintype.card G - (multipleFiber j (0 : G)).card := by
  simp [outside, card_sdiff_of_subset]

private def third (p : G × G) : G := -(p.1 + p.2)

/-- Ordered zero-sum triples with each point outside the two-torsion. The third
point is determined by the first two. -/
private def rawTriples : Finset (G × G) :=
  univ.filter fun p => p.1 ∈ outside 2 ∧ p.2 ∈ outside 2 ∧ third p ∈ outside 2

private theorem mem_raw {p : G × G} : p ∈ rawTriples ↔
    p.1 ∈ outside 2 ∧ p.2 ∈ outside 2 ∧ third p ∈ outside 2 := by simp [rawTriples]

private theorem raw_card : (rawTriples : Finset (G × G)).card =
    (Fintype.card G - (multipleFiber 2 (0 : G)).card) *
      (Fintype.card G - 2 * (multipleFiber 2 (0 : G)).card) := by
  classical
  have hc := card_eq_sum_card_fiberwise (s := rawTriples) (t := (outside 2 : Finset G))
    (f := Prod.fst) (fun _ h => (mem_raw.mp h).1)
  rw [hc, ← card_outside]
  apply sum_const_nat
  intro a ha
  have hn := mem_outside.mp ha
  let v : G := -(2 • a)
  have he : ∀ b : G, 2 • third (a,b) ≠ 0 ↔ 2 • b ≠ v := by
    intro b
    simp [third, v, add_eq_zero_iff_neg_eq]
  let good := univ \ (multipleFiber 2 0 ∪ multipleFiber 2 v)
  have hb : (rawTriples.filter (fun p : G × G => p.1 = a)).card = good.card := by
    apply card_nbij' Prod.snd (fun b => (a,b))
    · rintro ⟨x,b⟩ h
      have hh : (x,b) ∈ rawTriples := (mem_filter.mp h).1
      have hx : x = a := (mem_filter.mp h).2
      subst x
      obtain ⟨_, h1, h2⟩ := mem_raw.mp hh
      simpa [good] using And.intro (mem_outside.mp h1) ((he b).mp (mem_outside.mp h2))
    · intro b h
      have hh : 2 • b ≠ 0 ∧ 2 • b ≠ v := by simpa [good] using h
      exact mem_filter.mpr ⟨mem_raw.mpr ⟨ha, mem_outside.mpr hh.1, mem_outside.mpr ((he b).mpr hh.2)⟩, rfl⟩
    · rintro ⟨x,b⟩ h
      exact Prod.ext (mem_filter.mp h).2.symm rfl
    · intro _ _
      rfl
  have hd : Disjoint (multipleFiber 2 0) (multipleFiber 2 v) := by
    rw [disjoint_left]
    intro b h0 hv
    have h := (mem_multipleFiber.mp hv).symm.trans (mem_multipleFiber.mp h0)
    exact hn (by simpa [v] using h)
  have hv : v ∈ Set.range (fun x : G => 2 • x) := ⟨-a, by simp [v]⟩
  rw [hb, show good = _ from rfl, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hd,
    card_univ, card_multipleFiber 2 v, ite_eq_left hv, two_mul]

private def dup (x : G) : G := -(2 • x)

omit [Fintype G] [DecidableEq G] in
private theorem third_xx (x : G) : third (x,x) = dup x := by simp [third, dup, two_nsmul]
omit [Fintype G] [DecidableEq G] in
private theorem third_xd (x : G) : third (x,dup x) = x := by unfold third dup; dsimp; abel
omit [Fintype G] [DecidableEq G] in
private theorem third_dx (x : G) : third (dup x,x) = x := by unfold third dup; dsimp; abel

private theorem dup_four {x : G} : dup x ∈ outside 2 ↔ x ∈ outside 4 := by
  simp [mem_outside, dup, ← mul_nsmul]

private theorem four_two {x : G} (h : x ∈ outside 4) : x ∈ outside 2 := by
  rw [mem_outside] at *
  intro hx
  exact h (by rw [show 4 = 2 * 2 by decide, mul_nsmul, hx, nsmul_zero])

private theorem raw_xx {x : G} : (x,x) ∈ rawTriples ↔ x ∈ outside 4 := by
  simp only [mem_raw, third_xx, dup_four]
  exact ⟨fun h => h.2.2, fun h => ⟨four_two h, four_two h, h⟩⟩

private theorem raw_xd {x : G} : (x,dup x) ∈ rawTriples ↔ x ∈ outside 4 := by
  simp only [mem_raw, third_xd, dup_four]
  exact ⟨fun h => h.2.1, fun h => ⟨four_two h, h, four_two h⟩⟩

private theorem raw_dx {x : G} : (dup x,x) ∈ rawTriples ↔ x ∈ outside 4 := by
  simp only [mem_raw, third_dx, dup_four]
  exact ⟨fun h => h.1, fun h => ⟨h, four_two h, four_two h⟩⟩

omit [Fintype G] [DecidableEq G] in
private theorem third_eq_fst {a b : G} : a = third (a,b) ↔ b = dup a := by
  dsimp [third, dup]
  constructor
  · intro h
    calc b = -(a + -(a+b)) := by abel
         _ = -(2 • a) := by rw [← h, two_nsmul]
  · rintro rfl
    abel

omit [Fintype G] [DecidableEq G] in
private theorem third_eq_snd {a b : G} : b = third (a,b) ↔ a = dup b := by
  simpa only [third, add_comm b a] using (third_eq_fst (a := b) (b := a))

private def diag₁ : Finset (G × G) := rawTriples.filter fun p => p.1 = p.2
private def diag₂ : Finset (G × G) := rawTriples.filter fun p => p.1 = third p
private def diag₃ : Finset (G × G) := rawTriples.filter fun p => p.2 = third p

private theorem diag₁_card : (diag₁ : Finset (G × G)).card = (outside 4 : Finset G).card := by
  apply card_nbij' Prod.fst (fun x => (x,x))
  · rintro ⟨x,y⟩ h
    obtain ⟨hr, he : x = y⟩ := mem_filter.mp h
    subst y
    exact raw_xx.mp hr
  · intro x hx
    exact mem_filter.mpr ⟨raw_xx.mpr hx, rfl⟩
  · rintro ⟨x,y⟩ h
    exact Prod.ext rfl (mem_filter.mp h).2
  · intro _ _; rfl

private theorem diag₂_card : (diag₂ : Finset (G × G)).card = (outside 4 : Finset G).card := by
  apply card_nbij' Prod.fst (fun x => (x,dup x))
  · rintro ⟨x,y⟩ h
    have e : y = dup x := third_eq_fst.mp (mem_filter.mp h).2
    exact raw_xd.mp (e ▸ (mem_filter.mp h).1)
  · intro x hx
    exact mem_filter.mpr ⟨raw_xd.mpr hx, (third_xd x).symm⟩
  · rintro ⟨x,y⟩ h
    exact Prod.ext rfl (third_eq_fst.mp (mem_filter.mp h).2).symm
  · intro _ _; rfl

private theorem diag₃_card : (diag₃ : Finset (G × G)).card = (outside 4 : Finset G).card := by
  apply card_nbij' Prod.snd (fun x => (dup x,x))
  · rintro ⟨x,y⟩ h
    have e : x = dup y := third_eq_snd.mp (mem_filter.mp h).2
    exact raw_dx.mp (e ▸ (mem_filter.mp h).1)
  · intro x hx
    exact mem_filter.mpr ⟨raw_dx.mpr hx, (third_dx x).symm⟩
  · rintro ⟨x,y⟩ h
    exact Prod.ext (third_eq_snd.mp (mem_filter.mp h).2).symm rfl
  · intro _ _; rfl

omit [Fintype G] [DecidableEq G] in
private theorem dup_fixed {x : G} : x = dup x ↔ 3 • x = 0 := by
  rw [dup, eq_neg_iff_add_eq_zero]
  abel_nf

private theorem diag_inter_card : ((diag₁ ∩ diag₂ : Finset (G × G))).card =
    (multipleFiber 3 (0 : G)).card - 1 := by
  let nonzero := (multipleFiber 3 (0 : G)).erase 0
  have hc : (diag₁ ∩ diag₂ : Finset (G × G)).card = nonzero.card := by
    apply card_nbij' Prod.fst (fun x => (x,x))
    · rintro ⟨x,y⟩ h
      obtain ⟨h1,h2⟩ := mem_inter.mp h
      have e : x = y := (mem_filter.mp h1).2
      subst y
      have h3 := dup_fixed.mp (third_eq_fst.mp (mem_filter.mp h2).2)
      have h4 := mem_outside.mp (raw_xx.mp (mem_filter.mp h1).1)
      change x ∈ (multipleFiber 3 0).erase 0
      refine mem_erase.mpr ⟨?_, mem_multipleFiber.mpr h3⟩
      rintro rfl
      exact h4 (nsmul_zero 4)
    · intro x hx
      obtain ⟨hn,hm⟩ := mem_erase.mp hx
      have h3 : 3 • x = 0 := mem_multipleFiber.mp hm
      have h4 : x ∈ outside 4 := mem_outside.mpr (by rw [show 4 = 3 + 1 by decide, add_nsmul, h3, zero_add, one_nsmul]; exact hn)
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨raw_xx.mpr h4, rfl⟩,
        mem_filter.mpr ⟨raw_xx.mpr h4, third_eq_fst.mpr (dup_fixed.mpr h3)⟩⟩
    · rintro ⟨x,y⟩ h
      exact Prod.ext rfl (mem_filter.mp (mem_inter.mp h).1).2
    · intro _ _; rfl
  rw [hc, card_erase_of_mem (by simp : (0 : G) ∈ multipleFiber 3 0)]

private def distinctTriples : Finset (G × G) := rawTriples \ (diag₁ ∪ diag₂ ∪ diag₃)

private theorem mem_distinct {p : G × G} : p ∈ distinctTriples ↔
    p ∈ rawTriples ∧ p.1 ≠ p.2 ∧ p.1 ≠ third p ∧ p.2 ≠ third p := by
  simp only [distinctTriples, diag₁, diag₂, diag₃, mem_sdiff, mem_union, mem_filter]
  tauto

private theorem distinct_card : (distinctTriples : Finset (G × G)).card +
    3 * (Fintype.card G - (multipleFiber 4 (0 : G)).card) =
    (Fintype.card G - (multipleFiber 2 (0 : G)).card) *
    (Fintype.card G - 2 * (multipleFiber 2 (0 : G)).card) +
    2 * ((multipleFiber 3 (0 : G)).card - 1) := by
  have hsub : (diag₁ ∪ diag₂ ∪ diag₃ : Finset (G × G)) ⊆ rawTriples := by
    intro p hp
    simp only [diag₁, diag₂, diag₃, mem_union, mem_filter] at hp
    tauto
  have hi : ((diag₁ ∪ diag₂) ∩ diag₃ : Finset (G × G)) = diag₁ ∩ diag₂ := by
    ext p
    simp only [diag₁, diag₂, diag₃, mem_inter, mem_union, mem_filter]
    grind
  have h12 := card_union_add_card_inter (diag₁ : Finset (G × G)) diag₂
  have h123 := card_union_add_card_inter (diag₁ ∪ diag₂ : Finset (G × G)) diag₃
  have hrem := card_sdiff_add_card_eq_card hsub
  change (distinctTriples : Finset (G × G)).card + _ = _ at hrem
  rw [hi] at h123
  rw [diag₁_card, diag₂_card, diag_inter_card, card_outside] at h12
  rw [diag₃_card, diag_inter_card, card_outside] at h123
  rw [raw_card] at hrem
  omega

private def pack (p : G × G) : Finset G := {p.1, p.2, third p}

omit [Fintype G] [DecidableEq G] in
private theorem no_opposite {x y z : G} (h : x + y + z = 0) (hn : 2 • z ≠ 0) :
    -x ≠ y := by
  rintro rfl
  simp only [add_neg_cancel, zero_add] at h
  exact hn (by simp [h])

private theorem pack_mem {p : G × G} (hp : p ∈ distinctTriples) :
    pack p ∈ configurations 3 0 := by
  obtain ⟨hr, hxy, hxz, hyz⟩ := mem_distinct.mp hp
  obtain ⟨hx,hy,hz⟩ := mem_raw.mp hr
  let x := p.1
  let y := p.2
  let z := third p
  have he : x + y + z = 0 := add_neg_cancel _
  have nx := mem_outside.mp hx
  have ny := mem_outside.mp hy
  have nz := mem_outside.mp hz
  have key (a b c : G) (hh : a + b + c = 0) (hc : 2 • c ≠ 0) : -a ≠ b := no_opposite hh hc
  have h₁ : -x ≠ y := key _ _ _ he nz
  have h₂ : -y ≠ x := key _ _ z (by convert he using 1; abel) nz
  have h₃ : -x ≠ z := key _ _ y (by convert he using 1; abel) ny
  have h₄ : -z ≠ x := key _ _ y (by convert he using 1; abel) ny
  have h₅ : -y ≠ z := key _ _ x (by convert he using 1; abel) nx
  have h₆ : -z ≠ y := key _ _ x (by convert he using 1; abel) nx
  change ({x,y,z} : Finset G) ∈ configurations 3 0
  change x ≠ y at hxy
  change x ≠ z at hxz
  change y ≠ z at hyz
  rw [mem_configurations]
  refine ⟨by simp [hxy,hxz,hyz], by simpa [hxy,hxz,hyz, add_assoc] using he, ?_⟩
  intro a ha
  have h₇ : -x ≠ x := neg_ne_iff.mpr nx
  have h₈ : -y ≠ y := neg_ne_iff.mpr ny
  have h₉ : -z ≠ z := neg_ne_iff.mpr nz
  simp only [mem_insert, mem_singleton] at ha ⊢
  grind

private theorem pack_fiber {s : Finset G} (hs : s ∈ configurations 3 0) :
    (distinctTriples.filter fun p => pack p = s) = s.offDiag := by
  ext p
  rcases p with ⟨x,y⟩
  constructor
  · intro hp
    obtain ⟨hd, rfl⟩ := mem_filter.mp hp
    exact mem_offDiag.mpr ⟨by simp [pack], by simp [pack], (mem_distinct.mp hd).2.1⟩
  · intro hp
    obtain ⟨hx,hy,hxy : x ≠ y⟩ := mem_offDiag.mp hp
    obtain ⟨hc, hsum, hf⟩ := mem_configurations.mp hs
    have hy' : y ∈ s.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
    have hcard : ((s.erase x).erase y).card = 1 := by rw [card_erase_of_mem hy', card_erase_of_mem hx, hc]
    obtain ⟨z,hz⟩ := card_eq_one.mp hcard
    have hzm : z ∈ (s.erase x).erase y := by simp [hz]
    obtain ⟨hzy, hzm⟩ := mem_erase.mp hzm
    obtain ⟨hzx, hzs⟩ := mem_erase.mp hzm
    have hs' : s = {x,y,z} := by rw [← hz, insert_erase hy', insert_erase hx]
    have hsum' : (x+y)+z = 0 := by simpa [hs', hxy,hzx.symm,hzy.symm,add_assoc] using hsum
    have h3 : third (x,y) = z := (eq_neg_of_add_eq_zero_right hsum').symm
    have hnon (a : G) (ha : a ∈ s) : a ∈ outside 2 :=
      mem_outside.mpr (neg_ne_iff.mp (fun he => hf a ha (he.symm ▸ ha)))
    have hr : (x,y) ∈ rawTriples := mem_raw.mpr ⟨hnon x hx, hnon y hy, h3.symm ▸ hnon z hzs⟩
    exact mem_filter.mpr ⟨mem_distinct.mpr ⟨hr,hxy,h3.symm ▸ hzx.symm,h3.symm ▸ hzy.symm⟩,
      by simp only [pack, h3, hs']⟩

/-- The unordered triple formula, in an equality of naturals with no loss
from truncated subtraction in the inclusion–exclusion correction. -/
theorem six_mul_triple_count {T : G} (hT : 2 • T = 0) :
    6 * (configurations 3 T).card + 3 * (Fintype.card G - (multipleFiber 4 (0 : G)).card) =
      (Fintype.card G - (multipleFiber 2 (0 : G)).card) *
      (Fintype.card G - 2 * (multipleFiber 2 (0 : G)).card) +
      2 * ((multipleFiber 3 (0 : G)).card - 1) := by
  have hc := card_eq_sum_card_fiberwise (s := distinctTriples)
    (t := configurations 3 (0 : G)) (fun _ h => pack_mem h)
  have he : (distinctTriples : Finset (G × G)).card = (configurations 3 (0 : G)).card * 6 := by
    refine hc.trans (sum_const_nat ?_)
    intro s hs
    rw [pack_fiber hs, offDiag_card, (mem_configurations.mp hs).1]
  rw [← triple_count_translate hT, Nat.mul_comm 6, ← he]
  exact distinct_card

/-- Section 3's formula for the actual number of unordered signed triples
at every two-torsion subtotal, including zero. -/
theorem triple_count {T : G} (hT : 2 • T = 0) :
    (configurations 3 T).card =
      ((Fintype.card G - (multipleFiber 2 (0 : G)).card) *
        (Fintype.card G - 2 * (multipleFiber 2 (0 : G)).card) +
        2 * ((multipleFiber 3 (0 : G)).card - 1) -
        3 * (Fintype.card G - (multipleFiber 4 (0 : G)).card)) / 6 := by
  have := six_mul_triple_count hT
  omega

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- Two nonempty signed blocks of prescribed subtotals and combined size. -/
def mixedBlocks (n : ℕ) (T : G) (U : H) : Finset (Finset G × Finset H) :=
  univ.filter fun p => p.1.Nonempty ∧ p.2.Nonempty ∧ p.1.card + p.2.card = n ∧
    p.1 ∈ configurations p.1.card T ∧ p.2 ∈ configurations p.2.card U

private theorem min_card {s : Finset G} {T : G} (hT : 2 • T = 0)
    (hs : s ∈ configurations s.card T) (hn : s.Nonempty) : 2 ≤ s.card := by
  have hp := card_pos.mpr hn
  by_contra! h
  have hc : s.card = 1 := by omega
  rw [hc, configurations_one_empty hT] at hs
  exact notMem_empty _ hs

private theorem mem_mixed {p : Finset G × Finset H} {n : ℕ} {T : G} {U : H}
    (hT : 2 • T = 0) (hU : 2 • U = 0) : p ∈ mixedBlocks n T U ↔
      2 ≤ p.1.card ∧ 2 ≤ p.2.card ∧ p.1.card + p.2.card = n ∧
      p.1 ∈ configurations p.1.card T ∧ p.2 ∈ configurations p.2.card U := by
  simp only [mixedBlocks, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hl,hr,hn,hs,ht⟩
    exact ⟨min_card hT hs hl, min_card hU ht hr, hn,hs,ht⟩
  · rintro ⟨hl,hr,hn,hs,ht⟩
    exact ⟨card_pos.mp (by omega),card_pos.mp (by omega),hn,hs,ht⟩

private theorem block_product_mem {p : Finset G × Finset H} {a b : ℕ} {T : G} {U : H} :
    p ∈ configurations a T ×ˢ configurations b U ↔
    p.1.card = a ∧ p.2.card = b ∧
    p.1 ∈ configurations p.1.card T ∧ p.2 ∈ configurations p.2.card U := by
  simp only [mem_product, mem_configurations, eq_self, true_and]
  tauto

private theorem product_disjoint {a b c d : ℕ} (hne : a ≠ c) (T : G) (U : H) :
    Disjoint (configurations a T ×ˢ configurations b U) (configurations c T ×ˢ configurations d U) := by
  rw [disjoint_left]
  intro p h₁ h₂
  exact hne ((block_product_mem.mp h₁).1.symm.trans (block_product_mem.mp h₂).1)

/-- The four-point term in Theorem 3.1, at a prescribed common two-torsion subtotal. -/
theorem mixed_four_count {T : G} {U : H} (hT : 2 • T = 0) (hU : 2 • U = 0) :
    (mixedBlocks 4 T U).card = (configurations 2 T).card * (configurations 2 U).card := by
  have e : mixedBlocks 4 T U = configurations 2 T ×ˢ configurations 2 U := by
    ext p
    rw [mem_mixed hT hU, block_product_mem]
    grind
  rw [e, card_product]

/-- The five-point contributions from the two possible allocations of block sizes. -/
theorem mixed_five_count {T : G} {U : H} (hT : 2 • T = 0) (hU : 2 • U = 0) :
    (mixedBlocks 5 T U).card =
      (configurations 2 T).card * (configurations 3 U).card +
      (configurations 3 T).card * (configurations 2 U).card := by
  have e : mixedBlocks 5 T U = configurations 2 T ×ˢ configurations 3 U ∪
      configurations 3 T ×ˢ configurations 2 U := by
    ext p
    rw [mem_mixed hT hU, mem_union, block_product_mem, block_product_mem]
    grind
  rw [e, card_union_of_disjoint (product_disjoint (by decide) T U), card_product, card_product]

/-- The six-point contributions of block sizes (2,4), (3,3), and (4,2). -/
theorem mixed_six_count {T : G} {U : H} (hT : 2 • T = 0) (hU : 2 • U = 0) :
    (mixedBlocks 6 T U).card =
      (configurations 2 T).card * (configurations 4 U).card +
      (configurations 3 T).card * (configurations 3 U).card +
      (configurations 4 T).card * (configurations 2 U).card := by
  have e : mixedBlocks 6 T U = configurations 2 T ×ˢ configurations 4 U ∪
      configurations 3 T ×ˢ configurations 3 U ∪ configurations 4 T ×ˢ configurations 2 U := by
    ext p
    simp only [mem_mixed hT hU, mem_union, block_product_mem]
    grind
  rw [e, card_union_of_disjoint (disjoint_union_left.mpr
    ⟨product_disjoint (by decide) T U, product_disjoint (by decide) T U⟩),
    card_union_of_disjoint (product_disjoint (by decide) T U), card_product, card_product, card_product]

/-- At zero subtotal the only six-point blocks are a pair of triples. -/
theorem mixed_six_zero_count :
    (mixedBlocks 6 (0 : G) (0 : H)).card =
      (configurations 3 (0 : G)).card * (configurations 3 (0 : H)).card := by
  simpa [configurations_two_zero_empty] using
    (mixed_six_count (T := (0 : G)) (U := (0 : H)) (by simp) (by simp))

/-- Select the common subtotal and both signed blocks. The two maps give the
coordinates of that subtotal in the two finite abelian groups. -/
def subtotalBlocks {D : Type*} [DecidableEq D] (d : Finset D) (n : ℕ)
    (f : D → G) (g : D → H) := d.sigma fun v => mixedBlocks n (f v) (g v)

/-- Exact size-four total over the allowed common subtotals. -/
theorem subtotal_four_count {D : Type*} [DecidableEq D] (d : Finset D) (f : D → G) (g : D → H)
    (hf : ∀ v ∈ d, 2 • f v = 0) (hg : ∀ v ∈ d, 2 • g v = 0) :
    (subtotalBlocks d 4 f g).card =
      ∑ v ∈ d, (configurations 2 (f v)).card * (configurations 2 (g v)).card := by
  rw [subtotalBlocks, card_sigma]
  exact sum_congr rfl fun v hv => mixed_four_count (hf v hv) (hg v hv)

/-- Exact size-five total over the allowed common subtotals. -/
theorem subtotal_five_count {D : Type*} [DecidableEq D] (d : Finset D) (f : D → G) (g : D → H)
    (hf : ∀ v ∈ d, 2 • f v = 0) (hg : ∀ v ∈ d, 2 • g v = 0) :
    (subtotalBlocks d 5 f g).card =
      ∑ v ∈ d, ((configurations 2 (f v)).card * (configurations 3 (g v)).card +
        (configurations 3 (f v)).card * (configurations 2 (g v)).card) := by
  rw [subtotalBlocks, card_sigma]
  exact sum_congr rfl fun v hv => mixed_five_count (hf v hv) (hg v hv)

/-- Exact size-six total. Choosing the nonzero subtotals gives the three
terms in the irreducible count of Theorem 3.1. -/
theorem subtotal_six_count {D : Type*} [DecidableEq D] (d : Finset D) (f : D → G) (g : D → H)
    (hf : ∀ v ∈ d, 2 • f v = 0) (hg : ∀ v ∈ d, 2 • g v = 0) :
    (subtotalBlocks d 6 f g).card =
      ∑ v ∈ d, ((configurations 2 (f v)).card * (configurations 4 (g v)).card +
        (configurations 3 (f v)).card * (configurations 3 (g v)).card +
        (configurations 4 (f v)).card * (configurations 2 (g v)).card) := by
  rw [subtotalBlocks, card_sigma]
  exact sum_congr rfl fun v hv => mixed_six_count (hf v hv) (hg v hv)

section GeneratingFunction

open Polynomial

/-- The basis element indexed by a point in the integral group ring. -/
noncomputable def pointTerm (x : G) : AddMonoidAlgebra ℤ G := AddMonoidAlgebra.single x 1

/-- The two sign choices belonging to one opposite pair. -/
noncomputable def signTerm (x : G) := pointTerm x + pointTerm (-x)

private def signFree (s : Finset G) : Prop := ∀ x ∈ s, -x ∉ s

omit [Fintype G] in
private theorem free_insert {x : G} {s : Finset G} (hn : -x ≠ x) (h : -x ∉ s) :
    signFree (insert x s) ↔ signFree s := by
  simp only [signFree, mem_insert, forall_eq_or_imp, not_or]
  constructor
  · exact fun hf y hy => (hf.2 y hy).2
  · intro hf
    refine ⟨⟨hn,h⟩, fun y hy => ⟨?_,hf y hy⟩⟩
    intro he
    exact h (by simpa [← he] using hy)

private noncomputable def weight (s : Finset G) : Polynomial (AddMonoidAlgebra ℤ G) := by
  classical
  exact if signFree s then monomial s.card (pointTerm (∑ x ∈ s, x)) else 0

omit [Fintype G] in
private theorem weight_insert {x : G} {s : Finset G} (hn : -x ≠ x) (hx : x ∉ s) (hm : -x ∉ s) :
    weight (insert x s) = monomial 1 (pointTerm x) * weight s := by
  classical
  simp only [weight, free_insert hn hm]
  split_ifs with h
  · rw [card_insert_of_notMem hx, sum_insert hx, monomial_mul_monomial]
    simp [pointTerm, Nat.add_comm]
  · simp

omit [Fintype G] in
private theorem weight_insert_both (x : G) (s : Finset G) :
    weight (insert x (insert (-x) s)) = 0 := by
  have hn : ¬signFree (insert x (insert (-x) s)) := fun h => h x (by simp) (by simp)
  simp [weight, hn]

private def signedDomain (r : Finset G) : Finset G := r ∪ r.image Neg.neg

omit [Fintype G] in
private theorem mem_signedDomain {x : G} {r : Finset G} :
    x ∈ signedDomain r ↔ x ∈ r ∨ -x ∈ r := by
  simp [signedDomain, neg_eq_iff_eq_neg]

omit [Fintype G] in
private theorem disjoint_pair {x : G} {r : Finset G} (hr : signFree (insert x r)) (hx : x ∉ r) :
    -x ≠ x ∧ x ∉ signedDomain r ∧ -x ∉ signedDomain r := by
  have hn := hr x (by simp)
  simp only [mem_insert, not_or] at hn
  simp [mem_signedDomain, hx, hn]

omit [Fintype G] in
private theorem generating_sum (r : Finset G) (hr : signFree r) :
    (∑ s ∈ (signedDomain r).powerset, weight s) =
      ∏ x ∈ r, (1 + monomial 1 (signTerm x)) := by
  classical
  induction r using Finset.induction_on with
  | empty => simp [signedDomain, weight, signFree, pointTerm, ← AddMonoidAlgebra.one_def]
  | @insert x r hx ih =>
    obtain ⟨hn, hu, hm⟩ := disjoint_pair hr hx
    have hr' : signFree r := (free_insert hn (fun h => hm (mem_signedDomain.mpr (Or.inl h)))).mp hr
    have he : signedDomain (insert x r) = insert x (insert (-x) (signedDomain r)) := by
      ext y
      simp only [mem_signedDomain, mem_insert, neg_eq_iff_eq_neg]
      tauto
    rw [he, sum_powerset_insert (show x ∉ insert (-x) (signedDomain r) by simp [hn.symm, hu]),
      sum_powerset_insert hm, sum_powerset_insert hm, prod_insert hx, ← ih hr']
    have hmx : ∀ s ∈ (signedDomain r).powerset,
        weight (insert (-x) s) = monomial 1 (pointTerm (-x)) * weight s := by
      intro s hs
      have hh := mem_powerset.mp hs
      exact weight_insert (by simpa using hn.symm) (fun h => hm (hh h)) (by simpa using fun h => hu (hh h))
    have hpx : ∀ s ∈ (signedDomain r).powerset,
        weight (insert x s) = monomial 1 (pointTerm x) * weight s :=
      fun s hs => weight_insert hn (fun h => hu (mem_powerset.mp hs h)) (fun h => hm (mem_powerset.mp hs h))
    rw [sum_congr rfl hmx, sum_congr rfl hpx]
    simp only [weight_insert_both, sum_const_zero, add_zero, ← mul_sum, signTerm, map_add]
    ring

noncomputable def reps (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Finset G :=
  univ.filter fun x => Fintype.equivFin G x < Fintype.equivFin G (-x)

private theorem free_reps : signFree (reps G) := by
  intro x hx hm
  simp [reps] at hx hm
  omega

private theorem domain_reps : signedDomain (reps G) = outside 2 := by
  ext x
  simp only [mem_signedDomain, reps, mem_filter, mem_univ, true_and, neg_neg, mem_outside, ← neg_ne_iff]
  rw [← ne_iff_lt_or_gt, (Fintype.equivFin G).injective.ne_iff, ne_comm]

/-- The product over opposite pairs that enumerates signed configurations. -/
noncomputable def signedProduct (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Polynomial (AddMonoidAlgebra ℤ G) := ∏ x ∈ reps G, (1 + monomial 1 (signTerm x))

/-- The coefficient of degree `j` at group element `T` counts exactly the
signed configurations of size `j` with that subtotal. -/
theorem signedProduct_coeff (j : ℕ) (T : G) :
    ((signedProduct G).coeff j).coeff T = (configurations j T).card := by
  classical
  rw [signedProduct, ← generating_sum _ free_reps, domain_reps, finsetSum_coeff, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  have hw (s : Finset G) : ((weight s).coeff j).coeff T =
      if s ∈ configurations j T then (1 : ℤ) else 0 := by
    simp only [mem_configurations]
    have hsign : (∀ x ∈ s, -x ∉ s) ↔ signFree s := Iff.rfl
    by_cases h : signFree s <;> by_cases hc : s.card = j <;> by_cases he : (∑ x ∈ s, x) = T <;>
      simp [weight, pointTerm, hsign, h, hc, he]
  simp_rw [hw]
  rw [sum_boole]
  congr 1
  apply congrArg Finset.card
  apply Finset.ext
  intro s
  rw [mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro hs x hx
  obtain ⟨_,_,hf⟩ := mem_configurations.mp hs
  exact mem_outside.mpr (neg_ne_iff.mp (fun he => hf x hx (he.symm ▸ hx)))

noncomputable def polyE {A R : Type*} [CommRing R] (s : Finset A) (f : A → R) :
    Polynomial R := ∏ x ∈ s, (1 + monomial 1 (f x))

noncomputable def powerP {A R : Type*} [CommRing R] (s : Finset A) (f : A → R) (k : ℕ) :
    R := ∑ x ∈ s, (f x) ^ k

private theorem polyE_const {A R : Type*} [CommRing R] (s : Finset A) (f : A → R) :
    (polyE s f).coeff 0 = 1 := by
  simp [polyE, coeff_zero_prod]

theorem polyE_succ {A R : Type*} [DecidableEq A] [CommRing R] {s : Finset A} {a : A}
    (ha : a ∉ s) (f : A → R) (n : ℕ) :
    (polyE (insert a s) f).coeff (n+1) =
      (polyE s f).coeff (n+1) + f a * (polyE s f).coeff n := by
  simp only [polyE, prod_insert ha, add_mul, one_mul, coeff_add, coeff_monomial_mul]

theorem newton_four {A R : Type*} [CommRing R] (s : Finset A) (f : A → R) :
    let E := (polyE s f).coeff
    let P := powerP s f
    E 1 = P 1 ∧ 2 * E 2 = P 1 ^ 2 - P 2 ∧
    6 * E 3 = P 1 ^ 3 - 3 * P 1 * P 2 + 2 * P 3 ∧
    24 * E 4 = P 1 ^ 4 - 6 * P 1 ^ 2 * P 2 + 3 * P 2 ^ 2 + 8 * P 1 * P 3 - 6 * P 4 := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty =>
    have h₀ (n : ℕ) (hn : n ≠ 0) : (polyE (∅ : Finset A) f).coeff n = 0 := by
      rw [polyE, prod_empty, Polynomial.coeff_one, ite_eq_right hn]
    simp only [h₀ 1 (by decide), h₀ 2 (by decide), h₀ 3 (by decide), h₀ 4 (by decide)]
    simp [powerP]
  | @insert a s ha ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    rw [polyE_succ ha f 0, polyE_succ ha f 1, polyE_succ ha f 2, polyE_succ ha f 3, polyE_const]
    have hp (k : ℕ) : powerP (insert a s) f k = f a ^ k + powerP s f k := by simp [powerP, ha]
    simp only [hp, pow_one, mul_one]
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination h1
    · linear_combination h2 + (2 * f a) * h1
    · linear_combination h3 + (3 * f a) * h2
    · linear_combination h4 + (4 * f a) * h3

/-- Power sums over the single weight attached to each opposite pair. -/
noncomputable def signPower (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :=
  powerP (reps G) signTerm k

/-- Equation (four) in the paper. Multiplying the actual signed four-point
count by 24 gives the coefficient of Newton's degree-four expression. -/
theorem four_count_newton (T : G) :
    24 * ((configurations 4 T).card : ℤ) =
      ((signPower G 1)^4 - 6 * (signPower G 1)^2 * signPower G 2 +
        3 * (signPower G 2)^2 + 8 * signPower G 1 * signPower G 3 - 6 * signPower G 4).coeff T := by
  have he := (newton_four (reps G) signTerm).2.2.2
  change 24 * (signedProduct G).coeff 4 = _ at he
  simp only [signPower]
  rw [← signedProduct_coeff, ← he]
  have hc : (24 : AddMonoidAlgebra ℤ G) * (signedProduct G).coeff 4 =
      (24 : ℕ) • (signedProduct G).coeff 4 := by rw [nsmul_eq_mul]; norm_num
  rw [hc, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
  norm_num

/-- The sum of the basis elements indexed by the `k`-fold multiples, counting multiplicity. -/
noncomputable def multiples (k : ℕ) : AddMonoidAlgebra ℤ G := ∑ x : G, pointTerm (k • x)

/-- The group-ring sum over the two-torsion subgroup. -/
noncomputable def torsionSum : AddMonoidAlgebra ℤ G := ∑ x ∈ multipleFiber 2 (0 : G), pointTerm x

private noncomputable def outsideSum (k : ℕ) : AddMonoidAlgebra ℤ G :=
  ∑ x ∈ outside 2, pointTerm (k • x)

theorem paired_sum {R : Type*} [AddCommMonoid R] (f : G → R) :
    ∑ x ∈ outside 2, f x = ∑ x ∈ reps G, (f x + f (-x)) := by
  classical
  have hd : Disjoint (reps G) ((reps G).image Neg.neg) := by
    rw [disjoint_left]
    intro x h hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact free_reps y hy h
  rw [← domain_reps, signedDomain, sum_union hd, sum_image (fun _ _ _ _ h => neg_injective h), sum_add_distrib]

theorem two_card_reps : (2 : ℤ) * (reps G).card =
    Fintype.card G - ((multipleFiber 2 (0 : G)).card : ℤ) := by
  have h := paired_sum (fun _ : G => (1 : ℤ))
  have hs := card_sdiff_add_card_eq_card (subset_univ (multipleFiber 2 (0 : G)))
  change (outside 2 : Finset G).card + _ = _ at hs
  rw [card_univ] at hs
  simp at h
  omega

omit [Fintype G] [DecidableEq G] in
private theorem term_mul (x y : G) : pointTerm x * pointTerm y = pointTerm (x+y) := by
  simp [pointTerm]

omit [Fintype G] [DecidableEq G] in
private theorem term_pow (x : G) (k : ℕ) : pointTerm x ^ k = pointTerm (k • x) := by
  simp [pointTerm]

omit [Fintype G] [DecidableEq G] in
private theorem expand_sign (x : G) :
    signTerm x ^ 2 = pointTerm (2 • x) + pointTerm (2 • -x) + 2 ∧
    signTerm x ^ 3 = pointTerm (3 • x) + pointTerm (3 • -x) + 3 * signTerm x ∧
    signTerm x ^ 4 = pointTerm (4 • x) + pointTerm (4 • -x) +
      4 * (pointTerm (2 • x) + pointTerm (2 • -x)) + 6 := by
  have h : pointTerm x * pointTerm (-x) = 1 := by
    rw [term_mul, add_neg_cancel]; simp [pointTerm, AddMonoidAlgebra.one_def]
  simp only [← term_pow, signTerm]
  refine ⟨?_,?_,?_⟩
  · linear_combination 2 * h
  · linear_combination 3 * (pointTerm x + pointTerm (-x)) * h
  · linear_combination (4 * (pointTerm x ^ 2 + pointTerm (-x) ^ 2) +
      6 * (pointTerm x * pointTerm (-x) + 1)) * h

private theorem powers_outside :
    signPower G 1 = outsideSum 1 ∧
    signPower G 2 = outsideSum 2 + 2 * ((reps G).card : AddMonoidAlgebra ℤ G) ∧
    signPower G 3 = outsideSum 3 + 3 * outsideSum 1 ∧
    signPower G 4 = outsideSum 4 + 4 * outsideSum 2 + 6 * ((reps G).card : AddMonoidAlgebra ℤ G) := by
  have hs (k : ℕ) : (outsideSum k : AddMonoidAlgebra ℤ G) =
      ∑ x ∈ reps G, (pointTerm (k • x) + pointTerm (k • -x)) := paired_sum _
  simp only [signPower, powerP, hs, pow_one, one_smul]
  refine ⟨rfl,?_,?_,?_⟩
  · simp_rw [(expand_sign _).1, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  · simp_rw [(expand_sign _).2.1, sum_add_distrib, ← mul_sum, signTerm]
    rw [sum_add_distrib]
  · simp_rw [(expand_sign _).2.2, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [sum_add_distrib]
    ring

private theorem outside_forms :
    (outsideSum 1 : AddMonoidAlgebra ℤ G) = multiples 1 - torsionSum ∧
    (outsideSum 2 : AddMonoidAlgebra ℤ G) = multiples 2 - ((multipleFiber 2 (0 : G)).card : AddMonoidAlgebra ℤ G) ∧
    (outsideSum 3 : AddMonoidAlgebra ℤ G) = multiples 3 - torsionSum ∧
    (outsideSum 4 : AddMonoidAlgebra ℤ G) = multiples 4 - ((multipleFiber 2 (0 : G)).card : AddMonoidAlgebra ℤ G) := by
  have hs (k : ℕ) : (outsideSum k : AddMonoidAlgebra ℤ G) =
      multiples k - ∑ x ∈ multipleFiber 2 (0 : G), pointTerm (k • x) :=
    sum_sdiff_eq_sub (subset_univ _)
  have h2 (x : G) (hx : x ∈ multipleFiber 2 0) : pointTerm (2 • x) = 1 := by
    simp [mem_multipleFiber.mp hx, pointTerm, AddMonoidAlgebra.one_def]
  have h3 (x : G) (hx : x ∈ multipleFiber 2 0) : pointTerm (3 • x) = pointTerm x := by
    rw [show 3 = 2 + 1 by decide, add_nsmul, mem_multipleFiber.mp hx, zero_add, one_nsmul]
  have h4 (x : G) (hx : x ∈ multipleFiber 2 0) : pointTerm (4 • x) = 1 := by
    rw [show 4 = 2 * 2 by decide, mul_nsmul, mem_multipleFiber.mp hx, nsmul_zero]
    simp [pointTerm, AddMonoidAlgebra.one_def]
  exact ⟨by simp [hs, torsionSum], by simp [hs, sum_congr rfl h2],
    by rw [hs, sum_congr rfl h3, torsionSum], by simp [hs, sum_congr rfl h4]⟩

/-- All four power sums expressed through multiplication fibers and rational two-torsion. -/
theorem signPower_formulas :
    let h : AddMonoidAlgebra ℤ G := Fintype.card G
    let d : AddMonoidAlgebra ℤ G := (multipleFiber 2 (0 : G)).card
    signPower G 1 = multiples 1 - torsionSum ∧
    signPower G 2 = multiples 2 + (h - 2*d) ∧
    signPower G 3 = multiples 3 + 3*multiples 1 - 4*torsionSum ∧
    signPower G 4 = multiples 4 + 4*multiples 2 + (3*h - 8*d) := by
  obtain ⟨p1,p2,p3,p4⟩ := powers_outside (G := G)
  obtain ⟨h1,h2,h3,h4⟩ := outside_forms (G := G)
  have hc : (2 : AddMonoidAlgebra ℤ G) * (reps G).card =
      Fintype.card G - ((multipleFiber 2 (0 : G)).card : AddMonoidAlgebra ℤ G) := by
    have he := congrArg (Int.castRingHom (AddMonoidAlgebra ℤ G)) (two_card_reps (G := G))
    simpa using he
  simp only [p1,p2,p3,p4,h1,h2,h3,h4]
  refine ⟨True.intro, ?_, ?_, ?_⟩
  · linear_combination hc
  · ring
  · linear_combination 3 * hc

end GeneratingFunction

end TraceCriterion.SectionCounts
