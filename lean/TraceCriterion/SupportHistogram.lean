import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Disjoint unordered pairs of triples in the support histogram of §4.1.
All counts here are finite-set cardinalities. -/

namespace TraceCriterion.SupportHistogram

open Finset
variable {α : Type*} [DecidableEq α]

/-- Ambient vertices common to every member of an unordered set of blocks. -/
def common (V : Finset α) (p : Finset (Finset α)) := V.filter fun x => ∀ s ∈ p, x ∈ s

/-- Number of blocks containing a prescribed vertex set. -/
def degree (F : Finset (Finset α)) (u : Finset α) := (F.filter fun s => u ⊆ s).card

/-- Unordered pairs of blocks whose common vertex set is empty. -/
def disjointPairs (V : Finset α) (F : Finset (Finset α)) :=
  (F.powersetCard 2).filter fun p => common V p = ∅

theorem mem_disjointPairs {V : Finset α} {F : Finset (Finset α)}
    (hV : ∀ s ∈ F, s ⊆ V) {a b : Finset α} :
    {a,b} ∈ disjointPairs V F ↔ a ∈ F ∧ b ∈ F ∧ a ≠ b ∧ Disjoint a b := by
  by_cases hab : a = b
  · simp [hab,disjointPairs]
  · have H : common V {a,b} = V ∩ (a ∩ b) := by ext x; simp [common]
    simp only [disjointPairs,mem_filter,mem_powersetCard,insert_subset_iff,singleton_subset_iff,
      card_pair hab,H,and_true]
    constructor
    · rintro ⟨⟨ha,hb⟩,he⟩
      refine ⟨ha,hb,hab,Finset.disjoint_left.mpr fun x hx hy => ?_⟩
      have hh := Finset.mem_inter.mpr ⟨hV a ha hx, mem_inter.mpr ⟨hx,hy⟩⟩
      simp [he] at hh
    · rintro ⟨ha,hb,_,hd⟩
      exact ⟨⟨ha,hb⟩, by simp [Finset.disjoint_iff_inter_eq_empty.mp hd]⟩

private theorem subset_common {V u : Finset α} {p : Finset (Finset α)} :
    u ⊆ common V p ↔ u ⊆ V ∧ ∀ s ∈ p, u ⊆ s := by
  simp only [common, Finset.subset_iff, mem_filter]
  grind

/-- Count a pair of blocks and j common vertices by choosing either first. -/
theorem degree_double_count (V : Finset α) (F : Finset (Finset α)) (j : ℕ) :
    ∑ p ∈ F.powersetCard 2, (common V p).card.choose j =
    ∑ u ∈ V.powersetCard j, (degree F u).choose 2 := by
  have hleft (p : Finset (Finset α)) :
      (common V p).card.choose j = ∑ u ∈ V.powersetCard j, if ∀ s ∈ p, u ⊆ s then 1 else 0 := by
    rw [sum_boole, ← card_powersetCard]
    apply congrArg Finset.card
    ext u
    simp only [mem_powersetCard,mem_filter,subset_common]
    tauto
  have hright (u : Finset α) :
      (degree F u).choose 2 = ∑ p ∈ F.powersetCard 2, if ∀ s ∈ p, u ⊆ s then 1 else 0 := by
    rw [degree,sum_boole, ← card_powersetCard]
    apply congrArg Finset.card
    ext p
    simp only [mem_powersetCard,mem_filter,Finset.subset_iff]
    grind
  simp_rw [hleft,hright]
  rw [sum_comm]

private theorem common_le_two {V : Finset α} {F : Finset (Finset α)}
    (hF : ∀ s ∈ F, s.card = 3) {p : Finset (Finset α)} (hp : p ∈ F.powersetCard 2) :
    (common V p).card ≤ 2 := by
  obtain ⟨hs,hp2⟩ := mem_powersetCard.mp hp
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hp2
  obtain ⟨_,H⟩ := subset_common.mp (Finset.Subset.refl (common V {a,b}))
  have ha := H a (by simp)
  have hb := H b (by simp)
  have hca := hF a (hs (by simp))
  have hcb := hF b (hs (by simp))
  by_contra! h
  exact hab ((eq_of_subset_of_card_le ha (by omega)).symm.trans (eq_of_subset_of_card_le hb (by omega)))

/-- Count disjoint pairs once, subtracting an intersection at each vertex
and adding one for pairs subtracted twice. This gives the incidence part
of equation (k1pairs) for any family of distinct three-element supports. -/
theorem disjoint_triple_pairs (V : Finset α) (F : Finset (Finset α))
    (hF : ∀ s ∈ F, s.card = 3) :
    (disjointPairs V F).card + ∑ x ∈ V, (degree F {x}).choose 2 =
    F.card.choose 2 + ∑ u ∈ V.powersetCard 2, (degree F u).choose 2 := by
  have he (p : Finset (Finset α)) (hp : p ∈ F.powersetCard 2) :
      (if common V p = ∅ then 1 else 0) + (common V p).card =
      1 + (common V p).card.choose 2 := by
    have H := common_le_two (V := V) hF hp
    simp only [← Finset.card_eq_zero]
    interval_cases he : (common V p).card <;> decide
  have H := sum_congr rfl he
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_const,card_powersetCard,smul_eq_mul,mul_one] at H
  have H1 := degree_double_count V F 1
  simp [powersetCard_one] at H1
  rw [H1, degree_double_count] at H
  exact H


section Permutation

variable [Fintype α]

def moving (e : Equiv.Perm α) : Finset α := univ.filter fun x => e x ≠ x
def fixed (e : Equiv.Perm α) : Finset α := univ.filter fun x => e x = x

/-- Distinct adjacent unordered pairs under a permutation. -/
def edges (e : Equiv.Perm α) : Finset (Finset α) :=
  (moving e).image fun x => {x,e x}

/-- An adjacent unordered pair on which the permutation interchanges the vertices. -/
def twoCycles (e : Equiv.Perm α) := (edges e).filter fun u => ∀ y ∈ u, e (e y) = y

omit [Fintype α] in
private theorem eq_pairs {x y z w : α} :
    ({x,y} : Finset α) = {z,w} ↔ x=z ∧ y=w ∨ x=w ∧ y=z := by
  rw [← coe_inj]
  simpa only [coe_insert,coe_singleton] using (Set.pair_eq_pair_iff (x:=x) (y:=y) (z:=z) (w:=w))

theorem edge_count (e : Equiv.Perm α) : (moving e).card = (edges e).card+(twoCycles e).card := by
  have H := card_eq_sum_card_fiberwise (s := moving e) (t := edges e)
    (f := fun x => ({x,e x} : Finset α)) (fun x hx => mem_image_of_mem _ hx)
  have hc (u : Finset α) (hu : u ∈ edges e) :
      ((moving e).filter fun x => {x,e x} = u).card =
      1+(if ∀ y ∈ u, e (e y) = y then 1 else 0) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have hx' : e x ≠ x := (mem_filter.mp hx).2
    have hx'' : e (e x) ≠ e x := e.injective.ne hx'
    have h2 : (∀ y ∈ ({x,e x} : Finset α), e (e y) = y) ↔ e (e x) = x := by
      constructor
      · intro H; exact H x (by simp)
      · intro H y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact H
        · obtain rfl := mem_singleton.mp hy
          exact congrArg e H
    simp only [h2]
    by_cases h : e (e x) = x
    · have he : (moving e).filter (fun y => ({y,e y} : Finset α) = {x,e x}) = {x,e x} := by
        ext y
        simp only [mem_filter,moving,mem_univ,true_and,eq_pairs,mem_insert,mem_singleton]
        grind
      simp [he,h,card_pair hx'.symm]
    · have he : (moving e).filter (fun y => ({y,e y} : Finset α) = {x,e x}) = {x} := by
        ext y
        simp only [mem_filter,moving,mem_univ,true_and,eq_pairs,mem_singleton]
        grind
      simp [he,h]
  rw [sum_congr rfl hc, sum_add_distrib, sum_boole] at H
  simpa [twoCycles] using H

/-- The nonfixed vertices in two-cycles, counted with their starting vertex. -/
def periodTwo (e : Equiv.Perm α) := (moving e).filter fun x => e (e x) = x

theorem periodTwo_card (e : Equiv.Perm α) : (periodTwo e).card = 2*(twoCycles e).card := by
  let f (x : α) : Finset α := {x,e x}
  have hmap (x : α) (hx : x ∈ periodTwo e) : f x ∈ twoCycles e := by
    obtain ⟨hm,hc⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_image_of_mem _ hm,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hc
    · obtain rfl := mem_singleton.mp hy
      exact congrArg e hc
  rw [card_eq_sum_card_fiberwise (s := periodTwo e) (t := twoCycles e) hmap,mul_comm]
  apply sum_const_nat
  intro u hu
  obtain ⟨hm,hc⟩ := mem_filter.mp hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  have hn := (mem_filter.mp hx).2
  have hh : e (e x)=x := hc x (by simp)
  have he : (periodTwo e).filter (fun y => f y = {x,e x}) = {x,e x} := by
    ext y
    simp only [periodTwo,moving,f,mem_filter,mem_univ,true_and,eq_pairs,mem_insert,mem_singleton]
    grind
  rw [he,card_pair hn.symm]

/-- The disjoint-pair formula in terms of regular and exceptional vertex
degrees and the number of two-cycles of doubling. The two incidence
hypotheses describe which singleton and pair supports have completions. -/
theorem disjoint_triple_pairs_permutation (F : Finset (Finset α)) (hF : ∀ s ∈ F, s.card=3)
    (e : Equiv.Perm α) (b : ℕ)
    (hd : ∀ x, degree F {x} = if e x=x then b+1 else b)
    (hc : ∀ u ∈ (univ : Finset α).powersetCard 2,
      if u ∈ edges e then degree F u ≤ 1 else degree F u = 2) :
    (disjointPairs univ F).card + (fixed e).card*((b+1).choose 2) +
      (moving e).card*(b.choose 2) + (moving e).card =
      F.card.choose 2 + (Fintype.card α).choose 2 + (twoCycles e).card := by
  let V := (univ : Finset α).powersetCard 2
  have esub : edges e ⊆ V := by
    rintro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_powersetCard.mpr ⟨subset_univ _,card_pair ((mem_filter.mp hx).2).symm⟩
  have hdeg : (∑ x : α, (degree F {x}).choose 2) =
      (fixed e).card*((b+1).choose 2)+(moving e).card*(b.choose 2) := by
    have hh (x : α) : (degree F {x}).choose 2 =
        (if e x=x then (b+1).choose 2 else 0)+(if e x ≠ x then b.choose 2 else 0) := by
      rw [hd]; split_ifs <;> simp_all
    simp_rw [hh]
    simp [sum_add_distrib, fixed, moving, sum_ite]
  have hcodeg : (∑ u ∈ V, (degree F u).choose 2) = (V \ edges e).card := by
    have he (u) (hu : u∈V) : (degree F u).choose 2 = if u ∉ edges e then 1 else 0 := by
      have hh := hc u hu
      by_cases h : u ∈ edges e
      · simp [h] at hh ⊢
        exact Nat.choose_eq_zero_of_lt (by omega)
      · simp [h] at hh ⊢
        simp [hh]
    rw [sum_congr rfl he, sum_boole, filter_notMem_eq_sdiff]
    simp
  have H := disjoint_triple_pairs (univ : Finset α) F hF
  rw [hdeg,hcodeg] at H
  have H' := card_sdiff_add_card_eq_card esub
  have hV : V.card = (Fintype.card α).choose 2 := by simp [V]
  rw [hV] at H'
  have := edge_count e
  omega

end Permutation


section Abscissae

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Points with the same abscissa in a signed group configuration. -/
def signs (x : G) : Finset G := {x,-x}

theorem signs_eq_iff (x y : G) : signs x = signs y ↔ x=y ∨ x= -y := by
  constructor
  · intro h
    have H : x ∈ signs y := h ▸ (show x ∈ signs x by simp [signs])
    simpa [signs] using H
  · rintro (rfl | rfl) <;> simp [signs,Finset.pair_comm]

/-- Fixing the first point's sign leaves the two possible completion
abscissae represented by x+y and x−y. -/
theorem signed_completions (x y z : G) :
    (x+y+z=0 ∨ x+y-z=0 ∨ x-y+z=0 ∨ x-y-z=0) ↔
      signs (x+y) = signs z ∨ signs (x-y) = signs z := by
  simp only [signs_eq_iff, add_eq_zero_iff_eq_neg, sub_eq_zero]
  tauto

theorem completion_abscissae_distinct {x y : G} (hx : 2 • x ≠ 0) (hy : 2 • y ≠ 0) :
    signs (x+y) ≠ signs (x-y) := by
  rw [ne_eq,signs_eq_iff]
  rintro (h | h)
  · have H : y = -y := add_left_cancel (by simpa [sub_eq_add_neg] using h : x+y=x+-y)
    exact hy (by rw [two_nsmul,add_eq_zero_iff_eq_neg];exact H)
  · have H : x = -x := add_right_cancel (b:=y) (by simpa [sub_eq_add_neg,add_comm] using h : x+y= -x+y)
    exact hx (by rw [two_nsmul,add_eq_zero_iff_eq_neg];exact H)

omit [DecidableEq G] in
private theorem equal_difference {u v w z : G} (h : u-v=w-z) : u=v ↔ w=z := by
  rw [← sub_eq_zero, h, sub_eq_zero]

/-- Both candidate third abscissae are admissible precisely when neither
initial abscissa is the double of the other up to sign. -/
theorem two_completions_iff {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : signs x ≠ signs y) :
    (x+y ≠ 0 ∧ signs (x+y) ≠ signs x ∧ signs (x+y) ≠ signs y) ∧
    (x-y ≠ 0 ∧ signs (x-y) ≠ signs x ∧ signs (x-y) ≠ signs y) ↔
      signs (2 • x) ≠ signs y ∧ signs (2 • y) ≠ signs x := by
  have h₁ : x+y = -x ↔ 2 • x = -y := equal_difference (by abel)
  have h₂ : x+y = -y ↔ 2 • y = -x := equal_difference (by abel)
  have h₃ : x-y = -x ↔ 2 • x = y := equal_difference (by abel)
  have h₄ : x-y = y ↔ 2 • y = x := (equal_difference (w:=x) (z:=2 • y) (by abel)).trans eq_comm
  have h₅ : x-y = -y ↔ x=0 := equal_difference (by abel)
  have h₆ : x-y=x ↔ y=0 := by simp
  simp only [ne_eq,signs_eq_iff,add_eq_zero_iff_eq_neg,sub_eq_zero,add_eq_left,add_eq_right,
    h₁,h₂,h₃,h₄,h₅,h₆] at hxy ⊢
  tauto

omit [DecidableEq G] in
private theorem eq_of_succ_eq (m : ℕ) (x : G) : (m+1) • x = x ↔ m • x = 0 := by
  rw [succ_nsmul,add_eq_right]

omit [DecidableEq G] in
private theorem eq_neg_of_succ_zero (m : ℕ) (x : G) : m • x = -x ↔ (m+1) • x = 0 := by
  rw [succ_nsmul,add_eq_zero_iff_eq_neg]

/-- Fixed abscissae of doubling are the abscissae of three-torsion. -/
theorem doubling_fixed_iff (x : G) : signs (2 • x) = signs x ↔ 3 • x = 0 := by
  rw [signs_eq_iff,show 2 • x = x ↔ x=0 by simpa using eq_of_succ_eq 1 x,
      eq_neg_of_succ_zero]
  exact or_iff_right_of_imp (fun h => by simp [h])

/-- Exact two-cycles of doubling are given by nonzero five-torsion. -/
theorem doubling_period_two_iff {x : G} (hx : x ≠ 0) :
    signs (2 • (2 • x)) = signs x ∧ signs (2 • x) ≠ signs x ↔ 5 • x = 0 := by
  rw [← mul_nsmul,show 2*2=4 by decide,signs_eq_iff,ne_eq,doubling_fixed_iff,
      show 4 • x=x ↔ 3 • x=0 from eq_of_succ_eq 3 x,eq_neg_of_succ_zero]
  change ((3 • x=0 ∨ 5 • x=0) ∧ ¬3 • x=0) ↔ 5 • x=0
  refine ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h,?_⟩⟩
  intro h3
  apply hx
  calc
    x = 2 • (3 • x) - 5 • x := by rw [←mul_nsmul];norm_num; abel
    _ = 0 := by simp [h,h3]

/-- A negation-stable signed set with no self-opposite point has two signed
representatives for each abscissa in its image. -/
theorem signed_orbit_card (S : Finset G) (hneg : ∀ x ∈ S, -x ∈ S) (hfree : ∀ x ∈ S, -x ≠ x) :
    S.card = 2*(S.image signs).card := by
  have H := card_eq_sum_card_fiberwise (s:=S) (t:=S.image signs) (f:=signs)
    (fun x hx => mem_image_of_mem _ hx)
  have he (u) (hu : u ∈ S.image signs) : (S.filter fun x => signs x = u).card = 2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have hh : (S.filter fun y => signs y = signs x) = signs x := by
      ext y
      simp only [mem_filter,signs_eq_iff]
      change (y ∈ S ∧ (y=x ∨ y= -x)) ↔ y ∈ ({x,-x}:Finset G)
      simp only [mem_insert,mem_singleton]
      exact and_iff_right_of_imp (by rintro (rfl | rfl); exact hx; exact hneg _ hx)
    rw [hh]
    exact card_pair (hfree x hx).symm
  rw [sum_congr rfl he, sum_const,nsmul_eq_mul] at H
  simpa [mul_comm] using H

variable [Fintype G]

def torsionAbscissae (k : ℕ) : Finset (Finset G) :=
  ((univ.filter fun x : G => k • x = 0).erase 0).image signs

theorem torsion_abscissa_count (k : ℕ) (hodd : ∀ x : G, 2 • x = 0 → x=0) :
    (torsionAbscissae (G:=G) k).card =
      ((univ.filter fun x : G => k • x = 0).card-1)/2 := by
  let D := univ.filter fun x : G => k • x=0
  have hD : (0 : G) ∈ D := by simp [D]
  have H := signed_orbit_card (D.erase 0) (by
    intro x hx; simp [D] at hx ⊢; exact hx) (by
    intro x hx he
    exact (ne_of_mem_erase hx) (hodd x (by rw [two_nsmul,add_eq_zero_iff_eq_neg];exact he.symm)))
  rw [card_erase_of_mem hD] at H
  change ((D.erase 0).image signs).card = (D.card-1)/2
  omega

/-- The finite type of nonzero abscissae, represented by unordered sign pairs. -/
abbrev Abscissa (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :=
  ↥(((univ : Finset G).erase 0).image signs)

def abscissaOf (x : G) (hx : x ≠ 0) : Abscissa G := ⟨signs x, mem_image_of_mem _ (by simp [hx])⟩

theorem represents (a : Abscissa G) : ∃ x : G, ∃ hx : x ≠ 0, abscissaOf x hx = a := by
  obtain ⟨x,hx,he⟩ := mem_image.mp a.property
  exact ⟨x,ne_of_mem_erase hx,Subtype.ext he⟩

omit [DecidableEq G] [Fintype G] in
private theorem injective_double (hodd : ∀ x : G, 2 • x=0 → x=0) :
    Function.Injective (fun x : G => 2 • x) := by
  intro x y he
  change 2 • x = 2 • y at he
  exact sub_eq_zero.mp (hodd _ (by rw [nsmul_sub,he,sub_self]))

private def doubleMap (hodd : ∀ x : G, 2 • x=0 → x=0) (a : Abscissa G) : Abscissa G :=
  ⟨a.val.image (fun x => 2 • x), by
    obtain ⟨x,hx,rfl⟩ := represents a
    refine mem_image.mpr ⟨2 • x,mem_erase.mpr ⟨fun h => hx (hodd x h),mem_univ _⟩,?_⟩
    simp [abscissaOf,signs]⟩

noncomputable def doubling (hodd : ∀ x : G, 2 • x=0 → x=0) : Equiv.Perm (Abscissa G) :=
  Equiv.ofBijective (doubleMap hodd) (Finite.injective_iff_bijective.mp fun _ _ he =>
    Subtype.ext (Finset.image_injective (injective_double hodd) (congrArg Subtype.val he)))

theorem doubling_apply (hodd : ∀ x : G, 2 • x=0 → x=0) (x : G) (hx : x ≠ 0) :
    doubling hodd (abscissaOf x hx) = abscissaOf (2 • x) (fun h => hx (hodd x h)) := by
  apply Subtype.ext
  change (signs x).image (fun y => 2 • y) = signs (2 • x)
  simp [signs]

private theorem cardinality_from_torsion (k : ℕ) (S : Finset (Abscissa G))
    (h : ∀ (x : G) (hx : x ≠ 0), abscissaOf x hx ∈ S ↔ k • x = 0) :
    S.card = (torsionAbscissae (G:=G) k).card := by
  refine card_bij (fun a _ => a.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := represents a
    exact mem_image.mpr ⟨x,by simp [hx,(h x hx).mp ha],rfl⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have hh := ne_of_mem_erase hx
    exact ⟨abscissaOf x hh,(h x hh).mpr ((mem_filter.mp (mem_of_mem_erase hx)).2),rfl⟩

/-- Fixed doubling abscissae and unordered doubling two-cycles contribute
exactly (t₃−1)/2 and (t₅−1)/4 to equation (k1pairs). -/
theorem doubling_orbit_counts (hodd : ∀ x : G, 2 • x=0 → x=0) :
    (fixed (doubling hodd)).card = ((univ.filter fun x : G => 3 • x=0).card-1)/2 ∧
    (twoCycles (doubling hodd)).card = ((univ.filter fun x : G => 5 • x=0).card-1)/4 := by
  have hf (x : G) (hx : x≠0) : abscissaOf x hx ∈ fixed (doubling hodd) ↔ 3 • x=0 := by
    simp only [fixed,mem_filter,mem_univ,true_and]
    rw [doubling_apply,Subtype.ext_iff]
    exact doubling_fixed_iff x
  have hc (x : G) (hx : x≠0) : abscissaOf x hx ∈ periodTwo (doubling hodd) ↔ 5 • x=0 := by
    simp only [periodTwo,moving,mem_filter,mem_univ,true_and]
    simp only [doubling_apply,ne_eq,Subtype.ext_iff]
    exact and_comm.trans (doubling_period_two_iff hx)
  constructor
  · rw [cardinality_from_torsion 3 _ hf,torsion_abscissa_count 3 hodd]
  · have H := cardinality_from_torsion 5 _ hc
    rw [periodTwo_card,torsion_abscissa_count 5 hodd] at H
    omega

theorem abscissa_card (hodd : ∀ x : G, 2 • x=0 → x=0) :
    Fintype.card (Abscissa G) = (Fintype.card G-1)/2 := by
  let S := (univ : Finset G).erase 0
  have H := signed_orbit_card S (by intro x hx; simpa [S] using hx)
    (by intro x hx h; exact (ne_of_mem_erase hx) (hodd x (by rw [two_nsmul,add_eq_zero_iff_eq_neg];exact h.symm)))
  change (univ.erase (0:G)).card = 2*(S.image signs).card at H
  rw [card_erase_of_mem (mem_univ _),card_univ] at H
  change Fintype.card ↥(S.image signs) = _
  rw [Fintype.card_coe]
  omega

/-- Equation (k1pairs) with the fixed and moving abscissae and two-cycle
counts evaluated, in balanced form over natural numbers. -/
theorem k1pairs_of_incidence (hodd : ∀ x : G, 2 • x=0 → x=0)
    (F : Finset (Finset (Abscissa G))) (hF : ∀ s ∈ F, s.card=3) (b : ℕ)
    (hd : ∀ x, degree F {x} = if doubling hodd x=x then b+1 else b)
    (hc : ∀ u ∈ (univ : Finset (Abscissa G)).powersetCard 2,
      if u ∈ edges (doubling hodd) then degree F u ≤ 1 else degree F u = 2) :
    let v := (Fintype.card G-1)/2
    let f := ((univ.filter fun x : G => 3 • x=0).card-1)/2
    (disjointPairs univ F).card + f*((b+1).choose 2)+(v-f)*(b.choose 2)+(v-f) =
      F.card.choose 2 + v.choose 2 + ((univ.filter fun x : G => 5 • x=0).card-1)/4 := by
  dsimp only
  have H := disjoint_triple_pairs_permutation F hF (doubling hodd) b hd hc
  obtain ⟨hf,ht⟩ := doubling_orbit_counts hodd
  have hh := card_filter_add_card_filter_not (s:=univ) (fun x : Abscissa G => doubling hodd x=x)
  change (fixed (doubling hodd)).card+(moving (doubling hodd)).card = _ at hh
  rw [card_univ, abscissa_card hodd,hf] at hh
  have hm : (moving (doubling hodd)).card = (Fintype.card G-1)/2-
      ((univ.filter fun x : G => 3 • x=0).card-1)/2 := by omega
  rwa [hf,ht,hm,abscissa_card hodd] at H

end Abscissae

end TraceCriterion.SupportHistogram
