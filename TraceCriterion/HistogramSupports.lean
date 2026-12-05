import TraceCriterion.UnsignedTriples
import TraceCriterion.SectionCounts
import TraceCriterion.SixSignLifts

/-! # Multiplicity of the signed lifts of an unsigned abscissa support -/

open Finset
open scoped BigOperators
namespace TraceCriterion.SupportHistogram

open SectionCounts Results
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
local notation "A" => Abscissa G

private lemma sign_eq {a : A} {x : G} (h : x ∈ a.val) : signs x = a.val := by
  obtain ⟨z,hz,rfl⟩ := represents a
  exact (signs_eq_iff _ _).mpr (by simpa [abscissaOf,signs] using h)

private lemma nonzero {a : A} {x : G} (h : x ∈ a.val) : x ≠ 0 := by
  obtain ⟨z,hz,rfl⟩ := represents a
  simp only [abscissaOf,signs,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl <;> simp_all

private lemma coord_iff {a : A} {x y : G} (hx : x ∈ a.val) : y ∈ a.val ↔ y=x ∨ y= -x := by
  rw [←sign_eq hx]; simp [signs]

private lemma same_abscissa {a b : A} {x y : G} (hx : x ∈ a.val) (hy : y ∈ b.val)
    (h : x=y ∨ x= -y) : a=b := Subtype.ext ((sign_eq hx).symm.trans (((signs_eq_iff _ _).mpr h).trans (sign_eq hy)))

/-- All signed choices on an unsigned support whose sum is zero. -/
noncomputable def signings (s : Finset A) : Finset (s → G) := by
  classical
  exact univ.filter fun f => (∀ a, f a ∈ a.val.val) ∧ ∑ a, f a = 0

private lemma mem_signings {s : Finset A} {f : s → G} :
    f ∈ signings s ↔ (∀ a, f a ∈ a.val.val) ∧ ∑ a, f a = 0 := by
  classical exact mem_filter.trans (and_iff_right (mem_univ f))

/-- The nonzero sign pairs represented by a finite point set. -/
def signedSupport (p : Finset G) : Finset A := univ.filter fun a => ∃ x ∈ p, x ∈ a.val

private lemma mem_support {p : Finset G} {a : A} : a ∈ signedSupport p ↔ ∃ x ∈ p, x ∈ a.val := by
  simp [signedSupport]

private lemma selected_injective {s : Finset A} {P : s → G} (h : ∀ a, P a ∈ a.val.val) :
    Function.Injective P := fun i j he => Subtype.ext (same_abscissa (h i) (h j) (Or.inl he))

/-- Counting signings on this support is exactly the same as counting
the signed configurations of Section 3 that project to it. -/
theorem signing_fiber (ho : ∀ x : G, x = -x → x=0) (s : Finset A) :
    (signings s).card = ((configurations s.card (0:G)).filter (fun k => signedSupport k = s)).card := by
  classical
  apply card_nbij (fun P => univ.image P)
  · intro P hP
    obtain ⟨hh,hz⟩ := mem_signings.mp hP
    have hi := selected_injective hh
    apply mem_filter.mpr
    constructor
    · apply mem_configurations.mpr
      refine ⟨by simp [card_image_of_injective _ hi],by rwa [sum_image hi.injOn],?_⟩
      rintro x hx hn
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,he⟩ := mem_image.mp hn
      have hab : b=a := Subtype.ext (same_abscissa (hh b) (hh a) (Or.inr he))
      subst b
      exact nonzero (hh a) (ho _ he)
    · ext a
      rw [mem_support]
      constructor
      · rintro ⟨x,hx,ha⟩
        obtain ⟨b,_,rfl⟩ := mem_image.mp hx
        exact same_abscissa (hh b) ha (Or.inl rfl) ▸ b.property
      · intro ha
        exact ⟨P ⟨a,ha⟩,mem_image_of_mem _ (mem_univ _),hh ⟨a,ha⟩⟩
  · intro P hP Q hQ he
    funext a
    change univ.image P = univ.image Q at he
    have hm : P a ∈ univ.image Q := by rw [←he]; exact mem_image_of_mem P (mem_univ a)
    obtain ⟨b,_,hb⟩ := mem_image.mp hm
    have hab : a=b := Subtype.ext (same_abscissa ((mem_signings.mp hP).1 a) ((mem_signings.mp hQ).1 b) (Or.inl hb.symm))
    exact hab.symm ▸ hb.symm
  · intro k hk
    obtain ⟨hk,hs⟩ := mem_filter.mp hk
    obtain ⟨hc,hsum,hf⟩ := mem_configurations.mp hk
    have hrep (a : s) : ∃ x ∈ k, x ∈ a.val.val := mem_support.mp (hs.symm ▸ a.property)
    choose P hp hh using hrep
    have hi := selected_injective hh
    have he : univ.image P = k := eq_of_subset_of_card_le
      (image_subset_iff.mpr fun a _ => hp a) (by simp [card_image_of_injective _ hi,hc])
    refine ⟨P,mem_signings.mpr ⟨hh,?_⟩,he⟩
    rw [←he,sum_image hi.injOn] at hsum
    exact hsum

private lemma flip_card (ho : ∀ x : G, x = -x → x=0) {s : Finset A} {P : s → G} (hp : P ∈ signings s) :
    (zeroSumSignFlips P).card = (signings s).card := by
  classical
  obtain ⟨hh,hz⟩ := mem_signings.mp hp
  apply card_nbij (signFlip P)
  · intro t ht
    refine mem_signings.mpr ⟨fun i => (coord_iff (hh i)).mpr ?_, (mem_zeroSumSignFlips ..).mp ht⟩
    by_cases h : i ∈ t <;> simp [signFlip,piecewise,h]
  · exact (signFlip_injective P fun i h => nonzero (hh i) (ho _ h)).injOn
  · intro Q hQ
    obtain ⟨hq,hQ⟩ := mem_signings.mp hQ
    obtain ⟨t,ht⟩ := (exists_signFlip_iff P Q).mpr (fun i => (coord_iff (hh i)).mp (hq i))
    exact ⟨t,(mem_zeroSumSignFlips ..).mpr (ht ▸ hQ),ht⟩

private lemma not_inverse {s : Finset A} {P : s → G} (hh : ∀ a, P a ∈ a.val.val) :
    ∀ i j, i ≠ j → P i ≠ -P j :=
  fun i j h he => h (Subtype.ext (same_abscissa (hh i) (hh j) (Or.inr he)))

open scoped Classical in
theorem six_signing_count (ho : ∀ x : G, x = -x → x=0) {s : Finset A} (hs : s.card = 6)
    {P : s → G} (hp : P ∈ signings s) :
    (signings s).card = if ∃ t : Finset s, t.card=3 ∧ ∑ i ∈ t, P i = 0 then 4 else 2 := by
  obtain ⟨hh,hz⟩ := mem_signings.mp hp
  rw [←flip_card ho hp]
  have H := six_signFlip_card P (by simpa using hs) hz ho (fun i => nonzero (hh i))
    (selected_injective hh) (not_inverse hh)
  split <;> rename_i h <;> simpa only [h,ite_true,ite_false] using H

private lemma unsigned_iff {s : Finset A} : s ∈ unsignedTriples G ↔ s.card = 3 ∧ (signings s).Nonempty := by
  classical
  constructor
  · intro h
    obtain ⟨g,hg,hz⟩ := (mem_filter.mp h).2
    exact ⟨unsignedTriple_card h,fun i => g i.val,mem_signings.mpr
      ⟨fun i => hg _ i.property,(sum_coe_sort s g).trans hz⟩⟩
  · rintro ⟨hs,P,hP⟩
    let g (i : A) := if h : i ∈ s then P ⟨i,h⟩ else 0
    obtain ⟨hh,hz⟩ := mem_signings.mp hP
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,g,?_,?_⟩
    · intro a ha; simpa [g,ha] using hh ⟨a,ha⟩
    · rw [← sum_coe_sort]; simpa [g] using hz

theorem three_signing_count (ho : ∀ x : G, x = -x → x=0) {s : Finset A} (hs : s ∈ unsignedTriples G) :
    (signings s).card = 2 := by
  classical
  obtain ⟨hc,P,hP⟩ := unsigned_iff.mp hs
  obtain ⟨hh,hz⟩ := mem_signings.mp hP
  rw [←flip_card ho hP]
  have hcard : Fintype.card s = 3 := by simpa using hc
  have he : zeroSumSignFlips P = {∅,univ} := by
    ext t
    rw [mem_zeroSumSignFlips,signFlip_sum_zero_iff P hz ho,mem_insert,mem_singleton]
    constructor
    · intro ht
      by_cases h : t = ∅
      · exact Or.inl h
      · right
        apply eq_univ_of_card
        have hle := three_le_of_zero_sum P (fun i => nonzero (hh i)) (not_inverse hh) t
          (nonempty_iff_ne_empty.mpr h) ht
        have := card_le_univ t
        omega
    · rintro (rfl | rfl)
      · exact sum_empty
      · exact hz
  rw [he,card_pair]
  exact fun h => by have e := congrArg Finset.card h; simp [hc] at e

private def cut (s a : Finset A) : Finset s := univ.filter fun i => i.val ∈ a
private def project {s : Finset A} (t : Finset s) : Finset A := t.map (Function.Embedding.subtype _)
private lemma project_cut {s a : Finset A} (h : a ⊆ s) : project (cut s a) = a := by
  ext i
  simp only [project,mem_map,cut,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply]
  exact ⟨fun ⟨j,hj,hji⟩ => hji ▸ hj, fun hi => ⟨⟨i,h hi⟩,hi,rfl⟩⟩

private lemma cut_card {s a : Finset A} (h : a ⊆ s) : (cut s a).card = a.card := by
  simpa [project] using congrArg Finset.card (project_cut h)

private lemma cut_union {s a b : Finset A} (hs : a ∪ b = s) (hd : Disjoint a b) :
    cut s b = (cut s a)ᶜ := by
  ext i
  have h := mem_union.mp (show i.val ∈ a ∪ b by rw [hs]; exact i.property)
  simp only [cut,mem_filter,mem_univ,true_and,mem_compl]
  exact ⟨fun hb ha => disjoint_left.mp hd ha hb, h.resolve_left⟩

private lemma sum_cut {s a : Finset A} (h : a ⊆ s) (f : A → G) :
    ∑ i ∈ cut s a, f i.val = ∑ x ∈ a, f x := by
  calc _ = ∑ x ∈ project (cut s a), f x := by simp [project]
       _ = _ := by rw [project_cut h]

private lemma combine {s a b : Finset A} (hs : a ∪ b = s) (hd : Disjoint a b)
    (ha : a ∈ unsignedTriples G) (hb : b ∈ unsignedTriples G) :
    ∃ P ∈ signings s, ∑ i ∈ cut s a, P i = 0 := by
  classical
  obtain ⟨f,hf,hfz⟩ := (mem_filter.mp ha).2
  obtain ⟨g,hg,hgz⟩ := (mem_filter.mp hb).2
  let P (i : s) := if i.val ∈ a then f i.val else g i.val
  have H (i : s) := mem_union.mp (show i.val ∈ a ∪ b by rw [hs]; exact i.property)
  have incl₁ : a ⊆ s := hs ▸ subset_union_left
  have incl₂ : b ⊆ s := hs ▸ subset_union_right
  have h₁ : ∑ i ∈ cut s a, P i = 0 := by
    rw [←hfz,←sum_cut incl₁]; apply sum_congr rfl
    intro i hi; simp [P,(mem_filter.mp hi).2]
  have h₂ : ∑ i ∈ cut s b, P i = 0 := by
    rw [←hgz,←sum_cut incl₂]; apply sum_congr rfl
    intro i hi; exact ite_eq_right (show i.val ∉ a from fun h => disjoint_left.mp hd h (mem_filter.mp hi).2)
  refine ⟨P,mem_signings.mpr ⟨?_,?_⟩,h₁⟩
  · intro i
    by_cases h : i.val ∈ a
    · simpa [P,h] using hf _ h
    · simpa [P,h] using hg _ ((H i).resolve_left h)
  · rw [←(cut s a).sum_add_sum_compl P,h₁,←cut_union hs hd,h₂,add_zero]

private lemma project_triple {s : Finset A} {P : s → G} (hp : P ∈ signings s) {t : Finset s}
    (ht : t.card=3) (hz : ∑ i ∈ t, P i = 0) : project t ∈ unsignedTriples G := by
  classical
  let f (a : A) := if h : a ∈ s then P ⟨a,h⟩ else 0
  have hv (i : s) : f i.val = P i := by simp [f]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simpa [project] using ht⟩,f,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (hv i).symm ▸ (mem_signings.mp hp).1 i
  · simpa only [project,sum_map,Function.Embedding.subtype_apply,hv] using hz

private lemma persist (ho : ∀ x : G, x = -x → x=0) {s : Finset A} (hs : s.card=6)
    {P Q : s → G} (hp : P ∈ signings s) (hq : Q ∈ signings s)
    {t : Finset s} (ht : t.card=3) (hz : ∑ i ∈ t, P i = 0) : ∑ i ∈ t, Q i = 0 := by
  classical
  obtain ⟨hh,hP⟩ := mem_signings.mp hp
  obtain ⟨hh',hQ⟩ := mem_signings.mp hq
  obtain ⟨r,rfl⟩ := (exists_signFlip_iff P Q).mpr (fun i => (coord_iff (hh i)).mp (hh' i))
  have hr := (six_signFlip_iff_of_triple P (by simpa using hs) hP ho (fun i => nonzero (hh i))
    (selected_injective hh) (not_inverse hh) ht hz r).mp hQ
  have he : t ⊆ r ∨ Disjoint t r := by
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inr (by simp)
    · exact Or.inl (subset_univ _)
    · exact Or.inl Subset.rfl
    · exact Or.inr disjoint_compl_right
  rcases he with h | h
  · have hh (i) (hi : i ∈ t) : signFlip P r i = -P i := by simp [signFlip,piecewise,h hi]
    rw [sum_congr rfl hh,sum_neg_distrib,hz,neg_zero]
  · have hh (i) (hi : i ∈ t) : signFlip P r i = P i := by simp [signFlip,piecewise,disjoint_left.mp h hi]
    rw [sum_congr rfl hh,hz]

private lemma union_card {a b : Finset A} (ha : a ∈ unsignedTriples G) (hb : b ∈ unsignedTriples G)
    (hd : Disjoint a b) : (a ∪ b).card=6 := by
  rw [card_union_of_disjoint hd,unsignedTriple_card ha,unsignedTriple_card hb]

private lemma join_four (ho : ∀ x : G, x = -x → x=0) {a b : Finset A}
    (ha : a ∈ unsignedTriples G) (hb : b ∈ unsignedTriples G) (hd : Disjoint a b) :
    (signings (a ∪ b)).card=4 := by
  classical
  obtain ⟨P,hP,hz⟩ := combine rfl hd ha hb
  rw [six_signing_count ho (union_card ha hb hd) hP,ite_eq_left]
  exact ⟨_,(cut_card subset_union_left).trans (unsignedTriple_card ha),hz⟩

private lemma parts_eq (ho : ∀ x : G, x = -x → x=0) {a b c d : Finset A}
    (ha : a ∈ unsignedTriples G) (hb : b ∈ unsignedTriples G) (hd : Disjoint a b)
    (hc : c ∈ unsignedTriples G) (he : d ∈ unsignedTriples G) (hf : Disjoint c d)
    (hu : a ∪ b = c ∪ d) : ({a,b} : Finset _) = {c,d} := by
  classical
  let s := a ∪ b
  have hs : s.card=6 := union_card ha hb hd
  have hu' : c ∪ d = s := hu.symm
  obtain ⟨P,hP,hz⟩ := combine (s := s) rfl hd ha hb
  obtain ⟨Q,hQ,hz'⟩ := combine hu' hf hc he
  have sub₁ : a ⊆ s := subset_union_left
  have sub₂ : b ⊆ s := subset_union_right
  have sub₃ : c ⊆ s := hu' ▸ subset_union_left
  have sub₄ : d ⊆ s := hu' ▸ subset_union_right
  have H := persist ho hs hQ hP ((cut_card sub₃).trans (unsignedTriple_card hc)) hz'
  have zz := six_zero_triples_eq_or_compl P (by simpa using hs) (mem_signings.mp hP).2
    (selected_injective (mem_signings.mp hP).1) ((cut_card sub₁).trans (unsignedTriple_card ha))
    ((cut_card sub₃).trans (unsignedTriple_card hc)) hz H
  have comp₁ := cut_union (s := s) rfl hd
  have comp₂ := cut_union hu' hf
  rcases zz with h | h
  · have h₁ := congrArg project h
    have h₂ := congrArg project (comp₂.trans ((congrArg (fun z : Finset s => zᶜ) h).trans comp₁.symm))
    rw [project_cut sub₃,project_cut sub₁] at h₁
    rw [project_cut sub₄,project_cut sub₂] at h₂
    rw [h₁,h₂]
  · have h₁ := congrArg project (h.trans comp₁.symm)
    have h₂ := congrArg project (comp₂.trans ((congrArg (fun z : Finset s => zᶜ) h).trans (compl_compl _)))
    rw [project_cut sub₃,project_cut sub₂] at h₁
    rw [project_cut sub₄,project_cut sub₁] at h₂
    rw [h₁,h₂,pair_comm]

private lemma unpack {p : Finset (Finset A)} (hp : p ∈ disjointPairs univ (unsignedTriples G)) :
    ∃ a b, p={a,b} ∧ a ∈ unsignedTriples G ∧ b ∈ unsignedTriples G ∧ Disjoint a b := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp ((mem_powersetCard.mp (mem_filter.mp hp).1).2)
  obtain ⟨ha,hb,_,hd⟩ := (mem_disjointPairs (fun s _ => subset_univ s)).mp hp
  exact ⟨a,b,rfl,ha,hb,hd⟩

noncomputable def pureSupports (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :
    Finset (Finset (Abscissa G)) := by
  classical exact (univ.powersetCard 6).filter fun s => (signings s).card = k

/-- Single-type supports with four lifts correspond to unordered disjoint
pairs of unsigned triple supports. -/
theorem four_pure_supports (ho : ∀ x : G, x = -x → x=0) :
    (pureSupports G 4).card = (disjointPairs univ (unsignedTriples G)).card := by
  classical
  symm
  apply card_nbij (fun p : Finset (Finset A) => p.biUnion id)
  · intro p hp
    obtain ⟨a,b,rfl,ha,hb,hd⟩ := unpack hp
    change ({a,b} : Finset _).biUnion id ∈ pureSupports G 4
    rw [show ({a,b} : Finset _).biUnion id = a ∪ b by simp]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,union_card ha hb hd⟩,
        join_four ho ha hb hd⟩
  · intro p hp q hq h
    obtain ⟨a,b,rfl,ha,hb,hd⟩ := unpack hp
    obtain ⟨c,d,rfl,hc,he,hf⟩ := unpack hq
    exact parts_eq ho ha hb hd hc he hf (by simpa using h)
  · intro s h
    obtain ⟨hs,hfour⟩ := mem_filter.mp h
    have h₆ := (mem_powersetCard.mp hs).2
    obtain ⟨P,hp⟩ := card_pos.mp (by omega : 0 < (signings s).card)
    have hh := six_signing_count ho h₆ hp
    have ⟨t,ht,hz⟩ : ∃ t : Finset s, t.card=3 ∧ ∑ i ∈ t, P i = 0 := by
      split at hh <;> first | assumption | omega
    have hc : tᶜ.card=3 := by rw [card_compl,Fintype.card_coe,h₆,ht]
    have hzc : ∑ i ∈ tᶜ, P i = 0 := by
      simpa only [hz,zero_add] using ((sum_add_sum_compl t P).trans (mem_signings.mp hp).2)
    have ha := project_triple hp ht hz
    have hb := project_triple hp hc hzc
    have hd : Disjoint (project t) (project tᶜ) := (disjoint_map _).mpr disjoint_compl_right
    have : Nonempty s := Fintype.card_pos_iff.mp (by simpa only [Fintype.card_coe,h₆] using (by decide : 0<6))
    have hn : project t ≠ project tᶜ := fun h =>
      (compl_ne_self (a := t)) (map_inj.mp h).symm
    refine ⟨{project t,project tᶜ},(mem_disjointPairs (fun a _ => subset_univ a)).mpr ⟨ha,hb,hn,hd⟩,?_⟩
    change ({project t,project tᶜ} : Finset _).biUnion id = s
    rw [show ({project t,project tᶜ} : Finset _).biUnion id = project t ∪ project tᶜ by simp]
    change t.map _ ∪ tᶜ.map _ = s
    rw [←map_union,sup_compl_eq_top]
    exact attach_map_val

theorem card_support {n : ℕ} {T : G} {k : Finset G} (hk : k ∈ configurations n T) : (signedSupport k).card=n := by
  obtain ⟨hc,_,hf⟩ := mem_configurations.mp hk
  have hn {x} (hx : x ∈ k) : x ≠ 0 := by rintro rfl; exact hf _ hx (by simpa using hx)
  rw [←hc]
  symm
  apply card_bij (fun x hx => abscissaOf x (hn hx))
  · exact fun x hx => mem_support.mpr ⟨x,hx,by simp [abscissaOf,signs]⟩
  · intro a ha b hb he
    rcases (signs_eq_iff _ _).mp (congrArg Subtype.val he) with h | h
    · exact h
    · exact (hf _ hb (h ▸ ha)).elim
  · intro a ha
    obtain ⟨x,hx,hm⟩ := mem_support.mp ha
    exact ⟨x,hx,Subtype.ext (sign_eq hm)⟩

/-- Summing the cardinalities of all six-abscissa signing fibers gives the
actual signed six-point group count. -/
theorem sum_six_signings (ho : ∀ x : G, x = -x → x=0) :
    ∑ s ∈ (univ : Finset A).powersetCard 6, (signings s).card = (configurations 6 (0:G)).card := by
  classical
  calc _ = ∑ s ∈ (univ : Finset A).powersetCard 6,
      ((configurations 6 (0:G)).filter (fun k => signedSupport k = s)).card := by
        apply sum_congr rfl
        intro s hs
        simpa only [(mem_powersetCard.mp hs).2] using signing_fiber ho s
       _ = _ := by
        rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr]
        exact fun k hk => mem_powersetCard.mpr ⟨subset_univ _,card_support hk⟩

theorem pure_histogram (ho : ∀ x : G, x = -x → x=0) :
    2*(pureSupports G 2).card + 4*(disjointPairs univ (unsignedTriples G)).card =
      (configurations 6 (0:G)).card := by
  classical
  rw [←four_pure_supports ho,←sum_six_signings ho]
  let S := (univ : Finset A).powersetCard 6
  calc _ = ∑ s ∈ S, (if (signings s).card = 2 then 2 else 0) +
              ∑ s ∈ S, (if (signings s).card = 4 then 4 else 0) := by
                simp [pureSupports,S,←sum_filter,mul_comm]
       _ = _ := by
         rw [←sum_add_distrib]
         apply sum_congr rfl
         intro s hs
         by_cases hn : (signings s).Nonempty
         · obtain ⟨P,hP⟩ := hn
           have h := six_signing_count ho (mem_powersetCard.mp hs).2 hP
           split at h <;> simp [h]
         · simp [not_nonempty_iff_eq_empty.mp hn]

private lemma empty_signing : (signings (∅ : Finset A)).card = 1 := by
  classical
  have he : signings (∅ : Finset A) = univ := by
    ext P
    rw [mem_signings]
    simp
    exact Subsingleton.elim _ _
  rw [he,card_univ]
  simp

private lemma min_signing {s : Finset A} (hs : s.Nonempty) (hn : (signings s).Nonempty) : 3 ≤ s.card := by
  obtain ⟨P,hP⟩ := hn
  obtain ⟨hh,hz⟩ := mem_signings.mp hP
  obtain ⟨a,ha⟩ := hs
  have hu : (univ : Finset s).Nonempty := ⟨⟨a,ha⟩,mem_univ _⟩
  simpa only [card_univ,Fintype.card_coe] using
    three_le_of_zero_sum P (fun i => nonzero (hh i)) (not_inverse hh) _ hu hz

section Both
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
local notation "B" => Abscissa H

/-- An abscissa support specifies its sets of curve and twist sign pairs.
The independent zero-sum choices on the two summands give its lifts. -/
noncomputable def histogramSupports (G H : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (k : ℕ) :
    Finset (Finset (Abscissa G) × Finset (Abscissa H)) := by
  classical
  exact univ.filter fun p => p.1.card+p.2.card = 6 ∧ (signings p.1).card*(signings p.2).card = k

private lemma mem_hist {s : Finset A} {t : Finset B} {k : ℕ} : (s,t) ∈ histogramSupports G H k ↔
    s.card+t.card = 6 ∧ (signings s).card*(signings t).card = k := by simp [histogramSupports]

private lemma mem_pure {s : Finset A} {k : ℕ} : s ∈ pureSupports G k ↔
    s.card = 6 ∧ (signings s).card=k := by simp only [pureSupports,mem_filter,mem_powersetCard,subset_univ,true_and]

private lemma both_nonempty (ho : ∀ x : G, x = -x → x=0) (ht : ∀ x : H, x = -x → x=0)
    {s : Finset A} {t : Finset B} {k : ℕ} (hk : k ≠ 0) (hs : s.Nonempty) (hm : t.Nonempty) :
    (s,t) ∈ histogramSupports G H k ↔ s ∈ unsignedTriples G ∧ t ∈ unsignedTriples H ∧ k=4 := by
  rw [mem_hist]
  constructor
  · rintro ⟨hc,he⟩
    have hu := mul_ne_zero_iff.mp (he.trans_ne hk)
    have hl := card_pos.mp (Nat.pos_of_ne_zero hu.1)
    have hr := card_pos.mp (Nat.pos_of_ne_zero hu.2)
    have := min_signing hs hl
    have := min_signing hm hr
    have ha := unsigned_iff.mpr ⟨by omega,hl⟩
    have hb := unsigned_iff.mpr ⟨by omega,hr⟩
    rw [three_signing_count ho ha,three_signing_count ht hb] at he
    exact ⟨ha,hb,he.symm⟩
  · rintro ⟨ha,hb,rfl⟩
    rw [unsignedTriple_card ha,unsignedTriple_card hb,three_signing_count ho ha,three_signing_count ht hb]
    decide

private lemma split_hist (ho : ∀ x : G, x = -x → x=0) (ht : ∀ x : H, x = -x → x=0)
    {k : ℕ} (hk : k ≠ 0) :
    histogramSupports G H k =
      pureSupports G k ×ˢ {(∅ : Finset B)} ∪ {(∅ : Finset A)} ×ˢ pureSupports H k ∪
      (if k=4 then unsignedTriples G ×ˢ unsignedTriples H else ∅) := by
  classical
  ext ⟨s,t⟩
  have eg : (∅ : Finset A) ∉ unsignedTriples G := fun h => by simpa using unsignedTriple_card h
  have eh : (∅ : Finset B) ∉ unsignedTriples H := fun h => by simpa using unsignedTriple_card h
  by_cases hs : s=∅
  · subst s
    by_cases h : k=4 <;> simp [h,mem_hist,mem_pure,empty_signing,eg]
  by_cases hm : t=∅
  · subst t
    by_cases h : k=4 <;> simp [h,mem_hist,mem_pure,empty_signing,eh]
  rw [both_nonempty ho ht hk (nonempty_iff_ne_empty.mpr hs) (nonempty_iff_ne_empty.mpr hm)]
  by_cases h : k=4 <;> simp [h,Ne.symm hs,Ne.symm hm]

private lemma hist_card (ho : ∀ x : G, x = -x → x=0) (ht : ∀ x : H, x = -x → x=0)
    {k : ℕ} (hk : k ≠ 0) :
    (histogramSupports G H k).card = (pureSupports G k).card + (pureSupports H k).card +
      (if k=4 then (unsignedTriples G).card*(unsignedTriples H).card else 0) := by
  classical
  let a := pureSupports G k ×ˢ {(∅ : Finset B)}
  let b := {(∅ : Finset A)} ×ˢ pureSupports H k
  let c := unsignedTriples G ×ˢ unsignedTriples H
  have hab : Disjoint a b := by
    apply disjoint_left.mpr
    rintro ⟨s,t⟩ hp hq
    have hh := (mem_pure.mp (mem_product.mp hp).1).1
    have he := mem_singleton.mp (mem_product.mp hq).1
    change s = ∅ at he
    rw [he,card_empty] at hh
    omega
  have hac : Disjoint a c := by
    apply disjoint_left.mpr
    rintro ⟨s,t⟩ hp hq
    have hh := (mem_pure.mp (mem_product.mp hp).1).1
    have he := unsignedTriple_card (mem_product.mp hq).1
    omega
  have hbc : Disjoint b c := by
    apply disjoint_left.mpr
    rintro ⟨s,t⟩ hp hq
    have hh := (mem_pure.mp (mem_product.mp hp).2).1
    have he := unsignedTriple_card (mem_product.mp hq).2
    omega
  rw [split_hist ho ht hk]
  change (a ∪ b ∪ (if k=4 then c else ∅)).card = _
  by_cases h : k=4
  · rw [ite_eq_left h,ite_eq_left h,card_union_of_disjoint (disjoint_union_left.mpr ⟨hac,hbc⟩),
      card_union_of_disjoint hab]
    simp [a,b,c]
  · rw [ite_eq_right h,ite_eq_right h,union_empty,card_union_of_disjoint hab]
    simp [a,b]

/-- Four-lift supports are counted by the two disjoint-triple counts and
the product of the two unsigned-triple counts. -/
theorem four_support_histogram (ho : ∀ x : G, x = -x → x=0) (ht : ∀ x : H, x = -x → x=0) :
    (histogramSupports G H 4).card = (disjointPairs univ (unsignedTriples G)).card +
      (disjointPairs univ (unsignedTriples H)).card + (unsignedTriples G).card*(unsignedTriples H).card := by
  rw [hist_card ho ht (by decide),four_pure_supports ho,four_pure_supports ht,ite_eq_left rfl]

/-- The two-lift count is obtained from the two signed six-point counts
after subtracting four signings for every same-type disjoint triple pair. -/
theorem two_support_histogram (ho : ∀ x : G, x = -x → x=0) (ht : ∀ x : H, x = -x → x=0) :
    2*(histogramSupports G H 2).card + 4*((disjointPairs univ (unsignedTriples G)).card +
      (disjointPairs univ (unsignedTriples H)).card) =
      (configurations 6 (0:G)).card+(configurations 6 (0:H)).card := by
  have hg := pure_histogram ho
  have hh := pure_histogram ht
  rw [hist_card ho ht (by decide),ite_eq_right (by decide : 2 ≠ 4),add_zero]
  omega

private lemma six_values (ho : ∀ x : G, x = -x → x=0) {s : Finset A} (hs : s.card=6) :
    (signings s).card=0 ∨ (signings s).card=2 ∨ (signings s).card=4 := by
  classical
  by_cases hn : (signings s).Nonempty
  · obtain ⟨P,hP⟩ := hn
    have hh := six_signing_count ho hs hP
    split at hh <;> omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- Every six-element support contributes to exactly one of the zero-,
two-, and four-lift classes. -/
theorem zero_two_four_total (ho : ∀ x : G, x = -x → x=0) (ht : ∀ x : H, x = -x → x=0) :
    (histogramSupports G H 0).card+(histogramSupports G H 2).card+(histogramSupports G H 4).card =
      (Fintype.card A+Fintype.card B).choose 6 := by
  classical
  let V := (univ : Finset (Finset A × Finset B)).filter fun p => p.1.card+p.2.card=6
  have he : histogramSupports G H 0 ∪ histogramSupports G H 2 ∪ histogramSupports G H 4 = V := by
    ext ⟨s,t⟩
    simp only [mem_union,mem_hist,V,mem_filter,mem_univ,true_and]
    constructor
    · tauto
    · intro hc
      by_cases hs : s=∅
      · subst s; simp only [card_empty,zero_add] at hc
        simpa [hc,empty_signing,or_assoc] using six_values ht hc
      by_cases h : t=∅
      · subst t; simp only [card_empty,add_zero] at hc
        simpa [hc,empty_signing,or_assoc] using six_values ho hc
      by_cases hz : (signings s).card*(signings t).card=0
      · exact Or.inl (Or.inl ⟨hc,hz⟩)
      have hh := (both_nonempty ho ht hz (nonempty_iff_ne_empty.mpr hs) (nonempty_iff_ne_empty.mpr h)).mp
        (mem_hist.mpr ⟨hc,rfl⟩)
      exact Or.inr ⟨hc,hh.2.2⟩
  have hd {i j : ℕ} (h : i≠j) : Disjoint (histogramSupports G H i) (histogramSupports G H j) := by
    apply disjoint_left.mpr
    rintro ⟨s,t⟩ hi hj
    exact h ((mem_hist.mp hi).2.symm.trans (mem_hist.mp hj).2)
  have hc : V.card = ((univ : Finset (A ⊕ B)).powersetCard 6).card := by
    apply card_nbij (fun p => disjSum p.1 p.2)
    · intro p hp; exact mem_powersetCard.mpr ⟨subset_univ _,(card_disjSum ..).trans (mem_filter.mp hp).2⟩
    · exact (sumEquiv.symm.injective : Function.Injective (fun p : Finset A × Finset B => disjSum p.1 p.2)).injOn
    · intro s hs
      exact ⟨(s.toLeft,s.toRight),mem_filter.mpr ⟨mem_univ _,card_toLeft_add_card_toRight.trans
        (mem_powersetCard.mp hs).2⟩,toLeft_disjSum_toRight⟩
  rw [←he,card_union_of_disjoint (disjoint_union_left.mpr ⟨hd (by decide),hd (by decide)⟩),
    card_union_of_disjoint (hd (by decide)),card_powersetCard,card_univ,Fintype.card_sum] at hc
  exact hc

end Both
end TraceCriterion.SupportHistogram
