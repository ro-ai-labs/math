import TraceCriterion.SupportHistogram

/-! Incidence profiles for the actual unordered three-abscissa supports
admitting a signed zero sum in a finite group of odd order. -/

namespace TraceCriterion.SupportHistogram

open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
local notation "A" => Abscissa G

/-- A support belongs to the family when its three abscissae admit a choice
of one point per abscissa whose group sum is zero. -/
noncomputable def unsignedTriples (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Finset (Finset (Abscissa G)) := by
  classical
  exact (univ.powersetCard 3).filter fun s => ∃ g : Abscissa G → G,
    (∀ a ∈ s, g a ∈ a.val) ∧ (∑ a ∈ s, g a) = 0

theorem unsignedTriple_card {s : Finset A} (hs : s ∈ unsignedTriples G) : s.card = 3 :=
  (mem_powersetCard.mp (mem_filter.mp hs).1).2

private theorem triple_mem_iff {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    {a,b,c} ∈ unsignedTriples G ↔
      ∃ x ∈ a.val, ∃ y ∈ b.val, ∃ z ∈ c.val, x+y+z=0 := by
  classical
  have ha : a ∉ ({b,c}:Finset A) := by simp [hab,hac]
  have hb : b ∉ ({c}:Finset A) := by simp [hbc]
  constructor
  · intro hs
    obtain ⟨g,hg,h⟩ := (mem_filter.mp hs).2
    exact ⟨g a,hg _ (by simp),g b,hg _ (by simp),g c,hg _ (by simp),
      by simpa [sum_insert ha,sum_insert hb,add_assoc] using h⟩
  · rintro ⟨x,hx,y,hy,z,hz,h⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [ha,hb]⟩,
      (fun i => if i=a then x else if i=b then y else z),?_,?_⟩
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with H | H | H <;> subst i <;> simp [hab.symm,hac.symm,hbc.symm,hx,hy,hz]
    · simpa [ha,hb,hab.symm,hac.symm,hbc.symm,add_assoc] using h

omit [Fintype G] in
private theorem completion_iff (x y z : G) :
    (∃ i ∈ signs x, ∃ j ∈ signs y, ∃ k ∈ signs z, i+j+k=0) ↔
       signs (x+y)=signs z ∨ signs (x-y)=signs z := by
  rw [← signed_completions]
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,h⟩
    simp only [signs,mem_insert,mem_singleton] at hi hj hk
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
    all_goals first
      | exact Or.inl (by simpa [sub_eq_add_neg] using h)
      | exact Or.inr (Or.inl (by simpa [sub_eq_add_neg] using h))
      | exact Or.inr (Or.inr (Or.inl (by simpa [sub_eq_add_neg] using h)))
      | exact Or.inr (Or.inr (Or.inr (by simpa [sub_eq_add_neg] using h)))
      | exact Or.inl (by simpa [neg_add,add_comm,add_left_comm,add_assoc,sub_eq_add_neg] using congrArg Neg.neg h)
      | exact Or.inr (Or.inl (by simpa [neg_add,add_comm,add_left_comm,add_assoc,sub_eq_add_neg] using congrArg Neg.neg h))
      | exact Or.inr (Or.inr (Or.inl (by simpa [neg_add,add_comm,add_left_comm,add_assoc,sub_eq_add_neg] using congrArg Neg.neg h)))
      | exact Or.inr (Or.inr (Or.inr (by simpa [neg_add,add_comm,add_left_comm,add_assoc,sub_eq_add_neg] using congrArg Neg.neg h)))
  · rintro (h | h | h | h)
    · exact ⟨x,by simp [signs],y,by simp [signs],z,by simp [signs],h⟩
    · exact ⟨x,by simp [signs],y,by simp [signs],-z,by simp [signs],by simpa [sub_eq_add_neg] using h⟩
    · exact ⟨x,by simp [signs],-y,by simp [signs],z,by simp [signs],by simpa [sub_eq_add_neg] using h⟩
    · exact ⟨x,by simp [signs],-y,by simp [signs],-z,by simp [signs],by simpa [sub_eq_add_neg] using h⟩

private noncomputable def completions (a b : A) :=
  ((univ.erase a).erase b).filter fun c => {a,b,c} ∈ unsignedTriples G

private theorem pair_degree {a b : A} (hab : a≠b) :
    degree (unsignedTriples G) {a,b} = (completions a b).card := by
  classical
  symm
  apply card_bij (fun c _ => ({a,b,c} : Finset A))
  · intro c hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc).2,by simp⟩
  · intro c hc d hd he
    have hc' : c≠a ∧ c≠b := by simpa [completions,and_comm,and_assoc] using (mem_filter.mp hc).1
    have hm : c∈({a,b,d}:Finset A) := he ▸ (show c∈({a,b,c}:Finset A) by simp)
    simpa [hc'.1,hc'.2] using hm
  · intro s hs
    obtain ⟨hF, hsub⟩ := mem_filter.mp hs
    have ha := hsub (show a∈({a,b}:Finset A) by simp)
    have hb := hsub (show b∈({a,b}:Finset A) by simp)
    have hba : b ∈ s.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
    have hrest : ((s.erase a).erase b).card = 1 := by
      rw [card_erase_of_mem hba,card_erase_of_mem ha,unsignedTriple_card hF]
    obtain ⟨c,hc⟩ := card_eq_one.mp hrest
    have hm : c ∈ (s.erase a).erase b := by simp [hc]
    have h3 : ({a,b,c}:Finset A)=s := by
      rw [← hc,insert_erase hba,insert_erase ha]
    have hex : c ∈ ((univ.erase a).erase b) :=
      mem_erase.mpr ⟨ne_of_mem_erase hm,mem_erase.mpr ⟨ne_of_mem_erase (mem_of_mem_erase hm),mem_univ _⟩⟩
    exact ⟨c,mem_filter.mpr ⟨hex,h3 ▸ hF⟩,h3⟩

omit [Fintype G] [DecidableEq G] in
private theorem same_diff {i j k l : G} (h : i-j=k-l) : i=j ↔ k=l := by
  rw [← sub_eq_zero,h,sub_eq_zero]

private theorem card_erase_plus {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    (s.erase a).card + (if a∈s then 1 else 0) = s.card := by
  by_cases h : a∈s
  · rw [card_erase_of_mem h,ite_eq_left h]
    have := card_pos.mpr ⟨a,h⟩
    omega
  · simp [h]

/-- Every distinct pair has two candidate completions. A directed doubling
relation removes one. A two-cycle removes both. -/
theorem unsigned_pair_degree (hodd : ∀ x : G, 2 • x=0 → x=0) {a b : A} (hab : a≠b) :
    degree (unsignedTriples G) {a,b} + (if doubling hodd a=b then 1 else 0) +
      (if doubling hodd b=a then 1 else 0) = 2 := by
  classical
  obtain ⟨x,hx,rfl⟩ := represents a
  obtain ⟨y,hy,rfl⟩ := represents b
  let a := abscissaOf x hx
  let b := abscissaOf y hy
  have hxy : signs x ≠ signs y := fun he => hab (Subtype.ext he)
  have hz := (not_or.mp (mt (signs_eq_iff x y).mpr hxy))
  have hs : x+y≠0 := fun h => hz.2 (add_eq_zero_iff_eq_neg.mp h)
  have hd : x-y≠0 := fun h => hz.1 (sub_eq_zero.mp h)
  let c := abscissaOf (x+y) hs
  let d := abscissaOf (x-y) hd
  have hcd : c≠d := fun he => completion_abscissae_distinct
      (fun h => hx (hodd x h)) (fun h => hy (hodd y h)) (congrArg Subtype.val he)
  have hset : completions a b = (({c,d}:Finset A).erase a).erase b := by
    ext z
    obtain ⟨w,hw,rfl⟩ := represents z
    simp only [completions,mem_filter,mem_erase,mem_univ,and_true,mem_insert,mem_singleton]
    by_cases hw₁ : abscissaOf w hw=a
    · simp [hw₁]
    by_cases hw₂ : abscissaOf w hw=b
    · simp [hw₂]
    have H : ({a,b,abscissaOf w hw}:Finset A) ∈ unsignedTriples G ↔
        abscissaOf w hw=c ∨ abscissaOf w hw=d := by
      rw [triple_mem_iff (show a≠b from hab) (Ne.symm hw₁) (Ne.symm hw₂)]
      change (∃ i ∈ signs x, ∃ j ∈ signs y, ∃ k ∈ signs w, i+j+k=0) ↔ _
      rw [completion_iff]
      simp [c,d,abscissaOf,Subtype.ext_iff,eq_comm]
    rw [H]
    tauto
  have ha_mem : a ∈ ({c,d} : Finset A) ↔ doubling hodd a=b := by
    rw [show doubling hodd a=abscissaOf (2 • x) (fun h => hx (hodd x h)) by apply doubling_apply]
    simp only [mem_insert,mem_singleton,Subtype.ext_iff]
    change signs x=signs (x+y) ∨ signs x=signs (x-y) ↔ signs (2 • x)=signs y
    rw [eq_comm (a:=signs x) (b:=signs (x+y)),eq_comm (a:=signs x) (b:=signs (x-y))]
    simp only [signs_eq_iff,add_eq_left,hy,false_or,
      show x-y=x ↔ y=0 by simp,
      show x+y= -x ↔ 2 • x= -y from same_diff (by abel),
      show x-y= -x ↔ 2 • x=y from same_diff (by abel)]
    tauto
  have hb_mem : b ∈ ({c,d} : Finset A) ↔ doubling hodd b=a := by
    rw [show doubling hodd b=abscissaOf (2 • y) (fun h => hy (hodd y h)) by apply doubling_apply]
    simp only [mem_insert,mem_singleton,Subtype.ext_iff]
    change signs y=signs (x+y) ∨ signs y=signs (x-y) ↔ signs (2 • y)=signs x
    rw [eq_comm (a:=signs y) (b:=signs (x+y)),eq_comm (a:=signs y) (b:=signs (x-y))]
    simp only [signs_eq_iff,add_eq_right,hx,false_or,
      show x-y= -y ↔ x=0 from same_diff (by abel),
      show x+y= -y ↔ 2 • y= -x from same_diff (by abel),
      show x-y=y ↔ 2 • y=x from (same_diff (k:=x) (l:=2 • y) (by abel)).trans eq_comm]
    tauto
  change degree (unsignedTriples G) {a,b} + _ + _ = _
  rw [pair_degree hab,hset]
  have hcard : ({c,d}:Finset A).card = 2 := card_pair hcd
  have H := card_erase_plus ({c,d} : Finset A) a
  have H' := card_erase_plus (({c,d} : Finset A).erase a) b
  have hm : b∈({c,d}:Finset A).erase a ↔ doubling hodd b=a := by
    rw [mem_erase,hb_mem,and_iff_right (show b≠a from Ne.symm hab)]
  simp only [ha_mem,hcard] at H
  simp only [hm] at H'
  change _ + (if doubling hodd a=b then 1 else 0) + (if doubling hodd b=a then 1 else 0) = 2
  omega


private theorem vertex_pair_sum {α : Type*} [DecidableEq α] [Fintype α]
    (F : Finset (Finset α)) (hF : ∀ s ∈ F, s.card = 3) (a : α) :
    ∑ b ∈ univ.erase a, degree F {a,b} = 2*degree F {a} := by
  classical
  have H (b : α) : degree F {a,b} =
      ∑ s ∈ F, if a∈s then (if b∈s then 1 else 0) else 0 := by
    simp only [degree,insert_subset_iff,singleton_subset_iff, ← ite_and,
      sum_boole,Nat.cast_id]
  have J (s : Finset α) (hs : s∈F) :
      (∑ b ∈ univ.erase a, if a∈s then (if b∈s then 1 else 0) else 0) = if a∈s then 2 else 0 := by
    by_cases h : a∈s
    · simp only [ite_eq_left h,sum_boole,Nat.cast_id]
      have he : (univ.erase a).filter (fun b => b∈s) = s.erase a := by ext b; simp
      rw [he,card_erase_of_mem h,hF s hs]
    · simp [h]
  simp_rw [H]
  rw [sum_comm,sum_congr rfl J]
  simp [degree,sum_ite, mul_comm]

/-- Number of incident unordered supports at each nonzero abscissa.
Only a fixed point of doubling gains a completion. -/
theorem unsigned_vertex_degree (hodd : ∀ x : G, 2 • x=0 → x=0) (hsize : 5 ≤ Fintype.card G) (a : A) :
    degree (unsignedTriples G) {a} =
      if doubling hodd a=a then (Fintype.card G-5)/2+1 else (Fintype.card G-5)/2 := by
  classical
  let e := doubling hodd
  let S := (univ : Finset A).erase a
  have H (b : A) (hb : b ∈ S) := unsigned_pair_degree hodd (Ne.symm (ne_of_mem_erase hb))
  have J := sum_congr rfl H
  change (∑ b ∈ S, (degree (unsignedTriples G) {a,b} +
    (if e a=b then 1 else 0) + (if e b=a then 1 else 0))) = ∑ _b ∈ S, 2 at J
  rw [sum_add_distrib,sum_add_distrib,vertex_pair_sum _ (fun _ hs => unsignedTriple_card hs)] at J
  have ep (u : A) : (∑ b ∈ S, if u=b then 1 else 0) = if u=a then 0 else 1 := by
    simp [S,eq_comm]
  have e1 := ep (e a)
  have e2 : (∑ b ∈ S, if e b=a then 1 else 0) = if e a=a then 0 else 1 := by
    have eqw (b : A) : e b=a ↔ e.symm a=b := ⟨fun h => by rw [← h,e.symm_apply_apply],
      fun h => by rw [← h,e.apply_symm_apply]⟩
    simp_rw [eqw]
    rw [ep]
  have sc : S.card = (Fintype.card G-1)/2-1 := by
    rw [show S=(univ:Finset A).erase a by rfl,card_erase_of_mem (mem_univ a),card_univ,abscissa_card hodd]
  rw [e1,e2,sum_const,sc,
    nsmul_eq_mul] at J
  change _ = if e a=a then _ else _
  split_ifs with h
  · simp [h] at J
    omega
  · simp [h] at J
    omega

private theorem pair_in_edges {α : Type*} [DecidableEq α] [Fintype α] (e : Equiv.Perm α)
    {a b : α} (hab : a≠b) : ({a,b}:Finset α) ∈ edges e ↔ e a=b ∨ e b=a := by
  constructor
  · intro hm
    obtain ⟨x,hx,he⟩ := mem_image.mp hm
    have H := congrArg (fun s : Finset α => (s : Set α)) he
    simp only [coe_insert,coe_singleton,Set.pair_eq_pair_iff] at H
    rcases H with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h ▸ hab.symm⟩,by simp [h]⟩
    · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,h ▸ hab⟩,by simp [h,pair_comm]⟩

/-- The actual number of disjoint unordered pairs of zero-sum triple
supports, with both incidence profiles supplied by the signed group law. -/
theorem unsigned_disjoint_pair_count (hodd : ∀ x : G, 2 • x=0 → x=0) (hsize : 5 ≤ Fintype.card G) :
    let F := unsignedTriples G
    let v := (Fintype.card G-1)/2
    let f := ((univ.filter fun x : G => 3 • x=0).card-1)/2
    let b := (Fintype.card G-5)/2
    (disjointPairs univ F).card + f*((b+1).choose 2)+(v-f)*(b.choose 2)+(v-f) =
      F.card.choose 2 + v.choose 2 + ((univ.filter fun x : G => 5 • x=0).card-1)/4 := by
  refine k1pairs_of_incidence hodd (unsignedTriples G) (fun _ hs => unsignedTriple_card hs) _
    (unsigned_vertex_degree hodd hsize) ?_
  intro u hu
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hu).2
  have H := unsigned_pair_degree hodd hab
  simp only [pair_in_edges _ hab]
  split_ifs with h
  · rcases h with h | h <;> simp [h] at H <;> omega
  · simp only [not_or] at h
    simpa [h.1,h.2] using H

private theorem torsion_card_odd (k : ℕ) (hodd : ∀ x : G, 2 • x=0 → x=0) :
    let t := (univ.filter fun x : G => k • x=0).card
    t = 2*((t-1)/2)+1 := by
  let D := univ.filter fun x : G => k • x=0
  have hD : (0 : G) ∈ D := by simp [D]
  have hpos := card_pos.mpr ⟨0,hD⟩
  have H := signed_orbit_card (D.erase 0) (by intro x hx; simp [D] at hx ⊢; exact hx) (by
    intro x hx he
    exact (ne_of_mem_erase hx) (hodd x (by rw [two_nsmul,add_eq_zero_iff_eq_neg];exact he.symm)))
  rw [card_erase_of_mem hD] at H
  change D.card = 2*((D.card-1)/2)+1
  omega

/-- The number of unsigned collinear triple supports is B(h,t₃)/2. -/
theorem unsigned_triple_count (hodd : ∀ x : G, 2 • x=0 → x=0) (hsize : 5 ≤ Fintype.card G) :
    let h := Fintype.card G
    let t := (univ.filter fun x : G => 3 • x=0).card
    (unsignedTriples G).card = (h^2+3+2*t-6*h)/12 := by
  classical
  let F := unsignedTriples G
  let e := doubling hodd
  let h := Fintype.card G
  let b := (h-5)/2
  let v := (h-1)/2
  let t := (univ.filter fun x : G => 3 • x=0).card
  let f := (t-1)/2
  have H (a : A) : degree F {a} = ∑ s ∈ F, if a∈s then 1 else 0 := by
    simp [degree]
  have I (s : Finset A) (hs : s∈F) : (∑ a : A, if a∈s then (1:ℕ) else 0) = 3 := by
    rw [sum_boole,show (univ.filter fun a : A => a∈s)=s by ext a; simp only [mem_filter,mem_univ,true_and]]
    exact unsignedTriple_card hs
  have J : ∑ a : A, degree F {a} = 3*F.card := by
    simp_rw [H]
    rw [sum_comm,sum_congr rfl I,sum_const,nsmul_eq_mul,mul_comm,Nat.cast_id]
  have hd (a : A) : degree F {a} = b+(if e a=a then 1 else 0) := by
    rw [unsigned_vertex_degree hodd hsize]
    change (if e a=a then b+1 else b) = _
    split <;> simp_all
  simp_rw [hd] at J
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,abscissa_card hodd,sum_boole] at J
  change v*b+(fixed e).card = 3*F.card at J
  rw [(doubling_orbit_counts hodd).1] at J
  change v*b+f = 3*F.card at J
  have hh : h=2*v+1 := by simpa [h,v] using torsion_card_odd (G:=G) 0 hodd
  have ht : t=2*f+1 := torsion_card_odd 3 hodd
  have hv : v=b+2 := by dsimp [v,b,h] at *; omega
  have eqn : 12*F.card+6*h=h^2+3+2*t := by
    rw [hh,ht,hv]
    rw [hv] at J
    nlinarith only [J]
  change F.card=(h^2+3+2*t-6*h)/12
  omega

/-- Equation (k1pairs) as an explicit function of the group order and the
sizes of its 3- and 5-torsion subgroups. -/
private theorem unsigned_disjoint_pair_formula_of_size (hodd : ∀ x : G, 2 • x=0 → x=0) (hsize : 5 ≤ Fintype.card G) :
    let h := Fintype.card G
    let t₃ := (univ.filter fun x : G => 3 • x=0).card
    let t₅ := (univ.filter fun x : G => 5 • x=0).card
    let v := (h-1)/2
    let f := (t₃-1)/2
    let b := (h-5)/2
    let L := (h^2+3+2*t₃-6*h)/12
    (disjointPairs univ (unsignedTriples G)).card =
      L.choose 2 + v.choose 2 + (t₅-1)/4 -
        (f*((b+1).choose 2)+(v-f)*(b.choose 2)+(v-f)) := by
  have H := unsigned_disjoint_pair_count hodd hsize
  dsimp only at H ⊢
  rw [unsigned_triple_count hodd hsize] at H
  omega

/-- Equation (k1pairs) as an explicit function of the group order and the
sizes of its 3- and 5-torsion subgroups. -/
theorem unsigned_disjoint_pair_formula (hodd : Odd (Fintype.card G)) :
    let h := Fintype.card G
    let t₃ := (univ.filter fun x : G => 3 • x=0).card
    let t₅ := (univ.filter fun x : G => 5 • x=0).card
    let v := (h-1)/2
    let f := (t₃-1)/2
    let b := (h-5)/2
    let L := (h^2+3+2*t₃-6*h)/12
    (disjointPairs univ (unsignedTriples G)).card =
      L.choose 2 + v.choose 2 + (t₅-1)/4 -
        (f*((b+1).choose 2)+(v-f)*(b.choose 2)+(v-f)) := by
  have ht (x : G) (hx : 2 • x=0) : x=0 := by
    obtain ⟨k,hk⟩ := hodd
    have H : Fintype.card G • x=0 := card_nsmul_eq_zero
    rwa [hk,add_nsmul,mul_nsmul,hx,smul_zero,one_nsmul,zero_add] at H
  by_cases hsize : 5 ≤ Fintype.card G
  · exact unsigned_disjoint_pair_formula_of_size ht hsize
  have hempty : unsignedTriples G = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
    have hl := card_le_univ s
    rw [unsignedTriple_card hs,abscissa_card ht] at hl
    omega
  have t3le := card_le_univ (univ.filter fun x : G => 3 • x=0)
  have t5le := card_le_univ (univ.filter fun x : G => 5 • x=0)
  obtain ⟨k,hk⟩ := hodd
  have hk' : Fintype.card G=1 ∨ Fintype.card G=3 := by omega
  have hL : (Fintype.card G^2+3+2*(univ.filter fun x : G => 3 • x=0).card-
      6*Fintype.card G)/12=0 := by
    rcases hk' with hh|hh <;> rw [hh] at * <;> norm_num at * <;> omega
  have hv : ((Fintype.card G-1)/2).choose 2=0 := Nat.choose_eq_zero_of_lt (by omega)
  have h5 : ((univ.filter fun x : G => 5 • x=0).card-1)/4=0 := by omega
  dsimp only
  rw [hempty,hL,hv,h5]
  simp [disjointPairs,powersetCard_eq_empty.mpr (show (∅ : Finset (Finset A)).card < 2 by simp)]

end TraceCriterion.SupportHistogram
