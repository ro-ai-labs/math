import TraceCriterion.StandardCount

/-! Forgetting the first of two rotation orbits. A support here is an actual
finite set of abscissae over the ground field. -/
namespace TraceCriterion.ScaleSupports

open Finset
open TraceCriterion.MarkedScales

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Recover all abscissae in a set of cubed orbits. -/
noncomputable def abscissae (s : Finset (CubeOrbit F)) : Finset F :=
  univ.filter (fun x => ∃ u ∈ s, x^3 = (u.val : F))

theorem abscissae_injective : Function.Injective (abscissae (F := F)) := by
  intro s t h
  have sub {s t : Finset (CubeOrbit F)} (h : abscissae s ⊆ abscissae t) : s ⊆ t := by
    intro u hu
    obtain ⟨z, hz⟩ := u.property
    have hc : (z:F)^3 = (u.val:F) := congrArg Units.val hz
    obtain ⟨w, hw, hwu⟩ := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _, u, hu, hc⟩))).2
    have eq : u=w := Subtype.ext (Units.ext (hc.symm.trans hwu))
    exact eq ▸ hw
  exact Subset.antisymm (sub h.le) (sub h.ge)

/-- Each selected cubic value gives exactly three distinct abscissae. -/
theorem abscissae_card (s : Finset (CubeOrbit F)) (h₃ : 3 ∣ Fintype.card F - 1) :
    (abscissae s).card = 3*s.card := by
  classical
  let val (x : F) : ℤ := if x ∈ abscissae s then 1 else 0
  let inc (u : CubeOrbit F) : ℤ := if u ∈ s then 1 else 0
  let g := (powMonoidHom 3 : Fˣ →* Fˣ).rangeRestrict
  have he (z : Fˣ) : val (z:F) = inc (g z) := by
    have hz : ((g z).val : F)=(z:F)^3 := rfl
    have iff : (z:F) ∈ abscissae s ↔ g z ∈ s := by
      constructor
      · intro h
        obtain ⟨u,hu,eq⟩ := (mem_filter.mp h).2
        have hu' : g z = u := Subtype.ext (Units.ext (hz.trans eq))
        exact hu' ▸ hu
      · intro h
        exact mem_filter.mpr ⟨mem_univ _, g z, h, hz.symm⟩
    simp only [val, inc, iff]
  have zero : val 0 = 0 := by
    have h : (0:F) ∉ abscissae s := by
      intro hx
      obtain ⟨u,_,eq⟩ := (mem_filter.mp hx).2
      exact u.val.ne_zero (by simpa using eq.symm)
    simp [val, h]
  have h := sum_zero_units val
  rw [zero, zero_add] at h
  simp_rw [he] at h
  rw [show (∑ z, inc (g z)) = 3*∑ u, inc u from sum_cubes h₃ inc] at h
  simp [val, inc] at h
  exact_mod_cast h

noncomputable def startingSet (b : F) (c : CubeOrbit F) : Finset (CubeOrbit F) := by
  classical
  exact univ.filter (fun u => ¬ (IsSquare (b+(u.val:F)) ↔ IsSquare (b+((c*u).val:F))))

/-- The unordered mixed supports, with every underlying field abscissa included. -/
noncomputable def supports (b : F) (c : CubeOrbit F) : Finset (Finset F) := by
  classical
  exact (startingSet b c).image (fun u => abscissae {u,c*u})

theorem startingSet_card (b : F) (c : CubeOrbit F) : (startingSet b c).card = marked b c := by
  classical
  simp [startingSet, marked, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem support_card_six (b : F) (c : CubeOrbit F) (h₃ : 3 ∣ Fintype.card F - 1)
    {t : Finset F} (ht : t ∈ supports b c) : t.card = 6 := by
  classical
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  have hn : u ≠ c*u := by
    intro he
    have h := (mem_filter.mp hu).2
    exact h (by rw [← he])
  rw [abscissae_card _ h₃, card_pair hn]

private theorem pair_eq {G : Type*} [CommGroup G] [DecidableEq G] (c x y : G) :
    ({x,c*x}:Finset G) = {y,c*y} ↔ x=y ∨ (x=c*y ∧ c*x=y) := by
  constructor
  · intro h
    have hx : x ∈ ({y,c*y}:Finset G) := h ▸ mem_insert_self _ _
    have hy : y ∈ ({x,c*x}:Finset G) := h.symm ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at hx hy
    grind
  · rintro (rfl | ⟨h₁,h₂⟩)
    · rfl
    · rw [h₂, ← h₁, pair_comm]

/-- If the cube ratio is not an involution, marking is unique on each mixed support. -/
theorem supports_unique (b : F) (c : CubeOrbit F) (hc : c*c ≠ 1) :
    (supports b c).card = marked b c := by
  classical
  rw [← startingSet_card, supports, card_image_of_injective]
  intro x y he
  rcases (pair_eq c x y).mp (abscissae_injective he) with h | ⟨h₁,h₂⟩
  · exact h
  · apply False.elim (hc _)
    apply mul_right_cancel (b:=y)
    calc (c*c)*y = c*x := by rw [mul_assoc, ← h₁]
         _ = 1*y := by simpa using h₂

/-- At a nonidentity involution, every mixed support has two possible starting orbits. -/
theorem supports_twice (b : F) (c : CubeOrbit F) (hc : c*c = 1) (hne : c ≠ 1) :
    2*(supports b c).card = marked b c := by
  classical
  let s := startingSet b c
  let f (u : CubeOrbit F) := abscissae ({u,c*u} : Finset _)
  have hc' (x : CubeOrbit F) : c*(c*x)=x := by rw [← mul_assoc, hc, one_mul]
  have rev (x : CubeOrbit F) (hx : x ∈ s) : c*x ∈ s := by
    simp only [s, startingSet, mem_filter, mem_univ, true_and, hc'] at hx ⊢
    exact fun h => hx h.symm
  have fiber (u : CubeOrbit F) (hu : u ∈ s) : (s.filter (fun x => f x=f u)) = {u,c*u} := by
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_,he⟩
      rcases (pair_eq _ _ _).mp (abscissae_injective he) with h | ⟨h,_⟩
      exacts [Or.inl h, Or.inr h]
    · rintro (rfl | rfl)
      · exact ⟨hu,rfl⟩
      · exact ⟨rev u hu, congrArg abscissae ((pair_eq _ _ _).mpr (Or.inr ⟨rfl,hc' u⟩))⟩
  have hs := card_eq_sum_card_image f s
  have each (z : Finset F) (hz : z ∈ s.image f) : (s.filter (fun x => f x=z)).card=2 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rw [fiber u hu, card_pair]
    intro he
    exact hne (mul_right_cancel (show c*u=1*u by simpa using he.symm))
  rw [sum_congr rfl each, sum_const, nsmul_eq_mul] at hs
  rw [← startingSet_card]
  change 2*(s.image f).card = s.card
  simpa only [Nat.cast_id, mul_comm] using hs.symm

/-- The two multiplicities for the SEC 2 cube ratios. -/
theorem standard_multiplicities :
    2 * (supports 7 StandardCollision.minusOne).card = marked 7 StandardCollision.minusOne ∧
    (supports 7 StandardCollision.fiveFourths).card = marked 7 StandardCollision.fiveFourths := by
  let c := StandardCollision.minusOne
  let d := StandardCollision.fiveFourths
  have hc : c*c=1 := by
    apply Subtype.ext; apply Units.ext
    change (c.val : Secp256k1.F)*(c.val : Secp256k1.F)=1
    rw [show (c.val : Secp256k1.F) = -1 from StandardCollision.minusOne_val]
    ring
  have hc₁ : c ≠ 1 := by
    intro he
    have h := congrArg (fun u : CubeOrbit Secp256k1.F => (u.val : Secp256k1.F)) he
    rw [show (c.val : Secp256k1.F) = -1 from StandardCollision.minusOne_val] at h
    exact (by decide : (-1 : Secp256k1.F) ≠ 1) h
  have hd : d*d ≠ 1 := by
    intro he
    have h := congrArg (fun u : CubeOrbit Secp256k1.F => (u.val : Secp256k1.F)) he
    change (d.val : Secp256k1.F)*(d.val : Secp256k1.F)=1 at h
    rw [show (d.val : Secp256k1.F) = 5/4 from StandardCollision.fiveFourths_val] at h
    exact (by decide +kernel : (5/4 : Secp256k1.F)*(5/4) ≠ 1) h
  exact ⟨supports_twice 7 c hc hc₁, supports_unique 7 d hd⟩

/-- On the SEC 2 field the second shape gives twice as many actual mixed
six-abscissa supports as the first shape. -/
theorem standard_supports :
    (supports 7 StandardCollision.fiveFourths).card =
      2 * (supports 7 StandardCollision.minusOne).card :=
  standard_multiplicities.2.trans
    (StandardCollision.standard_collision.1.symm.trans standard_multiplicities.1.symm)

/-- Exact numbers of distinct six-abscissa mixed supports at the two scales. -/
theorem exact_supports :
    (supports 7 StandardCollision.minusOne).card = StandardCount.commonMarkedCount / 2 ∧
    (supports 7 StandardCollision.fiveFourths).card = StandardCount.commonMarkedCount := by
  have two := standard_multiplicities.1.trans StandardCount.exact_marked_counts.1
  exact ⟨by omega, standard_multiplicities.2.trans StandardCount.exact_marked_counts.2⟩

end TraceCriterion.ScaleSupports
