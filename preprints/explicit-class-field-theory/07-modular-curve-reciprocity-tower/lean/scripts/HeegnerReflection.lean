import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

/-!
# Independence from the orbit sums fixed by a reflection

For a family indexed by S × D, first sum over the p-group S and then
combine inverse pairs in D. The identity of D contributes just once.
The resulting sums detect independence of the whole family in
characteristic p. The argument uses translation and inversion of the
indices and works for noncyclic groups.

The final two theorems concern the possible complement of the orbit span in
the dihedral representation in Paper 07. The arithmetic construction
of the action and the exclusion of extra Selmer classes are separate.
-/

namespace HeegnerReflection

section Folding

variable {S D I V : Type*} [Fintype S] [Fintype D] [DecidableEq I] [AddCommGroup V]

/-- Sum each fibre of the label map on the second coordinate. In the
application each label stands for one orbit of inversion in D. -/
def orbitSums (Q : S × D → V) (label : D → I) (i : I) : V :=
  ∑ x, if label x.2 = i then Q x else 0

variable [Fintype I] {k : Type*} [Field k] [Module k V]

/-- A relation on orbit sums is the same relation with coefficients
constant on each fibre of the labels. -/
theorem combination_orbitSums (Q : S × D → V) (label : D → I) (b : I → k) :
    ∑ i, b i • orbitSums Q label i = ∑ x, b (label x.2) • Q x := by
  simp only [orbitSums, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  simp

variable [Group D]

/-- Independence after folding is equivalent to testing only
inversion-invariant relations on the sums over S. -/
theorem orbitSums_independent_iff (Q : S × D → V) (label : D → I)
    (onto : Function.Surjective label)
    (pairs : ∀ a b, label a = label b ↔ a = b ∨ a = b⁻¹) :
    LinearIndependent k (orbitSums Q label) ↔
      ∀ f : D → k, (∀ a, f a⁻¹ = f a) → (∑ x, f x.2 • Q x) = 0 → ∀ a, f a = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro test f even rel
    obtain ⟨r, hr⟩ := onto.hasRightInverse
    have eq (a : D) : f (r (label a)) = f a := by
      rcases (pairs _ _).mp (hr (label a)) with h | h
      · rw [h]
      · rw [h, even]
    have h : ∑ i, f (r i) • orbitSums Q label i = 0 := by
      rw [combination_orbitSums Q label (fun i => f (r i))]
      simpa only [eq] using rel
    exact fun a => (eq a).symm.trans (test _ h (label a))
  · intro test b rel i
    rw [combination_orbitSums] at rel
    have even (a : D) : b (label a⁻¹) = b (label a) :=
      congrArg b ((pairs _ _).mpr (Or.inr rfl))
    obtain ⟨a, rfl⟩ := onto i
    exact test (fun d => b (label d)) even rel a

end Folding

section Independence

variable {p : ℕ} [Fact p.Prime] {S D V : Type*}
  [Group S] [Fintype S] [Group D] [Fintype D] [AddCommGroup V] [Module (ZMod p) V]

/-- A relation can be translated whenever the same translation of
the family is induced by a linear map. -/
private theorem translate_relation (Q : S × D → V)
    (act : ∀ g : S × D, ∃ A : V →ₗ[ZMod p] V, ∀ i, A (Q i) = Q (g * i))
    (g : S × D) (f : S × D → ZMod p) (rel : ∑ i, f i • Q i = 0) :
    ∑ i, f (g * i) • Q i = 0 := by
  obtain ⟨A, hA⟩ := act g⁻¹
  have h := congrArg A rel
  rw [map_sum, map_zero, ← Equiv.sum_comp (Equiv.mulLeft g)] at h
  simpa [hA] using h

/-- For a p-group S, independence of the S-sums detects independence
of all the vectors. A nonzero kernel would have an S-fixed relation. -/
theorem independent_of_subgroup_sums (hS : IsPGroup p S) (Q : S × D → V)
    (act : ∀ g : S × D, ∃ A : V →ₗ[ZMod p] V, ∀ i, A (Q i) = Q (g * i))
    (test : ∀ f : D → ZMod p, (∑ x, f x.2 • Q x) = 0 → ∀ d, f d = 0) :
    LinearIndependent (ZMod p) Q := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f rel i
  by_contra hn
  let K := (Fintype.linearCombination (ZMod p) Q).ker
  let _ : Nontrivial K :=
    ⟨⟨⟨f, rel⟩, 0, fun h => hn (congrArg (fun v : K => v.val i) h)⟩⟩
  let _ : MulAction S K :=
    { smul := fun s b => ⟨_, translate_relation Q act (s⁻¹, 1) b.val b.property⟩
      one_smul := by
        intro b
        apply Subtype.ext
        funext x
        change b.val ((1⁻¹, 1) * x) = b.val x
        rw [inv_one, show ((1, 1) : S × D) = 1 from rfl, one_mul]
      mul_smul := by
        intro s t b
        apply Subtype.ext
        funext x
        change b.val (((s * t)⁻¹, 1) * x) = b.val ((t⁻¹, 1) * ((s⁻¹, 1) * x))
        simp [← mul_assoc] }
  have hd : p ∣ Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := K)).ne'
  have hz : (0 : K) ∈ MulAction.fixedPoints S K := fun _ => Subtype.ext rfl
  obtain ⟨b, hb, hne⟩ := hS.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hd hz
  have eq (x : S × D) : b.val (1, x.2) = b.val x := by
    have h := congrArg (fun v : K => v.val x) (hb x.1)
    change b.val ((x.1⁻¹, 1) * x) = b.val x at h
    cases x
    simpa using h
  have hrel : (∑ x, b.val (1, x.2) • Q x) = 0 := by
    simp_rw [eq]
    exact b.property
  apply hne
  apply Subtype.ext
  funext x
  exact ((eq x).symm.trans (test (fun d => b.val (1, d)) hrel x.2)).symm

/-- It suffices to check symmetry under inversion. Add each translate
of a relation to its reflection. The coefficient at the identity then
shows each coefficient is its own negative, so the relation itself is
symmetric. This also handles characteristic two. -/
theorem independent_of_symmetric_test (hS : IsPGroup p S) (Q : S × D → V)
    (act : ∀ g : S × D, ∃ A : V →ₗ[ZMod p] V, ∀ i, A (Q i) = Q (g * i))
    (reflect : ∃ c : V →ₗ[ZMod p] V, ∀ i, c (Q i) = Q i⁻¹)
    (test : ∀ f : D → ZMod p, (∀ a, f a⁻¹ = f a) →
      (∑ x, f x.2 • Q x) = 0 → ∀ a, f a = 0) :
    LinearIndependent (ZMod p) Q := by
  obtain ⟨c, hc⟩ := reflect
  apply independent_of_subgroup_sums hS Q act
  intro f rel
  have sym (d a : D) : f (d * a) + f (d * a⁻¹) = 0 := by
    have tr : ∑ x, f (d * x.2) • Q x = 0 :=
      translate_relation Q act (1, d) (fun x => f x.2) rel
    have inv : ∑ x, f (d * x.2⁻¹) • Q x = 0 := by
      have h := congrArg c tr
      rw [map_sum, map_zero, ← Equiv.sum_comp (Equiv.inv (S × D))] at h
      simpa [hc] using h
    refine test (fun j => f (d * j) + f (d * j⁻¹)) ?_ ?_ a
    · intro j
      simp [add_comm]
    · simp only [add_smul, Finset.sum_add_distrib, tr, inv, add_zero]
  apply test f _ rel
  intro a
  have h : f a⁻¹ + f a = 0 := by simpa using sym 1 a⁻¹
  have h' : f a + f a = 0 := by simpa using sym a 1
  exact add_right_cancel (h.trans h'.symm)

/-- The independence test in the reflection field is necessary and
sufficient. No choice of generators of either group is required. -/
theorem independent_iff_orbitSums (hS : IsPGroup p S) (Q : S × D → V)
    (act : ∀ g : S × D, ∃ A : V →ₗ[ZMod p] V, ∀ i, A (Q i) = Q (g * i))
    (reflect : ∃ c : V →ₗ[ZMod p] V, ∀ i, c (Q i) = Q i⁻¹)
    {I : Type*} [Fintype I] [DecidableEq I] (label : D → I)
    (onto : Function.Surjective label)
    (pairs : ∀ a b, label a = label b ↔ a = b ∨ a = b⁻¹) :
    LinearIndependent (ZMod p) Q ↔ LinearIndependent (ZMod p) (orbitSums Q label) := by
  rw [orbitSums_independent_iff Q label onto pairs]
  constructor
  · intro ind f _ rel a
    exact Fintype.linearIndependent_iff.mp ind (fun x => f x.2) rel (1, a)
  · exact independent_of_symmetric_test hS Q act reflect

end Independence

private theorem square_of_odd {D : Type*} [Group D] (odd : Odd (Nat.card D)) (d : D) :
    ∃ t, t * t = d := by
  obtain ⟨n, hn⟩ := odd
  refine ⟨d ^ (n + 1), ?_⟩
  rw [← pow_add, show n + 1 + (n + 1) = Nat.card D + 1 by rw [hn]; omega,
    pow_succ, pow_card_eq_one', one_mul]

/-- In a nonzero dihedral representation with no rotation-fixed
vectors, some nonzero vector is negated by the reflection. The only
group-order hypothesis is oddness of the rotation group. -/
theorem exists_odd_of_no_rotation_fixed {D k W : Type*} [Group D]
    [Field k] [AddCommGroup W] [Module k W] [Nontrivial W]
    (odd : Odd (Nat.card D)) (A : D →* Module.End k W) (c : W →ₗ[k] W)
    (invol : ∀ x, c (c x) = x) (dihedral : ∀ d x, c (A d x) = A d⁻¹ (c x))
    (noFixed : ∀ x, (∀ d, A d x = x) → x = 0) :
    ∃ x, x ≠ 0 ∧ c x = -x := by
  by_contra hn
  have hc : ∀ x, c x = x := by
    intro x
    by_contra hne
    refine hn ⟨c x - x, sub_ne_zero.mpr hne, ?_⟩
    rw [map_sub, invol, neg_sub]
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  apply hx
  apply noFixed
  intro d
  obtain ⟨t, ht⟩ := square_of_odd odd d
  have h := dihedral t x
  rw [hc, hc] at h
  rw [← ht, map_mul, mul_apply_eq_comp, h, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel, map_one, one_apply_eq_self]

/-- If the rotation order is invertible, a proper rotation-stable
subspace containing all rotation-fixed vectors misses an odd vector.
This yields the required vector outside the orbit span directly,
without choosing an invariant complement. -/
theorem exists_odd_outside {D k W : Type*} [Group D] [Fintype D]
    [Field k] [AddCommGroup W] [Module k W]
    (odd : Odd (Nat.card D)) (unit : (Fintype.card D : k) ≠ 0)
    (A : D →* Module.End k W) (c : W →ₗ[k] W)
    (invol : ∀ x, c (c x) = x) (dihedral : ∀ d x, c (A d x) = A d⁻¹ (c x))
    (U : Submodule k W) (proper : U ≠ ⊤)
    (stable : ∀ d x, x ∈ U → A d x ∈ U)
    (fixed : ∀ x, (∀ d, A d x = x) → x ∈ U) :
    ∃ x, x ∉ U ∧ c x = -x := by
  by_contra hn
  have diff (x : W) : c x - x ∈ U := by
    by_contra hx
    refine hn ⟨c x - x, hx, ?_⟩
    rw [map_sub, invol, neg_sub]
  apply proper
  apply top_unique
  intro x _
  have shifts (d : D) : x - A d x ∈ U := by
    obtain ⟨t, rfl⟩ := square_of_odd odd d
    have h := U.sub_mem (diff (A t x)) (stable t⁻¹ _ (diff x))
    rw [dihedral, map_sub, sub_sub_sub_cancel_left] at h
    have ht := stable t _ h
    rw [map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      mul_inv_cancel, map_one, one_apply_eq_self] at ht
    exact ht
  have trace : ∑ d, A d x ∈ U := by
    apply fixed
    intro g
    rw [map_sum]
    simp_rw [← mul_apply_eq_comp, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun d => A d x)
  have h : ∑ d, (x - A d x) ∈ U := U.sum_mem fun d _ => shifts d
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ] at h
  apply (U.smul_mem_iff unit).mp
  rw [Nat.cast_smul_eq_nsmul]
  simpa using U.add_mem h trace

#print axioms combination_orbitSums
#print axioms orbitSums_independent_iff
#print axioms independent_of_subgroup_sums
#print axioms independent_of_symmetric_test
#print axioms independent_iff_orbitSums
#print axioms exists_odd_of_no_rotation_fixed
#print axioms exists_odd_outside

end HeegnerReflection
